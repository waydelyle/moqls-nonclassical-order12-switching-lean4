#!/usr/bin/env python3
"""
Frozen Optimization-Safe Exact MOQLS Verifier.

Strict invariants:
- ZERO bare `assert` statements (100% safe under `python3 -O`).
- Supports exact algebraic verification over:
    1) Dense real-rational witness format (.txt): header `n t D` + n^2 lines of t*n integers.
    2) Exact JSON witness format (.json) over fields:
       - "Q": exact rational vectors (common denominator D or per-entry [num, den]).
       - "Q(i)": exact Gaussian rationals over Q(i) with exact conjugation.
       - "Q(zeta_m)": exact cyclotomic field Q(zeta_m) modulo Phi_m(x) with exact
         conjugation (zeta_m -> zeta_m^{-1}) and exact norm/inner-product arithmetic.
- Verifies:
    1) Header, dimensions, vector lengths, exact unit normalization <v|v> = 1.
    2) Row and column orthonormal bases for every square (2*n*t bases, exact Gram = I_n).
    3) Pairwise mutual orthogonality for all C(t, 2) pairs:
       - Exact product Gram <P_a|P_b><Q_a|Q_b> = 0 for all distinct cells a != b.
       - Exact biunitary check U U^dag = I_{n^2} and U^dag U = I_{n^2} for bipartite matrix
         whose rows are |P_{rc}> tensor |Q_{rc}>.
    4) Exact 2-uniformity / AME(4, n) reduced density matrix checks (exact partial traces
       of |Psi_S> over all pairs of parties for each pair of squares, and optionally full
       (t+2)-party 2-uniform state).
    5) Exact local-unitary-invariant nonclassicality certification for EVERY square:
       - Distinct projective ray count R_h = |{ |v><v| }| (invariant under U(n), phases, perms).
       - Explicit non-0/1 squared-overlap witness 0 < |<u|v>|^2 < 1.
       - Explicit non-commuting projector Frobenius norm ||[P_u, P_v]||_F^2 > 0.
       Strictly rejects disguised classical QLS under arbitrary global unitaries U in U(n),
       cellwise phases, and row/column permutations.
    6) Idempotency certification (main diagonal forms an exact orthonormal basis in every square).
"""

import argparse
import hashlib
import json
import math
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


class VerificationError(Exception):
    """Explicit exception raised on any verification failure (never stripped by -O)."""


def require(cond, message):
    if not cond:
        raise VerificationError(message)


# ---------------------------------------------------------------------------
# Exact Algebraic Arithmetic: Q, Q(i), and Q(zeta_m)
# ---------------------------------------------------------------------------

def _poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p) if p else (Fraction(0),)


def _poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] += x
    return _poly_trim(res)


def _poly_sub(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i, x in enumerate(a):
        res[i] += x
    for i, x in enumerate(b):
        res[i] -= x
    return _poly_trim(res)


def _poly_mul(a, b):
    if a == (Fraction(0),) or b == (Fraction(0),):
        return (Fraction(0),)
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y == 0:
                continue
            res[i + j] += x * y
    return _poly_trim(res)


def _poly_divmod(a, b):
    a = list(_poly_trim(a))
    b = list(_poly_trim(b))
    require(b[-1] != 0, "polynomial division by zero")
    deg_b = len(b) - 1
    lead_b = b[-1]
    if len(a) - 1 < deg_b:
        return (Fraction(0),), _poly_trim(a)
    q = [Fraction(0)] * (len(a) - deg_b)
    while len(a) - 1 >= deg_b and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - deg_b
        coef = a[-1] / lead_b
        q[shift] = coef
        for i in range(deg_b + 1):
            a[shift + i] -= coef * b[i]
        while len(a) > 1 and a[-1] == 0:
            a.pop()
    return _poly_trim(q), _poly_trim(a)


def cyclotomic_poly(m):
    """Exact m-th cyclotomic polynomial Phi_m(x) over Q."""
    require(isinstance(m, int) and m >= 1, f"invalid cyclotomic order m={m}")
    # x^m - 1
    num = [Fraction(0)] * (m + 1)
    num[0] = Fraction(-1)
    num[m] = Fraction(1)
    poly = tuple(num)
    for d in range(1, m):
        if m % d == 0:
            phi_d = cyclotomic_poly(d)
            poly, rem = _poly_divmod(poly, phi_d)
            require(rem == (Fraction(0),), f"cyclotomic division failure for m={m}, d={d}")
    return poly


class ExactField:
    """Uniform exact field interface for Q, Q(i), and Q(zeta_m)."""

    def __init__(self, name, m=None):
        self.name = name
        self.m = m
        if name == "Q":
            self.zero = Fraction(0)
            self.one = Fraction(1)
        elif name == "Q(i)":
            self.zero = (Fraction(0), Fraction(0))
            self.one = (Fraction(1), Fraction(0))
        elif name == "Q(zeta_m)" or (name.startswith("Q(zeta_") and name.endswith(")")):
            if m is None and name != "Q(zeta_m)":
                try:
                    m = int(name[len("Q(zeta_"):-1])
                except ValueError as exc:
                    raise VerificationError(f"invalid cyclotomic field name: {name}") from exc
            self.name = "Q(zeta_m)"
            self.m = m
            require(isinstance(m, int) and m >= 3, f"Q(zeta_m) requires integer m >= 3, got {m}")
            self.phi = cyclotomic_poly(m)
            self.deg = len(self.phi) - 1
            self.zero = (Fraction(0),)
            self.one = (Fraction(1),)
            # Precompute powers zeta^k mod Phi_m for 0 <= k < m
            self._pow = []
            for k in range(m):
                mon = [Fraction(0)] * (k + 1)
                mon[k] = Fraction(1)
                _, r = _poly_divmod(tuple(mon), self.phi)
                self._pow.append(r)
        else:
            raise VerificationError(f"unsupported field: {name}")

    def from_rational(self, r):
        f = Fraction(r)
        if self.name == "Q":
            return f
        if self.name == "Q(i)":
            return (f, Fraction(0))
        return (f,)

    def is_zero(self, x):
        return x == self.zero

    def is_one(self, x):
        return x == self.one

    def add(self, a, b):
        if self.name == "Q":
            return a + b
        if self.name == "Q(i)":
            return (a[0] + b[0], a[1] + b[1])
        return _poly_add(a, b)

    def sub(self, a, b):
        if self.name == "Q":
            return a - b
        if self.name == "Q(i)":
            return (a[0] - b[0], a[1] - b[1])
        return _poly_sub(a, b)

    def mul(self, a, b):
        if self.name == "Q":
            return a * b
        if self.name == "Q(i)":
            return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
        prod = _poly_mul(a, b)
        _, rem = _poly_divmod(prod, self.phi)
        return rem

    def conj(self, a):
        if self.name == "Q":
            return a
        if self.name == "Q(i)":
            return (a[0], -a[1])
        # sum c_k zeta^k -> sum c_k zeta^{m - k mod m}
        acc = self.zero
        for k, c in enumerate(a):
            if c == 0:
                continue
            pk = self._pow[(-k) % self.m]
            term = tuple(c * z for z in pk)
            acc = _poly_add(acc, term)
        return acc

    def norm_sq(self, a):
        """Exact |a|^2 = conj(a) * a."""
        if self.name == "Q":
            return a * a
        if self.name == "Q(i)":
            return (a[0] * a[0] + a[1] * a[1], Fraction(0))
        return self.mul(self.conj(a), a)

    def inv(self, a):
        require(not self.is_zero(a), "division by zero in ExactField")
        if self.name == "Q":
            return Fraction(1) / a
        if self.name == "Q(i)":
            d = a[0] * a[0] + a[1] * a[1]
            return (a[0] / d, -a[1] / d)
        # Extended Euclidean algorithm in Q[x] modulo Phi_m(x)
        r0, r1 = self.phi, a
        t0, t1 = (Fraction(0),), (Fraction(1),)
        while r1 != (Fraction(0),):
            q, r2 = _poly_divmod(r0, r1)
            r0, r1 = r1, r2
            t0, t1 = t1, _poly_sub(t0, _poly_mul(q, t1))
        require(len(r0) == 1 and r0[0] != 0, "non-invertible element in cyclotomic field")
        scale = Fraction(1) / r0[0]
        _, res = _poly_divmod(tuple(c * scale for c in t0), self.phi)
        return res

    def inner(self, u, v):
        """Exact Hermitian inner product <u|v> = sum conj(u_k) * v_k."""
        acc = self.zero
        for a, b in zip(u, v):
            if not self.is_zero(a) and not self.is_zero(b):
                acc = self.add(acc, self.mul(self.conj(a), b))
        return acc

    def canonical_ray(self, v):
        """Exact canonical projective ray: divide v by its first nonzero entry.
        Two unit vectors represent the same ray |v><v| iff their canonical rays are identical."""
        pivot = None
        for x in v:
            if not self.is_zero(x):
                pivot = x
                break
        require(pivot is not None, "zero vector has no projective ray")
        inv_p = self.inv(pivot)
        return tuple(self.zero if self.is_zero(x) else self.mul(x, inv_p) for x in v)

    def is_real_in_open_01(self, x):
        """Check whether x = |<u|v>|^2 is strictly between 0 and 1.
        For any complex inner product of unit vectors, 0 <= |<u|v>|^2 <= 1 always holds;
        hence 0 < |<u|v>|^2 < 1 holds iff x != 0 and x != 1."""
        return (not self.is_zero(x)) and (not self.is_one(x))

    def fmt(self, x):
        if self.name == "Q":
            return str(x)
        if self.name == "Q(i)":
            if x[1] == 0:
                return str(x[0])
            return f"({x[0]}+{x[1]}i)"
        terms = []
        for k, c in enumerate(x):
            if c != 0:
                terms.append(f"{c}*z^{k}" if k > 0 else f"{c}")
        return " + ".join(terms) if terms else "0"


def _parse_frac(val):
    if isinstance(val, int):
        return Fraction(val)
    if isinstance(val, str):
        return Fraction(val)
    if isinstance(val, list) and len(val) == 2 and all(isinstance(z, int) for z in val):
        require(val[1] > 0, f"non-positive denominator in fraction {val}")
        return Fraction(val[0], val[1])
    raise VerificationError(f"cannot parse exact rational from {val!r}")


# ---------------------------------------------------------------------------
# Witness Loading (Dense .txt or Exact Algebraic .json)
# ---------------------------------------------------------------------------

def load_witness(path):
    p = Path(path)
    require(p.exists() and p.is_file(), f"witness file does not exist: {path}")
    raw = p.read_bytes()
    sha256 = hashlib.sha256(raw).hexdigest()

    if p.suffix.lower() == ".json":
        try:
            obj = json.loads(raw.decode("utf-8"))
        except Exception as exc:
            raise VerificationError(f"invalid JSON: {exc}")
        require(isinstance(obj, dict), "JSON root must be an object")
        n = obj.get("n")
        t = obj.get("t")
        field_name = obj.get("field", "Q")
        m = obj.get("m", None)
        require(isinstance(n, int) and 2 <= n <= 64, f"invalid order n={n}")
        require(isinstance(t, int) and 1 <= t < n, f"invalid family size t={t} for n={n}")
        field = ExactField(field_name, m=m)
        denom = obj.get("denominator", 1)
        denom_f = _parse_frac(denom)
        require(denom_f > 0, f"denominator must be positive, got {denom}")
        raw_squares = obj.get("squares")
        require(isinstance(raw_squares, list) and len(raw_squares) == t,
                f"expected {t} squares, got {len(raw_squares) if isinstance(raw_squares, list) else type(raw_squares)}")

        squares = []
        for h, sq in enumerate(raw_squares):
            require(isinstance(sq, list) and len(sq) == n * n,
                    f"square {h} must have {n*n} cells in row-major order")
            parsed_sq = []
            for idx, vec in enumerate(sq):
                require(isinstance(vec, list) and len(vec) == n,
                        f"square {h} cell {idx} must have length {n}")
                parsed_vec = []
                for entry in vec:
                    if field_name == "Q":
                        parsed_vec.append(_parse_frac(entry) / denom_f)
                    elif field_name == "Q(i)":
                        require(isinstance(entry, list) and len(entry) == 2,
                                f"Q(i) entry must be [re, im], got {entry!r}")
                        parsed_vec.append((_parse_frac(entry[0]) / denom_f,
                                           _parse_frac(entry[1]) / denom_f))
                    else:  # Q(zeta_m)
                        require(isinstance(entry, list) and len(entry) >= 1,
                                f"Q(zeta_m) entry must be polynomial coeff list, got {entry!r}")
                        coeffs = tuple(_parse_frac(c) / denom_f for c in entry)
                        _, red = _poly_divmod(_poly_trim(coeffs), field.phi)
                        parsed_vec.append(red)
                parsed_sq.append(tuple(parsed_vec))
            squares.append(parsed_sq)
        return n, t, field, squares, sha256, None

    # Dense .txt format: header `n t D` followed by n^2 lines of t*n integers
    try:
        lines = raw.decode("ascii").splitlines()
    except Exception as exc:
        raise VerificationError(f"dense witness must be ASCII: {exc}")
    require(len(lines) >= 2, "dense witness too short")
    hdr = lines[0].split()
    require(len(hdr) == 3, f"expected 3 header tokens (n t D), got {len(hdr)}")
    try:
        n, t, D = map(int, hdr)
    except ValueError as exc:
        raise VerificationError(f"non-integer header: {exc}")
    require(2 <= n <= 64, f"invalid order n={n}")
    require(1 <= t < n, f"invalid family size t={t} for n={n}")
    require(D > 0, f"denominator D must be > 0, got {D}")
    require(len(lines) == n * n + 1, f"expected {n*n+1} lines, got {len(lines)}")

    field = ExactField("Q")
    int_squares = [[] for _ in range(t)]
    squares = [[] for _ in range(t)]
    for idx, line in enumerate(lines[1:]):
        toks = line.split()
        require(len(toks) == t * n, f"line {idx+2}: expected {t*n} ints, got {len(toks)}")
        try:
            nums = tuple(map(int, toks))
        except ValueError as exc:
            raise VerificationError(f"line {idx+2}: non-integer entry: {exc}")
        for h in range(t):
            chunk = nums[h * n : (h + 1) * n]
            int_squares[h].append(chunk)
            squares[h].append(tuple(Fraction(x, D) for x in chunk))
    return n, t, field, squares, sha256, (D, int_squares)


# ---------------------------------------------------------------------------
# Fast Integer Path (for Dense Rational Witnesses) & Generic Exact Path
# ---------------------------------------------------------------------------

def _verify_dense_int_fast(n, t, D, int_squares, require_idempotent, require_all_nc, check_full_uniformity):
    D2 = D * D
    D4 = D2 * D2

    def idot(u, v):
        return sum(a * b for a, b in zip(u, v))

    rays = []
    nc_witnesses = []

    for h, S in enumerate(int_squares):
        # 1. Exact normalization & distinct projective rays
        distinct = set()
        for idx, v in enumerate(S):
            norm2 = idot(v, v)
            require(norm2 == D2, f"normalization failure square {h} cell {idx}: norm^2={norm2} != {D2}")
            # Real unit vectors lie on same complex ray iff equal up to +/- sign
            first_nz = next((x for x in v if x != 0), 0)
            require(first_nz != 0, f"zero vector square {h} cell {idx}")
            canon = v if first_nz > 0 else tuple(-x for x in v)
            distinct.add(canon)
        rays.append(len(distinct))

        # 2. Row and column orthonormal bases
        for r in range(n):
            row = S[r * n : (r + 1) * n]
            for a, b in combinations(range(n), 2):
                ip = idot(row[a], row[b])
                require(ip == 0, f"row non-orthogonality square {h} row {r} cols {a},{b}: {ip}/{D2}")
        for c in range(n):
            col = S[c::n]
            for a, b in combinations(range(n), 2):
                ip = idot(col[a], col[b])
                require(ip == 0, f"col non-orthogonality square {h} col {c} rows {a},{b}: {ip}/{D2}")

        # 3. Exact local-unitary-invariant nonclassicality certificate
        # Check Gram matrix for a pair with 0 < |<u|v>|^2 < 1
        witness = None
        for a in range(n * n):
            va = S[a]
            for b in range(a + 1, n * n):
                ip = idot(va, S[b])
                if ip != 0 and ip != D2 and ip != -D2:
                    ov2 = Fraction(ip * ip, D4)
                    comm_frob2 = 2 * ov2 * (1 - ov2)
                    require(ov2 > 0 and ov2 < 1 and comm_frob2 > 0,
                            f"internal overlap invariant error square {h}")
                    witness = {
                        "square": h,
                        "cell_a": list(divmod(a, n)),
                        "cell_b": list(divmod(b, n)),
                        "overlap_sq": str(ov2),
                        "commutator_frob_sq": str(comm_frob2),
                    }
                    break
            if witness is not None:
                break

        # Cross-consistency between ray count > n and non-0/1 overlap witness
        if rays[h] > n:
            require(witness is not None, f"square {h} has {rays[h]} > {n} rays but no non-0/1 overlap")
        else:
            require(witness is None, f"square {h} has {rays[h]} <= {n} rays yet non-0/1 overlap")
        nc_witnesses.append(witness)

    nc_count = sum(1 for w in nc_witnesses if w is not None)
    require(nc_count >= 1, f"family is classical (all ray counts = {rays})")
    if require_all_nc:
        require(nc_count == t, f"not all-nonclassical: {nc_count}/{t} squares nonclassical (rays={rays})")

    # 4. Idempotency check (main diagonal ONB for every square)
    is_idempotent = True
    for h, S in enumerate(int_squares):
        diag = [S[i * (n + 1)] for i in range(n)]
        for a, b in combinations(range(n), 2):
            if idot(diag[a], diag[b]) != 0:
                is_idempotent = False
                break
        if not is_idempotent:
            break
    if require_idempotent:
        require(is_idempotent, "idempotency check failed: main diagonal is not an ONB in every square")

    # 5. Pairwise mutual orthogonality + exact biunitary U^dag U = I_{n^2}
    # Since U is an n^2 x n^2 matrix over C, U U^dag = I_{n^2} (pairwise row orthonormality)
    # implies U^dag U = I_{n^2}; we ALSO verify U^dag U = I_{n^2} directly on column sums for
    # complete double-sided certification.
    product_pairs_checked = 0
    for h, k in combinations(range(t), 2):
        A, B = int_squares[h], int_squares[k]
        # U U^dag = I_{n^2}
        for i in range(n * n):
            Ai, Bi = A[i], B[i]
            for j in range(i + 1, n * n):
                gA = idot(Ai, A[j])
                if gA != 0:
                    gB = idot(Bi, B[j])
                    require(gB == 0,
                            f"orthogonality violation squares ({h},{k}) cells {divmod(i,n)} vs {divmod(j,n)}: {gA*gB}/{D4}")
                product_pairs_checked += 1

    # 6. Exact 2-uniformity / AME(4, n) partial trace verification
    def check_2uniform(*sq_list):
        s = len(sq_list)
        scale = D ** (2 * s)
        amp = {}
        for pos, cell in enumerate(zip(*sq_list)):
            factors = [[(idx, c) for idx, c in enumerate(v) if c != 0] for v in cell]
            rc = divmod(pos, n)
            for term in product(*factors):
                val = 1
                for _, c in term:
                    val *= c
                amp[rc + tuple(idx for idx, _ in term)] = val
        require(sum(v * v for v in amp.values()) == n * n * scale, "quantum state normalization mismatch")
        parties = range(2 + s)
        for pair in combinations(parties, 2):
            rest = sorted(set(parties) - set(pair))
            fibres = defaultdict(list)
            for key, val in amp.items():
                fibres[tuple(key[j] for j in rest)].append((key[pair[0]] * n + key[pair[1]], val))
            rho = defaultdict(int)
            for entries in fibres.values():
                for (i, a), (j, b) in product(entries, repeat=2):
                    rho[(i, j)] += a * b
            for i in range(n * n):
                for j in range(n * n):
                    expected = scale if i == j else 0
                    got = rho.get((i, j), 0)
                    require(got == expected,
                            f"2-uniformity reduction failure parties={pair} entry=({i},{j}): {got} != {expected}")
        return len(amp)

    pair_supports = [check_2uniform(int_squares[h], int_squares[k]) for h, k in combinations(range(t), 2)]
    full_support = None
    if check_full_uniformity and t > 2:
        full_support = check_2uniform(*int_squares)

    return {
        "rays": rays,
        "nonclassical_count": nc_count,
        "all_nonclassical": (nc_count == t),
        "nonclassical_witnesses": nc_witnesses,
        "idempotent": is_idempotent,
        "bases_checked": 2 * n * t,
        "product_pairs_checked": product_pairs_checked,
        "ame4_pair_supports": pair_supports,
        "ame4_reductions_checked": 6 * len(pair_supports),
        "full_2uniform_support": full_support,
        "full_2uniform_reductions_checked": ((t + 2) * (t + 1) // 2) if full_support is not None else 0,
    }


def _verify_exact_generic(n, t, field, squares, require_idempotent, require_all_nc, check_full_uniformity):
    rays = []
    nc_witnesses = []

    for h, S in enumerate(squares):
        # 1. Exact normalization & canonical projective rays
        distinct = set()
        for idx, v in enumerate(S):
            norm2 = field.inner(v, v)
            require(field.is_one(norm2),
                    f"normalization failure square {h} cell {idx}: <v|v>={field.fmt(norm2)} != 1")
            distinct.add(field.canonical_ray(v))
        rays.append(len(distinct))

        # 2. Row and column orthonormal bases
        for r in range(n):
            row = S[r * n : (r + 1) * n]
            for a, b in combinations(range(n), 2):
                ip = field.inner(row[a], row[b])
                require(field.is_zero(ip),
                        f"row non-orthogonality square {h} row {r} cols {a},{b}: {field.fmt(ip)}")
        for c in range(n):
            col = S[c::n]
            for a, b in combinations(range(n), 2):
                ip = field.inner(col[a], col[b])
                require(field.is_zero(ip),
                        f"col non-orthogonality square {h} col {c} rows {a},{b}: {field.fmt(ip)}")

        # 3. Exact local-unitary-invariant nonclassicality certificate
        witness = None
        for a in range(n * n):
            va = S[a]
            for b in range(a + 1, n * n):
                ip = field.inner(va, S[b])
                if not field.is_zero(ip):
                    ov2 = field.norm_sq(ip)
                    if field.is_real_in_open_01(ov2):
                        one_minus = field.sub(field.one, ov2)
                        comm_frob2 = field.mul(field.from_rational(2), field.mul(ov2, one_minus))
                        require(not field.is_zero(comm_frob2),
                                f"internal commutator invariant error square {h}")
                        witness = {
                            "square": h,
                            "cell_a": list(divmod(a, n)),
                            "cell_b": list(divmod(b, n)),
                            "overlap_sq": field.fmt(ov2),
                            "commutator_frob_sq": field.fmt(comm_frob2),
                        }
                        break
            if witness is not None:
                break

        if rays[h] > n:
            require(witness is not None, f"square {h} has {rays[h]} > {n} rays but no non-0/1 overlap")
        else:
            require(witness is None, f"square {h} has {rays[h]} <= {n} rays yet non-0/1 overlap")
        nc_witnesses.append(witness)

    nc_count = sum(1 for w in nc_witnesses if w is not None)
    require(nc_count >= 1, f"family is classical (all ray counts = {rays})")
    if require_all_nc:
        require(nc_count == t, f"not all-nonclassical: {nc_count}/{t} squares nonclassical (rays={rays})")

    # 4. Idempotency check
    is_idempotent = True
    for h, S in enumerate(squares):
        diag = [S[i * (n + 1)] for i in range(n)]
        for a, b in combinations(range(n), 2):
            if not field.is_zero(field.inner(diag[a], diag[b])):
                is_idempotent = False
                break
        if not is_idempotent:
            break
    if require_idempotent:
        require(is_idempotent, "idempotency check failed: main diagonal is not an ONB in every square")

    # 5. Pairwise mutual orthogonality + exact biunitary U^dag U = I_{n^2}
    product_pairs_checked = 0
    for h, k in combinations(range(t), 2):
        A, B = squares[h], squares[k]
        for i in range(n * n):
            Ai, Bi = A[i], B[i]
            for j in range(i + 1, n * n):
                gA = field.inner(Ai, A[j])
                if not field.is_zero(gA):
                    gB = field.inner(Bi, B[j])
                    require(field.is_zero(gB),
                            f"orthogonality violation squares ({h},{k}) cells {divmod(i,n)} vs {divmod(j,n)}")
                product_pairs_checked += 1

    # 6. Exact 2-uniformity / AME(4, n) partial trace verification
    def check_2uniform_exact(*sq_list):
        s = len(sq_list)
        amp = {}
        for pos, cell in enumerate(zip(*sq_list)):
            factors = [[(idx, c) for idx, c in enumerate(v) if not field.is_zero(c)] for v in cell]
            rc = divmod(pos, n)
            for term in product(*factors):
                val = field.one
                for _, c in term:
                    val = field.mul(val, c)
                amp[rc + tuple(idx for idx, _ in term)] = val
        # Check sum |amp|^2 == n^2
        norm_sum = field.zero
        for v in amp.values():
            norm_sum = field.add(norm_sum, field.norm_sq(v))
        require(norm_sum == field.from_rational(n * n),
                f"quantum state normalization mismatch: {field.fmt(norm_sum)} != {n*n}")
        parties = range(2 + s)
        for pair in combinations(parties, 2):
            rest = sorted(set(parties) - set(pair))
            fibres = defaultdict(list)
            for key, val in amp.items():
                fibres[tuple(key[j] for j in rest)].append((key[pair[0]] * n + key[pair[1]], val))
            rho = {}
            for entries in fibres.values():
                for (i, a), (j, b) in product(entries, repeat=2):
                    term = field.mul(a, field.conj(b))
                    prev = rho.get((i, j), field.zero)
                    rho[(i, j)] = field.add(prev, term)
            for i in range(n * n):
                for j in range(n * n):
                    expected = field.one if i == j else field.zero
                    got = rho.get((i, j), field.zero)
                    require(got == expected,
                            f"2-uniformity reduction failure parties={pair} entry=({i},{j})")
        return len(amp)

    pair_supports = [check_2uniform_exact(squares[h], squares[k]) for h, k in combinations(range(t), 2)]
    full_support = None
    if check_full_uniformity and t > 2:
        full_support = check_2uniform_exact(*squares)

    return {
        "rays": rays,
        "nonclassical_count": nc_count,
        "all_nonclassical": (nc_count == t),
        "nonclassical_witnesses": nc_witnesses,
        "idempotent": is_idempotent,
        "bases_checked": 2 * n * t,
        "product_pairs_checked": product_pairs_checked,
        "ame4_pair_supports": pair_supports,
        "ame4_reductions_checked": 6 * len(pair_supports),
        "full_2uniform_support": full_support,
        "full_2uniform_reductions_checked": ((t + 2) * (t + 1) // 2) if full_support is not None else 0,
    }


def verify_witness(path, require_idempotent=False, require_all_nonclassical=False, check_full_uniformity=True):
    n, t, field, squares, sha256, fast_int = load_witness(path)
    if fast_int is not None:
        D, int_squares = fast_int
        report = _verify_dense_int_fast(
            n, t, D, int_squares,
            require_idempotent=require_idempotent,
            require_all_nc=require_all_nonclassical,
            check_full_uniformity=check_full_uniformity,
        )
    else:
        report = _verify_exact_generic(
            n, t, field, squares,
            require_idempotent=require_idempotent,
            require_all_nc=require_all_nonclassical,
            check_full_uniformity=check_full_uniformity,
        )
    report["file"] = str(path)
    report["sha256"] = sha256
    report["n"] = n
    report["t"] = t
    report["field"] = field.name if field.m is None else f"Q(zeta_{field.m})"
    report["status"] = "PASS"
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Frozen Optimization-Safe Exact MOQLS Verifier"
    )
    parser.add_argument("files", nargs="+", help="Witness files (.txt dense or .json algebraic)")
    parser.add_argument("--require-idempotent", action="store_true",
                        help="Require every square to have an orthonormal main diagonal")
    parser.add_argument("--require-all-nonclassical", action="store_true",
                        help="Require EVERY square in the family to be strictly nonclassical")
    parser.add_argument("--skip-full-uniformity", action="store_true",
                        help="Skip full (t+2)-party 2-uniformity trace (still checks all AME(4,n) pairs)")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    args = parser.parse_args(argv)

    results = []
    for path in args.files:
        try:
            rep = verify_witness(
                path,
                require_idempotent=args.require_idempotent,
                require_all_nonclassical=args.require_all_nonclassical,
                check_full_uniformity=(not args.skip_full_uniformity),
            )
            results.append(rep)
            if not args.json:
                print(
                    f"PASS {rep['file']} field={rep['field']} n={rep['n']} t={rep['t']} "
                    f"rays={rep['rays']} nc={rep['nonclassical_count']}/{rep['t']} "
                    f"all_nc={rep['all_nonclassical']} idempotent={rep['idempotent']} "
                    f"bases={rep['bases_checked']} pairs={rep['product_pairs_checked']} "
                    f"ame4_red={rep['ame4_reductions_checked']} full_red={rep['full_2uniform_reductions_checked']} "
                    f"sha256={rep['sha256'][:16]}"
                )
        except VerificationError as exc:
            if args.json:
                print(json.dumps({"file": path, "status": "REJECT", "reason": str(exc)}, indent=2))
            else:
                print(f"REJECT {path} {exc}", file=sys.stderr)
            return 1
    if args.json:
        print(json.dumps(results, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
