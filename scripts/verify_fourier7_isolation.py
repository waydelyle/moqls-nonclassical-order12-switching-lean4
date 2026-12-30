#!/usr/bin/env python3
"""
Exact Reproducible Verification of Theorem E (Rank-589 Isolation Certificate at Order 7),
Order-7 Fourier Idempotency Exclusion (0/84 over Z[zeta_7]), and Proposition B6 Scope Example.

All arithmetic is 100% exact (integer / mod-29 finite field / exact cyclotomic ring Z[zeta_7]).
Zero bare asserts; optimization-safe under `python3 -O`.
"""

import json
import sys
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FOURIER7_PATH = ROOT / "witnesses" / "fourier7_Q_zeta7.json"


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------------------
# Exact arithmetic in Z[zeta_7] = Z[X] / (1 + X + X^2 + X^3 + X^4 + X^5 + X^6)
# ---------------------------------------------------------------------------

def cyc7_reduce(coeffs):
    """Reduce a list/tuple of integer coefficients modulo X^7 - 1 and Phi_7(X)."""
    acc = [0] * 7
    for idx, val in enumerate(coeffs):
        acc[idx % 7] += int(val)
    c6 = acc[6]
    return tuple(acc[i] - c6 for i in range(6))


def cyc7_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def cyc7_conj(a):
    """Conjugation zeta_7 -> zeta_7^{-1} = zeta_7^6 in reduced degree-5 basis."""
    raw = [0] * 7
    raw[0] = a[0]
    for k in range(1, 6):
        raw[7 - k] += a[k]
    return cyc7_reduce(raw)


def cyc7_mul(a, b):
    raw = [0] * 7
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    raw[(i + j) % 7] += x * y
    return cyc7_reduce(raw)


def cyc7_dot(u, v):
    """Exact Hermitian inner product <u|v> = sum conj(u_k) * v_k in Z[zeta_7]."""
    acc = (0, 0, 0, 0, 0, 0)
    for a, b in zip(u, v):
        if any(a) and any(b):
            acc = cyc7_add(acc, cyc7_mul(cyc7_conj(a), b))
    return acc


def load_fourier7():
    obj = json.loads(FOURIER7_PATH.read_text(encoding="utf-8"))
    require(obj["n"] == 7 and obj["t"] == 2 and obj["field"] == "Q(zeta_7)", "unexpected fourier7 header")
    denom = int(obj["denominator"])
    require(denom == 7, f"expected denominator 7, got {denom}")
    squares = []
    for sq in obj["squares"]:
        parsed = []
        for vec in sq:
            parsed.append([cyc7_reduce(entry) for entry in vec])
        squares.append(parsed)
    return denom, squares[0], squares[1]


# ---------------------------------------------------------------------------
# 1. Exact Rank-589 Isolation Certificate (Theorem E, characteristic 29, X=16)
# ---------------------------------------------------------------------------

def mod_rank(rows, mod_p):
    """Exact Gaussian elimination rank over F_p for sparse dict rows."""
    pivots = {}
    for row in rows:
        w = {k: v % mod_p for k, v in row.items() if v % mod_p != 0}
        while w:
            col = min(w)
            if col not in pivots:
                inv = pow(w[col], mod_p - 2, mod_p)
                pivots[col] = {j: (a * inv) % mod_p for j, a in w.items()}
                break
            factor = w[col]
            piv = pivots[col]
            for j, pv in piv.items():
                nv = (w.get(j, 0) - factor * pv) % mod_p
                if nv:
                    w[j] = nv
                else:
                    w.pop(j, None)
    return len(pivots)


def tangent_ranks_mod29(square_vecs, mate_syms):
    """
    Build the complexified tangent system (independent ket variables z_{c,k} and conjugate
    variables w_{c,k}, 686 total variables on 49 cells x 7 coordinates) for all ordered cell
    pairs (i, j) sharing a row, column, or classical mate symbol (including i == j).
    Evaluate exact Z[zeta_7] entries at primitive 7th root X = 16 mod 29.
    """
    n = 7
    p = 29
    z = 16
    require(z != 1 and pow(z, 7, p) == 1, "16 must be a primitive 7th root of unity mod 29")
    pow_z = [pow(z, k, p) for k in range(6)]

    def eval_mod(poly):
        return sum(c * pow_z[k] for k, c in enumerate(poly)) % p

    n_vars_half = n * n * n  # 343
    rows_complex = []
    rows_real = []
    is_real_classical = all(sum(1 for entry in vec if any(entry)) == 1 for vec in square_vecs)

    for i in range(n * n):
        ri, ci = divmod(i, n)
        for j in range(n * n):
            rj, cj = divmod(j, n)
            if ri != rj and ci != cj and mate_syms[i] != mate_syms[j]:
                continue
            row = {}
            for k in range(n):
                val_j = eval_mod(square_vecs[j][k])
                if val_j:
                    row[n_vars_half + i * n + k] = val_j
                val_i_bar = eval_mod(cyc7_conj(square_vecs[i][k]))
                if val_i_bar:
                    row[j * n + k] = val_i_bar
            rows_complex.append(row)
            if is_real_classical and i <= j:
                rrow = Counter()
                for idx_var, val in row.items():
                    rrow[idx_var % n_vars_half] = (rrow[idx_var % n_vars_half] + val) % p
                rows_real.append({k: v for k, v in rrow.items() if v != 0})

    rk_c = mod_rank(rows_complex, p)
    rk_r = mod_rank(rows_real, p) if is_real_classical else None
    return len(rows_complex), rk_c, rk_r


def verify_theorem_e_isolation():
    _, sq0, sq1 = load_fourier7()
    n = 7
    mate = [(r + c) % n for r in range(n) for c in range(n)]

    # Verify square 0 is exactly the classical mate e_{(r+c) mod 7} (scaled by 7)
    for idx, vec in enumerate(sq0):
        expected_sym = mate[idx]
        for k in range(n):
            want = (7, 0, 0, 0, 0, 0) if k == expected_sym else (0, 0, 0, 0, 0, 0)
            require(vec[k] == want, f"fourier7 square 0 mismatch at cell {idx}, coord {k}")

    # Verify all 5 linear classical completions r + k*c (k = 2..6): real rank 322/343, complex rank 595/686
    for k in range(2, 7):
        lin_sq = [
            [(1, 0, 0, 0, 0, 0) if sym == (r + k * c) % n else (0, 0, 0, 0, 0, 0) for sym in range(n)]
            for r in range(n)
            for c in range(n)
        ]
        n_rows, rk_c, rk_r = tangent_ranks_mod29(lin_sq, mate)
        require(n_rows == 931, f"expected 931 rows for slope {k}, got {n_rows}")
        require(rk_r == 322, f"expected real rank 322 for slope {k}, got {rk_r}")
        require(rk_c == 595, f"expected complex rank 595 for slope {k}, got {rk_c}")

    # Verify Fourier square rank = 589 on 931 rows x 686 variables (nullity 97 = 49 + 49 - 1)
    n_rows, rk_c, _ = tangent_ranks_mod29(sq1, mate)
    require(n_rows == 931, f"expected 931 tangent rows for Fourier square, got {n_rows}")
    require(rk_c == 589, f"expected rank 589 for Fourier square, got {rk_c}")

    # Verify nonorthogonality graph connectivity (common neighbor for every pair of the 49 cells)
    nonortho = [[False] * 49 for _ in range(49)]
    for i in range(49):
        nonortho[i][i] = True
        for j in range(i + 1, 49):
            if any(cyc7_dot(sq1[i], sq1[j])):
                nonortho[i][j] = True
                nonortho[j][i] = True
    for i, j in combinations(range(49), 2):
        has_common = any(nonortho[i][k] and nonortho[k][j] for k in range(49))
        require(has_common, f"nonorthogonality graph diameter > 2 between cells {i} and {j}")

    print(
        "PASS [Theorem E isolation]: 5/5 linear classical completions have real rank 322/343 "
        "(nullity 21) and complex rank 595/686 (nullity 91); fourier7_Q_zeta7.json has exact "
        "mod-29 rank 589/686 on 931 rows (nullity 97 = 49 + 49 - 1) and connected "
        "nonorthogonality graph (diameter <= 2), certifying local isolation modulo U(7) x U(1)^49."
    )


# ---------------------------------------------------------------------------
# 2. Exact 0/84 Order-7 Fourier Idempotency Enumeration over Z[zeta_7]
# ---------------------------------------------------------------------------

def verify_fourier7_idempotency_exclusion():
    n = 7
    per_slope = Counter()
    total_diffs_tested = 0
    for perm in permutations(range(1, n)):
        f = (0,) + perm
        if all(f[x] == (f[1] * x) % n for x in range(n)):
            continue
        for m in range(1, n):
            if len({(f[x] - m * x) % n for x in range(n)}) < n:
                continue
            per_slope[m] += 1
            for a, b in product(range(1, n), repeat=2):
                if (m * a + b) % n == 0:
                    continue
                counts = [0] * n
                for x in range(n):
                    counts[(a * f[x] + b * x) % n] += 1
                red = cyc7_reduce(counts)
                require(any(red), f"unexpected orthogonal diagonal pair for f={f}, m={m}, a={a}, b={b}")
                total_diffs_tested += 1

    total_pairs = sum(per_slope.values())
    require(total_pairs == 84, f"expected 84 normalized Fourier pairs, got {total_pairs}")
    require(all(per_slope[m] == 14 for m in range(1, n)), f"expected 14 pairs per slope, got {dict(per_slope)}")
    require(total_diffs_tested == 2520, f"expected 2520 eligible differences, got {total_diffs_tested}")
    print(
        f"PASS [Order-7 Fourier idempotency]: exact Z[zeta_7] enumeration found {total_pairs} "
        f"normalized non-affine Fourier pairs (14 per slope m=1..6) and {total_diffs_tested}/{total_diffs_tested} "
        f"nonzero inner products modulo Phi_7 (0/84 idempotent)."
    )


# ---------------------------------------------------------------------------
# 3. Exact Counterexample to Unrestricted (Cell-Varying) Wording of Prop B6
# ---------------------------------------------------------------------------

def verify_prop_b6_scope_counterexample():
    """
    On F_3^2 (order 9), start with L = x + y, M = x + J(y) where J(a, b) = (-b, a).
    All 36 two-symbol incidence graphs of L are connected. Yet replacing M by H e_{x - y}
    with H = I - (2/9) J_9 (achievable cellwise by H * permutation, all diagonal entries nonzero)
    allows rotating symbols (0,0), (0,1) in L on rows with first coordinate 0, producing a valid
    nonclassical pair at denominator D = 45 with ray counts [11, 9].
    """
    def plus(x, y):
        return ((x // 3 + y // 3) % 3) * 3 + ((x + y) % 3)

    def neg(y):
        return plus(y, y)

    def rot_j(y):
        return ((-y) % 3) * 3 + (y // 3)

    cells = list(product(range(9), repeat=2))
    L = [plus(x, y) for x, y in cells]
    M = [plus(x, rot_j(y)) for x, y in cells]
    require(len(set(zip(L, M))) == 81, "L and M must be orthogonal")

    # Confirm all 36 two-symbol graphs of L against (row, col, M) are connected
    for a, b in combinations(range(9), 2):
        loc = [i for i in range(81) if L[i] in (a, b)]
        seen = {loc[0]}
        changed = True
        while changed:
            changed = False
            for i in loc:
                if i not in seen and any(
                    i // 9 == j // 9 or i % 9 == j % 9 or M[i] == M[j] for j in seen
                ):
                    seen.add(i)
                    changed = True
        require(len(seen) == 18, f"pair ({a},{b}) unexpectedly disconnected")

    # Build valid D = 45 pair: A has 11 rays (NC), B has 9 rays (classical rotated)
    D = 45
    D2 = D * D
    A, B = [], []
    for idx, (x, y) in enumerate(cells):
        va = [0] * 9
        if x < 3 and L[idx] == 0:
            va[0], va[1] = 27, 36
        elif x < 3 and L[idx] == 1:
            va[0], va[1] = -36, 27
        else:
            va[L[idx]] = 45
        A.append(tuple(va))
        target = plus(x, neg(y))
        vb = tuple(35 if k == target else -10 for k in range(9))
        B.append(vb)

    def idot(u, v):
        return sum(p * q for p, q in zip(u, v))

    for sq in (A, B):
        for v in sq:
            require(idot(v, v) == D2, "norm check failed in B6 counterexample")
        for r in range(9):
            row = sq[r * 9 : (r + 1) * 9]
            for i, j in combinations(range(9), 2):
                require(idot(row[i], row[j]) == 0, "row check failed in B6 counterexample")
        for c in range(9):
            col = sq[c::9]
            for i, j in combinations(range(9), 2):
                require(idot(col[i], col[j]) == 0, "col check failed in B6 counterexample")
    for i, j in combinations(range(81), 2):
        if idot(A[i], A[j]) != 0:
            require(idot(B[i], B[j]) == 0, "orthogonality failed in B6 counterexample")

    def ray_count(sq):
        rays = set()
        for v in sq:
            nz = next(x for x in v if x != 0)
            rays.add(v if nz > 0 else tuple(-x for x in v))
        return len(rays)

    ra, rb = ray_count(A), ray_count(B)
    require((ra, rb) == (11, 9), f"expected rays (11, 9), got {(ra, rb)}")
    print(
        "PASS [Prop B6 scope example]: verified exact D=45 order-9 pair with all 36 L-graphs "
        "connected yet rays [11, 9] under cell-varying companion unitaries (confirming necessity "
        "of the nonzero-mutual-overlap companion-line premise in Prop B6)."
    )


def main():
    verify_theorem_e_isolation()
    verify_fourier7_idempotency_exclusion()
    verify_prop_b6_scope_counterexample()


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
