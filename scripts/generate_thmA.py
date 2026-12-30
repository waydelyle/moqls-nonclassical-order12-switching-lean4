#!/usr/bin/env python3
"""
Exact Finite-Field Theorem A Generator for All-Nonclassical Idempotent t-MOQLS(q*m).

Implements genuine finite-field arithmetic F_{p^k} for arbitrary prime powers q = p^k
(including 4, 8, 9, 16, 25, 27, 32, 49, 64) via monic irreducible polynomials over F_p,
explicitly validates all classical MOLS hypotheses before emission (zero bare asserts;
optimization-safe under `python3 -O`), and constructs exact rational all-nonclassical
t-idempotent MOQLS(q*m) over Q (common denominator 5) with exactly q*m + 2*q distinct
projective rays per square and a computational-basis permutation main diagonal.
"""

import argparse
from itertools import combinations
from pathlib import Path


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def prime_power_factors(n):
    """If n = p^k for prime p and k >= 1, return (p, k); else None."""
    if n < 2:
        return None
    d = 2
    while d * d <= n:
        if n % d == 0:
            k = 0
            tmp = n
            while tmp % d == 0:
                tmp //= d
                k += 1
            return (d, k) if tmp == 1 else None
        d += 1
    return (n, 1)


def _poly_mul_mod(a, b, p, mod_poly, deg):
    res = [0] * (2 * deg - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    res[i + j] = (res[i + j] + x * y) % p
    for k in range(len(res) - 1, deg - 1, -1):
        c = res[k]
        if c:
            for j in range(deg):
                res[k - deg + j] = (res[k - deg + j] - c * mod_poly[j]) % p
            res[k] = 0
    return tuple(res[:deg])


def _find_irreducible_poly(p, deg):
    """Find a monic irreducible polynomial of degree `deg` over F_p (low-order coeffs)."""
    def poly_mod_div(num, den):
        num = list(num)
        while len(num) > 1 and num[-1] == 0:
            num.pop()
        den = list(den)
        while len(den) > 1 and den[-1] == 0:
            den.pop()
        lead_inv = pow(den[-1], p - 2, p)
        while len(num) >= len(den) and not (len(num) == 1 and num[0] == 0):
            shift = len(num) - len(den)
            coef = (num[-1] * lead_inv) % p
            for i in range(len(den)):
                num[shift + i] = (num[shift + i] - coef * den[i]) % p
            while len(num) > 1 and num[-1] == 0:
                num.pop()
        return num

    def is_irred(c):
        poly = list(c) + [1]
        for d in range(1, deg // 2 + 1):
            total = p ** d
            for mask in range(total):
                div = []
                tmp = mask
                for _ in range(d):
                    div.append(tmp % p)
                    tmp //= p
                div.append(1)
                rem = poly_mod_div(poly, div)
                if len(rem) == 1 and rem[0] == 0:
                    return False
        return True

    total = p ** deg
    for mask in range(total):
        c = []
        tmp = mask
        for _ in range(deg):
            c.append(tmp % p)
            tmp //= p
        if c[0] == 0:
            continue
        if is_irred(c):
            return tuple(c)
    raise ValueError(f"no irreducible polynomial found for F_{p}^{deg}")


def finite_field_tables(order):
    """Return (add, mul) tables on {0, ..., order-1} for F_order when order is a prime power."""
    fac = prime_power_factors(order)
    require(
        fac is not None,
        f"order={order} is not a prime power; supply explicit MOLS for non-prime-power orders",
    )
    p, k = fac
    if k == 1:
        add = [[(a + b) % p for b in range(p)] for a in range(p)]
        mul = [[(a * b) % p for b in range(p)] for a in range(p)]
        return add, mul
    mod_poly = _find_irreducible_poly(p, k)
    elems = []
    for mask in range(order):
        v = []
        tmp = mask
        for _ in range(k):
            v.append(tmp % p)
            tmp //= p
        elems.append(tuple(v))
    idx = {e: i for i, e in enumerate(elems)}
    add = [
        [idx[tuple((elems[a][r] + elems[b][r]) % p for r in range(k))] for b in range(order)]
        for a in range(order)
    ]
    mul = [
        [idx[_poly_mul_mod(elems[a], elems[b], p, mod_poly, k)] for b in range(order)]
        for a in range(order)
    ]
    for a in range(1, order):
        require(
            len(set(mul[a][b] for b in range(1, order))) == order - 1,
            f"field check failed for F_{order}",
        )
    return add, mul


def linear_mols_prime_power(order, count):
    """Return `count` mutually orthogonal Latin squares of prime-power order (count <= order - 1)."""
    require(
        1 <= count <= order - 1,
        f"cannot build {count} linear MOLS of prime-power order {order}",
    )
    add, mul = finite_field_tables(order)
    squares = []
    for slope in range(1, count + 1):
        sq = [[add[i][mul[slope][j]] for j in range(order)] for i in range(order)]
        squares.append(sq)
    return squares


def validate_mols(squares, n):
    """Explicitly validate Latin and mutual-orthogonality properties (zero bare asserts)."""
    for h, sq in enumerate(squares):
        require(len(sq) == n and all(len(row) == n for row in sq), f"square {h} wrong shape")
        for r in range(n):
            require(set(sq[r]) == set(range(n)), f"square {h} row {r} not Latin")
        for c in range(n):
            require(set(sq[r][c] for r in range(n)) == set(range(n)), f"square {h} col {c} not Latin")
    for h1, h2 in combinations(range(len(squares)), 2):
        pairs = {(squares[h1][r][c], squares[h2][r][c]) for r in range(n) for c in range(n)}
        require(len(pairs) == n * n, f"squares {h1},{h2} not orthogonal")


def build_theoremA_dense(q, m, t, out_path):
    """Construct exact rational all-nonclassical t-idempotent MOQLS(q*m) (denominator 5)."""
    require(q > m >= 3, f"Theorem A requires q > m >= 3, got q={q}, m={m}")
    require(t >= 2, f"Theorem A requires t >= 2, got t={t}")
    A = linear_mols_prime_power(q, t + 1)
    C = linear_mols_prime_power(m, t)
    validate_mols(A, q)
    validate_mols(C, m)

    n = q * m
    col_perm = {}
    for i in range(q):
        for j in range(q):
            p = A[0][i][j]
            if p < m:
                col_perm[(j, p)] = (i, p)
    require(len(col_perm) == n, "transversal column permutation size mismatch")
    inv_col_perm = {dst: src for src, dst in col_perm.items()}
    require(len(inv_col_perm) == n, "transversal column permutation not bijective")

    def swap_val(x, r, y):
        if y == x:
            return r
        if y == r:
            return x
        return y

    lines = [f"{n} {t} 5"]
    for row_idx in range(n):
        i, k = divmod(row_idx, m)
        for col_idx in range(n):
            j, l = inv_col_perm[divmod(col_idx, m)]
            p = A[0][i][j]
            row_tokens = []
            for h in range(t):
                outer_sym = A[h + 1][i][j]
                inner_sym = C[h][k][l]
                vec = [0] * n
                base = outer_sym * m
                if p < m:
                    img = swap_val(C[h][p][p], p, inner_sym)
                    vec[base + img] = 5
                else:
                    if inner_sym == 0:
                        vec[base + 0] = 3
                        vec[base + 1] = 4
                    elif inner_sym == 1:
                        vec[base + 0] = -4
                        vec[base + 1] = 3
                    else:
                        vec[base + inner_sym] = 5
                row_tokens.extend(str(v) for v in vec)
            lines.append(" ".join(row_tokens))

    Path(out_path).write_text("\n".join(lines) + "\n", encoding="ascii")
    return n


def main():
    ap = argparse.ArgumentParser(
        description="Exact Finite-Field Theorem A Generator (F_{p^k} arithmetic)"
    )
    ap.add_argument("q", type=int)
    ap.add_argument("m", type=int)
    ap.add_argument("t", type=int)
    ap.add_argument("out", type=str)
    args = ap.parse_args()
    n = build_theoremA_dense(args.q, args.m, args.t, args.out)
    print(f"GENERATED {args.out}: q={args.q} m={args.m} t={args.t} n={n} expected_rays={n + 2*args.q}")


if __name__ == "__main__":
    main()
