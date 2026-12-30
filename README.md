# All-Nonclassical 3-MOQLS(12), Unified Strong Idempotent 2-MOQLS(v) for v >= 9, Simultaneous Switching, and Partial Lean 4 Certification

Exact rational (`D = 5`) and cyclotomic (`Q(zeta_7)`) witnesses, structural proofs, local-unitary separation certificates, and a **partial** zero-Mathlib (`Init`-only) Lean 4 formalization for Mutually Orthogonal Quantum Latin Squares (MOQLS).

![All-Nonclassical 3-MOQLS(12) and Updated Small-Order MOQLS Existence Landscape](figures/moqls_landscape.png)

## Highlights

1. **All-Nonclassical `3-MOQLS(12)` (`M_all(12) >= 3`, 3/3 Nonclassical):**
   Four exact rational witnesses (`witnesses/m12_t3_allnc_*.txt`) with projective ray counts `[24, 20, 20]`, `[24, 24, 16]`, `[14, 14, 14]`, and `[14, 14, 14]`. No prior record of a nonclassical `3-MOQLS(12)` (even with one nonclassical square) was located as of 2026-12-30. By **Lemma F** and exact `16/25` squared-overlap pair multisets (`(384,256,256)`, `(384,384,128)`, `(64,64,64)`, `(72,72,64)`), all four packaged triples are pairwise inequivalent under arbitrary local unitaries and arbitrary party permutations (`6/6` pairs separated by `scripts/verify_lu_invariants.py`). None is a 1-step switch from McKay's published order-12 array (`0/60` triples on `data/oa12.txt`), and all four exceed the abelian group-covariant frequency ceiling (`t <= 2` at `n = 12`, **Theorem C**).

2. **Unified Theorem for Strong All-Nonclassical `2`-Idempotent `MOQLS(v)` for Every `v >= 9` (Theorem U):**
   Proves exact rational (`D = 5`) strong (`2/2` nonclassical) `2`-idempotent `MOQLS(v)` with computational-basis permutation main diagonals for every integer `v >= 9`:
   - Every `v >= 12` follows in a few lines from Han et al. (`arXiv:2507.20154v1`) Lemma 2.4(3) + Construction 2.6 (with explicit verified witnesses included at `v = 12, 14, 15, 18, 19, 23`).
   - Order `v = 9` follows from the `3 x 3` blockwise-twisted product of Zang, Facchi, and Tian (`arXiv:2111.04055`) plus a common orthonormal transversal (`witnesses/idem_allnc_v9_t2.txt`).
   - Only `v = 10` (`witnesses/idem_allnc_v10_t2.txt`, earlier unpublished work by the same author, first published here) and `v = 11` (`witnesses/idem_allnc_v11_t2.txt`, new strong witness here) require new explicit examples.
   - Residual open orders (as of 2026-12-30): `v = 7` (weak and strong) and `v = 8` (strong; weak `v = 8` is closed by OpenRSI #2528 / Hernandez Lopez Prop 8.1 and verified in `witnesses/idem_weak_v8_t2.txt`).

3. **Structural Theorems & Exact Certificates (`THEOREMS_AND_PROOFS.md`):**
   - **Theorem A:** Idempotent refinement of the Zang-Facchi-Tian / Ball-Simoens twisted product (`qm + 2q` rays; new reach starts at `t >= 3`, exemplified by all-nonclassical `3`-idempotent `MOQLS(20)` and exact finite-field generator `scripts/generate_thmA.py`).
   - **Theorem B & Proposition B6:** Simultaneous multi-square switching cross-block iff criterion `(B2)` (crediting Hernandez Lopez Section 7 for single-square `(B1)` and Section 3 for `n >= 2(t + 1)`) and restricted fixed-unitary `k`-symbol reduction with exact `D = 45` scope counterexample.
   - **Theorems C, D, E & Lemmas F, G:** Abelian group-covariant frequency ceiling (`v_p(n) = 1`), analytic order-7 double-counting obstruction plus exact `0/84` `Z[zeta_7]` Fourier idempotency check, local rigidity plus exact mod-29 rank-589 isolation certificate for `witnesses/fourier7_Q_zeta7.json`, `t >= 3` monomial LU rigidity, and `2-IMOLS(14; 4)` hole-transversal restriction.

4. **Partial Zero-Mathlib (`Init`-Only) Lean 4 Formalization (`lean/MOQLSTheorems.lean`):**
   Compiles cold under Lean 4.37.1 with 0 imports, 0 prohibited tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`), and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) across all **69 declarations** (49 source + 20 constructors/recursors/projections). Coverage is explicitly **Partial**: it formalizes the core algebraic switching iff (`switching_pair_iff`, `switching_line_iff`, `line_forces_latin`, `switching_nonclassical`), the Theorem A product/idempotent transversal/ray-list identities (`theoremA`, `T_row`, `T_col`, `rays_distinct`), and concrete `example15` (`Data 5 3 2`); Theorem U, B5, B6, C-G, the verifier, enumerations, and serialized witness files lie outside Lean. See `FINAL_REPORT.md` Section 4 for the full boundary table and attribution to Google DeepMind's `TwistedProduct.lean`.

## Repository Layout

- `FINAL_REPORT.md`: Complete scientific report, literature comparison tables (including updated Han et al. Theorem 3.8 and Theorem 3.4 tables), LU separation receipts, Lean scope table, and evidentiary tier ledger.
- `THEOREMS_AND_PROOFS.md`: Complete mathematical proofs of Theorems U, A, B (with Corollary B5 and Proposition B6), C, D, E, and Lemmas F, G.
- `PRIOR_ART.md`: Venue-by-venue prior-art audit, claim-by-claim attribution, and provenance disclosure.
- `witnesses/`: All 22 exact rational (`D = 5`) and cyclotomic (`Q(zeta_7)`) witnesses (including 4 all-nonclassical `3-MOQLS(12)`, 13 strong all-nonclassical idempotent families, 1 weak `v = 8` pair, 1 Han Thm 3.7 `v = 8` reference control, 1 order-7 Fourier witness, and 2 single-nonclassical `4-MOQLS` baselines first published here).
- `lean/MOQLSTheorems.lean`: Zero-Mathlib (`Init`-only) Lean 4 formalization (559 lines).
- `verifier/`: Optimization-safe exact algebraic verifier (`verifier_frozen.py`, 0 AST `Assert` nodes, SHA-256 pinned in `VERIFIER_SHA256.txt`) and 15 hostile negative controls (`run_hostile_controls.py` + `controls/`).
- `scripts/`:
  - `generate_thmA.py`: Exact finite-field `F_{p^k}` generator for Theorem A.
  - `verify_fourier7_isolation.py`: Exact mod-29 rank-589 Theorem E isolation certificate, `0/84` `Z[zeta_7]` Fourier idempotency check, and `D = 45` Prop B6 scope counterexample.
  - `verify_lu_invariants.py`: Pairwise separation of all 4 packaged `3-MOQLS(12)` triples, exact transversal counts, and exact 4-copy LU + 24-party-permutation invariant at `v = 12, 14, 15`.
  - `verify_order12_groups.cpp`: Exhaustive C++17 enumerator for all 5 groups of order 12 (1,440 `5-MOLS(12)` over `C_2 x C_6`, single orbit, 0 disconnected 2-symbol graphs across 665,280 tests, 0 `6-MOLS(12)`).
  - `verify_lean_axioms.py`: Token screen, cold Lean 4 compile, and complete 69-declaration axiom audit.
  - `make_figures.py`: Reproduces `figures/moqls_landscape.png`.
- `verify_dossier.sh`: Portable, fail-fast end-to-end verification wrapper (anchored to its own directory; fails non-zero if `lean` is absent).
- `SHA256SUMS.txt`: SHA-256 manifest covering all 44 other tracked files in the repository.

## Reproducibility

Requirements: `python3` (>= 3.9), `lean` (4.37.1), `g++` (C++17), `shasum`. Run from any directory:

```sh
./verify_dossier.sh
```

The suite exits non-zero on any mismatch, missing Lean compiler, or failed test. It verifies:
1. `verifier/verifier_frozen.py` SHA-256 digest and 0 AST `Assert` nodes across all Python scripts.
2. All 44 entries of `SHA256SUMS.txt`.
3. All 22 witnesses under `python3 -O verifier/verifier_frozen.py` with strictest flags (`--require-idempotent`, `--require-all-nonclassical`).
4. All 15 hostile negative controls under both `python3` and `python3 -O`.
5. `scripts/generate_thmA.py` on `(7, 3, 2)`, `(5, 4, 3)`, and `(16, 3, 2)` (verified by `verifier_frozen.py`).
6. `scripts/verify_fourier7_isolation.py` (rank-589 isolation, `0/84` order-7 Fourier check, Prop B6 `D = 45` example).
7. `scripts/verify_lu_invariants.py` (4 packaged `3-MOQLS(12)` + 4-copy LU invariants at `v = 12, 14, 15`).
8. `scripts/verify_order12_groups.cpp` (compiled and run across all 5 order-12 groups).
9. `scripts/verify_lean_axioms.py` (Lean 4.37.1 cold compile + full 69-declaration axiom audit).

## License & Citation

Released under the [MIT License](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
