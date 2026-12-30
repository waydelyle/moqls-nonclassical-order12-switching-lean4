# All-Nonclassical 3-MOQLS(12), Unified Strong Idempotent 2-MOQLS(v) for All v >= 9, Multi-Square Switching, and Partial Zero-Mathlib Lean 4 Certification

**Author:** Wayde Lyle (Independent, Isle of Man; ORCID `0009-0002-3379-4540`)
**Date:** 2026-12-30 UTC
**License:** MIT
**Exact Verifier:** `verifier/verifier_frozen.py` (SHA-256 `a79a6e6ab0450033639970a5865a94d32184188cb625d4a902e782ddfc9e0f81`, 0 AST `Assert` nodes, 15/15 hostile negative controls rejected under both `python3` and `python3 -O`)

---

## Executive Summary

This repository presents verified exact rational and cyclotomic constructions, structural theorems, and a partial zero-Mathlib (`Init`-only) Lean 4 formalization in quantum combinatorics, organized around five core contributions:

1. **Lead Result: Four Pairwise LU + Party-Permutation Inequivalent All-Nonclassical `3-MOQLS(12)` (`M_all(12) >= 3`, 3/3 Nonclassical):**
   No prior record of a nonclassical `3-MOQLS(12)` (even with one nonclassical square, let alone all three nonclassical) was located as of 2026-12-30 across arXiv, Zenodo, GitHub, OpenRSI, Hexagon, HAL, Crossref, OpenAlex, and Semantic Scholar. We supply four exact rational witnesses (common denominator `5`) in which **every** square is strictly nonclassical, produced by two independent methods (multi-pair simultaneous switching on exact-cover completions and a `Z_6`-invariant SAT construction):
   - `witnesses/m12_t3_allnc_balanced_24_20_20.txt`: rays `[24, 20, 20]`, exact `16/25`-overlap pair counts `(384, 256, 256)`.
   - `witnesses/m12_t3_allnc_peak_24_24_16.txt`: rays `[24, 24, 16]`, exact `16/25`-overlap pair counts `(384, 384, 128)`.
   - `witnesses/m12_t3_allnc_sym_14_14_14.txt`: rays `[14, 14, 14]`, exact `16/25`-overlap pair counts `(64, 64, 64)`.
   - `witnesses/m12_t3_allnc_z6_14_14_14.txt`: rays `[14, 14, 14]`, exact `16/25`-overlap pair counts `(72, 72, 64)`.
   By **Lemma F** (full-state monomial local-unitary rigidity for `t >= 3`, adapting Burchardt and Raissi 2020) and exact overlap-count separation (`scripts/verify_lu_invariants.py`), all four packaged triples are **pairwise inequivalent under arbitrary local unitaries and arbitrary party permutations** (`6/6` pairs separated). None is a 1-step switch from the published McKay order-12 array (`0/60` triples on `data/oa12.txt` in Hernandez Lopez `quantum-latin-two-companions`), and all four lie strictly above the **Theorem C** abelian group-covariant frequency ceiling (`t <= 2` at `n = 12`). None is idempotent (exact search confirms `0` quantum and `0` classical common transversals on all four). Together with the single-nonclassical `4-MOQLS(12)` and `4-MOQLS(15)` baselines first published here (`witnesses/baseline_w12_4.txt`, `witnesses/baseline_e15_4.txt`), this updates the status of Han et al. (2025, Theorem 3.8) at orders `12` and `15`.

2. **Unified Theorem for Strong All-Nonclassical `2`-Idempotent `MOQLS(v)` for Every `v >= 9` (Theorem U):**
   Han, Zang, Zhang, and Tian (`arXiv:2507.20154v1`, Theorem 3.4, source label `th3.6`) established nonclassical `2`-idempotent `MOQLS(v)` for all `v >= 6` except possibly 12 orders `{6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 23}`, without explicitly specifying whether "nonclassical" requires at least one square (*weak reading*) or both squares (*strong reading*). Rather than treating each order separately, **Theorem U** proves that an exact rational (denominator `5`) **strong (all-`2/2`-nonclassical)** `2`-idempotent `MOQLS(v)` with a computational-basis permutation main diagonal exists for **every integer `v >= 9`**:
   - **Every `v >= 12` (unified short proof):** Follows directly from Han et al. Lemma 2.4(3) (`3-IMOLS(v; 3)` exists for all `v >= 12`) plus Construction 2.6 (fill the hole of squares 1 and 2 with rotated `2-MOLS(3)`, leave the hole of square 3 empty, and take any outside symbol class of square 3 as a common computational-basis transversal). This covers `v = 12, 14, 15, 18, 19, 23` and all larger orders simultaneously; we also supply concrete verified witnesses at `v = 12, 14, 15, 18, 19, 23` (including two full-LU-separated pairs at `v = 12` and `v = 14`).
   - **Order `v = 9`:** Follows from the `3 x 3` blockwise-twisted product of Zang, Facchi, and Tian (`arXiv:2111.04055`) plus a common orthonormal transversal (verified in `witnesses/idem_allnc_v9_t2.txt`, rays `[11, 11]`; see also Zang, Zhang, Tian, and Fei 2026, `doi:10.1002/qute.70293`, on genuinely quantum orthogonal Sudoku pairs of order `N^2`).
   - **Explicitly required strong examples (`v = 10, 11`):** Han et al.'s printed pairs at `v = 10, 11` admit zero common transversals; we certify exact strong witnesses at `v = 10` (`witnesses/idem_allnc_v10_t2.txt`, rays `[12, 12]`, originating from unpublished earlier work by the same author and first published here) and `v = 11` (`witnesses/idem_allnc_v11_t2.txt`, rays `[13, 13]`, new here for the strong reading; weak reading follows from Ball and Simoens `arXiv:2607.12933v2` Corollary 7).
   - **Remaining open spectrum (as of 2026-12-30):** `v <= 6` are impossible (`v = 3, 4, 5` by Han et al. Thm 3.2; `v = 6` by Ball-Simoens `M(6) = 1`). Under the weak reading (`>= 1` NC), `v = 8` is closed by OpenRSI `physics-commons` #2528 / Hernandez Lopez Prop 8.1 (`witnesses/idem_weak_v8_t2.txt`), leaving only `v = 7` open. Under the strong reading (`2/2` NC), `v = 7` and `v = 8` remain open.

3. **Structural Theorems (`THEOREMS_AND_PROOFS.md`) with Explicit Attribution & Exact Certificates:**
   - **Theorem A (Idempotent Refinement of Twisted Product):** Refines Zang-Facchi-Tian (`arXiv:2111.04055`) / Ball-Simoens (`arXiv:2607.12933v2` Thm 3) with a uniform computational-basis transversal and exact ray count `qm + 2q` for `q > m >= 3`, `N(q) >= t + 1`, `N(m) >= t`. New reach begins at `t >= 3`, demonstrated by all-nonclassical `3`-idempotent `MOQLS(20)` (`witnesses/idem_allnc_v20_t3_thmA.txt`, rays `[30, 30, 30]`) and the exact finite-field generator `scripts/generate_thmA.py` (tested on `(7, 3, 2)`, `(5, 4, 3)`, and `(16, 3, 2)`).
   - **Theorem B, Corollary B5, and Proposition B6:** Credits Hernandez Lopez (`ARR-2026-066VFN610M98M8EP`, Section 7) for the single-square switching criterion `(B1)` and Section 3 (`n >= 2d`, Section 11 `t <= n/2 - 1`) for the order bound `n >= 2(t + 1)` in Corollary B5; establishes the simultaneous cross-block iff condition `(B2)` and the fixed-unitary `k`-symbol reduction **Proposition B6** under the explicit **nonzero-companion-line-overlap** premise (accompanied by an exact `D = 45` order-9 counterexample in `scripts/verify_fourier7_isolation.py` proving cell-varying nonzero-diagonal companion unitaries violate the unrestricted wording).
   - **Theorem C (Abelian Group-Covariant Frequency Ceiling):** Extends Hachenberger and Jungnickel's (1992) subgroup translation-net ceiling and complements Bhunia (`arXiv:2611.01465v1`, Prop 10.4) to arbitrary subsets in abelian groups of order `n^2` whenever `v_p(n) = 1`, giving `t <= p - 1` (`t <= 1` at `n = 10, 14`; `t <= 2` at `n = 12, 15`) even when all squares are nonclassical.
   - **Theorem D (Order-7 Double-Counting Obstruction):** Five-line analytic proof (`10 <= 9`, zero SAT dependency; cf. Cavenagh, Donovan, and Demirkale 2016) ruling out single-level pair switching on every `2-MOLS(7)`, paired with exact finite `Z[zeta_7]` enumeration (`scripts/verify_fourier7_isolation.py`) proving `0/84` normalized order-7 Fourier pairs are idempotent.
   - **Theorem E (Local Infinitesimal Rigidity & Exact Rank-589 Isolation Certificate):** Exact linearized tangent dimension `c(L_t)` (real) and `2 c(L_t) + n^2` (complex), local isolation via independent constraint rows and the implicit function theorem, simultaneous-motion decoupling, and an exact characteristic-29 (`X = 16`) rank-589 certificate (`scripts/verify_fourier7_isolation.py`) proving `witnesses/fourier7_Q_zeta7.json` is itself locally isolated modulo `U(7) x U(1)^49` with fixed mate, demonstrating failure of global exclusion.
   - **Lemma F** (adapting Burchardt and Raissi 2020 to `t >= 3` nonclassical MOQLS) and **Lemma G** (hole-transversal bound `1 <= h <= 3` on filled `2-IMOLS(14; 4)`).

4. **Partial Zero-Mathlib (`Init`-Only) Lean 4 Formalization (`lean/MOQLSTheorems.lean`):**
   559 lines, 0 imports, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`, compiled cold with Lean 4.37.1 and audited across all **69 declarations** (49 source declarations + 20 constructors/recursors/field projections) by `scripts/verify_lean_axioms.py` (standard axioms `{propext, Classical.choice, Quot.sound}` only). Formalizes core Theorem A (`theoremA`, `rays_distinct`, `T_row`, `T_col`, `example15`) and core Theorem B (`switching_pair_iff`, `switching_line_iff`, `line_forces_latin`, `switching_nonclassical`); clearly scoped as **Partial** (acknowledging Google DeepMind `formal-papers-2026` `TwistedProduct.lean` for the twisted product itself, and documenting every theorem and assembly step outside Lean).

5. **Honest Frontier Boundaries & Provenance Disclosure:**
   We do **not** improve unrestricted `M(12) >= 4` (`witnesses/baseline_w12_4.txt`, a single switch from the McKay order-12 array `data/oa12.txt` in Hernandez Lopez `quantum-latin-two-companions`), `M(15) >= 4` (`witnesses/baseline_e15_4.txt`), or `M(14) >= 2`: `M(12) >= 5`, `M(14) >= 3`, `M(15) >= 5`, all-nonclassical `3-MOQLS(15)`, and idempotent all-nonclassical `3-MOQLS(12)` remain open. Both `baseline_w12_4.txt` and `baseline_e15_4.txt`, as well as the earlier strong idempotent pairs at `v = 10, 12, 14, 15` (`idem_allnc_v10_t2.txt`, `idem_allnc_v12_t2_thmA.txt`, `idem_allnc_v14a_t2.txt`, `idem_allnc_v15_t2_thmA.txt`), originate from unpublished earlier work by the same author and are first published here with full verification receipts (zero prior DOI).

![All-Nonclassical 3-MOQLS(12) and Updated Small-Order MOQLS Existence Landscape](figures/moqls_landscape.png)

---

## 1. Status Tables Against Primary Literature

Full prior-art sweep details and venue coverage appear in `PRIOR_ART.md`.

### Table 1A: Unrestricted `M(n)` (`>= 1` Nonclassical Square) vs. All-Nonclassical `M_all(n)`

| Order `n` | Ball-Simoens Table 2 (`2607.12933v2`) | Bhunia Ring/Field Bound (`2611.01465v1`)* | Hernandez Lopez Upper Bound (`ARR-2026-066VFN610M98M8EP`, `c>=1` / `c>=2`) | First Published Here (`c >= 1`, earlier unpub. work) | **All-Nonclassical `M_all(n)` (ALL squares NC) & Attribution** | **Notes** |
|---:|---:|---:|---:|---:|---|---|
| 7 | `2..4` | `2` (Cor. 10.2, `Z_7`) | `M(7) = 2` | -- | `>= 1` (`c=1` `49`-ray `Q(zeta_7)`, Ball-Simoens) | Thm D proves 0 single-level switches; `fourier7` shows failure of global exclusion |
| 8 | `2..5` | `3` (proof direction bound; printed field thm allows `4`) | `M(8) = 3` | -- | `>= 2` (Han et al. Thm 3.7; `nonidem_allnc_v8_t2.txt` included as control) | Weak idem `1/2` (`v=8`) follows from OpenRSI #2528 / HL Prop 8.1 |
| 10 | `2..7` | `1` (Prop. 10.4) | `<= 5` / `<= 5` | -- | `>= 2` (Han et al. Thm 3.7; strong idem `2/2` first published here) | `M_all(10) >= 2` from Han Thm 3.7; `idem_allnc_v10_t2.txt` adds strong idempotency |
| **12** | `2..9` | `2` (Prop. 10.4) | `<= 6` / `<= 6` | `4` (`1/4` `baseline_w12_4.txt`, 1 switch from McKay `oa12.txt`) | **`>= 3` (NEW here: 4 LU-inequivalent `3/3` triples)** | **Lead result** (no prior record located as of 2026-12-30); above Thm C ceiling `2` |
| **14** | `2..11` | `1` (Prop. 10.4) | `<= 8` / `<= 7` | -- | `>= 2` (Han et al. Thm 3.7; 2 LU-inequivalent `2/2` strong idem pairs here) | `M(14) >= 3` remains open |
| **15** | `2..12` | `2` (Prop. 10.4) | `<= 8` / `<= 8` | `4` (`1/4` `baseline_e15_4.txt`) | `>= 2` (Han et al. Thm 3.7; 2 isotopy-distinct `2/2` strong idem pairs here) | `M(15) in [4, 8]` first published here; `M_all(15) >= 3` open |
| **20** | -- | `3` (Prop. 10.4) | -- | -- | **`>= 3` (`3/3` strong idem `[30, 30, 30]`, Thm A `(5, 4, 3)`)** | Theorem A new reach starts at `t >= 3` |

*\*Note on Bhunia (`arXiv:2611.01465v1`):* Proposition 10.4 establishes the MacNeish bound `min(p_i^{a_i} - 1)` for non-prime-power orders (`n = 10, 12, 14, 15, 20`) within Ball-Simoens's Theorem 6 finite-ring construction only. For prime powers, `n = 7` follows from Corollary 10.2 (`(p-3)/2 = 2`); at `n = 8`, the value `3` comes from the direction bound used inside Bhunia's proof, whereas the printed finite-field theorem statement allows `4`. Our **Theorem C** complements Proposition 10.4 by proving `t <= p - 1` for all grid-specialized abelian group-covariant frequency families whenever `v_p(n) = 1` (even when every square is nonclassical), whereas Proposition 10.4 covers finite rings without requiring `v_p(n) = 1` (for example, at `n = 20 = 2^2 * 5`, Theorem C with `p = 5` gives the weaker ceiling `t <= 4` versus Bhunia's sharper ring bound `3`, and `n = 36` has no first-power prime).

### Table 1B: Updated Status of Han et al. Theorem 3.8 (`3-MOQLS(v)`, At Least One Nonclassical Square)

Han, Zang, Zhang, and Tian (`arXiv:2507.20154v1`, Theorem 3.8) established nonclassical `3-MOQLS(v)` for all `v >= 4` except possibly `v in {4, 5, ..., 15}`. As of 2026-12-30, the status of those 12 orders is:

| Order `v` | Nonclassical `3-MOQLS(v)` (`>= 1` nonclassical square) | Status & Source |
|---|---|---|
| `4, 5, 6, 7` | **Impossible** | `M(4) = M(5) = M(6) = 1`, `M(7) = 2` (Ball-Simoens Table 2; Hernandez Lopez) |
| `8` | **Exists** | OpenRSI `physics-commons` #2528 (17 Dec 2026); Hernandez Lopez Prop 8.1 (21 Dec 2026) |
| `9, 11, 13` | **Exists** | Ball and Simoens (`arXiv:2607.12933v2`, Table 2) |
| `12` | **Exists (strengthened to 3/3 all-nonclassical here)** | 4 LU-inequivalent all-nonclassical `3-MOQLS(12)` + `1/4` baseline `baseline_w12_4.txt` (first published here) |
| `15` | **Exists (first published here)** | `1/4` nonclassical `4-MOQLS(15)` baseline `baseline_e15_4.txt` (from unpublished earlier work by the same author, first published here; `3/3` all-NC open) |
| `10, 14` | **Open** | Open as of 2026-12-30 |

### Table 1C: Updated Status of Han et al. Theorem 3.4 (Source Label `th3.6`, `2`-Idempotent `MOQLS(v)`)

Han et al. Theorem 3.4 left 12 possible exceptions `{6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 19, 23}`. Under **Theorem U**, every `v >= 9` admits a rational denominator-5 **strong (`2/2` nonclassical)** `2`-idempotent `MOQLS(v)`:

| Order `v` | Weak Reading (`>= 1/2` NC) | Strong Reading (`2/2` NC) | Packaged Witness (`witnesses/`) & Rays | Provenance / Basis |
|---:|---|---|---|---|
| 6 | Impossible (`M(6) = 1`) | Impossible (`M(6) = 1`) | -- | Ball-Simoens Table 2 |
| 7 | **Open** | **Open** | (`fourier7_Q_zeta7.json` is non-idem; `0/84` Fourier idem) | Thm D excludes single-level switching |
| 8 | **Exists** (OpenRSI #2528 / HL Prop 8.1) | **Open** | `idem_weak_v8_t2.txt` `[10, 8]` (weak); `nonidem_allnc_v8_t2.txt` `[10, 10]` (control, Han Thm 3.7) | Weak corollary of OpenRSI #2528 / HL Prop 8.1; strong open |
| 9 | Exists (Ball-Simoens Cor. 7) | **Exists (Thm U: ZFT 2021 + transv.)** | `idem_allnc_v9_t2.txt` `[11, 11]` | Near-immediate corollary of Zang-Facchi-Tian 2021 (cf. Zang et al. 2026) |
| 10 | Exists (via strong witness) | **Exists (explicit witness, first pub. here)** | `idem_allnc_v10_t2.txt` `[12, 12]` | Unpublished earlier work by same author (QDM(7+3) + Constr. 2.6), first pub. here |
| 11 | Exists (Ball-Simoens Cor. 7) | **Exists (NEW explicit strong witness)** | `idem_allnc_v11_t2.txt` `[13, 13]` | New strong witness here (QDM(8+3) + Constr. 2.6); weak anticipated by BS Cor. 7 |
| 12 | Exists (Thm U) | **Exists (Thm U: Han Lem 2.4(3)+C2.6)** | `idem_allnc_v12_t2_thmA.txt` `[20, 20]`, `idem_allnc_v12_t2_minimal.txt` `[14, 14]` | Unified corollary for `v >= 12`; `thmA` from earlier unpub. work, `minimal` new |
| 14 | Exists (Thm U) | **Exists (Thm U: Han Lem 2.4(3)+C2.6)** | `idem_allnc_v14a_t2.txt` `[16, 16]`, `idem_allnc_v14b_t2.txt` `[16, 16]` | Unified corollary for `v >= 12`; `14a` earlier unpub. work, `14b` new LU-distinct |
| 15 | Exists (Thm U) | **Exists (Thm U: Han Lem 2.4(3)+C2.6)** | `idem_allnc_v15_t2_thmA.txt` `[25, 25]`, `idem_allnc_v15_t2_minimal.txt` `[17, 17]` | Unified corollary for `v >= 12`; `thmA` earlier unpub. work, `minimal` new |
| 18 | Exists (Thm U) | **Exists (Thm U: Han Lem 2.4(3)+C2.6)** | `idem_allnc_v18_t2.txt` `[20, 20]` | Unified corollary for `v >= 12` + explicit QDM(15+3) witness |
| 19 | Exists (Ball-Simoens Cor. 7) | **Exists (Thm U: Han Lem 2.4(3)+C2.6)** | `idem_allnc_v19_t2.txt` `[21, 21]` | Unified corollary for `v >= 12` + explicit QDM(16+3) witness |
| 23 | Exists (Ball-Simoens Cor. 7) | **Exists (Thm U: Han Lem 2.4(3)+C2.6)** | `idem_allnc_v23_t2.txt` `[25, 25]` | Unified corollary for `v >= 12` + explicit QDM(20+3) witness |

---

## 2. Local-Unitary Inequivalence & Exact 4-Copy Contraction Invariant

### 2.1 Four Packaged All-Nonclassical `3-MOQLS(12)` Triples
By **Lemma F**, any local-unitary equivalence (with arbitrary party permutation) between two all-nonclassical `t-MOQLS(n)` families with `t >= 3` must preserve the row/column grid up to transpose and monomial changes, and can only permute the `t` output squares. Consequently, the sorted multiset of unordered cell pairs per square having exact squared overlap `16/25` is an exact LU + party-permutation invariant. `scripts/verify_lu_invariants.py` computes these counts exactly:
- `m12_t3_allnc_balanced_24_20_20.txt`: `(384, 256, 256)` -> sorted `(256, 256, 384)`
- `m12_t3_allnc_peak_24_24_16.txt`: `(384, 384, 128)` -> sorted `(128, 384, 384)`
- `m12_t3_allnc_sym_14_14_14.txt`: `(64, 64, 64)` -> sorted `(64, 64, 64)`
- `m12_t3_allnc_z6_14_14_14.txt`: `(72, 72, 64)` -> sorted `(64, 72, 72)`

All four sorted multisets are distinct, certifying pairwise LU + party-permutation inequivalence across all `6` pairs of the four packaged triples.

### 2.2 Four-Copy LU + 24-Party-Permutation Invariant for Duplicate-Order Idempotent Pairs (`t = 2`)
For a `2-MOQLS(n)` (4-party state), let `T = n |psi> = sum_{r,c} |r, c, Psi_1(r, c), Psi_2(r, c)>`. Wire 4 copies of `T` (ket cells `x_i = (r_i, c_i)`, `i = 0..3`) against 4 copies of `T^*` (bra cells `y_i = (r_i, c_{i xor 1})`) using the Klein four-group `V_4 = {id, (01)(23), (02)(13), (03)(12)}` across the four parties:
$$I_4 = \frac{1}{D^{16}} \sum_{r_0, \dots, r_3,\, c_0, \dots, c_3} \prod_{i=0}^{3} \langle \tilde{\Psi}_1(r_i, c_{i \oplus 1}) | \tilde{\Psi}_1(r_{i \oplus 2}, c_{i \oplus 2}) \rangle \langle \tilde{\Psi}_2(r_i, c_{i \oplus 1}) | \tilde{\Psi}_2(r_{i \oplus 3}, c_{i \oplus 3}) \rangle,$$
where `tilde{Psi}_h = D * Psi_h` are the integer-scaled witness vectors (using normalized states `|psi>` multiplies `I_4` by `n^{-8}`). Local unitaries cancel on every wire, and independent bra/ket replica relabelings in `S_4 x S_4` generate all `24` permutations of the four party wirings (verified directly in `scripts/verify_lu_invariants.py`), proving full invariance under all `U(n)^4` local unitaries and all `24` party permutations without needing Lemma F for `t = 2`.

Exact values computed by `scripts/verify_lu_invariants.py`:

| Order & Witness | Parallel-Ray Rectangles | Exact `I_4` | Separation Scope |
|---|---:|---:|---|
| `v = 12`, `idem_allnc_v12_t2_thmA.txt` | `(36, 36)` | `730363032/390625` | **Full LU + 24-party-permutation separated** |
| `v = 12`, `idem_allnc_v12_t2_minimal.txt` | `(84, 100)` | `50752/25` | **Full LU + 24-party-permutation separated** |
| `v = 14`, `idem_allnc_v14a_t2.txt` | `(33, 33)` | `482156/625` | **Full LU + 24-party-permutation separated** |
| `v = 14`, `idem_allnc_v14b_t2.txt` | `(22, 22)` | `395344/625` | **Full LU + 24-party-permutation separated** |
| `v = 15`, `idem_allnc_v15_t2_thmA.txt` | `(0, 0)` | `225` | **Isotopy separated only** (rays `[25, 25]` vs `[17, 17]`) |
| `v = 15`, `idem_allnc_v15_t2_minimal.txt` | `(0, 0)` | `225` | **Isotopy separated only** (`I_4` equal; no full-LU claim) |

---

## 3. Complete Verified Witness Catalog & Exact SHA-256 Receipts

Every file below passes `python3 -O verifier/verifier_frozen.py` with the strictest applicable flags (`--require-idempotent`, `--require-all-nonclassical`) and full 2-uniformity / AME(`4, n`) reduced-density verification (zero residual). All 13 strong all-nonclassical idempotent files (`v = 9, 10, 11, 12, 14, 15, 18, 19, 20, 23`) have main diagonals that are exact permutations of the computational basis in every square.

| Witness (`witnesses/`) | Field | `n` | `t` | Rays | NC | Idem | Bases / Cell Pairs / AME(4) + Full Red. | SHA-256 |
|---|---|---:|---:|---|---:|---|---|---|
| `m12_t3_allnc_balanced_24_20_20.txt` | `Q` | 12 | 3 | `[24, 20, 20]` | `3/3` | no (0 tr.) | `72 / 30,888 / 18 + 10` | `ac2ec5e72d458fbcdb0749c4c966ca7ded09c22d07b11e450e887179e1cb8c1e` |
| `m12_t3_allnc_peak_24_24_16.txt` | `Q` | 12 | 3 | `[24, 24, 16]` | `3/3` | no (0 tr.) | `72 / 30,888 / 18 + 10` | `1dbac270b3219176f8a1ea233e4b55e4764d022973b95694d808f8dad4a29ec9` |
| `m12_t3_allnc_sym_14_14_14.txt` | `Q` | 12 | 3 | `[14, 14, 14]` | `3/3` | no (0 tr.) | `72 / 30,888 / 18 + 10` | `244d316391747990779fd48a8b680232f23dd2ba4debc8fe7fbda21a28619151` |
| `m12_t3_allnc_z6_14_14_14.txt` | `Q` | 12 | 3 | `[14, 14, 14]` | `3/3` | no (0 tr.) | `72 / 30,888 / 18 + 10` | `7df0debf05ac318b585fae1e7992bbeca2c282494a3ff9e0fe2fd80bac5d04d5` |
| `idem_allnc_v9_t2.txt` | `Q` | 9 | 2 | `[11, 11]` | `2/2` | **yes** | `36 / 3,240 / 6 + 0` | `f9b40ae3bad32ac72419ccb8e37ccf9019ba0727482cd31b8cc6b22f2ee8bdc9` |
| `idem_allnc_v10_t2.txt` | `Q` | 10 | 2 | `[12, 12]` | `2/2` | **yes** | `40 / 4,950 / 6 + 0` | `3c26650afd10c49efbee3bf1aa6ad0362858d5d402c42bb41f82f1cdf981d566` |
| `idem_allnc_v11_t2.txt` | `Q` | 11 | 2 | `[13, 13]` | `2/2` | **yes** | `44 / 7,260 / 6 + 0` | `209a3b31bcbef07caa8d225de1eac380600bf329aeea7479a35c642a25d1d6ba` |
| `idem_allnc_v12_t2_thmA.txt` | `Q` | 12 | 2 | `[20, 20]` | `2/2` | **yes** | `48 / 10,296 / 6 + 0` | `935328e5f05c0b9d2e93326a76e8ec149ce5acb17fd8016eac8dd6846365e8fa` |
| `idem_allnc_v12_t2_minimal.txt` | `Q` | 12 | 2 | `[14, 14]` | `2/2` | **yes** | `48 / 10,296 / 6 + 0` | `9460351c8a86fbdca7c88c2659e4e596faf893ee8f1b478f758b7be4a84f50e2` |
| `idem_allnc_v14a_t2.txt` | `Q` | 14 | 2 | `[16, 16]` | `2/2` | **yes** | `56 / 19,110 / 6 + 0` | `69cbc3a29a5ca57d2d73675d301b5e0dd147e3b2a5776f4cc3bf99dafef1e4eb` |
| `idem_allnc_v14b_t2.txt` | `Q` | 14 | 2 | `[16, 16]` | `2/2` | **yes** | `56 / 19,110 / 6 + 0` | `0b68074b15b4be2155f2e2ebb0185f21b0ffb669d99a81aeed961f6537a10d78` |
| `idem_allnc_v15_t2_thmA.txt` | `Q` | 15 | 2 | `[25, 25]` | `2/2` | **yes** | `60 / 25,200 / 6 + 0` | `f0d6b9dbf8849bada5ca799a04020a1bcab96782721116e30504fa0cca4372df` |
| `idem_allnc_v15_t2_minimal.txt` | `Q` | 15 | 2 | `[17, 17]` | `2/2` | **yes** | `60 / 25,200 / 6 + 0` | `d753d7dce65b8199758e9c73795c9f8a7ea3745c312b117c70485a681feed1b3` |
| `idem_allnc_v18_t2.txt` | `Q` | 18 | 2 | `[20, 20]` | `2/2` | **yes** | `72 / 52,326 / 6 + 0` | `406320d245281f612e1e1c9342f2574611d88e7a073dc65bb8541abb63b4f953` |
| `idem_allnc_v19_t2.txt` | `Q` | 19 | 2 | `[21, 21]` | `2/2` | **yes** | `76 / 64,980 / 6 + 0` | `2cc25f6f44dff2fdd109fb82ebde7c2bc1cde3d433acf10d9799a13a6f1773d6` |
| `idem_allnc_v23_t2.txt` | `Q` | 23 | 2 | `[25, 25]` | `2/2` | **yes** | `92 / 139,656 / 6 + 0` | `6bc08dce9b0e9d177113765bf993fbede28067cf9bdafb0edc2b6db676113132` |
| `idem_allnc_v20_t3_thmA.txt` | `Q` | 20 | 3 | `[30, 30, 30]` | `3/3` | **yes** | `120 / 239,400 / 18 + 10` | `79b20fe333a283fb3ac992d74e33cf28f05a0570c5cda5bd8fd137264841888c` |
| `idem_weak_v8_t2.txt` | `Q` | 8 | 2 | `[10, 8]` | `1/2` | **yes** | `32 / 2,016 / 6 + 0` | `1fdf3fef8bc3ef345e7696ff14747890c6a54f703b4f5fe0f58a38091d7d7fa5` |
| `nonidem_allnc_v8_t2.txt` (control, Han Thm 3.7) | `Q` | 8 | 2 | `[10, 10]` | `2/2` | no (0 Q / 96 C tr.) | `32 / 2,016 / 6 + 0` | `fb63e10adb1667174fad6725639640b4dec3714c1664f9923dc82c9b24828cd0` |
| `fourier7_Q_zeta7.json` (Ball-Simoens) | `Q(zeta_7)` | 7 | 2 | `[7, 49]` | `1/2` | no | `28 / 1,176 / 6 + 0` | `fa9de5625e019d270c5059d1819fc3bf66499f2d03e97556480cd2a398329fcc` |
| `baseline_w12_4.txt` (1st pub. here) | `Q` | 12 | 4 | `[12, 12, 12, 14]` | `1/4` | no | `96 / 61,776 / 36 + 15` | `1b25d44cbf22a3c9ca1af7391e58f2d934ac122fb1358a463d4f68ee734e9957` |
| `baseline_e15_4.txt` (1st pub. here) | `Q` | 15 | 4 | `[15, 15, 15, 19]` | `1/4` | no | `120 / 151,200 / 36 + 15` | `bf38bd392c0a4925c00a8dc2be909fdb5437886a36658e1905cc14a375b6451e` |

**Generator Realizations (`scripts/generate_thmA.py`):** Verified on `(7, 3, 2)` (`n = 21`, rays `[35, 35]`, SHA-256 `13b3395a68dfc5c0ae47ab92add3c73cb659db2cdac0c9bbe8c73c11a1656f76`), `(5, 4, 3)` (`n = 20`, rays `[30, 30, 30]`, SHA-256 `805d63eead0b371431fa6aa806734806a89e3893d7d45e26fa55c09762045f0d`), and `(16, 3, 2)` (`n = 48`, rays `[80, 80]`, SHA-256 `039d0c2e7201e651c5efe1fc92341bf51188dd5b43c1412f158f9c8a21b2d466`, `2,653,056` cell pairs, `0` residual). Both `witnesses/idem_allnc_v20_t3_thmA.txt` (`79b20fe3...`) and the output of `generate_thmA.py 5 4 3` (`805d63ee...`) are valid exact Theorem A realizations at `(q = 5, m = 4, t = 3)` with distinct SHA-256 hashes (we make no claim that they are related by a column permutation with rows fixed).

---

## 4. Partial Zero-Mathlib Lean 4 Formalization Scope (`lean/MOQLSTheorems.lean`)

**Prior Formalization Attribution:** Google DeepMind's `formal-papers-2026` repository already formalized the MOQLS twisted product in `TwistedProduct.lean` (public by 5 December 2026). The distinct contributions of `lean/MOQLSTheorems.lean` (SHA-256 `161716005da8ef5b18ada33cca0a9e80e43527f89b5a320393d041c164ff9282`) are the `Init`-only formalizations of the simultaneous multi-square switching iff (`switching_pair_iff`, `switching_line_iff`, `line_forces_latin`, `switching_nonclassical`), the explicit idempotent transversal (`OnT`, `T_row`, `T_col`, `A_idempotent`), and the `q(m + 2)` reference ray list (`rays_distinct`, `rays_occur`).

**Complete Axiom Audit:** `scripts/verify_lean_axioms.py` compiles `lean/MOQLSTheorems.lean` cold with Lean 4.37.1, confirms zero prohibited tokens (`import`, `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`), and audits all **69 declarations** (49 source declarations: 33 theorems, 14 definitions, 2 structures; plus 20 generated constructors, recursors, and field projections). Of the 69 outputs, 36 have no axiom dependencies, 1 uses `propext` alone, and 32 use `{propext, Classical.choice, Quot.sound}`; zero extra axioms occur.

| Lean Declaration | Formalized Statement | External Assembly Steps / Scope Caveats |
|---|---|---|
| `switching_pair_iff` | Theorem B for two orthogonal classical squares, as an iff, for fixed `(3, 4)/5` rotation on arbitrary `Cell` type | Fixed `(3, 4)/5` rotation (not arbitrary `theta in (0, pi/2)`); pair-label injectivity assumed; no finite grid or OA surjectivity in Lean |
| `switching_line_iff`, `line_forces_latin` | Theorem B for rows, columns, and transversals (iff) + pointwise Latin distinctness | Assumes symmetric line relation and classical injectivity |
| `switching_nonclassical` | Exact scaled dot product `15` (overlap `3/5`, squared overlap `9/25`) between switched and unswitched cell on symbol `a` | Unit-vector reading uses `b < n` and occurrence of both entries; full `(B4)` iff and exact `n + 2` ray count proved analytically |
| `theoremA` | Scaled norm `25`, row/col orthogonality, pairwise orthogonality, transversal orthogonality on `OnT`, nonclassicality witness (dot `15`), and occurrence of all `q(m + 2)` reference rays | Spanning over `Q`/`C` follows externally from finite Gram `V^T V = I`; upper ray coverage (no other rays occur), `t >= 2`, and deriving `Data` from MOLS proved analytically |
| `rays_distinct`, `T_row`, `T_col` | Pairwise non-parallelism of the `q(m + 2)` reference rays; conditional row coverage and column injectivity of `OnT` | `T_row` takes row-surjectivity of `A_0` as hypothesis; finite pigeonhole, common column permutation, and computational-basis diagonal identification are external |
| `example15` | Concrete modular `Data 5 3 2 exA exC` (`q = 5, m = 3, t = 2`) | Proves `theoremA` hypotheses are non-vacuous; no serialized `.txt` witness file is read or certified inside Lean |

**Explicitly Outside Lean (Partial Coverage):** Theorem U (Han Lemma 2.4(3) + Construction 2.6 extension and Zang-Facchi-Tian order-9 corollary), Corollary B5, Proposition B6, Theorems C, D, E, Lemmas F, G, the Python verifier, the generator, all computational enumerations, and all serialized witness files.

---

## 5. Evidentiary Tiers: Analytic Proofs, Direct Replay, External Enumerations, and Non-Global Searches

### Tier 1A: Analytic Proofs (Zero Solver Dependency; `THEOREMS_AND_PROOFS.md`)
- **Theorem U:** Rational denominator-5 strong `2`-idempotent `MOQLS(v)` for every `v >= 9` (conditional on cited Han et al. Lemma 2.4(3) for `v >= 12` and verified explicit witnesses at `v = 9, 10, 11`).
- **Theorem A, Theorem B, Corollary B5, Proposition B6 (restricted), Theorem C, Theorem D, Theorem E, Lemma F, Lemma G.**

### Tier 1B: Exact Finite Computations Replayed Directly by `./verify_dossier.sh`
- **All 22 witnesses** verified under `python3 -O verifier/verifier_frozen.py` (`15/15` hostile negative controls rejected under both `python3` and `python3 -O`).
- **Lean 4.37.1 cold compile + 69-declaration axiom audit** (`scripts/verify_lean_axioms.py`).
- **Order-7 Theorem E rank-589 isolation certificate + `0/84` exact `Z[zeta_7]` Fourier idempotency exclusion + Prop B6 `D = 45` scope counterexample** (`scripts/verify_fourier7_isolation.py`).
- **Pairwise LU + party-permutation separation of all 4 packaged `3-MOQLS(12)` triples + exact 4-copy LU invariants at `v = 12, 14, 15` + common transversal counts** (`scripts/verify_lu_invariants.py`).
- **Exhaustive order-12 group orthomorphism enumeration** across all five groups of order 12 (`scripts/verify_order12_groups.cpp`): `C_12` (`0` orthomorphisms), `Dic_3` (`0`), `D_12` (`6,336` orthomorphisms, `3,456` edges, `0` triangles), `A_4` (`3,840`, `0` edges), and `C_2 x C_6` (`16,512` orthomorphisms, `32,256` edges, `7,680` triangles, `1,440` 4-cliques = `5-MOLS(12)`, `0` 5-cliques = `6-MOLS(12)`); all `1,440` `5-MOLS(12)` form **one** equivalence orbit and have `0` disconnected 2-symbol graphs across all `665,280` tests (excluding fixed single-level switches by Proposition B6; does not exhaust arbitrary non-group `5-MOLS(12)`).
- **Theorem A generator tests** on `(7, 3, 2)`, `(5, 4, 3)`, and `(16, 3, 2)` (`scripts/generate_thmA.py`).

### Tier 2: External Computational Records (Not Replayed by `./verify_dossier.sh`)
- **Order 14 cyclic `Z_13 + inf` near-orthomorphisms (`t = 3`):** External exhaustive C++17 enumerations run by the author (and independently replicated during pre-release auditing; search source code and intermediate logs are not shipped in this release) across all `79,259` normalized (`1,030,367 = 13 x 79,259` unnormalized) near-orthomorphisms found `58,904` compatible pairs, `40` normalized (`1,040` total) 5-row arrays, `0` 6-row extensions, and `0` disconnected 2-symbol incidence graphs across both `{\infty, b}` and finite `{a, b}` pair types (`18,200` graph checks).
- **Order 15 `Z_15` cyclic orthomorphisms (`t = 3, 4, 5`):** External exhaustive enumeration recovered `2,424,195` normalized functions (`3,577` orbits), `150,843` representative pairs, `112` triples (`4-MOLS`), `0` 4-cliques (`5-MOLS`), and `0` simultaneous 2-output switches.
- **Direct `k`-symbol scans** on fixed seed arrays confirmed Proposition B6 with `0` exceptions.

### Tier 3: Uncertified SAT Runs & Bounded Heuristic Searches (No Global Exclusion Implied)
- **SAT runs (no saved DRAT/LRAT proofs):** At order 8 (`t = 2` strong idempotent), `64/64` balanced `4+4` switching cases returned `UNSAT` in `kissat`, while `7/9` cases in the `3+5` branch remain undecided; at order 8 (`t = 3`, `>= 2` NC), `64/64` multi-switch cases returned `UNSAT`; at order 14 (`t = 3`, `1/3` NC, selected cyclic actions `Z_6, Z_4, Z_3`) and order 15 (`t = 3`, `3/3` NC, `Z_15` trivial on one square), tested symmetry sectors returned `UNSAT` while `Z_7` (order 14) and `Z_3, Z_5` (order 15) timed out.
- **Bounded exact-cover, Douglas-Rachford polar projection, and Adam Fourier phase searches:** Failed to find `M(12) >= 5`, `M(14) >= 3`, or `M(15) >= 5` within bounded budgets; no global exclusion follows.

---

## 6. Reproducibility & Verification Commands

From **any** working directory (requires `lean` 4.37.1, `python3`, `g++`, and `shasum`; fails non-zero if `lean` is absent):

```sh
./verify_dossier.sh
```

`verify_dossier.sh` anchors itself to its own directory (`SCRIPT_DIR`), checks `verifier/verifier_frozen.py` against `verifier/VERIFIER_SHA256.txt`, verifies all 44 entries in `SHA256SUMS.txt` (every tracked repository file except `SHA256SUMS.txt` itself), checks all 22 witnesses under `python3 -O` with the strictest applicable flags, runs all 15 hostile negative controls under both `python3` and `python3 -O`, verifies `scripts/generate_thmA.py` on `(7, 3, 2)`, `(5, 4, 3)`, and `(16, 3, 2)`, runs `scripts/verify_fourier7_isolation.py`, `scripts/verify_lu_invariants.py`, and `scripts/verify_order12_groups.cpp`, and runs the cold Lean 4 compile and 69-declaration axiom audit (`scripts/verify_lean_axioms.py`).

---

## 7. Bibliography

1. **S. Ball and R. Simoens** (2026). *Large sets of mutually orthogonal quantum Latin squares*. `arXiv:2607.12933v2` [math.CO]. (Table 2, Theorem 3, Theorem 5, Theorem 6, Corollary 7.)
2. **S. Ball and R. Simoens** (2026). *Thirty-Six Quantum Officers Are Entangled*. *Physical Review Letters* **137**(5), 050202. `doi:10.1103/hxzf-nmpx`.
3. **D. K. Bhunia** (2026). *Extremal permutations of `Z_n` with many good slopes and applications to quantum Latin squares*. `arXiv:2611.01465v1` [math.CO]. (Corollary 10.2, Proposition 10.4.)
4. **A. Burchardt and Z. Raissi** (2020). *Stochastic local operations with classical communication of absolutely maximally entangled states*. *Physical Review A* **102**, 022413. `arXiv:2003.13639`.
5. **N. J. Cavenagh, D. M. Donovan, and F. Demirkale** (2016). *Orthogonal trades in complete sets of MOLS*. `arXiv:1607.04429v2`.
6. **Google DeepMind** (2026). `formal-papers-2026`: `TwistedProduct.lean` (`https://github.com/google-deepmind/formal-papers-2026/blob/main/arxiv/2607.12933/Papers/arxiv_2607_12933/TwistedProduct.lean`, Lean 4 formalization of the MOQLS twisted product; public by 5 Dec 2026).
7. **D. Goyeneche, Z. Raissi, S. Di Martino, and K. Zyczkowski** (2018). *Entanglement and quantum combinatorial designs*. *Physical Review A* **97**, 062326.
8. **Y. Han, Y.-J. Zang, H.-J. Zhang, and Z.-H. Tian** (2025). *The existence of non-classical orthogonal quantum Latin squares*. `arXiv:2507.20154v1` [quant-ph]. (Construction 2.3, Lemma 2.4(3), Construction 2.6, Lemma 2.10(2), Construction 2.11, Theorem 3.2, Theorem 3.4 [label `th3.6`], Theorem 3.7, Theorem 3.8.)
9. **S. Hernandez Lopez** (2026). *Bounds for nonclassical families of orthogonal quantum Latin squares*. AIRR `ARR-2026-066VFN610M98M8EP` v1 (29 Dec 2026); repositories `droidosergioh/quantum-latin-nonclassical` and `droidosergioh/quantum-latin-two-companions` (`data/oa12.txt`, McKay order-12 array via SageMath). (Theorem 1.4, Sections 3, 7, 8, 9, 11.)
10. **S. Hernandez Lopez** (2026). *Orthogonal quantum Latin squares of maximal cardinality in every sufficiently large order*. `hexagon:2612.03962v1`; Zenodo `doi:10.5281/zenodo.25372802`.
11. **D. Hachenberger and D. Jungnickel** (1992). *Translation nets: a survey*. *Discrete Mathematics* **106-107**, 231-242. `doi:10.1016/0012-365X(92)90550-Y`.
12. **B. Musto and J. Vicary** (2016). *Quantum Latin squares and unitary error bases*. *Quantum Information & Computation* **16**(15-16), 1318-1332.
13. **OpenRSI Physics Commons** (2026). *Switched nonclassical `3-MOQLS(8)`*, `https://github.com/OpenRSI-Foundation/physics-commons/issues/2528` (17 Dec 2026).
14. **D. T. Todorov** (1985). *Three mutually orthogonal Latin squares of order 14*. *Ars Combinatoria* **20** (1985).
15. **D. T. Todorov** (2012). *Four mutually orthogonal Latin squares of order 14*. *Journal of Combinatorial Designs* **20**(8), 363-367.
16. **Y.-J. Zang, P. Facchi, and Z.-H. Tian** (2021). *Quantum combinatorial designs and `k`-uniform states*. *Journal of Physics A: Mathematical and Theoretical* **54**, 505204. `arXiv:2111.04055`.
17. **Y.-J. Zang, H.-J. Zhang, Z.-H. Tian, and S.-M. Fei** (2026). *Genuinely Quantum Solutions of Orthogonal Sudoku Squares*. *Advanced Quantum Technologies*, May 2026. `doi:10.1002/qute.70293` (assessed via Crossref/Semantic Scholar metadata and abstract; constructs genuinely quantum orthogonal Sudoku pairs of order `d^2` for any integer `d >= 2`, including `v = 9`; Wiley full text not accessed).
18. **Y. Zhang and H. Cao** (2026). *Resolvable quantum Latin squares with maximal cardinality*. `arXiv:2608.29201v2` (Lemma 2.2).
