# Prior-Art Audit and Attribution Notes

**Audit Date:** 2026-12-30 UTC
**Scope:** Mutually Orthogonal Quantum Latin Squares (MOQLS), nonclassical family bounds `M(n)` and all-nonclassical bounds `M_all(n)`, strong and weak idempotent nonclassical MOQLS, AME / 2-uniform states, and Lean 4 formalizations across arXiv, Zenodo, GitHub, OpenRSI, Hexagon, AIRR, HAL, Crossref, OpenAlex, and Semantic Scholar.

---

## 1. Venue Coverage Summary (as of 2026-12-30)

| Venue | Coverage & Key Findings |
|---|---|
| **arXiv** | Screened 31 QLS/MOQLS records; inspected full TeX sources for `2507.20154v1` (Han et al.), `2607.12933v2` (Ball-Simoens), `2611.01465v1` (Bhunia), `2111.04055` (Zang-Facchi-Tian), `2608.29201v2` (Zhang-Cao), and `2003.13639` (Burchardt-Raissi); `1607.04429v2` (Cavenagh, Donovan, and Demirkale) was checked via arXiv metadata/abstract. No competing `3-MOQLS(12)` record located. |
| **OpenRSI (`physics-commons`)** | Live issue `https://github.com/OpenRSI-Foundation/physics-commons/issues/2528` (17 Dec 2026) establishes a switched nonclassical `3-MOQLS(8)` (yielding a weak idempotent `2-MOQLS(8)` as an immediate corollary). |
| **GitHub** | Screened `droidosergioh/quantum-latin-*` (all 5 repositories, including `quantum-latin-nonclassical` and `quantum-latin-two-companions` containing McKay's order-12 array `data/oa12.txt` via SageMath), `0thernes/quantum-latin-design-frontier`, `xiaohuang-6/pc-840-moqls10-obstructions`, and Google DeepMind's `formal-papers-2026` (`TwistedProduct.lean`, public by 5 Dec 2026). |
| **AIRR & Hexagon** | Confirmed Hernandez Lopez `ARR-2026-066VFN610M98M8EP` (29 Dec 2026, link-only preprint, not peer reviewed) and `hexagon:2612.03962v1` / Zenodo `10.5281/zenodo.25372802` (18 Dec 2026, asymptotic maximal cardinality). |
| **Zenodo, HAL, OpenAlex, Crossref, Semantic Scholar** | Screened 9 QLS Zenodo records, 1 HAL record, 67 OpenAlex records, 40 Crossref records, and citing works of Han et al. and Ball-Simoens. Confirmed Ball-Simoens *Phys. Rev. Lett.* **137**(5), 050202 (`doi:10.1103/hxzf-nmpx`) and Zang, Zhang, Tian, and Fei (2026), *Advanced Quantum Technologies* (`doi:10.1002/qute.70293`, assessed via Crossref metadata/abstract; Wiley full text not accessed). |
| **Blocked / Unsearched** | Google Scholar (HTTP 429), ResearchGate direct scraping (HTTP 403), and GigaLean internal index were not exhaustively searched; "no prior record located as of 2026-12-30" reflects only the venues that answered. |

---

## 2. Claim-by-Claim Attribution & Novelty Scope

1. **All-Nonclassical `3-MOQLS(12)` (`M_all(12) >= 3`, 4 LU + party-permutation inequivalent witnesses):**
   No prior record of a nonclassical `3-MOQLS(12)` (with even one nonclassical square) was located as of 2026-12-30. Han et al. (`arXiv:2507.20154v1`, Theorem 3.8) left `v = 12` open. Unlike `baseline_w12_4.txt` (which is a single switch from McKay's published order-12 array `data/oa12.txt` in `droidosergioh/quantum-latin-two-companions`), direct 1-step switching on `data/oa12.txt` yields `0/60` all-nonclassical triples.

2. **Unified Strong Idempotent `2-MOQLS(v)` for All `v >= 9` (Theorem U):**
   - `v >= 12` (`12, 14, 15, 18, 19, 23` and all larger orders): Direct few-line corollary of Han et al. (`arXiv:2507.20154v1`) Lemma 2.4(3) + Construction 2.6 (not stated in Han et al., whose Theorem 3.4 left `12, 14, 15, 18, 19, 23` as possible exceptions).
   - `v = 9`: Near-immediate corollary of Zang, Facchi, and Tian (`arXiv:2111.04055`, `3 x 3` blockwise-twisted product) plus a common orthonormal transversal (note also Zang, Zhang, Tian, and Fei 2026, `doi:10.1002/qute.70293`, on genuinely quantum orthogonal Sudoku squares of order `N^2`).
   - `v = 10` (strong): Explicit QDM(7+3) + Construction 2.6 witness from unpublished earlier work by the same author, first published here with full verification receipts (Han et al.'s printed order-10 pair has zero common transversals).
   - `v = 11` (strong): New explicit strong witness here (Han et al.'s printed order-11 pair has zero common transversals); weak reading (`>= 1` NC) already follows from Ball and Simoens (`arXiv:2607.12933v2`, Corollary 7).
   - `v = 8` (weak) and `v = 9, 11, 19, 23` (weak): Follow immediately from OpenRSI #2528 / Hernandez Lopez Prop 8.1 (`v = 8`) and Ball-Simoens Corollary 7 (`v = 9, 11, 19, 23`) via any symbol class of a classical member (cf. Zhang and Cao `arXiv:2608.29201`, Lemma 2.2).
   - `nonidem_allnc_v8_t2.txt`: Included strictly as a reference control; an all-nonclassical non-idempotent `2-MOQLS(8)` is already printed in Han et al. Theorem 3.7 (and `M_all >= 2` at `v = 8, 10, 14, 15` is attributed to Han et al. Theorem 3.7 and its proof).

3. **Theorem A (Idempotent Twisted Product):**
   The blockwise-twisted product is due to Zang, Facchi, and Tian (`arXiv:2111.04055`) and Ball and Simoens (`arXiv:2607.12933v2`, Theorem 3). Our addition is the `A_0`-indexed computational-basis transversal and exact `qm + 2q` ray count; its new reach begins at `t >= 3` (exemplified by `v = 20, t = 3`).

4. **Theorem B, Corollary B5, and Proposition B6:**
   - Single-square criterion `(B1)` with converse: Hernandez Lopez (`ARR-2026-066VFN610M98M8EP`, Section 7; also used in OpenRSI #2528).
   - Order bound `n >= 2(t + 1)` (Corollary B5): Special case of Hernandez Lopez Section 3 plane lemma (`n >= 2d`) and Section 11 (`t <= n/2 - 1`).
   - Simultaneous cross-block criterion `(B2)` and restricted `k`-symbol reduction **Proposition B6**: Proved here (with exact scope boundary verified at `D = 45`).

5. **Theorems C, D, E, and Lemmas F, G:**
   - **Theorem C:** Generalizes the subgroup case of translation nets / partial congruence partitions (Hachenberger and Jungnickel 1992, `doi:10.1016/0012-365X(92)90550-Y`) and complements Bhunia's finite-ring ceiling (`arXiv:2611.01465v1`, Prop 10.4) to arbitrary subsets when `v_p(n) = 1`.
   - **Theorem D:** Exact double-counting proof at order 7 (related to orthogonal trades in Cavenagh, Donovan, and Demirkale 2016, `arXiv:1607.04429v2`), paired with exact `0/84` `Z[zeta_7]` Fourier idempotency check.
   - **Theorem E:** Local linearization + exact mod-29 rank-589 isolation certificate for the Ball-Simoens `fourier7_Q_zeta7.json` witness.
   - **Lemma F:** Adapts monomial local-unitary rigidity for minimal-support `k`-uniform states (Burchardt and Raissi 2020, *Phys. Rev. A* 102, 022413, `arXiv:2003.13639`) to nonclassical outputs of `t >= 3` MOQLS.
   - **Lemma G:** Elementary hole-transversal restriction matching the classical `v >= 4k` condition for `3-IMOLS(v; k)`.

6. **Lean 4 Formalization (`lean/MOQLSTheorems.lean`):**
   Google DeepMind's `formal-papers-2026` (`TwistedProduct.lean`) already formalized the MOQLS twisted product. Our `Init`-only development adds the simultaneous switching iff (`switching_pair_iff`, `switching_line_iff`, `line_forces_latin`, `switching_nonclassical`), the idempotent transversal (`OnT`, `T_row`, `T_col`, `A_idempotent`), and the `q(m + 2)` reference ray list (`rays_distinct`, `rays_occur`).

7. **Author Provenance & Self-Overlap Disclosure:**
   All 22 witness files are released publicly for the first time in this repository (zero prior GitHub or Zenodo DOI overlap). The single-nonclassical baselines `baseline_w12_4.txt` (`M(12) >= 4`, 1 switch from McKay's `oa12.txt`) and `baseline_e15_4.txt` (`M(15) >= 4`), together with the strong idempotent pairs `idem_allnc_v10_t2.txt`, `idem_allnc_v12_t2_thmA.txt`, `idem_allnc_v14a_t2.txt`, and `idem_allnc_v15_t2_thmA.txt`, originate from unpublished earlier work by the same author and are first published here with full exact verification receipts.
