#!/usr/bin/env python3
"""
Hostile Negative Controls Suite (>= 14 adversarial test cases) for verifier_frozen.py.
Must pass under BOTH `python3` AND `python3 -O` (optimization-safe: ZERO bare asserts).
"""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

VERIFIER = Path(__file__).resolve().parent / "verifier_frozen.py"
CONTROLS_DIR = Path(__file__).resolve().parent / "controls"


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def run_verifier(path, extra_args=None, optimize=False):
    cmd = [sys.executable]
    if optimize:
        cmd.append("-O")
    cmd.append(str(VERIFIER))
    if extra_args:
        cmd.extend(extra_args)
    cmd.append(str(path))
    return subprocess.run(cmd, capture_output=True, text=True)


def make_classical_mols4():
    """Classical 2-MOLS(4) over GF(4): A(i,j)=i^j, B(i,j)=i^(2*j)."""
    def mul4(a, b):
        r = 0
        for i in range(2):
            if (b >> i) & 1:
                r ^= a << i
        return r ^ 7 if (r & 4) else r

    A = [[i ^ j for j in range(4)] for i in range(4)]
    B = [[i ^ mul4(2, j) for j in range(4)] for i in range(4)]
    return A, B


def apply_unitary_to_basis(sym, U):
    return [U[r][sym] for r in range(len(U))]


def main():
    with tempfile.TemporaryDirectory(prefix="moqls_controls_") as td:
        tmp = Path(td)
        controls = []

        # Baseline positive control: local control w8_3.txt (valid nonclassical 3-MOQLS(8), 1/3 NC)
        w8 = CONTROLS_DIR / "w8_3.txt"
        require(w8.exists(), f"missing local control {w8}")
        res_pos = run_verifier(w8, optimize=True)
        require(res_pos.returncode == 0, f"positive control w8_3 failed: {res_pos.stderr}")
        print("[PASS] Positive baseline w8_3.txt under python3 -O")

        # Control 1: Classical 2-MOLS(4) in standard basis -> MUST REJECT as classical
        A4, B4 = make_classical_mols4()
        c1 = tmp / "c01_classical_std.json"
        sqA = [[1 if k == A4[i][j] else 0 for k in range(4)] for i in range(4) for j in range(4)]
        sqB = [[1 if k == B4[i][j] else 0 for k in range(4)] for i in range(4) for j in range(4)]
        c1.write_text(json.dumps({"n": 4, "t": 2, "field": "Q", "denominator": 1, "squares": [sqA, sqB]}))
        controls.append(("C01_classical_standard", c1, [], "classical"))

        # Control 2: Disguised classical 2-MOLS(4) rotated by dense Hadamard H_4 -> MUST REJECT
        H4 = [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]
        c2 = tmp / "c02_disguised_hadamard.json"
        sqA_h = [apply_unitary_to_basis(A4[i][j], H4) for i in range(4) for j in range(4)]
        sqB_h = [apply_unitary_to_basis(B4[i][j], H4) for i in range(4) for j in range(4)]
        c2.write_text(json.dumps({"n": 4, "t": 2, "field": "Q", "denominator": 2, "squares": [sqA_h, sqB_h]}))
        controls.append(("C02_disguised_global_unitary_H4", c2, [], "classical"))

        # Control 3: Disguised classical 2-MOLS(4) over Q(i) with cellwise phases {1, i, -1, -i} + global unitary
        phases = [(1, 0), (0, 1), (-1, 0), (0, -1)]
        def cmul(p, v):
            return [[p[0] * x, p[1] * x] for x in v]
        c3 = tmp / "c03_disguised_Qi_phases.json"
        sqA_p = [cmul(phases[(i + 2 * j) % 4], apply_unitary_to_basis(A4[i][j], H4)) for i in range(4) for j in range(4)]
        sqB_p = [cmul(phases[(3 * i + j) % 4], apply_unitary_to_basis(B4[i][j], H4)) for i in range(4) for j in range(4)]
        c3.write_text(json.dumps({"n": 4, "t": 2, "field": "Q(i)", "denominator": 2, "squares": [sqA_p, sqB_p]}))
        controls.append(("C03_disguised_Qi_global_unitary_and_phases", c3, [], "classical"))

        # Control 4: Disguised classical QLS over Q(zeta_5) with cyclotomic phases zeta_5^{i+j}
        c4 = tmp / "c04_disguised_cyclotomic.json"
        def z5_pow(k):
            v = [0] * 5
            v[k % 5] = 1
            return v
        sqA_z = [[[z5_pow(i + j)[p] if k == A4[i][j] else 0 for p in range(5)] for k in range(4)]
                 for i in range(4) for j in range(4)]
        sqB_z = [[[z5_pow(2 * i + 3 * j)[p] if k == B4[i][j] else 0 for p in range(5)] for k in range(4)]
                 for i in range(4) for j in range(4)]
        c4.write_text(json.dumps({"n": 4, "t": 2, "field": "Q(zeta_5)", "m": 5, "denominator": 1, "squares": [sqA_z, sqB_z]}))
        controls.append(("C04_disguised_cyclotomic_Q_zeta5", c4, [], "classical"))

        # Load w8_3.txt lines to craft surgical corruptions of a genuine nonclassical witness
        w8_lines = w8.read_text().splitlines()

        # Control 5: Non-normalized entry (add 1 to one coordinate)
        c5 = tmp / "c05_bad_norm.txt"
        l5 = list(w8_lines)
        toks = list(map(int, l5[1].split()))
        toks[0] += 1
        l5[1] = " ".join(map(str, toks))
        c5.write_text("\n".join(l5) + "\n")
        controls.append(("C05_normalization_violation", c5, [], "normalization"))

        # Control 6: Row non-orthogonality (copy cell (0,0) of sq 2 into cell (0,1) of sq 2)
        c6 = tmp / "c06_row_nonortho.txt"
        l6 = list(w8_lines)
        t0 = l6[1].split()
        t1 = l6[2].split()
        t1[16:24] = t0[16:24]
        l6[2] = " ".join(t1)
        c6.write_text("\n".join(l6) + "\n")
        controls.append(("C06_row_nonorthogonality", c6, [], "row non-orthogonality"))

        # Control 7: Column non-orthogonality (swap two entries in row 0 of sq 2, preserving row ONB, breaking col ONB)
        c7 = tmp / "c07_col_nonortho.txt"
        l7 = list(w8_lines)
        t0 = l7[1].split()
        t1 = l7[2].split()
        t0[16:24], t1[16:24] = t1[16:24], t0[16:24]
        l7[1] = " ".join(t0)
        l7[2] = " ".join(t1)
        c7.write_text("\n".join(l7) + "\n")
        controls.append(("C07_column_nonorthogonality", c7, [], "col non-orthogonality"))

        # Control 8: Mutual orthogonality violation (local bad8.txt: swap two rows of sq 2 only; all Latin & rays intact)
        controls.append(("C08_mutual_orthogonality_row_swap", CONTROLS_DIR / "bad8.txt", [], "orthogonality violation"))

        # Control 9: Subtle incomplete-component rotation (un-rotate a single rotated cell in w8_3 sq 2)
        c9 = tmp / "c09_incomplete_switch.txt"
        l9 = list(w8_lines)
        patched = False
        for idx in range(1, len(l9)):
            nums = list(map(int, l9[idx].split()))
            sq2 = nums[16:24]
            if 3 in sq2 or -3 in sq2:
                # Replace rotated vector with standard basis vector along its 3-component
                pos3 = sq2.index(3) if 3 in sq2 else sq2.index(-3)
                nums[16:24] = [5 if k == pos3 else 0 for k in range(8)]
                l9[idx] = " ".join(map(str, nums))
                patched = True
                break
        require(patched, "failed to craft C09")
        c9.write_text("\n".join(l9) + "\n")
        controls.append(("C09_incomplete_component_switch", c9, [], "non-orthogonality"))

        # Control 10: Non-idempotent valid witness tested with --require-idempotent
        controls.append(("C10_non_idempotent_rejected", w8, ["--require-idempotent"], "idempotency"))

        # Control 11: Partially classical valid witness (1/3 NC) tested with --require-all-nonclassical
        controls.append(("C11_not_all_nonclassical_rejected", w8, ["--require-all-nonclassical"], "not all-nonclassical"))

        # Control 12: Truncated file (missing last cell)
        c12 = tmp / "c12_truncated.txt"
        c12.write_text("\n".join(w8_lines[:-1]) + "\n")
        controls.append(("C12_truncated_cell_count", c12, [], "expected 65 lines"))

        # Control 13: Invalid header (D = 0)
        c13 = tmp / "c13_zero_denom.txt"
        l13 = list(w8_lines)
        l13[0] = "8 3 0"
        c13.write_text("\n".join(l13) + "\n")
        controls.append(("C13_zero_denominator", c13, [], "denominator"))

        # Control 14: Invalid header (t >= n)
        c14 = tmp / "c14_t_ge_n.txt"
        l14 = list(w8_lines)
        l14[0] = "8 8 5"
        c14.write_text("\n".join(l14) + "\n")
        controls.append(("C14_t_ge_n", c14, [], "invalid family size"))

        # Control 15: Exact cyclotomic Q(zeta_8) non-unit norm corruption (norm != 1)
        c15 = tmp / "c15_cyclotomic_bad_norm.json"
        sqA_bad = [[[1, 1] if k == A4[i][j] else [0] for k in range(4)] for i in range(4) for j in range(4)]
        c15.write_text(json.dumps({"n": 4, "t": 2, "field": "Q(zeta_8)", "m": 8, "denominator": 1, "squares": [sqA_bad, sqA_bad]}))
        controls.append(("C15_cyclotomic_norm_violation", c15, [], "normalization"))

        # Run EVERY control under BOTH normal mode and python3 -O
        for opt in (False, True):
            mode = "python3 -O" if opt else "python3"
            for name, path, args, expected_sub in controls:
                res = run_verifier(path, extra_args=args, optimize=opt)
                require(res.returncode != 0, f"[{mode}] {name} unexpectedly PASSED!")
                require(expected_sub.lower() in res.stderr.lower(),
                        f"[{mode}] {name} rejected with unexpected reason: {res.stderr.strip()}")
            print(f"[PASS] All {len(controls)} hostile negative controls properly REJECTED under {mode}")

    print(f"HOSTILE_CONTROLS_SUMMARY: {len(controls)}/15 controls verified under both python3 and python3 -O.")


if __name__ == "__main__":
    main()
