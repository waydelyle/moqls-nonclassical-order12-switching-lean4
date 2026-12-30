#!/usr/bin/env bash
# Portable, fail-fast end-to-end verification suite.
# Anchored to its own directory; runs cleanly from any working directory.
# Fails non-zero if Lean 4 or any verification check fails.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"

VERIFIER="verifier/verifier_frozen.py"
VERIFIER_SHA_FILE="verifier/VERIFIER_SHA256.txt"
LEAN_BIN="${LEAN_BIN:-$(command -v lean || true)}"
CXX="${CXX:-$(command -v g++ || command -v clang++ || true)}"

TMPDIR_RUN="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_RUN"' EXIT

echo "=== 1. Check frozen verifier SHA-256 and 0 AST Assert nodes ==="
(cd verifier && shasum -a 256 -c VERIFIER_SHA256.txt)
python3 -O - <<'PY'
import ast, sys
from pathlib import Path

py_files = sorted(
    [Path("verifier/verifier_frozen.py"), Path("verifier/run_hostile_controls.py")]
    + list(Path("scripts").glob("*.py"))
)
for p in py_files:
    tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
    asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    if asserts:
        print(f"FAIL: {p} contains {len(asserts)} ast.Assert node(s)", file=sys.stderr)
        sys.exit(1)
print(f"PASS: 0 ast.Assert nodes across all {len(py_files)} Python files")
PY

echo "=== 2. Check SHA256SUMS.txt manifest ==="
shasum -a 256 -c SHA256SUMS.txt

echo "=== 3. Verify all-nonclassical 3-MOQLS(12) triples and order-8 control (python3 -O) ==="
for f in \
  witnesses/m12_t3_allnc_balanced_24_20_20.txt \
  witnesses/m12_t3_allnc_peak_24_24_16.txt \
  witnesses/m12_t3_allnc_sym_14_14_14.txt \
  witnesses/m12_t3_allnc_z6_14_14_14.txt \
  witnesses/nonidem_allnc_v8_t2.txt
do
  python3 -O "$VERIFIER" --require-all-nonclassical "$f"
done

echo "=== 4. Verify all 13 strong all-nonclassical idempotent families (python3 -O) ==="
for f in \
  witnesses/idem_allnc_v9_t2.txt \
  witnesses/idem_allnc_v10_t2.txt \
  witnesses/idem_allnc_v11_t2.txt \
  witnesses/idem_allnc_v12_t2_thmA.txt \
  witnesses/idem_allnc_v12_t2_minimal.txt \
  witnesses/idem_allnc_v14a_t2.txt \
  witnesses/idem_allnc_v14b_t2.txt \
  witnesses/idem_allnc_v15_t2_thmA.txt \
  witnesses/idem_allnc_v15_t2_minimal.txt \
  witnesses/idem_allnc_v18_t2.txt \
  witnesses/idem_allnc_v19_t2.txt \
  witnesses/idem_allnc_v23_t2.txt \
  witnesses/idem_allnc_v20_t3_thmA.txt
do
  python3 -O "$VERIFIER" --require-idempotent --require-all-nonclassical "$f"
done

echo "=== 5. Verify weak idempotent v=8, cyclotomic Q(zeta_7), and 4-MOQLS baselines ==="
python3 -O "$VERIFIER" --require-idempotent witnesses/idem_weak_v8_t2.txt
python3 -O "$VERIFIER" witnesses/fourier7_Q_zeta7.json
python3 -O "$VERIFIER" witnesses/baseline_w12_4.txt
python3 -O "$VERIFIER" witnesses/baseline_e15_4.txt

echo "=== 6. Run 15 hostile negative controls under python3 and python3 -O ==="
python3 verifier/run_hostile_controls.py

echo "=== 7. Verify Theorem A finite-field generator on (7,3,2), (5,4,3), and (16,3,2) ==="
python3 -O scripts/generate_thmA.py 7 3 2 "$TMPDIR_RUN/gen21.txt"
python3 -O "$VERIFIER" --require-idempotent --require-all-nonclassical "$TMPDIR_RUN/gen21.txt"
python3 -O scripts/generate_thmA.py 5 4 3 "$TMPDIR_RUN/gen20.txt"
python3 -O "$VERIFIER" --require-idempotent --require-all-nonclassical "$TMPDIR_RUN/gen20.txt"
python3 -O scripts/generate_thmA.py 16 3 2 "$TMPDIR_RUN/gen48.txt"
python3 -O "$VERIFIER" --require-idempotent --require-all-nonclassical "$TMPDIR_RUN/gen48.txt"

echo "=== 8. Verify Theorem E rank-589 isolation, 0/84 order-7 Fourier check, and Prop B6 scope ==="
python3 -O scripts/verify_fourier7_isolation.py

echo "=== 9. Verify LU + party-permutation separation (3-MOQLS(12) & 4-copy invariants) ==="
python3 -O scripts/verify_lu_invariants.py

echo "=== 10. Verify exhaustive order-12 group orthomorphism enumeration (all 5 groups) ==="
if [ -z "$CXX" ]; then
  echo "FAIL: C++17 compiler (g++/clang++) not found on PATH" >&2
  exit 1
fi
"$CXX" -std=c++17 -O3 scripts/verify_order12_groups.cpp -o "$TMPDIR_RUN/verify_order12_groups"
"$TMPDIR_RUN/verify_order12_groups"

echo "=== 11. Verify zero-Mathlib Lean 4 formalization & 69-declaration axiom audit ==="
if [ -z "$LEAN_BIN" ]; then
  echo "FAIL: lean executable not found on PATH (set LEAN_BIN=/path/to/lean)" >&2
  exit 1
fi
python3 -O scripts/verify_lean_axioms.py --lean-bin "$LEAN_BIN" lean/MOQLSTheorems.lean

echo "=== ALL VERIFICATION CHECKS PASSED (100% REPLAYED, INCLUDING LEAN 4 69-DECL AXIOM AUDIT) ==="
