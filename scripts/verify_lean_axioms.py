#!/usr/bin/env python3
"""
Comprehensive Lean 4 Axiom and Token Audit Driver.

Checks lean/MOQLSTheorems.lean for:
  1) Zero prohibited tokens (import, sorry, admit, axiom, native_decide, unsafe, implemented_by).
  2) Clean cold compilation with the required Lean 4 binary.
  3) Complete axiom audit across ALL 69 declarations (49 source declarations plus 20
     constructors, recursors, and field projections), verifying that every declaration
     depends only on standard axioms {propext, Classical.choice, Quot.sound}.
Zero bare asserts; optimization-safe under `python3 -O`.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED_LEAN_VERSION = "4.37.1"
PROHIBITED_RE = re.compile(r"\b(import|sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def collect_declarations(source_text):
    """Collect all top-level defs/theorems/structures plus structure mk/rec/fields."""
    names = re.findall(r"^(?:def|theorem|structure)\s+([\w.]+)", source_text, re.M)
    source_count = len(names)
    thm_count = len(re.findall(r"^theorem\s+", source_text, re.M))
    def_count = len(re.findall(r"^def\s+", source_text, re.M))
    struct_names = re.findall(r"^structure\s+([\w.]+)", source_text, re.M)

    generated = []
    for st in struct_names:
        generated.append(f"{st}.mk")
        generated.append(f"{st}.rec")
        block = source_text.split(f"structure {st}", 1)[1].split("\n\n", 1)[0]
        for field in re.findall(r"^  (\w+)\s*:", block, re.M):
            generated.append(f"{st}.{field}")
    all_names = names + generated
    return all_names, source_count, thm_count, def_count, len(struct_names), len(generated)


def main():
    ap = argparse.ArgumentParser(description="Audit all Lean 4 declarations and axioms.")
    ap.add_argument(
        "lean_file",
        nargs="?",
        default=str(Path(__file__).resolve().parent.parent / "lean" / "MOQLSTheorems.lean"),
        help="Path to MOQLSTheorems.lean",
    )
    ap.add_argument(
        "--lean-bin",
        default=os.environ.get("LEAN_BIN", ""),
        help="Path to lean executable (defaults to LEAN_BIN env var or PATH lookup)",
    )
    args = ap.parse_args()

    lean_bin = args.lean_bin or shutil.which("lean")
    require(lean_bin is not None and len(lean_bin) > 0, "FAIL: lean executable not found (set LEAN_BIN or add lean to PATH)")

    ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True)
    require(ver.returncode == 0, f"FAIL: lean --version exited {ver.returncode}: {ver.stderr}")
    ver_line = ver.stdout.strip().splitlines()[0]
    require(
        f"version {REQUIRED_LEAN_VERSION}" in ver_line,
        f"FAIL: pinned Lean version {REQUIRED_LEAN_VERSION} required, got: {ver_line}",
    )
    print(f"LEAN_VERSION: {ver_line} (pinned {REQUIRED_LEAN_VERSION} verified)")

    src_path = Path(args.lean_file)
    require(src_path.is_file(), f"FAIL: Lean file not found: {src_path}")
    src_text = src_path.read_text(encoding="utf-8")

    # 1. Screen prohibited tokens
    bad = PROHIBITED_RE.findall(src_text)
    require(len(bad) == 0, f"FAIL: prohibited Lean tokens found: {bad}")
    print("PASS: zero prohibited tokens (import/sorry/admit/axiom/native_decide/unsafe/implemented_by)")

    # 2. Cold compile original file
    res_orig = subprocess.run([lean_bin, str(src_path)], capture_output=True, text=True)
    require(res_orig.returncode == 0, f"FAIL: cold compile failed:\n{res_orig.stdout}\n{res_orig.stderr}")
    print(f"PASS: cold compile of {src_path.name} exited 0")

    # 3. Full 69-declaration axiom audit
    all_names, src_cnt, thm_cnt, def_cnt, struct_cnt, gen_cnt = collect_declarations(src_text)
    require(
        len(all_names) == 69 and src_cnt == 49 and thm_cnt == 33 and def_cnt == 14 and struct_cnt == 2 and gen_cnt == 20,
        f"FAIL: unexpected declaration counts: total={len(all_names)} src={src_cnt} thm={thm_cnt} def={def_cnt} struct={struct_cnt} gen={gen_cnt}",
    )

    body = src_text.split("#print axioms", 1)[0]
    audit_src = body + "\n" + "".join(f"#print axioms MOQLS.{name}\n" for name in all_names)

    with tempfile.TemporaryDirectory(prefix="moqls_lean_audit_") as td:
        audit_file = Path(td) / "AllAxiomsAudit.lean"
        audit_file.write_text(audit_src, encoding="utf-8")
        res_audit = subprocess.run([lean_bin, str(audit_file)], capture_output=True, text=True)
        require(
            res_audit.returncode == 0,
            f"FAIL: full axiom audit compile failed:\n{res_audit.stdout}\n{res_audit.stderr}",
        )

    out_lines = [ln.strip() for ln in res_audit.stdout.splitlines() if ln.strip()]
    seen = {}
    for ln in out_lines:
        m_none = re.match(r"^'MOQLS\.([\w.]+)' does not depend on any axioms$", ln)
        if m_none:
            seen[m_none.group(1)] = frozenset()
            continue
        m_ax = re.match(r"^'MOQLS\.([\w.]+)' depends on axioms: \[(.*)\]$", ln)
        if m_ax:
            ax_set = frozenset(tok.strip() for tok in m_ax.group(2).split(",") if tok.strip())
            seen[m_ax.group(1)] = ax_set
            continue

    missing = [name for name in all_names if name not in seen]
    require(len(missing) == 0, f"FAIL: missing axiom audit output for declarations: {missing}")

    unexpected = {}
    no_ax = 0
    propext_only = 0
    std_three = 0
    for name in all_names:
        ax = seen[name]
        if not ax.issubset(ALLOWED_AXIOMS):
            unexpected[name] = sorted(ax - ALLOWED_AXIOMS)
        if len(ax) == 0:
            no_ax += 1
        elif ax == frozenset({"propext"}):
            propext_only += 1
        elif ax == frozenset(ALLOWED_AXIOMS):
            std_three += 1

    require(len(unexpected) == 0, f"FAIL: non-standard axioms detected: {unexpected}")
    print(
        f"PASS: full axiom audit checked {len(all_names)}/69 declarations "
        f"(49 source = 33 theorems + 14 defs + 2 structures; 20 constructors/recursors/projections): "
        f"{no_ax} axiom-free, {propext_only} propext-only, {std_three} standard-three "
        f"{{propext, Classical.choice, Quot.sound}}; 0 extra axioms."
    )


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
