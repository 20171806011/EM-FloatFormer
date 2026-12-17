"""Stage 19 LV5 Bridge Lean 4.36.0 Cloud Verifier & Axiom Auditor.

Reuses the strict zero-cheat, `-DwarningAsError=true`, 1:1 `#print axioms`, and
3-standard-axiom whitelist `{propext, Classical.choice, Quot.sound}` verification
engine from `scripts/ci/stage12_math_lean_audit.py` for the four Stage 19 LV5
formalization modules.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Sequence

_CI_DIR = str(Path(__file__).resolve().parent)
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)

from stage12_math_lean_audit import (
    ALLOWED_AXIOMS,
    EXPECTED_LEAN_VERSION,
    EXPECTED_MATHLIB_REV,
    VERSION_RE,
    collect_cache_modules,
    run_cmd,
    static_check_lean_file,
    verify_lean_file,
)

STAGE19_LV5_LEAN_FILES: tuple[str, ...] = (
    "research/stage19_lv5_bridge/formal/LV5_01_ChannelFactorization.lean",
    "research/stage19_lv5_bridge/formal/LV5_02_HermiteMarginalLaw.lean",
    "research/stage19_lv5_bridge/formal/LV5_03_MomentsAndCalibrationWall.lean",
    "research/stage19_lv5_bridge/formal/LV5_04_FallibleReferenceAndTimingFlip.lean",
)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Stage 19 LV5 Bridge Lean 4.36.0 proofs and axiom whitelist.")
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--mathlib-dir", type=Path, default=None)
    parser.add_argument("--lean", type=str, default="lean")
    parser.add_argument("--files", nargs="*", default=list(STAGE19_LV5_LEAN_FILES))
    parser.add_argument("--print-cache-modules", action="store_true")
    parser.add_argument("--static-only", action="store_true")
    parser.add_argument("--out", type=Path, default=None)
    parser.add_argument("--summary-md", type=Path, default=None)
    args = parser.parse_args(argv)

    repo_root = args.repo_root.resolve()
    files = list(args.files)

    if args.print_cache_modules:
        print(" ".join(collect_cache_modules(repo_root, files)))
        return 0

    if args.static_only:
        static_results = []
        for rel in files:
            meta = static_check_lean_file(repo_root, rel)
            static_results.append(
                {
                    "file": meta["file"],
                    "sha256": meta["sha256"],
                    "public_theorem_count": len(meta["public_theorems"]),
                    "public_theorems": sorted(meta["public_theorems"]),
                    "mathlib_modules": meta["mathlib_modules"],
                }
            )
            print(
                f"[STATIC PASS] {rel} ({len(meta['public_theorems'])} public theorems, "
                f"{len(meta['mathlib_modules'])} Mathlib imports)"
            )
        if args.out:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_bytes(
                (json.dumps({"status": "STATIC_PASS", "files": static_results}, indent=2) + "\n").encode("utf-8")
            )
        return 0

    mathlib_dir = args.mathlib_dir.resolve() if args.mathlib_dir else None
    version_out = run_cmd([args.lean, "--version"], cwd=repo_root)
    m_ver = VERSION_RE.search(version_out)
    lean_version = m_ver.group(1) if m_ver else version_out.strip()
    if lean_version != EXPECTED_LEAN_VERSION:
        raise RuntimeError(f"Expected Lean {EXPECTED_LEAN_VERSION}, got {lean_version!r} ({version_out.strip()})")

    results = []
    for rel in files:
        res = verify_lean_file(
            repo_root,
            rel,
            lean_bin=args.lean,
            mathlib_dir=mathlib_dir,
            warning_as_error=True,
        )
        results.append(res)
        print(f"[PASS] {rel} ({res['audited_count']} audited theorems, Lean {lean_version})")

    summary = {
        "status": "PASS",
        "lean_version": lean_version,
        "mathlib4_rev": EXPECTED_MATHLIB_REV,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "files": results,
        "total_theorems": sum(int(r["audited_count"]) for r in results),
    }
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes((json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8"))
    if args.summary_md:
        lines = [
            "## Stage 19 LV5 Bridge Lean 4.36.0 Verification",
            "",
            (
                f"- Status: **{summary['status']}** | Lean `{summary['lean_version']}` | "
                f"mathlib4 `{summary['mathlib4_rev'][:8]}` | Total Theorems: **{summary['total_theorems']}** | "
                f"Allowed Axioms: `{summary['allowed_axioms']}`"
            ),
            "",
            "| File | Theorems | Axioms Used |",
            "|---|---:|---|",
        ]
        for f in results:
            used = sorted({a for ax in f["theorems"].values() for a in ax})
            lines.append(f"| `{f['file']}` | {f['audited_count']} | `{used}` |")
        lines.append("")
        args.summary_md.parent.mkdir(parents=True, exist_ok=True)
        with args.summary_md.open("a", encoding="utf-8") as fh:
            fh.write("\n".join(lines) + "\n")
    print(f"[ALL PASS] {len(results)} files, {summary['total_theorems']} theorems verified under {sorted(ALLOWED_AXIOMS)}")
    return 0


if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    raise SystemExit(main())
