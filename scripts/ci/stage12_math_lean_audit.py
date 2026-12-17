"""Stage 12 Mathematical Conjectures (C1-C5) Lean 4.36.0 Cloud Verifier & Axiom Auditor."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any, Sequence

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
EXPECTED_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_LEAN_VERSION = "4.36.0"
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

BANNED_TOKENS_RE = re.compile(r"\b(sorry|admit|native_decide|implemented_by|unsafe|axiom)\b")
IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)", re.M)
AXIOM_DEP_RE = re.compile(r"'([A-Za-z0-9_.']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
AXIOM_NONE_RE = re.compile(r"'([A-Za-z0-9_.']+)' does not depend on any axioms")
VERSION_RE = re.compile(r"Lean \(version ([^, )]+)")

STAGE12_MATH_LEAN_FILES: tuple[str, ...] = (
    "research/stage12_math/formal/C1_RMSNormSaturation.lean",
    "research/stage12_math/formal/C2_NumeralManifold.lean",
    "research/stage12_math/formal/C3_SimplexSaddleSoftmax.lean",
    "research/stage12_math/formal/C4_WriteCollisionWindow.lean",
    "research/stage12_math/formal/C5_PhaseBlindCoherentLift.lean",
)


def strip_lean_comments(text: str) -> str:
    """Strip Lean `--` line comments and nested `/- -/` block comments, preserving strings and newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(text[i])
            if text[i] == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
            elif text[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif text[i : i + 2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True
                out.append(text[i])
                i += 1
            else:
                out.append(text[i])
                i += 1
    return "".join(out)


def parse_declarations_and_prints(clean_code: str) -> tuple[set[str], list[str]]:
    """Resolve public Lean theorem/lemma declarations and `#print axioms` targets across namespaces/sections."""
    scope_stack: list[tuple[str, str]] = []
    public_theorems: set[str] = set()
    printed_targets: list[str] = []

    def current_namespace() -> str:
        parts = [name for kind, name in scope_stack if kind == "namespace"]
        return ".".join(parts)

    def qualify(ident: str) -> str:
        ns = current_namespace()
        if not ns or ident == ns or ident.startswith(ns + "."):
            return ident
        return f"{ns}.{ident}"

    for line in clean_code.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)", stripped)
        if m_ns:
            scope_stack.append(("namespace", m_ns.group(1)))
            continue
        m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.']+))?", stripped)
        if m_sec:
            scope_stack.append(("section", m_sec.group(1) or ""))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.']+))?", stripped)
        if m_end:
            end_name = m_end.group(1)
            if scope_stack:
                if not end_name:
                    scope_stack.pop()
                else:
                    for idx in range(len(scope_stack) - 1, -1, -1):
                        if scope_stack[idx][1] == end_name:
                            del scope_stack[idx:]
                            break
            continue
        m_thm = re.match(
            r"^(?:@\[[^\]]+\]\s+)*(?:(private|protected)\s+)?(?:noncomputable\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)",
            stripped,
        )
        if m_thm:
            if m_thm.group(1) != "private":
                public_theorems.add(qualify(m_thm.group(2)))
            continue
        m_print = re.match(r"^#print\s+axioms\s+([A-Za-z0-9_.']+)", stripped)
        if m_print:
            printed_targets.append(qualify(m_print.group(1)))
    return public_theorems, printed_targets


def extract_mathlib_modules(clean_code: str) -> list[str]:
    modules: list[str] = []
    for imp in IMPORT_RE.findall(clean_code):
        if imp == "Mathlib" or imp.startswith("Mathlib."):
            modules.append(imp.replace(".", "/") + ".lean")
    return sorted(set(modules))


def parse_axiom_output(raw: str) -> dict[str, list[str]]:
    if "sorryAx" in raw or "Lean.ofReduceBool" in raw:
        raise RuntimeError(f"Prohibited kernel axiom (`sorryAx` or `Lean.ofReduceBool`) detected:\n{raw}")
    reports: dict[str, list[str]] = {}
    for name, terms in AXIOM_DEP_RE.findall(raw):
        reports[name] = sorted(term.strip() for term in terms.split(",") if term.strip())
    for name in AXIOM_NONE_RE.findall(raw):
        reports[name] = []
    return reports


def run_cmd(cmd: Sequence[str], cwd: Path, timeout: int = 900) -> str:
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        list(cmd),
        cwd=cwd,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
        env=env,
        check=False,
    )
    combined = (proc.stdout or "") + (proc.stderr or "")
    if proc.returncode != 0:
        raise RuntimeError(f"Command {' '.join(cmd)} (cwd={cwd}) failed ({proc.returncode}):\n{combined}")
    return combined


def collect_cache_modules(repo_root: Path, files: Sequence[str]) -> list[str]:
    modules: set[str] = set()
    for rel in files:
        p = repo_root / rel
        if not p.is_file():
            raise FileNotFoundError(f"Missing Lean file: {rel}")
        clean = strip_lean_comments(p.read_text(encoding="utf-8"))
        modules.update(extract_mathlib_modules(clean))
    return sorted(modules)


def static_check_lean_file(repo_root: Path, rel_path: str) -> dict[str, Any]:
    abs_path = (repo_root / rel_path).resolve()
    if not abs_path.is_file():
        raise FileNotFoundError(f"Missing Lean file: {rel_path}")
    raw_bytes = abs_path.read_bytes()
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM detected in {rel_path}")
    text = raw_bytes.decode("utf-8")
    clean = strip_lean_comments(text)
    ban = BANNED_TOKENS_RE.search(clean)
    if ban:
        raise ValueError(f"Prohibited token `{ban.group(1)}` found in {rel_path}")

    public_theorems, printed_targets = parse_declarations_and_prints(clean)
    mathlib_modules = extract_mathlib_modules(clean)

    if not public_theorems:
        raise ValueError(f"No public theorem/lemma declarations found in {rel_path}")
    if len(printed_targets) != len(set(printed_targets)):
        raise ValueError(f"Duplicate `#print axioms` in {rel_path}")
    if set(printed_targets) != public_theorems:
        raise ValueError(
            f"`#print axioms` must match all public theorems 1:1 in {rel_path}: "
            f"missing={sorted(public_theorems - set(printed_targets))}, "
            f"extra={sorted(set(printed_targets) - public_theorems)}"
        )

    return {
        "file": rel_path,
        "abs_path": abs_path,
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "public_theorems": public_theorems,
        "mathlib_modules": mathlib_modules,
    }


def verify_lean_file(
    repo_root: Path,
    rel_path: str,
    *,
    lean_bin: str,
    mathlib_dir: Path | None,
    warning_as_error: bool = True,
) -> dict[str, Any]:
    meta = static_check_lean_file(repo_root, rel_path)
    abs_path: Path = meta["abs_path"]
    public_theorems: set[str] = meta["public_theorems"]
    mathlib_modules: list[str] = meta["mathlib_modules"]

    flags = ["-DwarningAsError=true"] if warning_as_error else []
    if mathlib_modules:
        if mathlib_dir is None:
            raise ValueError(f"--mathlib-dir is required to verify {rel_path}")
        raw = run_cmd(["lake", "env", "lean", *flags, str(abs_path)], cwd=mathlib_dir)
    else:
        raw = run_cmd([lean_bin, *flags, str(abs_path)], cwd=abs_path.parent)

    reports = parse_axiom_output(raw)
    if set(reports) != public_theorems:
        raise ValueError(
            f"Compiler axiom output mismatch in {rel_path}: "
            f"missing={sorted(public_theorems - set(reports))}, "
            f"extra={sorted(set(reports) - public_theorems)}\n{raw}"
        )

    for thm, ax in reports.items():
        disallowed = set(ax) - ALLOWED_AXIOMS
        if disallowed:
            raise ValueError(f"Disallowed axioms for {thm} in {rel_path}: {sorted(disallowed)}")

    return {
        "file": rel_path,
        "sha256": meta["sha256"],
        "uses_mathlib": bool(mathlib_modules),
        "mathlib_modules": mathlib_modules,
        "warning_as_error": warning_as_error,
        "audited_count": len(reports),
        "theorems": dict(sorted(reports.items())),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Stage 12 C1-C5 Lean 4.36.0 proofs and axiom whitelist.")
    parser.add_argument("--repo-root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--mathlib-dir", type=Path, default=None)
    parser.add_argument("--lean", type=str, default="lean")
    parser.add_argument("--files", nargs="*", default=list(STAGE12_MATH_LEAN_FILES))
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
        static_results: list[dict[str, Any]] = []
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
            print(f"[STATIC PASS] {rel} ({len(meta['public_theorems'])} public theorems, {len(meta['mathlib_modules'])} Mathlib imports)")
        if args.out:
            args.out.parent.mkdir(parents=True, exist_ok=True)
            args.out.write_bytes((json.dumps({"status": "STATIC_PASS", "files": static_results}, indent=2) + "\n").encode("utf-8"))
        return 0

    mathlib_dir = args.mathlib_dir.resolve() if args.mathlib_dir else None
    version_out = run_cmd([args.lean, "--version"], cwd=repo_root)
    m_ver = VERSION_RE.search(version_out)
    lean_version = m_ver.group(1) if m_ver else version_out.strip()
    if lean_version != EXPECTED_LEAN_VERSION:
        raise RuntimeError(f"Expected Lean {EXPECTED_LEAN_VERSION}, got {lean_version!r} ({version_out.strip()})")

    results: list[dict[str, Any]] = []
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
            "## Stage 12 Mathematical Conjectures (C1-C5) Lean 4.36.0 Verification",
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
    raise SystemExit(main())
