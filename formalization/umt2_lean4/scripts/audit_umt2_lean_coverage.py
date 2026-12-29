#!/usr/bin/env python3
"""Static hygiene, coverage, and Lean kernel log auditor for UMT-2 Lean 4 formalization."""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

if not __debug__ or sys.flags.optimize:
    raise SystemExit("FATAL: Run without Python -O / -OO so all assertions remain active.")

CHAPTER_MODULES = [
    "Ch01_ModelAndLP",
    "Ch02_DependencyDAGv2",
    "Ch03_HypergraphAndNonAdditivity",
    "Ch04_ArithmeticHierarchyAndS",
    "Ch05_BinaryLiftAndTwoPrices",
    "Ch06_MetricAndBandwidth",
    "Ch07_CutpointSeparationBelowL",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

TRACKED_SUFFIXES = {".lean", ".toml", ".json", ".md", ".yml", ".yaml", ".gitattributes", ".py"}

PRIVACY_PATTERNS = [
    ("local Windows user path", re.compile(r"[A-Za-z]:[/\\]" + r"Users[/\\]")),
    ("WSL Windows user path", re.compile(r"/mnt/[a-z]/" + r"Users/")),
    ("GitHub classic token", re.compile(r"(?:ghp|gho|ghu|ghs|ghr)_" + r"[A-Za-z0-9_]{20,}")),
    ("GitHub fine-grained PAT", re.compile(r"github_pat_" + r"[A-Za-z0-9_]{20,}")),
    ("API secret token", re.compile(r"sk-" + r"[A-Za-z0-9_-]{20,}")),
    ("AWS access key", re.compile(r"AKIA" + r"[0-9A-Z]{16}")),
]

FORBIDDEN_LEAN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom declaration", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("opaque declaration", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b")),
    ("if_pos", re.compile(r"\bif_pos\b")),
    ("if_neg", re.compile(r"\bif_neg\b")),
    ("True := trivial", re.compile(r"\bTrue\s*:=\s*trivial\b")),
]


def strip_lean_comments(src: str) -> str:
    """Strip Lean `--` line comments and nested `/- ... -/` block comments while respecting strings."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue

        if ch == "-" and nxt == "-":
            out.append("  ")
            i += 2
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        out.append(ch)
        i += 1

    assert block_depth == 0, "Unclosed Lean block comment /- ... -/ detected"
    return "".join(out)


def check_file_hygiene(fp: Path, repo_root: Path, require_lf: bool = True) -> str:
    """Verify strict UTF-8 without BOM, LF-only line endings (when required), and zero privacy/token leaks."""
    raw = fp.read_bytes()
    rel = fp.relative_to(repo_root)
    assert not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM detected in {rel}"
    if require_lf:
        assert b"\r" not in raw, f"CRLF/CR line ending detected in {rel}"
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise AssertionError(f"Non-UTF-8 bytes in {rel}: {exc}") from exc

    for label, pat in PRIVACY_PATTERNS:
        m = pat.search(text)
        assert m is None, f"Privacy/credential leak ({label}) detected in {rel}"

    return text


def collect_tracked_files(umt2_dir: Path, ci_yml: Path) -> list[Path]:
    """Collect all tracked configuration, script, doc, and Lean source files."""
    files: list[Path] = []
    for p in sorted(umt2_dir.rglob("*")):
        if not p.is_file():
            continue
        if ".lake" in p.parts or "__pycache__" in p.parts:
            continue
        if p.name in {"lake_build.log", "lean_axiom_output.log"}:
            continue
        if p.name in {".gitattributes", "lean-toolchain"} or p.suffix in TRACKED_SUFFIXES:
            files.append(p)
    if ci_yml.exists():
        files.append(ci_yml)
    return files


def resolve_mode(mode_arg: str, umt2_dir: Path) -> str:
    """Resolve `auto` into `stage0` or `full` based on presence of chapter files."""
    if mode_arg != "auto":
        return mode_arg
    chapter_paths = [umt2_dir / "UMT2" / f"{mod}.lean" for mod in CHAPTER_MODULES]
    present = [p.exists() for p in chapter_paths]
    if all(present):
        return "full"
    if not any(present):
        return "stage0"
    missing = [p.name for p, ok in zip(chapter_paths, present) if not ok]
    raise SystemExit(
        f"FATAL: Partial chapter set under UMT2/ in auto mode; missing: {', '.join(missing)}"
    )


def audit_lean_sources(umt2_dir: Path, mode: str, repo_root: Path) -> int:
    """Audit Lean files, imports, `#print axioms` footer, and ledger (in full mode)."""
    basic_path = umt2_dir / "UMT2" / "Basic.lean"
    root_lean = umt2_dir / "UMT2.lean"
    assert basic_path.exists(), f"Missing {basic_path.relative_to(repo_root)}"
    assert root_lean.exists(), f"Missing {root_lean.relative_to(repo_root)}"

    lean_files = sorted((umt2_dir / "UMT2").glob("*.lean")) + [root_lean]
    for lf in lean_files:
        src = lf.read_text(encoding="utf-8")
        stripped = strip_lean_comments(src)
        rel = lf.relative_to(repo_root)
        for label, pat in FORBIDDEN_LEAN_PATTERNS:
            m = pat.search(stripped)
            assert m is None, f"Forbidden Lean construct `{label}` found in {rel}"

    root_stripped = strip_lean_comments(root_lean.read_text(encoding="utf-8"))
    assert re.search(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+UMT2\.Basic\b", root_stripped), (
        "UMT2.lean must import UMT2.Basic"
    )

    axiom_prints = re.findall(r"(?m)^\s*#print\s+axioms\s+(\S+)", root_stripped)
    min_axioms = 8 if mode == "stage0" else 40
    assert len(axiom_prints) >= min_axioms, (
        f"Mode `{mode}` requires >= {min_axioms} #print axioms in UMT2.lean, found {len(axiom_prints)}"
    )

    if mode == "full":
        for mod in CHAPTER_MODULES:
            mod_file = umt2_dir / "UMT2" / f"{mod}.lean"
            assert mod_file.exists(), f"Missing chapter module UMT2/{mod}.lean"
            assert re.search(
                rf"(?m)^\s*(?:(?:public|meta)\s+)*import\s+UMT2\.{re.escape(mod)}\b",
                root_stripped,
            ), f"UMT2.lean must import UMT2.{mod}"

        ledger_path = umt2_dir / "UMT2_FORMALIZATION_LEDGER.md"
        assert ledger_path.exists(), "Missing UMT2_FORMALIZATION_LEDGER.md in full mode"
        ledger_text = ledger_path.read_text(encoding="utf-8")
        assert "[Full General]" in ledger_text, (
            "UMT2_FORMALIZATION_LEDGER.md must classify [Full General] results"
        )
        assert "[Core Structural/Conditional Kernel + Exact Witness]" in ledger_text, (
            "UMT2_FORMALIZATION_LEDGER.md must classify "
            "[Core Structural/Conditional Kernel + Exact Witness] results"
        )
        for boundary_marker in ["H = 2L", "Pi^0_2", "BCVIIPromise"]:
            assert boundary_marker in ledger_text, (
                f"UMT2_FORMALIZATION_LEDGER.md must document excluded boundary `{boundary_marker}`"
            )

    return len(axiom_prints)


def audit_log_common(log_path: Path, label: str) -> str:
    """Assert zero sorry messages and zero compiler warnings in a Lean/Lake output log."""
    text = log_path.read_text(encoding="utf-8")
    assert "declaration uses 'sorry'" not in text, f"{label} reported declaration uses 'sorry'!"
    warn_lines = [
        line for line in text.splitlines() if re.search(r"\bwarning:", line)
    ]
    assert not warn_lines, f"{label} contains compiler/linter warnings:\n" + "\n".join(warn_lines[:20])
    return text


def audit_axiom_log(axiom_log_path: Path, min_axioms: int) -> dict[str, list[str]]:
    """Parse `#print axioms` output and verify only standard Lean axioms appear."""
    text = audit_log_common(axiom_log_path, "lean_axiom_output.log")
    audited: dict[str, list[str]] = {}
    for line in text.splitlines():
        s = line.strip()
        m = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]$", s)
        if m:
            thm = m.group(1)
            axs = [x.strip() for x in m.group(2).split(",") if x.strip()]
            bad = [x for x in axs if x not in ALLOWED_AXIOMS]
            assert not bad, f"Disallowed axioms {bad} on {thm}"
            audited[thm] = axs
            continue
        m0 = re.match(r"^'([^']+)' does not depend on any axioms$", s)
        if m0:
            audited[m0.group(1)] = []

    assert len(audited) >= min_axioms, (
        f"Expected >= {min_axioms} audited theorems in {axiom_log_path}, found {len(audited)}"
    )
    return audited


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit UMT-2 Lean 4.36.0 formalization coverage and hygiene.")
    parser.add_argument("--mode", choices=["auto", "stage0", "full"], default="auto")
    parser.add_argument("--build-log", type=Path, default=None, help="Path to `lake build UMT2` log")
    parser.add_argument("--axiom-log", type=Path, default=None, help="Path to `lake env lean UMT2.lean` log")
    args = parser.parse_args()

    umt2_dir = Path(__file__).resolve().parents[1]
    repo_root = Path(__file__).resolve().parents[3]
    ci_yml = repo_root / ".github" / "workflows" / "umt2-lean4-ci.yml"

    assert (umt2_dir / "lean-toolchain").exists(), "Missing lean-toolchain"
    assert (umt2_dir / "lakefile.toml").exists(), "Missing lakefile.toml"
    assert (umt2_dir / "lake-manifest.json").exists(), "Missing lake-manifest.json"
    assert (umt2_dir / ".gitattributes").exists(), "Missing formalization/umt2_lean4/.gitattributes"
    assert ci_yml.exists(), "Missing .github/workflows/umt2-lean4-ci.yml"

    toolchain_text = (umt2_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert toolchain_text == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {toolchain_text!r}"

    tracked = collect_tracked_files(umt2_dir, ci_yml)
    for fp in tracked:
        check_file_hygiene(fp, repo_root, require_lf=(fp != ci_yml))

    mode = resolve_mode(args.mode, umt2_dir)
    axiom_count = audit_lean_sources(umt2_dir, mode, repo_root)
    min_axioms = 8 if mode == "stage0" else 40

    if args.build_log is not None:
        assert args.build_log.exists(), f"Missing build log: {args.build_log}"
        audit_log_common(args.build_log, "lake_build.log")

    audited_summary = ""
    if args.axiom_log is not None:
        assert args.axiom_log.exists(), f"Missing axiom log: {args.axiom_log}"
        audited = audit_axiom_log(args.axiom_log, min_axioms)
        audited_summary = f", kernel_axioms_verified={len(audited)}"

    print(
        f"UMT2 Lean 4 audit PASS (mode={mode}, files={len(tracked)}, "
        f"print_axioms={axiom_count}{audited_summary})"
    )


if __name__ == "__main__":
    main()
