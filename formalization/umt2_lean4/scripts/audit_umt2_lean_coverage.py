#!/usr/bin/env python3
"""Static hygiene, coverage, and Lean kernel log auditor for UMT-2 Lean 4 formalization."""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

if not __debug__ or sys.flags.optimize:
    raise SystemExit("FATAL: Run without Python -O / -OO so all assertions remain active.")

MAX_LEAN_LINE_LEN = 100
MIN_AXIOMS_STAGE0 = 8
MIN_AXIOMS_FULL = 60
MIN_MODULE_AXIOMS_FULL = 3

CHAPTER_MODULES = [
    "Ch01_ModelAndLP",
    "Ch02_DependencyDAGv2",
    "Ch03_HypergraphAndNonAdditivity",
    "Ch04_ArithmeticHierarchyAndS",
    "Ch05_BinaryLiftAndTwoPrices",
    "Ch06_MetricAndBandwidth",
    "Ch07_CutpointSeparationBelowL",
]

CHAPTER_SUBMODULES: dict[str, list[str]] = {
    "Ch04_ArithmeticHierarchyAndS": [
        "Ch04_P0_Coding",
        "Ch04_P1_Hierarchy",
        "Ch04_P2_GridAndPermTest",
        "Ch04_P3_Combinatorics",
        "Ch04_P4_Soundness",
    ],
    "Ch04_P3_Combinatorics": [
        "Ch04_P3A_InfoAndDomination",
        "Ch04_P3B_Completeness",
        "Ch04_P3C_Soundness6AB",
        "Ch04_P3D_AnovaColoring6D",
    ],
    "Ch04_P4_Soundness": [
        "Ch04_P4A_OneRoleCoupling",
        "Ch04_P4B_QRoleAndExtraction",
        "Ch04_P4C_RigidityAndSoundness",
    ],
    "Ch04_P4B_QRoleAndExtraction": [
        "Ch04_P4B1_QRoleMaskVar",
    ],
    "Ch04_P4C_RigidityAndSoundness": [
        "Ch04_P4C1_RigidityRepairAndStep4",
        "Ch04_P4C2_RigidityStep4",
    ],
    "Ch05_BinaryLiftAndTwoPrices": [
        "Ch05_P1_BinaryLift",
        "Ch05_P2_TwoActionAnd100x30x3",
        "Ch05_P3_Witness50x18x2",
        "Ch05_P4_ScaledGuardAndCriticalScale",
    ],
    "Ch07_CutpointSeparationBelowL": [
        "Ch07_P1_PositiveAndMetric",
        "Ch07_P2_GibbsConverse",
        "Ch07_P3_InputSetupAndPrimrec",
    ],
}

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


LEDGER_REQUIRED_MARKERS = [
    "[Full General]",
    "[Core Structural/Conditional Kernel + Exact Witness]",
    "BCVIIPromise",
    "Step2ConvexSource",
    "H = 2L",
    "Pi^0_2",
    "fixed_cutpoint_decidable_below_L",
    "100x30x3",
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


def mask_lean_strings(stripped_src: str) -> str:
    """Replace string literal interiors with spaces while preserving line structure."""
    out: list[str] = []
    i = 0
    n = len(stripped_src)
    in_string = False
    while i < n:
        ch = stripped_src[i]
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(ch)
            else:
                out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def extract_exported_theorems(stripped_src: str, mod_name: str) -> dict[str, str]:
    """Extract exported theorem/lemma full names mapped to their source module."""
    clean = mask_lean_strings(stripped_src)
    lines = clean.splitlines()
    stack: list[tuple[str, str | None]] = []
    exports: dict[str, str] = {}

    ns_re = re.compile(r"^\s*namespace\s+([A-Za-z0-9_'\.]+)\b")
    sec_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable)\s+)*section(?:\s+([A-Za-z0-9_'\.]+))?\b"
    )
    end_re = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_'\.]+))?\b")
    thm_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)?(?:(private)\s+)?(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'\.]+)\b"
    )
    exp_re = re.compile(r"^\s*export\s+([A-Za-z0-9_'\.]+)\s*\(([^)]+)\)")

    def current_ns() -> str:
        parts: list[str] = []
        for kind, val in stack:
            if kind == "ns" and val:
                parts.extend(val.split("."))
        return ".".join(parts)

    i = 0
    while i < len(lines):
        line = lines[i]
        m_ns = ns_re.match(line)
        if m_ns:
            stack.append(("ns", m_ns.group(1)))
            i += 1
            continue
        m_sec = sec_re.match(line)
        if m_sec:
            stack.append(("sec", m_sec.group(1)))
            i += 1
            continue
        m_end = end_re.match(line)
        if m_end:
            target = m_end.group(1)
            if target is None:
                if stack:
                    stack.pop()
            else:
                for idx in range(len(stack) - 1, -1, -1):
                    if stack[idx][1] == target:
                        del stack[idx:]
                        break
            i += 1
            continue
        m_thm = thm_re.match(line)
        if m_thm and m_thm.group(1) != "private":
            ns = current_ns()
            short = m_thm.group(2)
            full = f"{ns}.{short}" if ns else short
            exports[full] = mod_name
            i += 1
            continue

        if re.match(r"^\s*export\b", line):
            buf = line
            j = i
            while ")" not in buf and j + 1 < len(lines):
                j += 1
                buf += " " + lines[j]
            m_exp = exp_re.match(buf)
            if m_exp:
                ns = current_ns()
                for ident in m_exp.group(2).split():
                    full = f"{ns}.{ident}" if ns else ident
                    exports[full] = mod_name
                i = j + 1
                continue
        i += 1
    return exports


def audit_lean_sources(umt2_dir: Path, mode: str, repo_root: Path) -> int:
    """Audit Lean files, line lengths, exports, `#print axioms` footer, and ledger."""
    basic_path = umt2_dir / "UMT2" / "Basic.lean"
    root_lean = umt2_dir / "UMT2.lean"
    assert basic_path.exists(), f"Missing {basic_path.relative_to(repo_root)}"
    assert root_lean.exists(), f"Missing {root_lean.relative_to(repo_root)}"

    lean_files = sorted((umt2_dir / "UMT2").glob("*.lean")) + [root_lean]
    stripped_by_file: dict[Path, str] = {}
    for lf in lean_files:
        src = lf.read_text(encoding="utf-8")
        rel = lf.relative_to(repo_root)
        long_lines = [
            (idx + 1, len(ln))
            for idx, ln in enumerate(src.splitlines())
            if len(ln) > MAX_LEAN_LINE_LEN
        ]
        assert not long_lines, (
            f"Lines exceed {MAX_LEAN_LINE_LEN} chars in {rel}: "
            + ", ".join(f"L{ln}({sz})" for ln, sz in long_lines[:10])
        )
        stripped = strip_lean_comments(src)
        stripped_by_file[lf] = stripped
        for label, pat in FORBIDDEN_LEAN_PATTERNS:
            m = pat.search(stripped)
            assert m is None, f"Forbidden Lean construct `{label}` found in {rel}"

    root_stripped = stripped_by_file[root_lean]
    assert re.search(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+UMT2\.Basic\b", root_stripped), (
        "UMT2.lean must import UMT2.Basic"
    )

    exported_theorems: dict[str, str] = {}
    exported_theorems.update(extract_exported_theorems(stripped_by_file[basic_path], "Basic"))
    if mode == "full":
        for mod in CHAPTER_MODULES:
            mod_file = umt2_dir / "UMT2" / f"{mod}.lean"
            assert mod_file.exists(), f"Missing chapter module UMT2/{mod}.lean"
            assert re.search(
                rf"(?m)^\s*(?:(?:public|meta)\s+)*import\s+UMT2\.{re.escape(mod)}\b",
                root_stripped,
            ), f"UMT2.lean must import UMT2.{mod}"
            exported_theorems.update(extract_exported_theorems(stripped_by_file[mod_file], mod))
        for parent_mod, submods in CHAPTER_SUBMODULES.items():
            parent_file = umt2_dir / "UMT2" / f"{parent_mod}.lean"
            assert parent_file.exists(), f"Missing parent umbrella UMT2/{parent_mod}.lean"
            parent_stripped = stripped_by_file[parent_file]
            for submod in submods:
                sub_file = umt2_dir / "UMT2" / f"{submod}.lean"
                assert sub_file.exists(), f"Missing submodule UMT2/{submod}.lean"
                assert re.search(
                    rf"(?m)^\s*(?:(?:public|meta)\s+)*import\s+UMT2\.{re.escape(submod)}\b",
                    parent_stripped,
                ), f"UMT2/{parent_mod}.lean must import UMT2.{submod}"
                exported_theorems.update(
                    extract_exported_theorems(stripped_by_file[sub_file], parent_mod)
                )

    axiom_prints = re.findall(r"(?m)^\s*#print\s+axioms\s+(\S+)", root_stripped)
    min_axioms = MIN_AXIOMS_STAGE0 if mode == "stage0" else MIN_AXIOMS_FULL
    assert len(axiom_prints) >= min_axioms, (
        f"Mode `{mode}` requires >= {min_axioms} #print axioms in UMT2.lean, found {len(axiom_prints)}"
    )

    module_hits: dict[str, int] = {"Basic": 0, **{m: 0 for m in CHAPTER_MODULES}}
    missing_exports: list[str] = []
    for sym in axiom_prints:
        owner = exported_theorems.get(sym)
        if owner is None:
            missing_exports.append(sym)
        else:
            module_hits[owner] = module_hits.get(owner, 0) + 1
    assert not missing_exports, (
        "Unknown `#print axioms` symbol(s) in UMT2.lean not found as exported theorem/lemma: "
        + ", ".join(missing_exports[:10])
    )

    if mode == "full":
        required_mods = ["Basic"] + CHAPTER_MODULES
        low_coverage = [
            f"{m}({module_hits.get(m, 0)})"
            for m in required_mods
            if module_hits.get(m, 0) < MIN_MODULE_AXIOMS_FULL
        ]
        assert not low_coverage, (
            f"Full mode requires >= {MIN_MODULE_AXIOMS_FULL} `#print axioms` per module; "
            "below threshold: " + ", ".join(low_coverage)
        )

        ledger_path = umt2_dir / "UMT2_FORMALIZATION_LEDGER.md"
        assert ledger_path.exists(), "Missing UMT2_FORMALIZATION_LEDGER.md in full mode"
        ledger_text = ledger_path.read_text(encoding="utf-8")
        for marker in LEDGER_REQUIRED_MARKERS:
            assert marker in ledger_text, (
                f"UMT2_FORMALIZATION_LEDGER.md missing required marker `{marker}`"
            )

    return len(axiom_prints)


def audit_atlas_json(atlas_json_path: Path, umt2_dir: Path) -> None:
    """Optionally cross-check Ch02 DAG counts and edge list against M0_dependency_graph.json."""
    assert atlas_json_path.exists(), f"Missing atlas JSON: {atlas_json_path}"
    data = json.loads(atlas_json_path.read_text(encoding="utf-8"))
    dag = data.get("dag")
    assert isinstance(dag, dict), "Atlas JSON missing `dag` mapping"
    json_nodes = len(dag)
    json_edges = sum(len(v) for v in dag.values())

    ch02_path = umt2_dir / "UMT2" / "Ch02_DependencyDAGv2.lean"
    assert ch02_path.exists(), "Missing UMT2/Ch02_DependencyDAGv2.lean for atlas check"
    ch02_src = strip_lean_comments(ch02_path.read_text(encoding="utf-8"))

    m_nodes = re.search(r"(?m)^\s*(?:def|abbrev)\s+umt2NodeCount\s*:\s*Nat\s*:=\s*(\d+)", ch02_src)
    m_edges = re.search(r"(?m)^\s*(?:def|abbrev)\s+umt2EdgeCount\s*:\s*Nat\s*:=\s*(\d+)", ch02_src)
    assert m_nodes and int(m_nodes.group(1)) == json_nodes, (
        f"Ch02 umt2NodeCount mismatch vs atlas JSON ({json_nodes})"
    )
    assert m_edges and int(m_edges.group(1)) == json_edges, (
        f"Ch02 umt2EdgeCount mismatch vs atlas JSON ({json_edges})"
    )

    edge_section_m = re.search(r"(?s)section\s+EdgeChunks(.*?)end\s+EdgeChunks", ch02_src)
    assert edge_section_m, "Missing `section EdgeChunks ... end EdgeChunks` in Ch02"
    edge_pairs = re.findall(r"\((\d+)\s*,\s*(\d+)\)", edge_section_m.group(1))
    assert len(edge_pairs) == json_edges, (
        f"Ch02 encoded edge pair count ({len(edge_pairs)}) != atlas JSON edges ({json_edges})"
    )
    for u_s, v_s in edge_pairs:
        u, v = int(u_s), int(v_s)
        assert 0 <= u < json_nodes and 0 <= v < json_nodes, (
            f"Out-of-range edge ({u}, {v}) in Ch02"
        )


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
    parser.add_argument(
        "--atlas-json",
        type=Path,
        default=None,
        help="Optional read-only M0_dependency_graph.json path to verify Ch02 DAG counts",
    )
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
    min_axioms = MIN_AXIOMS_STAGE0 if mode == "stage0" else MIN_AXIOMS_FULL

    if args.atlas_json is not None:
        audit_atlas_json(args.atlas_json, umt2_dir)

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
