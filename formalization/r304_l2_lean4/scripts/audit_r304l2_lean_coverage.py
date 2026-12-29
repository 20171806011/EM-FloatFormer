#!/usr/bin/env python3
"""Static Lean 4.36.0 hygiene, encoding, privacy, and coverage auditor for R304L2."""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

MODULE_NAMES = [
    "R304L2.Basic",
    "R304L2.Ch01_OneRead_Rigidity",
    "R304L2.Ch02_Transfer_Coarse_Noncrit",
    "R304L2.Ch03_Sequential_Tables_Leading",
    "R304L2.Ch04_Pivots_Batch_Bellman_TN",
    "R304L2.Ch05_Critical_AllWord_Cap",
    "R304L2.Ch06_Overflow_Short_Variance",
    "R304L2.Ch07_Robust_Hybrid_Progressive",
    "R304L2.Ch08_FiniteLength_AllN",
    "R304L2.Ch09_Asymptotic_Remainder_Bounds",
    "R304L2.Ch10_Interrupt_Dilation_Meta",
]

REQUIRED_LEDGER_IDS = [
    "T1.1a", "T1.1b", "T1.1c", "T1.1d",
    "T1.2a", "T1.2b", "T1.2c", "T1.2d", "T1.2e",
    "T2.1a", "T2.1b", "T2.2a", "T2.2b", "T2.2c",
    "T2.2d", "T2.2e", "T2.2f", "T2.2g", "T2.2h",
    "T3.1", "T3.2a", "T3.2b",
    "E1", "E2", "E3", "E4",
    "S0", "S8", "B1",
    "N1", "N5", "Q1", "Q5", "AF1",
    "T1", "T11", "R1", "R5", "T18", "D1", "D6",
    "T75", "T81", "T99", "T119",
    "BA1", "BA7", "PF1", "PF4", "GT1", "GT5",
    "IQ", "IG", "IR1_priv", "IR3_priv",
    "IB1", "IB9", "IW1", "IW11", "TN1", "TN4", "TN8",
    "C0", "C1", "C16", "W1", "W9",
    "OF1", "OF3", "SH1", "SH4", "BR1", "BR8",
    "HJ1", "HJ9", "ET", "EO", "NM", "MH", "HX",
    "GM", "GX", "PX", "KT", "RB1", "RB6", "HY1", "HY10",
    "F1", "Y1", "Z1", "FP", "FT", "FW",
    "FU", "FC", "FL", "FM", "FK", "FX", "KC", "KCO",
    "FQ", "KZ", "KR", "KG", "KH", "KD", "KI", "KLO",
    "KE", "KQ", "KA",
    "C31", "C32", "SP1", "SP4", "IR1", "IR3", "NS1", "NS3",
]

FORBIDDEN_CODE_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    (":= trivial", re.compile(r":=\s*(?:by\s+)?trivial\b")),
]


def _privacy_patterns() -> list[tuple[str, re.Pattern[str]]]:
    win_users = "C:" + r"\\Users\\"
    win_users_fwd = "C:" + "/Users/"
    local_user = "\u674e\u5219\u5f90"
    ghp_tok = "ghp" + "_"
    gh_pat = "github_" + "pat_"
    akia_tok = "AKIA" + "[0-9A-Z]{12,}"
    return [
        ("Windows user path", re.compile(re.escape(win_users), re.IGNORECASE)),
        ("Windows slash user path", re.compile(re.escape(win_users_fwd), re.IGNORECASE)),
        ("Local username", re.compile(re.escape(local_user))),
        ("GitHub classic token", re.compile(re.escape(ghp_tok) + r"[A-Za-z0-9]{10,}")),
        ("GitHub fine-grained token", re.compile(re.escape(gh_pat) + r"[A-Za-z0-9_]{10,}")),
        ("AWS key", re.compile(akia_tok)),
    ]


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean line comments, nested block comments, and string literals while keeping newlines."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" ")
                out.append("\n" if nxt == "\n" else " ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.extend((" ", " "))
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def check_file_hygiene(path: Path, allow_crlf: bool = False) -> str:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise AssertionError(f"UTF-8 BOM detected in {path}")
    if not allow_crlf and b"\r" in raw:
        raise AssertionError(f"CRLF (\\r) detected in {path}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise AssertionError(f"Invalid UTF-8 in {path}: {exc}") from exc

    for label, pat in _privacy_patterns():
        if pat.search(text):
            raise AssertionError(f"Privacy/secret violation ({label}) detected in {path}")
    return text


def module_to_relpath(mod: str) -> Path:
    return Path(*mod.split(".")).with_suffix(".lean")


def extract_exported_theorems(stripped_src: str) -> list[str]:
    thms: list[str] = []
    pat = re.compile(
        r"(?m)^\s*(?:(private)\s+)?(?:protected\s+|noncomputable\s+|@\[[^\]]*\]\s*)*"
        r"theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
    )
    for m in pat.finditer(stripped_src):
        if m.group(1) == "private":
            continue
        thms.append(m.group(2))
    return thms


def extract_namespace(stripped_src: str) -> str | None:
    m = re.search(r"(?m)^\s*namespace\s+([A-Za-z0-9_.']+)\b", stripped_src)
    return m.group(1) if m else None


def extract_print_axioms(stripped_src: str) -> list[str]:
    return re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", stripped_src)


def collect_exported_theorems(root: Path) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    for mod in MODULE_NAMES:
        fp = root / module_to_relpath(mod)
        text = check_file_hygiene(fp)
        stripped = strip_lean_comments_and_strings(text)
        ns = extract_namespace(stripped) or mod
        for thm in extract_exported_theorems(stripped):
            out.append((ns, thm))
    return out


def audit_lean_file(path: Path) -> tuple[list[str], list[str]]:
    text = check_file_hygiene(path)
    stripped = strip_lean_comments_and_strings(text)
    for label, pat in FORBIDDEN_CODE_PATTERNS:
        m = pat.search(stripped)
        if m:
            line_no = stripped[: m.start()].count("\n") + 1
            raise AssertionError(f"Forbidden token '{label}' in {path}:{line_no}")
    if re.search(r"\bif_pos\b|\bif_neg\b", stripped):
        raise AssertionError(f"Deprecated if_pos/if_neg found in {path}")
    return extract_exported_theorems(stripped), extract_print_axioms(stripped)


def audit_configs(root: Path) -> None:
    gitattr = root / ".gitattributes"
    toolchain = root / "lean-toolchain"
    lakefile = root / "lakefile.toml"
    manifest = root / "lake-manifest.json"
    for fp in (gitattr, toolchain, lakefile, manifest):
        if not fp.exists():
            raise AssertionError(f"Missing required config file: {fp}")

    assert "* text=auto eol=lf" in check_file_hygiene(gitattr), ".gitattributes must enforce eol=lf"
    assert check_file_hygiene(toolchain).strip() == "leanprover/lean4:v4.36.0", "Unexpected lean-toolchain"

    lf_txt = check_file_hygiene(lakefile)
    for req in (
        'name = "r304_l2_formal"',
        "relaxedAutoImplicit = false",
        "weak.linter.mathlibStandardSet = true",
        'name = "R304L2"',
    ):
        assert req in lf_txt, f"lakefile.toml missing required setting: {req}"

    mf = json.loads(check_file_hygiene(manifest))
    assert mf.get("name") == "r304_l2_formal", "lake-manifest.json name must be r304_l2_formal"

    script_self = root / "scripts" / "audit_r304l2_lean_coverage.py"
    if script_self.exists():
        check_file_hygiene(script_self)

    ci_yml = root.parent.parent / ".github" / "workflows" / "r304-l2-lean4-ci.yml"
    if ci_yml.exists():
        check_file_hygiene(ci_yml, allow_crlf=True)


def run_stage0(root: Path) -> None:
    audit_configs(root)
    basic_path = root / "R304L2" / "Basic.lean"
    if not basic_path.exists():
        raise AssertionError(f"Missing {basic_path}")
    exported, printed = audit_lean_file(basic_path)
    assert len(exported) >= 20, f"Stage-0 Basic.lean expected >= 20 exported theorems, got {len(exported)}"
    printed_set = set(printed)
    missing = [
        t for t in exported
        if t not in printed_set and not any(p.endswith(f".{t}") for p in printed_set)
    ]
    assert not missing, f"Basic.lean missing #print axioms for exported theorems: {missing}"
    print(
        f"Stage-0 audit PASS: {len(exported)} exported theorems in R304L2/Basic.lean, "
        f"{len(printed)} #print axioms checks."
    )


def run_full(root: Path) -> None:
    audit_configs(root)
    aggregator = root / "R304L2.lean"
    ledger = root / "R304L2_FORMALIZATION_LEDGER.md"
    if not aggregator.exists():
        raise AssertionError(f"Missing {aggregator} in Full mode")
    if not ledger.exists():
        raise AssertionError(f"Missing {ledger} in Full mode")

    agg_text = check_file_hygiene(aggregator)
    agg_stripped = strip_lean_comments_and_strings(agg_text)
    for label, pat in FORBIDDEN_CODE_PATTERNS:
        if pat.search(agg_stripped):
            raise AssertionError(f"Forbidden token '{label}' in {aggregator}")

    for mod in MODULE_NAMES:
        if not re.search(rf"(?m)^\s*(?:public\s+)?import\s+{re.escape(mod)}\b", agg_stripped):
            raise AssertionError(f"R304L2.lean missing import {mod}")

    all_exported: list[tuple[str, str]] = []
    for mod in MODULE_NAMES:
        fp = root / module_to_relpath(mod)
        if not fp.exists():
            raise AssertionError(f"Missing required Lean module: {fp}")
        exported, _ = audit_lean_file(fp)
        ns = extract_namespace(strip_lean_comments_and_strings(fp.read_text(encoding="utf-8"))) or mod
        for thm in exported:
            all_exported.append((ns, thm))

    assert len(all_exported) >= 100, (
        f"Full mode requires >= 100 exported theorems across Basic + Ch01..Ch10, got {len(all_exported)}"
    )

    printed = extract_print_axioms(agg_stripped)
    printed_set = set(printed)
    missing: list[str] = []
    for ns, thm in all_exported:
        fqn = f"{ns}.{thm}"
        if fqn not in printed_set and thm not in printed_set:
            missing.append(fqn)
    assert not missing, f"R304L2.lean missing #print axioms for {len(missing)} theorem(s): {missing[:15]}"

    ledger_text = check_file_hygiene(ledger)
    missing_ids = [tid for tid in REQUIRED_LEDGER_IDS if not re.search(rf"\b{re.escape(tid)}\b", ledger_text)]
    assert not missing_ids, f"Ledger missing Rev 6 theorem IDs: {missing_ids}"
    assert "[OPEN FRONTIER]" in ledger_text, "Ledger must honestly mark open frontiers with [OPEN FRONTIER]"

    print(
        f"Full audit PASS: 11 modules imported, {len(all_exported)} exported theorems, "
        f"{len(printed)} #print axioms checks, ledger IDs verified."
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit R304-L2 Lean 4.36.0 formalization coverage and hygiene.")
    parser.add_argument("--mode", choices=("auto", "stage0", "full"), default="auto")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    args = parser.parse_args()

    mode = args.mode
    if mode == "auto":
        mode = "full" if (args.root / "R304L2.lean").exists() else "stage0"

    if mode == "stage0":
        run_stage0(args.root)
    else:
        run_full(args.root)
    return 0


if __name__ == "__main__":
    sys.exit(main())
