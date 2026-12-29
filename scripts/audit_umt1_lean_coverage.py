#!/usr/bin/env python3
"""Static hygiene, anti-cheat, and 100% theorem-ledger coverage audit for UMT1 Lean 4.36.0."""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

EXPECTED_SUBMODULES = [
    "Basic",
    "Ch01_Master_Transfer",
    "Ch02_Bellman_Blind",
    "Ch03_Greedy_Regret_Calib",
    "Ch04_Conservation_Edits",
    "Ch05_Archive_Fibers",
    "Ch06_FourWay_Cushion",
    "Ch07_Equivariant_Physical",
    "Ch08_CFO_Profile_Release",
    "Ch09_Shared_Interleaved",
    "Ch10_Tangent_ZeroReserve",
    "Ch11_Linear_Heterogeneous",
    "Ch12_FiniteWidth_MasterLaw",
]

# All 289 unique U/S/R theorem IDs across UMT_ACCEPTANCE_MATRIX.md §§1-6l
CHAPTER_IDS: dict[str, list[str]] = {
    "Ch01_Master_Transfer": [
        "M1", "M2", "M3", "M4", "M5", "M5a",
        "DR1", "DR1a", "DR2", "DR3", "DR3b", "DR4", "DR4a", "DR5", "DR6",
    ],
    "Ch02_Bellman_Blind": [
        "BK1", "BK1a", "BK1b", "BK2", "BK2a", "BK3", "BK3a", "BK4",
        "BK5", "BK5a", "BK5b", "BK5c", "BK5d", "BK6",
        "BK7", "BK7a", "BK7b", "BK7c",
        "BK8", "BK8a", "BK8b", "BK8c", "BK8d", "BK8e", "BK9",
        "BL1", "BL1a", "BL2", "BL3", "BL4", "BL5",
    ],
    "Ch03_Greedy_Regret_Calib": [
        "BL6", "GR1", "GR2", "GR2a", "GR2b", "GR2c",
        "GR3", "GR3a", "GR3b", "GR3c", "GR3d", "GR3e", "GR4", "GR4a", "GR5",
        "RG1", "RG1a", "RG2", "RG2a", "RG3", "RG3a", "RG3b", "RG4",
        "RG5", "RG5a", "RG5b", "RG6", "RG7", "RG7a",
        "PC1", "PC1a", "PC1b", "PC2", "PC3", "PC3a", "PC4",
    ],
    "Ch04_Conservation_Edits": [
        "GE1", "GE1a", "GE2", "GE2a", "GE3", "GE4",
        "ED0", "ED1", "ED2", "ED3", "ED3a", "ED3b", "ED0a",
        "GE5", "GE6", "GE6a", "GE7", "GE7a", "GE8", "GE9",
    ],
    "Ch05_Archive_Fibers": [
        "AR1", "AR1f", "AR1K", "AR1C",
        "AR4", "AR4a", "AR4b", "AR4c",
        "AR5", "AR5a", "AR5b", "AR5c", "AR5d", "AR5e", "AR5.16", "AR5e+", "AR5f",
        "AR6", "AR6a", "AR6b", "AR6c", "AR7",
        "AR8", "AR8a", "AR8a+", "AR8b", "AR8c", "AR8d",
        "AR2", "AR9", "AR9a", "AR9b", "AR9c",
        "AR3", "AR10", "AR10S",
        "RA0", "RA0a", "RA1", "RA2", "RA3", "RA4", "RA5", "RA6", "RA6a",
        "RA7", "RA8", "RA9", "RA9a",
    ],
    "Ch06_FourWay_Cushion": [
        "FW1", "FW2", "FW2a", "FW3", "FW3a",
        "FW4", "FW4a", "FW4b", "FW4r", "FW4c",
        "FW5", "FW6", "FW7", "FW7a", "FW7b",
        "FW8", "FW9", "FW9a", "FW10",
    ],
    "Ch07_Equivariant_Physical": [
        "EQ1", "EQ2", "EQ3", "EQ4", "EQ4a", "EQ4b", "EQ4c", "EQ5", "EQ6", "EQ7",
        "EQ8", "EQ8u", "EQ9", "EQ9a", "EQ9b", "EQ9c", "EQ10", "EQ10a",
        "GX1", "GX1a", "GX2", "GX2a", "GX3", "GX3a", "GX4", "GX4a", "GX4b",
        "IV1",
    ],
    "Ch08_CFO_Profile_Release": [
        "CL1", "CL2", "CL3", "CL3a", "CL4", "CL4a", "CL5", "CL5a", "CL5b",
        "CL6", "CL6a", "CL7", "PL1", "PL2", "PL3", "PL4",
    ],
    "Ch09_Shared_Interleaved": [
        "SC1", "SC2", "SC2a", "SC2b", "SC2c", "SC3", "SC3a", "SC4", "SC5",
        "SC6", "SC6a", "SC7", "SC7a", "SC7b",
        "FI1", "FI2", "FI2a", "FI2b", "FI2c", "FI3", "FI4", "FI5",
    ],
    "Ch10_Tangent_ZeroReserve": [
        "QC1", "QC2", "QC2a", "QC3", "QC3a", "QC3b", "QC4", "QC4a", "QC5",
        "ZR1", "ZR2", "ZR2a", "ZR3", "ZR3a", "ZR4", "ZR5",
    ],
    "Ch11_Linear_Heterogeneous": [
        "SL1", "SL2", "SL2a", "SL2b", "SL3", "SL4", "SL4a", "SL4b",
        "SL5", "SL5a", "SL5b", "SL6", "SL7",
        "LH1", "LH2", "LH2a", "LH3", "LH3a", "LH4", "LH4a", "LH4b", "LH4c", "LH5",
    ],
    "Ch12_FiniteWidth_MasterLaw": [
        "SF1", "SF2", "SF2a", "SF2b",
        "UM1", "UM1a", "UM2", "UM2a", "UM2b", "UM2c", "UM3", "UM3a", "UM3b", "UM3c",
    ],
}

SECTION7_REFUTED_IDS = ["DR4a", "ED0"]
SECTION7_OPEN_IDS = ["AR1", "AR2", "EQ9", "BK5d", "SC4", "UM3a"]


def id_to_lean_prefix(matrix_id: str) -> str:
    """Convert matrix ID to canonical lowercase Lean theorem prefix per SPEC §4.1."""
    s = matrix_id.replace("+", "_plus").replace(".", "_")
    return s.lower() + "_"


def strip_lean_comments(src: str) -> str:
    """Strip nested Lean block comments `/- ... -/` and line comments `-- ...` preserving strings."""
    out: list[str] = []
    n = len(src)
    i = 0
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def check_text_hygiene(path: Path, privacy_re: re.Pattern[str], errors: list[str]) -> str:
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        errors.append(f"UTF-8 BOM detected in {path}")
    if b"\r" in raw:
        errors.append(f"CRLF (\\r) detected in {path}")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        errors.append(f"Invalid UTF-8 in {path}: {exc}")
        return ""
    if privacy_re.search(text):
        errors.append(f"Privacy/local-path/token pattern detected in {path}")
    return text


def scan_lean_prohibitions(path: Path, text: str, errors: list[str]) -> set[str]:
    stripped = strip_lean_comments(text)
    for kw in ("sorry", "admit", "native_decide"):
        if re.search(rf"\b{kw}\b", stripped):
            errors.append(f"Forbidden token '{kw}' found in {path}")
    if re.search(
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|scoped|noncomputable)\s+)*axiom\b",
        stripped,
    ):
        errors.append(f"Custom 'axiom' declaration found in {path}")
    if re.search(
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|scoped|noncomputable)\s+)*opaque\b",
        stripped,
    ):
        errors.append(f"Forbidden 'opaque' declaration found in {path}")

    decls: set[str] = set()
    decl_pat = re.compile(
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:open\s+(?:scoped\s+)?[A-Za-z0-9_. ]+\s+in\s+)*"
        r"(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|scoped)\s+)*"
        r"(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_.']*)"
    )
    for m in decl_pat.finditer(stripped):
        name = m.group(1)
        decls.add(name)
        decls.add(name.split(".")[-1])
    return decls


def run_audit(repo_root: Path, smoke: bool) -> dict[str, object]:
    errors: list[str] = []
    bs = chr(92)
    win_users = f"[A-Za-z]:{bs}{bs}" + "Users" + f"{bs}{bs}"
    mac_users = "/" + "Users" + "/"
    priv_pat = (
        f"(?:{win_users}|{mac_users}"
        + "|ghp" + r"_[A-Za-z0-9]{20,}|github_pat" + r"_[A-Za-z0-9_]{20,}|sk" + r"-[A-Za-z0-9]{20,})"
    )
    privacy_re = re.compile(priv_pat)

    lean_dir = repo_root / "formalization" / "umt1_lean4"
    workflow = repo_root / ".github" / "workflows" / "umt1-lean4-ci.yml"
    audit_script = repo_root / "scripts" / "audit_umt1_lean_coverage.py"

    required_base = [
        lean_dir / "lean-toolchain",
        lean_dir / "lakefile.toml",
        lean_dir / "lake-manifest.json",
        lean_dir / "UMT1" / "Basic.lean",
        workflow,
        audit_script,
    ]
    for fp in required_base:
        if not fp.is_file():
            errors.append(f"Missing required file: {fp}")
        else:
            check_text_hygiene(fp, privacy_re, errors)

    optional_gitattributes = [
        lean_dir / ".gitattributes",
        repo_root / "scripts" / ".gitattributes",
        repo_root / ".github" / "workflows" / ".gitattributes",
    ]
    for fp in optional_gitattributes:
        if fp.is_file():
            check_text_hygiene(fp, privacy_re, errors)

    all_decls: dict[str, set[str]] = {}
    basic_path = lean_dir / "UMT1" / "Basic.lean"
    if basic_path.is_file():
        basic_text = basic_path.read_text(encoding="utf-8")
        all_decls["Basic"] = scan_lean_prohibitions(basic_path, basic_text, errors)

    if smoke:
        if errors:
            raise SystemExit("AUDIT FAILED (smoke):\n- " + "\n- ".join(errors))
        return {
            "mode": "smoke",
            "status": "PASS",
            "checked_files": len(required_base),
            "basic_decls": len(all_decls.get("Basic", set())),
        }

    # Full mode checks
    for sub in EXPECTED_SUBMODULES:
        p = lean_dir / "UMT1" / f"{sub}.lean"
        if not p.is_file():
            errors.append(f"Missing submodule: {p}")
        else:
            txt = check_text_hygiene(p, privacy_re, errors)
            all_decls[sub] = scan_lean_prohibitions(p, txt, errors)

    root_lean = lean_dir / "UMT1.lean"
    if not root_lean.is_file():
        errors.append(f"Missing root module: {root_lean}")
        root_text = ""
    else:
        root_text = check_text_hygiene(root_lean, privacy_re, errors)
        scan_lean_prohibitions(root_lean, root_text, errors)

    if root_text:
        root_stripped = strip_lean_comments(root_text)
        for sub in EXPECTED_SUBMODULES:
            if not re.search(
                rf"(?m)^\s*(?:public\s+)?import\s+UMT1\.{re.escape(sub)}\b", root_stripped
            ):
                errors.append(f"UMT1.lean missing import UMT1.{sub}")

        axiom_targets = re.findall(
            r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", root_stripped
        )
        if len(axiom_targets) < 100:
            errors.append(
                f"UMT1.lean has only {len(axiom_targets)} #print axioms checks (need >= 100)"
            )
        union_decls = set().union(*all_decls.values())
        for target in axiom_targets:
            short = target.split(".")[-1]
            if short not in union_decls:
                errors.append(
                    f"#print axioms target '{target}' not found in declared UMT1 theorems/defs"
                )

    # Check module coverage against all 289 IDs
    total_ids = sum(len(v) for v in CHAPTER_IDS.values())
    assert total_ids == 289, f"Internal error: expected 289 IDs, got {total_ids}"
    for mod, ids in CHAPTER_IDS.items():
        mod_decls = all_decls.get(mod, set())
        for mid in ids:
            prefix = id_to_lean_prefix(mid)
            if not any(d.startswith(prefix) for d in mod_decls):
                errors.append(
                    f"Module {mod}.lean missing declaration with prefix '{prefix}' for matrix ID '{mid}'"
                )

    # Check UMT1_FORMALIZATION_LEDGER.md
    ledger_path = lean_dir / "UMT1_FORMALIZATION_LEDGER.md"
    if not ledger_path.is_file():
        errors.append(f"Missing ledger: {ledger_path}")
    else:
        ledger_text = check_text_hygiene(ledger_path, privacy_re, errors)
        all_289 = [mid for ids in CHAPTER_IDS.values() for mid in ids]
        table_rows: list[str] = [
            ln for ln in ledger_text.splitlines() if ln.strip().startswith("|")
        ]
        for mid in all_289:
            pat = re.compile(rf"\|\s*`?{re.escape(mid)}`?\s*\|")
            if not any(pat.search(ln) for ln in table_rows):
                errors.append(f"Ledger missing table row for matrix ID '{mid}'")
        for rid in SECTION7_REFUTED_IDS:
            pat_r = re.compile(rf"\|\s*`?{re.escape(rid)}`?\s*\|[^|]*\bR\b")
            if not any(pat_r.search(ln) for ln in table_rows):
                errors.append(f"Ledger missing Section 7 refuted (R) row for '{rid}'")
        for oid in SECTION7_OPEN_IDS:
            pat_o = re.compile(
                rf"\|\s*`?{re.escape(oid)}`?\s*\|[^|]*\bO\b.*(?:Open|Not Claimed)",
                re.IGNORECASE,
            )
            if not any(pat_o.search(ln) for ln in table_rows):
                errors.append(
                    f"Ledger missing explicit non-claim Section 7 Open (O) row for '{oid}'"
                )

    if errors:
        raise SystemExit("AUDIT FAILED (full):\n- " + "\n- ".join(errors))

    return {
        "mode": "full",
        "status": "PASS",
        "submodules": len(EXPECTED_SUBMODULES),
        "unique_matrix_ids": total_ids,
        "section7_open_non_claim": len(SECTION7_OPEN_IDS),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--smoke",
        action="store_true",
        help="Run Stage 0 foundation smoke audit (Basic.lean + toolchain/CI configs only).",
    )
    args = parser.parse_args()
    repo_root = Path(__file__).resolve().parent.parent
    result = run_audit(repo_root, smoke=args.smoke)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
