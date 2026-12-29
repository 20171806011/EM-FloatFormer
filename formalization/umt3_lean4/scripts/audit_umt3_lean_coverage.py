#!/usr/bin/env python3
"""Static hygiene, privacy, LF encoding, axiom-audit, and 64-ID coverage verifier for UMT3 Lean 4."""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ALL_64_IDS = [
    # Ch01 (10)
    "G1", "J", "J0", "W", "W4", "W5", "W6", "W7", "W8", "W9",
    # Ch02 (5)
    "Q", "Q2", "Q3", "Q4", "Q5",
    # Ch03 (8)
    "G2", "G2s", "G3", "G4", "G5", "O", "O3", "G6",
    # Ch04 (6)
    "G7", "G8", "G9", "G10", "G11", "G12",
    # Ch05 (5)
    "S1", "S2", "S3", "S4", "S5",
    # Ch06 (4)
    "S6", "S7", "S8", "S9",
    # Ch07 (8)
    "H1", "H2", "H3", "I1", "I2", "I3", "I4", "I5",
    # Ch08 (7)
    "I6", "I6e", "H4", "I7", "H5", "I8", "FINITE",
    # Ch09 (6)
    "I9", "I10", "H6", "I11", "I12", "I13",
    # Ch10 (5)
    "H7", "H8", "I14", "I15", "I16",
]

CHAPTER_MODULES = [
    "UMT3/Ch01_Joint_Decoder_Edge.lean",
    "UMT3/Ch02_Quantization_Clearance.lean",
    "UMT3/Ch03_Gauge_Blind_Orbit.lean",
    "UMT3/Ch04_Mixing_Delay_Nyquist.lean",
    "UMT3/Ch05_Streaming_GDN_Precision.lean",
    "UMT3/Ch06_Blind_Gaps_RMS_Integer.lean",
    "UMT3/Ch07_Hardware_Identifiability.lean",
    "UMT3/Ch08_Cert_Signature_Continuum.lean",
    "UMT3/Ch09_Compatibility_OnePort.lean",
    "UMT3/Ch10_DeviceGroup_Peeling.lean",
]

FORBIDDEN_LEAN_TOKENS = ["sorry", "admit", "native_decide"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PRIVACY_PATTERNS = [
    re.compile(r"[A-Za-z]:\\Users\\"),
    re.compile(r"/mnt/[a-z]/Users/"),
    re.compile(r"gh[opusr]_[A-Za-z0-9_]{20,}"),
    re.compile(r"sk-[A-Za-z0-9_-]{20,}"),
]


def check_text_encoding_and_privacy(fp: Path) -> str:
    raw = fp.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise AssertionError(f"UTF-8 BOM detected in {fp}")
    if b"\r" in raw:
        raise AssertionError(f"CRLF line ending detected in {fp}")
    text = raw.decode("utf-8")
    for pat in PRIVACY_PATTERNS:
        m = pat.search(text)
        if m:
            raise AssertionError(f"Privacy/credential pattern {pat.pattern!r} matched in {fp}: {m.group(0)!r}")
    return text


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove `-- ...` line comments and `/- ... -/` block comments for keyword scanning."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def audit_lean_file(fp: Path) -> tuple[int, list[str], str]:
    raw_text = check_text_encoding_and_privacy(fp)
    code_only = strip_lean_comments_and_strings(raw_text)

    for kw in FORBIDDEN_LEAN_TOKENS:
        if re.search(rf"\b{kw}\b", code_only):
            raise AssertionError(f"Forbidden token {kw!r} found in {fp}")

    if re.search(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", code_only):
        raise AssertionError(f"Custom axiom declaration found in {fp}")

    if re.search(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b", code_only):
        raise AssertionError(f"Opaque declaration found in {fp}")

    if re.search(r":\s*True\s*:=\s*(?:by\s+)?trivial\b", code_only):
        raise AssertionError(f"Toy `True := trivial` found in {fp}")

    thms = re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", code_only)
    line_count = len(raw_text.splitlines())
    return line_count, thms, raw_text


def audit_axiom_log(log_path: Path, min_audited: int) -> dict[str, list[str]]:
    log_text = log_path.read_text(encoding="utf-8")
    if "declaration uses 'sorry'" in log_text:
        raise AssertionError("Lean compiler output reported sorry!")
    warn_lines = [
        line for line in log_text.splitlines()
        if re.match(r"^[^\n]*\bwarning:", line)
    ]
    if warn_lines:
        raise AssertionError("Compiler warnings detected:\n" + "\n".join(warn_lines))

    audited: dict[str, list[str]] = {}
    for line in log_text.splitlines():
        s = line.strip()
        m = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", s)
        if m:
            thm = m.group(1)
            axs = [x.strip() for x in m.group(2).split(",") if x.strip()]
            bad = [x for x in axs if x not in ALLOWED_AXIOMS]
            if bad:
                raise AssertionError(f"Disallowed axioms {bad} on {thm}")
            audited[thm] = axs
        m0 = re.match(r"^'([^']+)' does not depend on any axioms", s)
        if m0:
            audited[m0.group(1)] = []

    if len(audited) < min_audited:
        raise AssertionError(f"Expected >= {min_audited} audited theorems in log, got {len(audited)}")
    return audited


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument("--mode", choices=["auto", "stage0", "full"], default="auto")
    parser.add_argument("--axiom-log", type=Path, default=None)
    args = parser.parse_args()

    root: Path = args.root
    all_chapters_present = all((root / rel).is_file() for rel in CHAPTER_MODULES)
    mode = ("full" if all_chapters_present else "stage0") if args.mode == "auto" else args.mode

    static_files = [
        root / "lean-toolchain",
        root / "lakefile.toml",
        root / "lake-manifest.json",
        root / ".gitattributes",
        root / "UMT3.lean",
        root / "UMT3" / "Basic.lean",
        root / "scripts" / "audit_umt3_lean_coverage.py",
    ]
    for fp in static_files:
        if not fp.is_file():
            raise AssertionError(f"Missing required file: {fp}")
        check_text_encoding_and_privacy(fp)

    lean_files = [root / "UMT3" / "Basic.lean", root / "UMT3.lean"]
    if mode == "full":
        for rel in CHAPTER_MODULES:
            fp = root / rel
            if not fp.is_file():
                raise AssertionError(f"Missing chapter module in full mode: {fp}")
            lean_files.append(fp)

    total_lines = 0
    total_theorems = 0
    combined_raw = []
    for fp in lean_files:
        lc, thms, raw = audit_lean_file(fp)
        total_lines += lc
        total_theorems += len(thms)
        combined_raw.append(raw)

    root_src = (root / "UMT3.lean").read_text(encoding="utf-8")
    axiom_prints = re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_'.]+)", root_src)

    if mode == "stage0":
        if len(axiom_prints) < 8:
            raise AssertionError(f"Stage 0 requires >= 8 #print axioms in UMT3.lean, found {len(axiom_prints)}")
        if args.axiom_log is not None:
            audited = audit_axiom_log(args.axiom_log, min_audited=8)
            print(f"[STAGE0 PASS] {len(audited)} theorems audited cleanly; {total_lines} Lean lines.")
        else:
            print(f"[STAGE0 STATIC PASS] {total_lines} Lean lines, {total_theorems} theorem/lemma decls.")
        return 0

    # Full mode checks
    ledger_path = root / "UMT3_FORMALIZATION_LEDGER.md"
    if not ledger_path.is_file():
        raise AssertionError(f"Missing {ledger_path}")
    ledger_text = check_text_encoding_and_privacy(ledger_path)

    full_text = "\n".join(combined_raw)
    missing_in_lean = []
    missing_in_ledger = []
    for cid in ALL_64_IDS:
        pat = re.compile(rf"(?<![A-Za-z0-9]){re.escape(cid)}(?![A-Za-z0-9])")
        if not pat.search(full_text):
            missing_in_lean.append(cid)
        if not pat.search(ledger_text):
            missing_in_ledger.append(cid)

    if missing_in_lean:
        raise AssertionError(f"Claim IDs missing from Lean modules: {missing_in_lean}")
    if missing_in_ledger:
        raise AssertionError(f"Claim IDs missing from UMT3_FORMALIZATION_LEDGER.md: {missing_in_ledger}")

    if "PARTIAL" not in ledger_text or "W6" not in ledger_text:
        raise AssertionError("Ledger must preserve honest W6 PARTIAL status.")

    if len(axiom_prints) < 64:
        raise AssertionError(f"Full mode requires >= 64 #print axioms checks in UMT3.lean, found {len(axiom_prints)}")

    if args.axiom_log is not None:
        audited = audit_axiom_log(args.axiom_log, min_audited=64)
        print(
            f"[FULL KERNEL PASS] 64/64 claim IDs covered | {total_lines} Lean lines | "
            f"{total_theorems} theorem/lemma decls | {len(audited)} #print axioms audited."
        )
    else:
        print(
            f"[FULL STATIC PASS] 64/64 claim IDs covered | {total_lines} Lean lines | "
            f"{total_theorems} theorem/lemma decls | {len(axiom_prints)} #print axioms declared."
        )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"AUDIT FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
