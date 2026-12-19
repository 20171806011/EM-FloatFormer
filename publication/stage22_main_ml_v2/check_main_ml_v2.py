#!/usr/bin/env python3
"""Fail-closed hygiene, citation, structural, and provenance verifier for stage22_main_ml_v2.

Stdlib-only, read-only, pure LF, zero host paths/usernames/emails.
Run directly: python -B publication/stage22_main_ml_v2/check_main_ml_v2.py
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import sys
from pathlib import Path
from typing import Dict, List, Set, Tuple

PACKAGE_DIR = Path(__file__).resolve().parent

REQUIRED_FILES = [
    "ARTIFACT_PROVENANCE.md",
    "README.md",
    "check_main_ml_v2.py",
    "main.tex",
    "refs.bib",
    "tests/test_main_ml_v2.py",
]

HOST_PATH_PATTERNS = [
    re.compile(r"[A-Za-z]:\\"),
    re.compile(r"[A-Za-z]:" + "/" + "Users/", re.IGNORECASE),
    re.compile("/" + "Users/[A-Za-z0-9._-]+"),
    re.compile("/" + "home/[A-Za-z0-9._-]+"),
    re.compile(chr(67) + ":" + chr(92)*2 + "Users", re.IGNORECASE),
]

EMAIL_PATTERN = re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b")

# Tokens banned from main.tex / refs.bib (must live strictly in ARTIFACT_PROVENANCE.md or are retired).
FORBIDDEN_MAIN_TEX_TOKENS = [
    "Dot2API",
    "Astra",
    "Fleet-",
    "Helium-16",
    "Colab",
    "CAMERA_READY_PASS",
    "Stage-1 Proto-Grokking",
    "7x PHASE",
    "29,991",
    "STATIC_ONLY",
    "59.2%",
    "92.3%",
    "98.6%",
    "4e043906",
    "d0978363",
    "ea054e42",
    "dad4d52c",
    "50314913121",
    "50237236911",
    "47431585826",
    "50266044723",
    "46439135970",
    "1155372a",
    "a603b948",
    "CU/hr",
    "2,430.99",
    "2430.99",
]

REQUIRED_PENDING_PREFIX = "WAVE_B_"
REQUIRED_TABLE_LABELS = [
    "tab:1a",
    "tab:1bt",
    "tab:1c_fixed",
    "tab:1c_herm16",
    "tab:1c_adapt",
    "tab:1d",
    "tab:roofline",
]
ROW_ZERO_REQUIRED_TABLES = [
    "tab:1a",
    "tab:1bt",
    "tab:1c_fixed",
    "tab:1c_herm16",
    "tab:1c_adapt",
    "tab:1d",
]
COMPANION_BIB_KEYS = {
    "companion_paper_a",
    "companion_paper_b",
    "companion_theory_note",
}


def check_finite_json(obj: object, path_label: str = "$") -> List[str]:
    errs: List[str] = []
    if isinstance(obj, float):
        if not math.isfinite(obj):
            errs.append(f"non-finite float at {path_label}: {obj!r}")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            errs.extend(check_finite_json(v, f"{path_label}.{k}"))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            errs.extend(check_finite_json(v, f"{path_label}[{i}]"))
    return errs


def check_text_hygiene(rel: str, raw: bytes) -> Tuple[str, List[str]]:
    errs: List[str] = []
    if raw.startswith(b"\xef\xbb\xbf"):
        errs.append(f"{rel}: UTF-8 BOM forbidden")
    if b"\r" in raw:
        errs.append(f"{rel}: CR/CRLF detected (pure LF required)")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        errs.append(f"{rel}: invalid UTF-8: {exc}")
        return "", errs
    # Do not trigger self-check regex source lines inside check_main_ml_v2.py or tests.
    if rel not in {"check_main_ml_v2.py", "tests/test_main_ml_v2.py"}:
        for pat in HOST_PATH_PATTERNS:
            m = pat.search(text)
            if m:
                errs.append(f"{rel}: forbidden host path pattern {m.group(0)!r}")
        em = EMAIL_PATTERN.search(text)
        if em:
            errs.append(f"{rel}: forbidden email address {em.group(0)!r}")
    if rel.endswith(".json"):
        try:
            data = json.loads(text)
        except json.JSONDecodeError as exc:
            errs.append(f"{rel}: invalid JSON: {exc}")
        else:
            errs.extend(f"{rel}: {e}" for e in check_finite_json(data))
    return text, errs


def parse_bib_entries(bib_text: str) -> Tuple[Dict[str, int], List[str]]:
    errs: List[str] = []
    entries: Dict[str, int] = {}
    pat = re.compile(r"@\w+\s*\{\s*([^,\s]+)\s*,", re.MULTILINE)
    matches = list(pat.finditer(bib_text))
    for i, m in enumerate(matches):
        key = m.group(1)
        start = m.end()
        end = matches[i + 1].start() if i + 1 < len(matches) else len(bib_text)
        body = bib_text[start:end]
        if key in entries:
            errs.append(f"refs.bib: duplicate entry key {key!r}")
        ym = re.search(r"year\s*=\s*\{?\s*(\d{4})\s*\}?", body, re.IGNORECASE)
        if not ym:
            errs.append(f"refs.bib: entry {key!r} missing 4-digit year")
            year = 0
        else:
            year = int(ym.group(1))
        entries[key] = year
    return entries, errs


def check_latex_balance(tex: str) -> List[str]:
    errs: List[str] = []
    # Strip comments line-by-line (ignoring escaped \%).
    cleaned_lines = []
    for line in tex.splitlines():
        out = []
        i = 0
        while i < len(line):
            if line[i] == "%" and (i == 0 or line[i - 1] != "\\"):
                break
            out.append(line[i])
            i += 1
        cleaned_lines.append("".join(out))
    cleaned = "\n".join(cleaned_lines)

    # Check \begin{env} / \end{env} nesting.
    stack: List[str] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", cleaned):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            stack.append(env)
        else:
            if not stack or stack[-1] != env:
                errs.append(f"main.tex: mismatched \\end{{{env}}} (stack={stack})")
            else:
                stack.pop()
    if stack:
        errs.append(f"main.tex: unclosed environments {stack}")

    # Check bare '&' outside tabular/align environments inside document body.
    in_doc = False
    in_amp_env = 0
    for lineno, line in enumerate(cleaned_lines, start=1):
        for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", line):
            kind, env = m.group(1), m.group(2)
            if env == "document":
                in_doc = kind == "begin"
            elif env in {"tabular", "tabularx", "align", "align*", "array", "matrix", "bmatrix"}:
                in_amp_env += 1 if kind == "begin" else -1
        if in_doc and in_amp_env == 0:
            if re.search(r"(?<!\\)&", line):
                errs.append(f"main.tex:{lineno}: unescaped '&' outside alignment/table environment")
    return errs


def extract_table_blocks(tex: str) -> Dict[str, str]:
    blocks: Dict[str, str] = {}
    for m in re.finditer(r"[\x5c]begin\{table\*?\}(.*?)\\end\{table\*?\}", tex, re.DOTALL):
        body = m.group(1)
        lm = re.search(r"[\x5c]label\{([^}]+)\}", body)
        if lm:
            blocks[lm.group(1)] = body
    return blocks


def verify_main_tex_and_bib(tex: str, bib_text: str) -> List[str]:
    errs: List[str] = []
    errs.extend(check_latex_balance(tex))

    # Forbidden internal/retired leaks in main.tex and refs.bib.
    for tok in FORBIDDEN_MAIN_TEX_TOKENS:
        if tok in tex:
            errs.append(f"main.tex: forbidden internal/retired token {tok!r}")
        if tok in bib_text:
            errs.append(f"refs.bib: forbidden internal/retired token {tok!r}")

    # Check bib count and cite resolution.
    bib_entries, bib_errs = parse_bib_entries(bib_text)
    errs.extend(bib_errs)
    ext_2022_2026 = [
        k for k, yr in bib_entries.items() if k not in COMPANION_BIB_KEYS and 2022 <= yr <= 2026
    ]
    if len(ext_2022_2026) < 45:
        errs.append(f"refs.bib: expected >=45 external 2022-2026 refs, got {len(ext_2022_2026)}")

    cited: Set[str] = set()
    for m in re.finditer(r"[\x5c]cite[a-zA-Z]*\{([^}]+)\}", tex):
        for k in m.group(1).split(","):
            key = k.strip()
            if key:
                cited.add(key)
                if key not in bib_entries:
                    errs.append(f"main.tex: undefined citation key {key!r}")
    uncited_ext = sorted(set(ext_2022_2026) - cited)
    if uncited_ext:
        errs.append(f"refs.bib: uncited external entries: {uncited_ext[:10]}")

    # Check \PENDING{...} macro discipline.
    if r"\newcommand{\PENDING}" not in tex:
        errs.append("main.tex: missing \\PENDING macro definition")
    pending_calls = re.findall(r"[\x5c]PENDING\{([^}]+)\}", tex)
    if len(pending_calls) < 20:
        errs.append(f"main.tex: expected >=20 explicit \\PENDING{{WAVE_B_...}} cells, got {len(pending_calls)}")
    for arg in pending_calls:
        norm = arg.replace(r"\_", "_")
        if not norm.startswith(REQUIRED_PENDING_PREFIX):
            errs.append(f"main.tex: \\PENDING argument missing {REQUIRED_PENDING_PREFIX} prefix: {arg!r}")

    # Check segregated table blocks and Row 0 rule-host requirement.
    blocks = extract_table_blocks(tex)
    for lbl in REQUIRED_TABLE_LABELS:
        if lbl not in blocks:
            errs.append(f"main.tex: missing table block \\label{{{lbl}}}")
    for lbl in ROW_ZERO_REQUIRED_TABLES:
        body = blocks.get(lbl, "")
        if not body:
            continue
        if r"\RowZero" not in body:
            errs.append(f"main.tex: table {lbl} missing \\RowZero at top")
            continue
        # Ensure \RowZero appears before any data row after \midrule inside tabular.
        tm = re.search(r"[\x5c]begin\{tabular\}.*?\\toprule.*?\\midrule(.*?)\\bottomrule", body, re.DOTALL)
        if not tm:
            errs.append(f"main.tex: table {lbl} malformed tabular block")
        else:
            after_head = tm.group(1).lstrip()
            if not after_head.startswith(r"\RowZero"):
                errs.append(f"main.tex: table {lbl} does not place \\RowZero as Row 0")

    # Check Roofline table required disclosures.
    roof = blocks.get("tab:roofline", "")
    for needle in ("3.712", "49.50", "float32", "B=4", "S_{\\mathrm{sys}}", "1.393", "1.384", "1.140"):
        if needle not in roof and needle not in tex:
            errs.append(f"main.tex: missing roofline disclosure {needle!r}")
    if "49.50" not in roof or "3.712" not in roof or "float32" not in roof:
        errs.append("main.tex: tab:roofline missing 3.712 / 49.50 / float32 anchors")

    # Check Alpha / Beta / Gamma abstract & conclusion templates.
    for outcome in ("Alpha", "Beta", "Gamma"):
        if f"Abstract Template --- Outcome {outcome}" not in tex:
            errs.append(f"main.tex: missing Abstract Template for Outcome {outcome}")
        if f"Conclusion Template --- Outcome {outcome}" not in tex:
            errs.append(f"main.tex: missing Conclusion Template for Outcome {outcome}")

    # Check verified Phase-1 + live c63 verbatim anchors.
    for anchor in (
        "1/40",
        "-0.025",
        "-0.0015625",
        "1/16",
        "9/32",
        "9/16",
        "25/32",
        "0/192",
        "12/32",
        "0/1{,}033{,}595",
        "0.069093",
        "0.087135",
        "0.157528",
        "0.351",
    ):
        if anchor not in tex:
            errs.append(f"main.tex: missing verbatim verified anchor {anchor!r}")

    return errs


def verify_provenance(prov_text: str) -> List[str]:
    errs: List[str] = []
    for needle in (
        "4e043906e15610d141183a5cfc2376f17fcef415",
        "1155372a18419ce3f263575a62170ccb9958089e",
        "50314913121",
        "50237236911",
        "139ad90c05aea0d7e6b5f5f18a706a91a565af925fb3534d1b1df6f3cbaeaa89",
        "e41f50c3b3c4cd9a56fbd76c418b1806c8cc0484b62e496b79e6699b6a809fcd",
        "c63_a_s1/a_s1_receipt.json",
        "c63_a_d0r/a_d0r_receipt.json",
        "WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY",
        "0.225838",
        "SEALED_UNTOUCHED",
    ):
        if needle not in prov_text:
            errs.append(f"ARTIFACT_PROVENANCE.md: missing anchor {needle!r}")
    return errs


def verify_sha256sums(pkg_dir: Path) -> List[str]:
    errs: List[str] = []
    sums_path = pkg_dir / "SHA256SUMS"
    if not sums_path.exists():
        return ["SHA256SUMS: missing"]
    raw = sums_path.read_bytes()
    text, h_errs = check_text_hygiene("SHA256SUMS", raw)
    errs.extend(h_errs)
    actual_files = sorted(
        p.relative_to(pkg_dir).as_posix()
        for p in pkg_dir.rglob("*")
        if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts
    )
    listed: List[str] = []
    for line in text.splitlines():
        if not line:
            errs.append("SHA256SUMS: unexpected blank line")
            continue
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not m:
            errs.append(f"SHA256SUMS: malformed line {line!r}")
            continue
        digest, rel = m.group(1), m.group(2)
        listed.append(rel)
        fp = pkg_dir / rel
        if not fp.is_file():
            errs.append(f"SHA256SUMS: missing referenced file {rel}")
            continue
        got = hashlib.sha256(fp.read_bytes()).hexdigest()
        if got != digest:
            errs.append(f"SHA256SUMS: digest mismatch for {rel}: expected {digest}, got {got}")
    if listed != sorted(listed):
        errs.append("SHA256SUMS: entries are not POSIX-sorted")
    if listed != actual_files:
        errs.append(f"SHA256SUMS: coverage mismatch listed={listed} actual={actual_files}")
    return errs


def run_all_checks(pkg_dir: Path = PACKAGE_DIR, check_sums: bool = True) -> List[str]:
    errs: List[str] = []
    for p in pkg_dir.rglob("__pycache__"):
        errs.append(f"forbidden __pycache__ directory present: {p.relative_to(pkg_dir).as_posix()}")

    for rel in REQUIRED_FILES:
        if not (pkg_dir / rel).is_file():
            errs.append(f"missing required file: {rel}")

    texts: Dict[str, str] = {}
    for fp in sorted(p for p in pkg_dir.rglob("*") if p.is_file() and "__pycache__" not in p.parts):
        rel = fp.relative_to(pkg_dir).as_posix()
        if rel == "SHA256SUMS":
            continue
        text, h_errs = check_text_hygiene(rel, fp.read_bytes())
        errs.extend(h_errs)
        texts[rel] = text

    if "main.tex" in texts and "refs.bib" in texts:
        errs.extend(verify_main_tex_and_bib(texts["main.tex"], texts["refs.bib"]))
    if "ARTIFACT_PROVENANCE.md" in texts:
        errs.extend(verify_provenance(texts["ARTIFACT_PROVENANCE.md"]))
    if check_sums:
        errs.extend(verify_sha256sums(pkg_dir))
    return errs


def main() -> int:
    errs = run_all_checks(PACKAGE_DIR, check_sums=True)
    if errs:
        for e in errs:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    bib_entries, _ = parse_bib_entries((PACKAGE_DIR / "refs.bib").read_text(encoding="utf-8"))
    ext_count = sum(1 for k, yr in bib_entries.items() if k not in COMPANION_BIB_KEYS and 2022 <= yr <= 2026)
    tex = (PACKAGE_DIR / "main.tex").read_text(encoding="utf-8")
    pending_count = len(re.findall(r"[\x5c]PENDING\{[^}]+\}", tex))
    print(
        f"PASS: stage22_main_ml_v2 checks clean "
        f"(ext_2022_2026_refs={ext_count}, total_bib={len(bib_entries)}, "
        f"pending_macros={pending_count}, tables={len(extract_table_blocks(tex))})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
