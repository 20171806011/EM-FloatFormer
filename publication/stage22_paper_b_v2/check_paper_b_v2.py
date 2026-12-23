"""Comprehensive Self-Audit & Hygiene Verifier for Paper B v2.

Validates:
  1. Pure LF line endings, UTF-8 without BOM, zero __pycache__ / .pyc artifacts.
  2. Zero host paths, usernames, emails, internal codenames, CU balances, or commit SHAs.
  3. Zero LLM tables, zero Paper A Lean proof blocks, zero Stage 20C overlap tables.
  4. Strict JSON finiteness (no NaN / Infinity) and deterministic ledger match.
  5. BibTeX hygiene: >=30 real entries, >=10 entries with year >= 2022, required classics,
     unique keys, balanced braces, 100% bidirectional cite coverage in .tex & .md.
  6. All mandatory upfront disclosures and provenance tags present in .md & .tex.
  7. All markdown and LaTeX figure/file links resolve on disk.
  8. POSIX-sorted pure-LF SHA256SUMS covering every file except SHA256SUMS.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
from pathlib import Path
from typing import Any

PKG_DIR = Path(__file__).resolve().parent
TEXT_EXTS = {".md", ".tex", ".bib", ".py", ".json", ".svg"}

FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("windows_drive_path", re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:\\(?![ntr\"'\\])")),
    ("users_path", re.compile("(?:/" + "Users/|/" + "home/|/content/|" + chr(92)*2 + "Users" + chr(92)*2 + ")", re.I)),
    ("email_address", re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b")),
    ("internal_dot2api", re.compile(r"\bDot2API\b", re.I)),
    ("internal_council", re.compile(r"\bHelium-16\b|\bFleet-[A-Za-z0-9_-]+", re.I)),
    ("internal_slot_id", re.compile(r"\bQ17_PaperB\b|\bq17_paperb\b|\bstage22/q17\b", re.I)),
    ("internal_camera_ready", re.compile(r"\bCAMERA_READY_PASS\b")),
    ("internal_old_spec", re.compile(r"\bEMFF-S20-21-A63\b")),
    ("internal_cu_balance", re.compile(r"\bCU/hr\b|\b2,430\.99\b|\bcompute units?\b", re.I)),
    ("internal_git_sha", re.compile(r"\b(?:4e043906|b4ef0414|ea054e42|a603b948|dad4d52c|1155372a)\b")),
    ("internal_blind_split", re.compile(r"\bblind64\b|\bconfirm32\b|\bconfirm128\b")),
    ("zero_overlap_llm", re.compile(r"\b(?:Qwen\d|LoRA|rsLoRA|SwiGLU|RMSNorm|GatedDeltaNet|B2_NONDEG64)\b")),
    ("zero_overlap_lean", re.compile(r"\b(?:Stage22_CFO_NonDeg|Stage22_CFO_Unwrap|Stage12Math|propext|native_decide|bv_decide)\b")),
    ("zero_overlap_s20c", re.compile(r"\b(?:Stage 20C|stage20c_results|EMFF_STAGE20_PAIR_CPU_V1)\b")),
    ("agent_id_leak", re.compile(r"\b(?:M0[1-9]|M1[0-6]|R0[1-9]|R1[0-6]|A[1-4]_Track|A[1-4]_Stats|A[1-4]_Physics)\b")),
)

REQUIRED_DISCLOSURES_MD: tuple[str, ...] = (
    "0 / 1,033,595",
    "-3 / 966,959",
    "-20.71%",
    "0.069093",
    "0.087135",
    "+3.0226 pp",
    "0.757843",
    "0.727618",
    "lv5_identifiability_and_frechet.py:1014",
    "+4.77 dB",
    "+4.48 pp",
    ":996",
    "92/102",
    "0.6386",
    "-0.002594",
    "MODEL_UNKNOWN",
    "0.827284",
    "0.238613",
    "FRESH_SHIELDED_OTA_8_4_8_PENDING",
    "ZERO_FABRICATED_JOULES = true",
    "PRE_REGISTERED_NOT_YET_COLLECTED",
    "CONTROLLED_CABLED_RF",
    "DESIGN_FROZEN_PENDING_DATA_HOST_REPLAY",
    "CURVED(+)",
    "CURVED(-)",
    "FLAT(0)",
    "MEAN_ISO_RADIAL_AUXILIARY",
    "0 / 64",
    "102 / 102",
    "1,024",
    "Moose",
    "Fitz",
    "Kay",
    "soft_LLR_post_err",
    "adaptive 8-quantile",
    "Nested 5-Fold",
    "VoI(r)",
    "SER_TAIL_ONLY",
    "LV5-ANG-v1",
    "0.122180",
    "L <= 52",
)

REQUIRED_DISCLOSURES_TEX: tuple[str, ...] = (
    "1{,}033{,}595",
    "966{,}959",
    "-20.71\\%",
    "0.069093",
    "0.087135",
    "+3.0226",
    "0.757843",
    "0.727618",
    "L1014",
    "+4.77",
    "+4.48",
    "L996",
    "92/102",
    "0.6386",
    "-0.002594",
    "MODEL\\_UNKNOWN",
    "0.8273",
    "0.2386",
    "FRESH\\_SHIELDED\\_OTA\\_8\\_4\\_8\\_PENDING",
    "ZERO\\_FABRICATED\\_JOULES = true",
    "PRE\\_REGISTERED\\_NOT\\_YET\\_COLLECTED",
    "CONTROLLED\\_CABLED\\_RF",
    "CURVED(+)",
    "CURVED(-)",
    "FLAT(0)",
    "mean-iso-radial auxiliary",
    "0/64",
    "102/102",
    "1{,}024",
    "Moose",
    "Fitz",
    "Kay",
    "soft\\_LLR",
    "adaptive 8-quantile",
    "nested 5-fold",
    "SER\\_TAIL\\_ONLY",
    "LV5-ANG-v1",
    "0.122180",
    "L\\le 52",
)

REQUIRED_BIB_KEYS: tuple[str, ...] = (
    "bargmann1964note",
    "wilson1974confinement",
    "berry1984quantal",
    "kay1989fast",
    "moose1994technique",
    "fitz1994further",
    "mengali1997data",
    "schmidl1997robust",
    "singer2011angular",
    "liu2023unified",
    "hanna2022wisig",
    "boegner2022torchsig",
    "guo2025smorffi",
    "roelofs2022mitigating",
    "pastore2021cttc",
    "latha2026pluto",
)


def _assert_finite(obj: Any, path: str = "$") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{path}[{i}]")
    elif isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite JSON float at {path}: {obj!r}")


def parse_bibtex_entries(text: str) -> dict[str, int]:
    """Return {cite_key: year} from a BibTeX file, verifying brace balance and uniqueness."""
    depth = 0
    for ch in text:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                raise ValueError("Unbalanced closing brace in references.bib.")
    if depth != 0:
        raise ValueError(f"Unbalanced braces in references.bib (final depth={depth}).")

    entries: dict[str, int] = {}
    blocks = re.split(r"(?=@\w+\s*\{)", text)
    for blk in blocks:
        blk = blk.strip()
        if not blk:
            continue
        m_key = re.match(r"@\w+\s*\{\s*([^,\s]+)\s*,", blk)
        if not m_key:
            raise ValueError(f"Malformed BibTeX entry header: {blk[:60]!r}")
        key = m_key.group(1)
        if key in entries:
            raise ValueError(f"Duplicate BibTeX key: {key}")
        m_year = re.search(r"\byear\s*=\s*\{?\s*(\d{4})\s*\}?", blk)
        if not m_year:
            raise ValueError(f"Missing year field in BibTeX entry: {key}")
        entries[key] = int(m_year.group(1))
    return entries


def check_all(pkg_dir: Path = PKG_DIR, *, check_checksums: bool = True) -> dict[str, Any]:
    errors: list[str] = []

    # 1. No __pycache__ or .pyc
    pycache_hits = list(pkg_dir.rglob("__pycache__")) + list(pkg_dir.rglob("*.pyc"))
    if pycache_hits:
        errors.append(f"Found forbidden cache artifacts: {[p.name for p in pycache_hits]}")

    # 2. Pure LF, UTF-8 no BOM, and forbidden pattern scan
    all_files = sorted(
        (p for p in pkg_dir.rglob("*") if p.is_file() and "__pycache__" not in p.parts),
        key=lambda p: p.relative_to(pkg_dir).as_posix(),
    )
    for fpath in all_files:
        rel = fpath.relative_to(pkg_dir).as_posix()
        raw = fpath.read_bytes()
        if rel == "SHA256SUMS" or fpath.suffix.lower() in TEXT_EXTS:
            if raw.startswith(b"\xef\xbb\xbf"):
                errors.append(f"UTF-8 BOM detected: {rel}")
            if b"\r" in raw:
                errors.append(f"CR/CRLF line ending detected: {rel}")
            text = raw.decode("utf-8")
            # Do not run forbidden-regex self-matches against check_paper_b_v2.py itself
            if rel != "check_paper_b_v2.py":
                for pat_name, pat in FORBIDDEN_PATTERNS:
                    m = pat.search(text)
                    if m:
                        errors.append(f"Forbidden pattern '{pat_name}' in {rel}: {m.group(0)!r}")

    # 3. Finite JSON check & provenance assertions
    ledger_path = pkg_dir / "paper_b_v2_ledger.json"
    ledger_text = ledger_path.read_text(encoding="utf-8")
    ledger = json.loads(
        ledger_text,
        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"Non-finite JSON constant: {c}")),
    )
    _assert_finite(ledger)
    prov = ledger["provenance"]
    for k, expected in (
        ("domain_1_archive", "HISTORICAL_OFFLINE_ARCHIVE"),
        ("eval_mode", "ARCHIVE_REPLAY"),
        ("fresh_ota_status", "FRESH_SHIELDED_OTA_8_4_8_PENDING"),
        ("lv5_ang_v1_status", "PRE_REGISTERED_NOT_YET_COLLECTED"),
        ("lv5_ang_v1_capture_tag", "CONTROLLED_CABLED_RF"),
        ("zero_fabricated_joules", True),
        ("zero_llm_tables", True),
        ("zero_paper_a_proof_overlap", True),
    ):
        if prov.get(k) != expected:
            errors.append(f"Ledger provenance mismatch for {k}: {prov.get(k)!r} != {expected!r}")

    # 4. BibTeX & bidirectional citation audit
    bib_text = (pkg_dir / "references.bib").read_text(encoding="utf-8")
    bib_entries = parse_bibtex_entries(bib_text)
    n_bib = len(bib_entries)
    n_recent = sum(1 for yr in bib_entries.values() if yr >= 2022)
    if n_bib < 30:
        errors.append(f"Need >=30 BibTeX entries, found {n_bib}.")
    if n_recent < 10:
        errors.append(f"Need >=10 BibTeX entries with year >= 2022, found {n_recent}.")
    for rk in REQUIRED_BIB_KEYS:
        if rk not in bib_entries:
            errors.append(f"Missing required BibTeX key: {rk}")

    tex_text = (pkg_dir / "PAPER_B_V2_MANUSCRIPT.tex").read_text(encoding="utf-8")
    md_text = (pkg_dir / "PAPER_B_V2_MANUSCRIPT.md").read_text(encoding="utf-8")

    tex_cites: set[str] = set()
    for m in re.finditer(r"[\x5c]cite\{([^}]+)\}", tex_text):
        for k in m.group(1).split(","):
            tex_cites.add(k.strip())
    missing_in_bib = sorted(tex_cites - set(bib_entries))
    uncited_in_tex = sorted(set(bib_entries) - tex_cites)
    if missing_in_bib:
        errors.append(f"Undefined \\cite keys in .tex: {missing_in_bib}")
    if uncited_in_tex:
        errors.append(f"Uncited BibTeX entries in .tex: {uncited_in_tex}")

    for k in bib_entries:
        if k not in md_text:
            errors.append(f"BibTeX key missing from .md reference coverage: {k}")

    # 5. Required disclosures in .md and .tex
    for req in REQUIRED_DISCLOSURES_MD:
        if req not in md_text:
            errors.append(f"Missing required disclosure in .md: {req!r}")
    for req in REQUIRED_DISCLOSURES_TEX:
        if req not in tex_text:
            errors.append(f"Missing required disclosure in .tex: {req!r}")

    # 6. Verify figure & local markdown/LaTeX links resolve
    for m in re.finditer(r"!\[[^\]]*\]\(([^)]+)\)", md_text):
        target = pkg_dir / m.group(1)
        if not target.is_file():
            errors.append(f"Broken image link in .md: {m.group(1)}")
    for m in re.finditer(r"[\x5c]includegraphics(?:\[[^\]]*\])?\{([^}]+)\}", tex_text):
        target = pkg_dir / m.group(1)
        if not target.is_file():
            errors.append(f"Broken \\includegraphics path in .tex: {m.group(1)}")
    for stem in (
        "fig1_cp0_collapse_and_loco_ece",
        "fig2_pluto_l2_and_voi_design",
        "fig3_lv5_ang_v1_protocol",
    ):
        for ext in (".svg", ".png"):
            if not (pkg_dir / "figures" / f"{stem}{ext}").is_file():
                errors.append(f"Missing figure file: figures/{stem}{ext}")

    # 7. SHA256SUMS POSIX-sorted verification
    sums_path = pkg_dir / "SHA256SUMS"
    if check_checksums:
        if not sums_path.is_file():
            errors.append("Missing SHA256SUMS file.")
        else:
            raw_sums = sums_path.read_bytes()
            if b"\r" in raw_sums or raw_sums.startswith(b"\xef\xbb\xbf"):
                errors.append("SHA256SUMS must be pure LF UTF-8 without BOM.")
            lines = [ln for ln in raw_sums.decode("utf-8").split("\n") if ln]
            listed: list[str] = []
            for ln in lines:
                parts = ln.split("  ", 1)
                if len(parts) != 2 or len(parts[0]) != 64:
                    errors.append(f"Malformed SHA256SUMS line: {ln!r}")
                    continue
                digest, rel = parts
                listed.append(rel)
                target = pkg_dir / rel
                if not target.is_file():
                    errors.append(f"SHA256SUMS lists missing file: {rel}")
                    continue
                actual = hashlib.sha256(target.read_bytes()).hexdigest()
                if actual != digest:
                    errors.append(f"SHA-256 mismatch for {rel}: expected {digest}, got {actual}")
            if listed != sorted(listed):
                errors.append("SHA256SUMS is not strictly POSIX-sorted.")
            expected_rels = sorted(
                p.relative_to(pkg_dir).as_posix()
                for p in all_files
                if p.relative_to(pkg_dir).as_posix() != "SHA256SUMS"
            )
            if listed != expected_rels:
                errors.append(
                    f"SHA256SUMS coverage mismatch. missing={sorted(set(expected_rels)-set(listed))}, "
                    f"extra={sorted(set(listed)-set(expected_rels))}"
                )

    return {
        "passed": len(errors) == 0,
        "error_count": len(errors),
        "errors": errors,
        "n_files": len(all_files),
        "n_bib_entries": n_bib,
        "n_bib_recent_ge_2022": n_recent,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Self-audit Paper B v2 package.")
    parser.add_argument("--no-checksums", action="store_true", help="Skip SHA256SUMS check.")
    args = parser.parse_args()

    res = check_all(PKG_DIR, check_checksums=not args.no_checksums)
    print(
        f"CHECK_PAPER_B_V2: {'PASS' if res['passed'] else 'FAIL'} | "
        f"files={res['n_files']} | bib={res['n_bib_entries']} (>=2022: {res['n_bib_recent_ge_2022']}) | "
        f"errors={res['error_count']}"
    )
    for err in res["errors"]:
        print(f"  - {err}", file=sys.stderr)
    return 0 if res["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
