#!/usr/bin/env python3
"""Live local Real-RF PB-v2 data discovery and deep Stage 21-O forensic auditor.

Strictly READ-ONLY on research/stage21_realrf_archive/, research/stage21_realrf_v2/,
research/stage9a/, and any local SDR cache.

What this tool verifies:
  1. Local cache discovery: checks EMFF_DATA_CACHE, optional --data-cache, and
     bounded directory scans for raw SDR archive files (.mat, .iq, QPSKlink.mat,
     source_QPSK.dat, file_1.dat, file_2.dat, ofdm_valset_4_8_sdr.pth). Emits
     ONLY anonymized logical location labels (zero host paths/usernames/emails).
  2. Read-only SHA-256 verification of sibling SHA256SUMS manifests in
     research/stage21_realrf_archive/ and research/stage21_realrf_v2/.
  3. Deep forensic audit of EVERY section and metric in
     research/stage21_realrf_archive/results/stage21_o_results.json:
       - 30/30 manifest entries vs research/stage9a/inputs.json & 9/9 anchors
         (incl. exact 4,019,724,575-byte sum vs archive README typo check);
       - exact r == r_mag (0/1,033,595 CTTC SER>=0.05; +3/1,126,163 CTTC FER;
         all 9 folds and 3 frequencies; -3/966,959 Pluto SER>=0.05; +4/762,671
         Pluto FER);
       - Pluto dd_evm Brier reduction (-20.7056%, i.e. r +26.1124% higher);
       - Pluto WILSON_REPLAY FER tradeoff (+3.0226 pp vs RANDOM_WOR_1024;
         SER -1.5024 pp; y05 +3.3637 pp) & 10/102 batch truncation (92 omitted);
       - r_phi fixed-SEC83 bin-0 ECE trap (f433_snr0 ECE=0.8273, pooled=0.2386,
         b4_r_phi=0.0246);
       - direct source-line audit of lv5_identifiability_and_frechet.py verifying
         L1014 3-loop pre-seal (+4.7712 dB) vs L1018 1-loop and L996 RAM negate,
         plus f433_snr0_coherent_d0p00 (+4.4782 pp) and all 5 reversal rows;
       - CTTC M2 ledger, matched_k 66.67% saturation, 2-level anti-shortcut
         (incl. Pluto L2 failure & missing phase-pure row), digital C4 twins,
         R22/R26 Frechet/BH certificates, R27 2w/3w/common-fault/weak-signal
         MODEL_UNKNOWN, and R26 real-USRP Frechet bounds.
  4. Exact numeric cross-audit against research/stage21_realrf_v2/pb_v2_replay.py
     (build_honest_disclosures() and all 6 fix contracts).
  5. Execution mode:
       - If verified raw IQ archives ARE present locally: executes real PB-v2
         replay (loop_matched_preseal=True, Pluto L2 ablation, 102/102 batches +
         1,024 WOR, adaptive 8-quantile ECE, nested 5-fold VoI) and writes
         live_pb_v2_receipt.json.
       - If raw IQ archives are NOT on this host: writes an honest
         CACHE_ABSENT_ARCHIVE_FORENSICS_ONLY manifest
         (cache_absent_archive_forensics_manifest.json) detailing all 30 exact
         required filenames, byte sizes, SHA-256 digests, and PB-v2 synthetic
         parity verification (ZERO fabricated RF data!).
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import inspect
import json
import math
import os
import platform
import re
import string
import sys
import time
from pathlib import Path
from typing import Any

import numpy as np

# Ensure sibling read-only research packages are importable in every invocation mode
_PKG_DIR = Path(__file__).resolve().parent
_RESEARCH_DIR = _PKG_DIR.parent
_REPO_ROOT_DEFAULT = _RESEARCH_DIR.parent
if str(_RESEARCH_DIR) not in sys.path:
    sys.path.insert(0, str(_RESEARCH_DIR))

from stage21_realrf_archive import archive_intake as _intake  # noqa: E402
from stage21_realrf_v2 import lv5_ang_v1_spec as _lv5ang  # noqa: E402
from stage21_realrf_v2 import pb_v2_replay as _pbv2  # noqa: E402

if __package__ in (None, ""):
    from stage21_realrf_live_audit import (  # noqa: E402
        CACHE_ABSENT_STATUS,
        EVAL_MODE,
        FRESH_BENCH_STATUS,
        FRESH_SHIELDED_OTA_8_4_8_PENDING,
        LEGACY_SPEC_ID,
        LIVE_REPLAY_STATUS,
        PB_V2_SPEC_ID,
        PROVENANCE,
        SPEC_ID,
        STAGE21_GATE_STATUS,
        ZERO_FABRICATED_JOULES,
        ZERO_FABRICATED_RF_DATA,
    )
else:
    from . import (  # noqa: E402
        CACHE_ABSENT_STATUS,
        EVAL_MODE,
        FRESH_BENCH_STATUS,
        FRESH_SHIELDED_OTA_8_4_8_PENDING,
        LEGACY_SPEC_ID,
        LIVE_REPLAY_STATUS,
        PB_V2_SPEC_ID,
        PROVENANCE,
        SPEC_ID,
        STAGE21_GATE_STATUS,
        ZERO_FABRICATED_JOULES,
        ZERO_FABRICATED_RF_DATA,
    )

SDR_TARGET_FILENAMES: frozenset[str] = frozenset({
    "qpsklink.mat",
    "source_qpsk.dat",
    "ofdm_valset_4_8_sdr.pth",
    "file_1.dat",
    "file_2.dat",
})
SDR_TARGET_EXTS: frozenset[str] = frozenset({".mat", ".iq"})
SCAN_SKIP_DIRS: frozenset[str] = frozenset({
    ".git",
    ".venv",
    "node_modules",
    "__pycache__",
    ".cache",
})
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")

HYGIENE_PATTERNS: dict[str, re.Pattern[str]] = {
    "drive path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
    "private directory": re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp)/"),
    "network share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
    "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
    "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
    "chat archive": re.compile(r"<(?:USER_REQUEST|conversation_history)>"),
}


# ---------------------------------------------------------------------------
# Generic Helpers: Finite Validation, Checksums, Hygiene, Pure-LF Writes
# ---------------------------------------------------------------------------

def assert_all_finite(obj: Any, ctx: str = "root") -> None:
    """Raise ValueError if any nested float is NaN or infinite."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_all_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_all_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj!r}")


def _close(a: float, b: float, tol: float = 1e-12) -> bool:
    return math.isfinite(a) and math.isfinite(b) and abs(a - b) <= tol


def _make_check(name: str, passed: bool, detail: Any = None) -> dict[str, Any]:
    out: dict[str, Any] = {"name": name, "passed": bool(passed)}
    if detail is not None:
        out["detail"] = detail
    return out


def write_json_pure_lf(path: Path, payload: dict[str, Any]) -> int:
    """Serialize strictly finite UTF-8 (no BOM) pure-LF JSON."""
    clean = _intake.sanitize_finite(payload)
    assert_all_finite(clean)
    raw = (json.dumps(clean, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")
    if b"\r\n" in raw or raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError("Generated JSON violated pure-LF / no-BOM invariant")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    return len(raw)


def scan_text_hygiene(text: str, *, local_user: str | None = None) -> list[str]:
    """Return list of hygiene violations (empty list means clean)."""
    issues: list[str] = []
    norm = text.replace("\\", "/")
    for label, pat in HYGIENE_PATTERNS.items():
        if pat.search(norm):
            issues.append(label)
    user = os.environ.get("USERNAME", "") if local_user is None else local_user
    if len(user) >= 4 or (user and not user.isascii()):
        if re.search(r"(?<!\w)" + re.escape(user) + r"(?!\w)", text, re.I):
            issues.append("local user identifier")
    return issues


# ---------------------------------------------------------------------------
# 1. Read-Only Local SDR Cache Discovery (Zero Host Paths Emitted)
# ---------------------------------------------------------------------------

def _scan_dir_for_sdr_files(root: Path, *, max_depth: int = 3) -> dict[str, Any]:
    """Bounded read-only os.scandir sweep returning counts/extensions only (no host paths)."""
    if not root.is_dir():
        return {"exists": False, "max_depth": int(max_depth), "match_count": 0, "matches": []}
    matches: list[dict[str, Any]] = []
    truncated = False
    stack: list[tuple[Path, int]] = [(root, 0)]
    while stack:
        cur, depth = stack.pop()
        try:
            with os.scandir(cur) as it:
                for entry in it:
                    name_l = entry.name.lower()
                    try:
                        if entry.is_dir(follow_symlinks=False):
                            if depth < max_depth and name_l not in SCAN_SKIP_DIRS:
                                stack.append((Path(entry.path), depth + 1))
                        elif entry.is_file(follow_symlinks=False):
                            ext = Path(name_l).suffix
                            if name_l in SDR_TARGET_FILENAMES or ext in SDR_TARGET_EXTS:
                                st = entry.stat(follow_symlinks=False)
                                matches.append({
                                    "basename": entry.name,
                                    "ext": ext,
                                    "bytes": int(st.st_size),
                                    "depth": int(depth),
                                })
                                if len(matches) >= 64:
                                    truncated = True
                                    break
                    except OSError:
                        continue
            if truncated:
                break
        except OSError:
            continue
    return {
        "exists": True,
        "max_depth": int(max_depth),
        "match_count": len(matches),
        "truncated": truncated,
        "matches": sorted(matches, key=lambda m: (m["basename"].lower(), m["bytes"])),
    }


def _build_default_logical_scan_roots(repo_root: Path) -> list[tuple[str, Path, int]]:
    """Construct anonymized logical scan roots without hardcoding host paths."""
    roots: list[tuple[str, Path, int]] = [
        ("repo_root", repo_root, 4),
        ("repo_data_cache", repo_root / "data_cache", 4),
        ("repo_research_data_cache", repo_root / "research" / "data_cache", 4),
        ("sibling_scratch", repo_root.parent, 3),
    ]
    home = Path.home()
    for sub in ("Downloads", "Documents"):
        roots.append((f"user_{sub.lower()}", home / sub, 3))
    for cache_sub in ("data_cache", "emff_data_cache", "sdr_cache", "rf_cache"):
        roots.append((f"home_{cache_sub}", home / cache_sub, 3))
    # Discover mounted filesystem roots portably without literal drive strings
    if os.name == "nt":
        for ch in string.ascii_uppercase:
            anchor = Path(f"{ch}:{os.sep}")
            try:
                if anchor.is_dir():
                    for idx, cache_sub in enumerate(("data_cache", "emff_data_cache", "sdr_cache", "rf_cache")):
                        roots.append((f"fs_root_{idx}_{cache_sub}", anchor / cache_sub, 3))
            except OSError:
                continue
    return roots


def discover_local_sdr_cache(
    *,
    data_cache: Path | str | None = None,
    stage9a_dir: Path | str | None = None,
    repo_root: Path | str | None = None,
    extra_scan_roots: list[tuple[str, Path | str, int]] | None = None,
    skip_default_host_scans: bool = False,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Discover local EMFF_DATA_CACHE and raw SDR .mat/.iq files without leaking host paths.

    Returns (anonymized_report, internal_resolved_handles).
    """
    rr = Path(repo_root).resolve() if repo_root is not None else _REPO_ROOT_DEFAULT
    det = _pbv2.detect_real_rf_archive(data_cache=data_cache, stage9a_dir=stage9a_dir, repo_root=rr)

    scan_plan: list[tuple[str, Path, int]] = []
    if extra_scan_roots is not None:
        for label, p, depth in extra_scan_roots:
            scan_plan.append((str(label), Path(p), int(depth)))
    if not skip_default_host_scans:
        scan_plan.extend(_build_default_logical_scan_roots(rr))
    if data_cache is not None:
        scan_plan.insert(0, ("explicit_data_cache_arg", Path(data_cache), 4))

    scan_summaries: list[dict[str, Any]] = []
    total_raw_hits = 0
    for label, path_obj, depth in scan_plan:
        res = _scan_dir_for_sdr_files(path_obj, max_depth=depth)
        total_raw_hits += int(res["match_count"])
        scan_summaries.append({"logical_root": label, **res})

    env_cache_set = bool(os.environ.get("EMFF_DATA_CACHE", "").strip())
    env_s9a_set = bool(os.environ.get("EMFF_STAGE9A_DIR", "").strip())
    env_repo_set = bool(os.environ.get("EMFF_REPO_ROOT", "").strip())

    report = {
        "env_flags": {
            "EMFF_DATA_CACHE_set": env_cache_set,
            "EMFF_STAGE9A_DIR_set": env_s9a_set,
            "EMFF_REPO_ROOT_set": env_repo_set,
        },
        "pb_v2_detect_real_rf_archive": {
            "real_archive_available": bool(det["real_archive_available"]),
            "data_cache_found": bool(det["data_cache_found"]),
            "stage9a_manifests_found": bool(det["stage9a_manifests_found"]),
            "env_emff_data_cache_set": bool(det["env_emff_data_cache_set"]),
        },
        "target_filenames": sorted(SDR_TARGET_FILENAMES),
        "target_extensions": sorted(SDR_TARGET_EXTS),
        "n_logical_roots_scanned": len(scan_summaries),
        "total_raw_sdr_hits": int(total_raw_hits),
        "raw_sdr_files_present_locally": bool(det["data_cache_found"] or total_raw_hits > 0),
        "full_30file_archive_ready": bool(det["real_archive_available"]),
        "logical_root_scans": scan_summaries,
        "privacy_note": "Host paths, drive letters, and usernames are intentionally omitted.",
    }
    return report, det


# ---------------------------------------------------------------------------
# 2. Read-Only SHA-256 Verification of Sibling Package Manifests
# ---------------------------------------------------------------------------

def _sha256_lf_normalized_hex(path: Path) -> tuple[str, str, bool]:
    """Return (raw_sha256, lf_normalized_sha256, has_crlf) read-only."""
    raw = path.read_bytes()
    has_crlf = b"\r\n" in raw
    raw_hex = hashlib.sha256(raw).hexdigest()
    lf_hex = hashlib.sha256(raw.replace(b"\r\n", b"\n")).hexdigest() if has_crlf else raw_hex
    return raw_hex, lf_hex, has_crlf


def verify_package_sha256sums(
    pkg_dir: Path,
    label: str,
    *,
    require_raw_lf: bool = False,
) -> dict[str, Any]:
    """Verify every line in <pkg_dir>/SHA256SUMS read-only (POSIX-sorted).

    When require_raw_lf=False (used for read-only sibling packages checked out under
    root .gitattributes `* text=auto eol=crlf`), verifies LF-normalized SHA-256 digests
    matching the Git index blobs (`i/lf`) and honestly records working-tree EOL state.
    When require_raw_lf=True (used for this package), enforces exact raw pure-LF bytes.
    """
    sums_path = pkg_dir / "SHA256SUMS"
    if not sums_path.is_file():
        return {
            "package": label,
            "manifest_present": False,
            "all_verified": False,
            "verified_count": 0,
            "mismatches": ["SHA256SUMS missing"],
        }
    raw = sums_path.read_bytes()
    no_bom = not raw.startswith(b"\xef\xbb\xbf")
    pure_lf_raw = (b"\r\n" not in raw) and no_bom
    lines = [ln for ln in raw.decode("utf-8").splitlines() if ln.strip()]
    entries: list[tuple[str, str]] = []
    mismatches: list[dict[str, Any]] = []
    raw_match_count = 0
    lf_match_count = 0
    crlf_file_count = 0
    for ln in lines:
        parts = ln.split("  ", 1)
        if len(parts) != 2 or not HEX64_RE.match(parts[0]):
            mismatches.append({"entry": ln, "reason": "malformed_line"})
            continue
        exp_hex, rel = parts
        entries.append((exp_hex, rel))
        target = pkg_dir / Path(rel)
        if not target.is_file():
            mismatches.append({"relative_path": rel, "reason": "missing_file"})
            continue
        raw_hex, lf_hex, has_crlf = _sha256_lf_normalized_hex(target)
        if has_crlf:
            crlf_file_count += 1
        if raw_hex == exp_hex:
            raw_match_count += 1
        if lf_hex == exp_hex:
            lf_match_count += 1
        if require_raw_lf:
            if has_crlf or raw_hex != exp_hex:
                mismatches.append({
                    "relative_path": rel,
                    "reason": "raw_sha256_or_crlf_mismatch",
                    "expected": exp_hex,
                    "actual_raw": raw_hex,
                    "has_crlf": has_crlf,
                })
        else:
            if lf_hex != exp_hex:
                mismatches.append({
                    "relative_path": rel,
                    "reason": "lf_sha256_mismatch",
                    "expected": exp_hex,
                    "actual_lf": lf_hex,
                })
    rels = [rel for _, rel in entries]
    posix_sorted = rels == sorted(rels)
    eol_ok = pure_lf_raw if require_raw_lf else no_bom
    all_digests_ok = bool(eol_ok and len(entries) > 0 and len(mismatches) == 0)
    return {
        "package": label,
        "manifest_present": True,
        "require_raw_lf": bool(require_raw_lf),
        "no_bom": no_bom,
        "pure_lf_raw": pure_lf_raw,
        "checkout_crlf_file_count": crlf_file_count,
        "posix_sorted": posix_sorted,
        "expected_count": len(entries),
        "raw_match_count": raw_match_count,
        "lf_normalized_match_count": lf_match_count,
        "verified_count": len(entries) - len(mismatches),
        "mismatches": mismatches,
        "all_digests_verified": all_digests_ok,
        "all_verified": bool(all_digests_ok and posix_sorted),
    }


# ---------------------------------------------------------------------------
# 3. Required 30-File Corpus Manifest (Exact Filenames, Bytes, SHA-256)
# ---------------------------------------------------------------------------

def build_required_files_manifest(
    inputs_data: dict[str, Any],
    anchors_data: list[dict[str, Any]],
) -> dict[str, Any]:
    """Build exact 30-file manifest required to run live PB-v2 replay on real SDR data."""
    anchor_by_cid = {str(a["capture_id"]): a for a in anchors_data}
    rows: list[dict[str, Any]] = []
    total_bytes = 0
    counts_by_role: dict[str, int] = {}

    for entry in sorted(inputs_data["files"], key=lambda e: str(e["name"])):
        rel = str(entry["name"])
        n_bytes = int(entry["bytes"])
        sha = str(entry["sha256"])
        total_bytes += n_bytes

        bit_alignment: int | None = None
        if rel == "pluto/QPSKlink.mat":
            role = "pluto_qpsk_mat"
            source_ref = str(inputs_data["sources"]["pluto"])
        elif rel == "cttc/work/sources/source_QPSK.dat":
            role = "cttc_source_bits"
            source_ref = str(inputs_data["sources"]["cttc"])
        elif rel.startswith("ofdm/"):
            role = "ofdm_excluded_from_qpsk"
            source_ref = str(inputs_data["sources"]["ofdm"])
        elif rel.endswith("/file_1.dat"):
            role = "cttc_iq_file1_pre_rrc"
            source_ref = str(inputs_data["sources"]["cttc"])
        elif rel.endswith("/file_2.dat"):
            role = "cttc_iq_file2_post_rrc"
            source_ref = str(inputs_data["sources"]["cttc"])
            cid = rel.split("/")[3]
            if cid in anchor_by_cid:
                bit_alignment = int(anchor_by_cid[cid]["bit_alignment"])
        elif rel.endswith("/config.txt"):
            role = "cttc_capture_config"
            source_ref = str(inputs_data["sources"]["cttc"])
        else:
            role = "other"
            source_ref = "unknown"

        counts_by_role[role] = counts_by_role.get(role, 0) + 1
        row: dict[str, Any] = {
            "relative_path": rel,
            "bytes": n_bytes,
            "sha256": sha,
            "role": role,
            "source_ref": source_ref,
        }
        if bit_alignment is not None:
            row["bit_alignment"] = bit_alignment
        rows.append(row)

    return {
        "manifest_ref": "research/stage9a/inputs.json",
        "anchors_ref": "research/stage9a/routing_anchors.json",
        "sources": dict(inputs_data["sources"]),
        "total_required_files": len(rows),
        "total_required_bytes": int(total_bytes),
        "counts_by_role": dict(sorted(counts_by_role.items())),
        "expected_complex_entries": {
            "pluto_complex128_entries": _intake.PLUTO_EXPECTED_COMPLEX_ENTRIES,
            "cttc_file1_complex64_entries": _intake.CTTC_EXPECTED_FILE2_ENTRIES,
            "cttc_file2_complex64_entries": _intake.CTTC_EXPECTED_FILE2_ENTRIES,
            "cttc_total_complex64_entries": _intake.CTTC_EXPECTED_TOTAL_COMPLEX_ENTRIES,
            "combined_total_complex_entries": _intake.TOTAL_EXPECTED_COMPLEX_ENTRIES,
        },
        "files": rows,
    }


# ---------------------------------------------------------------------------
# 4. Line-Level Source Audit of Stage 21-O L1014 (3-loop) & L996 (RAM Flip)
# ---------------------------------------------------------------------------

def audit_lv5_source_confounds(lv5_source_text: str) -> dict[str, Any]:
    """Forensically inspect lv5_identifiability_and_frechet.py for L996, L1014, L1018."""
    lines = lv5_source_text.splitlines()
    # Parse AST to ensure file is syntactically valid read-only Python
    ast.parse(lv5_source_text)

    def _find_line(needle: str) -> list[int]:
        return [i + 1 for i, ln in enumerate(lines) if needle in ln]

    l996_hits = _find_line("y_new = -y_new")
    l1014_hits = _find_line("ch.seal(_qpsk_hard_2bit(np.mean(aligned_old, axis=0)))")
    l1018_hits = _find_line("c0_late = _qpsk_hard_2bit(aligned_old[1])")
    # Also confirm 3 loops are appended in the reversal section
    l_rxs_hits = _find_line("for r_lp in pkt[\"rxs\"]:")

    return {
        "source_ref": "research/stage21_realrf_archive/lv5_identifiability_and_frechet.py",
        "ram_flip_y_new_neg_lines": l996_hits,
        "early_3loop_mean_preseal_lines": l1014_hits,
        "late_1loop_read_lines": l1018_hits,
        "early_loop_iter_lines": l_rxs_hits,
        "l996_confirmed": 996 in l996_hits,
        "l1014_confirmed": 1014 in l1014_hits,
        "l1018_confirmed": 1018 in l1018_hits,
        "legacy_early_loops": 3,
        "legacy_late_loops": 1,
        "legacy_snr_advantage_db": float(10.0 * math.log10(3.0)),
        "all_source_confounds_confirmed": bool(996 in l996_hits and 1014 in l1014_hits and 1018 in l1018_hits),
    }


# ---------------------------------------------------------------------------
# 5. Deep Forensic Audit of stage21_o_results.json + Cross-Audit vs pb_v2_replay
# ---------------------------------------------------------------------------

def _summarize_checks(checks: list[dict[str, Any]]) -> dict[str, Any]:
    n_pass = sum(1 for c in checks if c["passed"])
    failed = [c for c in checks if not c["passed"]]
    return {
        "n_checks": len(checks),
        "n_passed": n_pass,
        "n_failed": len(failed),
        "all_passed": len(failed) == 0,
        "failed_names": [c["name"] for c in failed],
        "checks": checks,
    }


def audit_stage21_o_results_forensics(
    arch_data: dict[str, Any],
    inputs_data: dict[str, Any],
    anchors_data: list[dict[str, Any]],
    lv5_source_text: str,
    archive_readme_text: str,
) -> dict[str, Any]:
    """Deeply audit EVERY section and metric of stage21_o_results.json vs pb_v2_replay.py."""
    checks: list[dict[str, Any]] = []

    # --- A. Top-level provenance & gate constants ---
    checks.append(_make_check(
        "top_level_provenance_flags",
        arch_data["spec_id"] == LEGACY_SPEC_ID
        and arch_data["PROVENANCE"] == PROVENANCE
        and arch_data["EVAL_MODE"] == "ARCHIVE_REPLAY"
        and arch_data["FRESH_BENCH_STATUS"] == FRESH_BENCH_STATUS
        and arch_data["STAGE21_GATE_STATUS"] == STAGE21_GATE_STATUS
        and arch_data["ZERO_FABRICATED_JOULES"] is True,
    ))

    # --- B. Part 1: 30/30 manifest & anchors & README byte-count check ---
    p1 = arch_data["part1_archive_intake_sec7"]
    mc = p1["manifest_sha256_verification"]
    fx = p1["fixture_checks"]
    arch_files_map = {str(e["relative_path"]): e for e in mc["files"]}
    inputs_files_map = {str(e["name"]): e for e in inputs_data["files"]}
    manifest_exact_30 = (
        len(arch_files_map) == 30
        and set(arch_files_map.keys()) == set(inputs_files_map.keys())
        and all(
            int(arch_files_map[k]["bytes"]) == int(inputs_files_map[k]["bytes"])
            and str(arch_files_map[k]["sha256"]) == str(inputs_files_map[k]["sha256"])
            and bool(arch_files_map[k]["sha256_verified"]) is True
            and bool(arch_files_map[k]["manifest_match"]) is True
            for k in inputs_files_map
        )
    )
    checks.append(_make_check("part1_manifest_30of30_exact_match", manifest_exact_30, {"n_files": len(arch_files_map)}))

    inputs_sum_bytes = sum(int(e["bytes"]) for e in inputs_data["files"])
    json_sum_bytes = int(mc["total_verified_bytes"])
    checks.append(_make_check(
        "part1_total_verified_bytes_exact",
        inputs_sum_bytes == json_sum_bytes == 4_019_724_575,
        {"inputs_sum_bytes": inputs_sum_bytes, "json_total_verified_bytes": json_sum_bytes},
    ))
    readme_mentions_4019724800 = "4,019,724,800" in archive_readme_text
    readme_byte_typo_delta = 4_019_724_800 - inputs_sum_bytes if readme_mentions_4019724800 else 0

    anchors_match = (
        len(anchors_data) == 9
        and all(
            str(a["sha256"]) == str(inputs_files_map[f"cttc/work/data/{a['capture_id']}/file_2.dat"]["sha256"])
            for a in anchors_data
        )
    )
    checks.append(_make_check("part1_routing_anchors_9of9_sha256_match", anchors_match))

    ec = fx["exact_complex_entry_counts"]
    counts_ok = (
        int(ec["pluto_complex128_entries"]) == 53_645_760
        and int(ec["cttc_file1_complex64_entries"]) == 198_017_172
        and int(ec["cttc_file2_complex64_entries"]) == 198_017_172
        and int(ec["cttc_total_complex64_entries"]) == 396_034_344
        and int(ec["combined_total_complex_entries"]) == 449_680_104
    )
    checks.append(_make_check("part1_complex_entry_counts_exact", counts_ok))
    checks.append(_make_check(
        "part1_fixtures_and_zero_ofdm_contamination",
        bool(fx["all_passed"])
        and bool(fx["zero_ofdm_contamination"])
        and mc["ofdm_manifest_entries_excluded_from_qpsk"] == ["ofdm/ofdm_valset_4_8_sdr.pth"]
        and fx["pluto_archive_fixture"]["barker26_tx_max_err"] == 0.0
        and fx["pluto_archive_fixture"]["fixture_16col_max_payload_ser"] == 0.0
        and all(bool(r["fixture_ok"]) for r in fx["cttc_archive_fixtures"]),
    ))

    odd_cids = sorted(str(r["capture_id"]) for r in fx["cttc_archive_fixtures"] if bool(r["is_odd_alignment"]))
    checks.append(_make_check(
        "part1_cttc_odd_alignment_captures",
        odd_cids == ["f433_snr0_QPSK", "f433_snr20_QPSK"],
        {"odd_alignment_captures": odd_cids},
    ))

    # --- C. Part 2a: O-reproduction M2 Ledger ---
    p2 = arch_data["part2_o_tables_and_antishortcut_sec7_sec82"]
    o_rep = p2["o_reproduction_m2_ledger"]
    cm2 = o_rep["cttc_m2_replay"]
    m2_led = cm2["nominal_20pct_m2_replay_ledger"]
    checks.append(_make_check(
        "part2a_m2_reproduction_consistency",
        cm2["n_train_packets"] == 1458
        and cm2["n_test_packets"] == 1458
        and _close(m2_led["actual_trigger_rate"], m2_led["actual_k_triggered"] / 1458.0)
        and m2_led["actual_k_triggered"] == 294
        and m2_led["m2_random_nominal_k"] == 292
        and o_rep["pluto_m2_natural_unmodified"]["observed_ser"] == 0.0
        and o_rep["pluto_m2_natural_unmodified"]["fer_discrimination_auroc"] == "NA",
    ))

    # --- D. Part 2b: CTTC 9-Fold Cyclic LOCO Forensic Audit ---
    cttc = p2["o_corrected_sec7"]["cttc_x310_9fold_cyclic_loco"]
    cttc_geom = cttc["protocol_geometry"]
    cttc_ord = cttc_geom["ordered_captures_0_to_8"]
    cttc_folds = cttc["per_fold_9capture_loco"]
    cttc_pooled = cttc["pooled_and_per_freq_metrics"]
    sec82_cttc = p2["two_level_anti_shortcut_audit_sec82"]["cttc_x310"]

    cyclic_ok = len(cttc_folds) == 9 and all(
        int(f["fold_index"]) == i
        and str(f["test_capture_id"]) == cttc_ord[i]
        and str(f["calib_capture_id"]) == cttc_ord[(i + 1) % 9]
        and len(f["fit_capture_ids"]) == 7
        and str(f["test_capture_id"]) not in f["fit_capture_ids"]
        and str(f["calib_capture_id"]) not in f["fit_capture_ids"]
        and int(f["n_fit"]) == 2744
        and int(f["n_calib"]) == 196
        and int(f["n_test"]) == 236
        for i, f in enumerate(cttc_folds)
    )
    checks.append(_make_check("part2b_cttc_9fold_cyclic_loco_schedule", cyclic_ok))

    # Exact discordant pair counts on CTTC
    cttc_ser05_n_pos = int(sec82_cttc["ser_ge_0p05"]["level1_fixed_window_operator_entry"]["zero_phase_dd_unit"]["n_pos"])
    cttc_ser05_n_neg = int(sec82_cttc["ser_ge_0p05"]["level1_fixed_window_operator_entry"]["zero_phase_dd_unit"]["n_neg"])
    cttc_ser05_pairs = cttc_ser05_n_pos * cttc_ser05_n_neg
    cttc_fer_n_pos = int(sec82_cttc["fer"]["level1_fixed_window_operator_entry"]["zero_phase_dd_unit"]["n_pos"])
    cttc_fer_n_neg = int(sec82_cttc["fer"]["level1_fixed_window_operator_entry"]["zero_phase_dd_unit"]["n_neg"])
    cttc_fer_pairs = cttc_fer_n_pos * cttc_fer_n_neg

    cttc_r = cttc_pooled["r"]
    cttc_rmag = cttc_pooled["r_mag"]
    cttc_ser05_diff = float(cttc_r["overall_auroc_ser_ge_0p05"]) - float(cttc_rmag["overall_auroc_ser_ge_0p05"])
    cttc_ser05_disc = cttc_ser05_diff * cttc_ser05_pairs
    cttc_fer_diff = float(cttc_r["overall_auroc_fer"]) - float(cttc_rmag["overall_auroc_fer"])
    cttc_fer_disc = cttc_fer_diff * cttc_fer_pairs

    per_freq_eq = all(
        cttc_r["per_frequency_auroc"][fq]["auroc_ser_ge_0p05"] == cttc_rmag["per_frequency_auroc"][fq]["auroc_ser_ge_0p05"]
        and cttc_r["per_frequency_auroc"][fq]["auroc_fer"] == cttc_rmag["per_frequency_auroc"][fq]["auroc_fer"]
        for fq in ("433MHz", "708MHz", "2450MHz")
    )
    per_fold_eq = all(
        f["scores"]["r"] == f["scores"]["r_mag"]
        for f in cttc_folds
    )
    checks.append(_make_check(
        "part2b_cttc_r_equals_r_mag_exact",
        cttc_ser05_pairs == 1_033_595
        and cttc_ser05_diff == 0.0
        and cttc_ser05_disc == 0.0
        and cttc_fer_pairs == 1_126_163
        and abs(cttc_fer_disc - 3.0) < 1e-6
        and cttc_r["overall_ece_10bin_ser_ge_0p05"] == cttc_rmag["overall_ece_10bin_ser_ge_0p05"]
        and cttc_r["overall_brier_ser_ge_0p05"] == cttc_rmag["overall_brier_ser_ge_0p05"]
        and per_freq_eq
        and per_fold_eq,
        {
            "ser05_pairs": cttc_ser05_pairs,
            "ser05_discordant": cttc_ser05_disc,
            "ser05_auroc_diff": cttc_ser05_diff,
            "fer_pairs": cttc_fer_pairs,
            "fer_discordant_approx": cttc_fer_disc,
            "fer_auroc_diff": cttc_fer_diff,
            "ece_equal": float(cttc_r["overall_ece_10bin_ser_ge_0p05"]),
            "brier_equal": float(cttc_r["overall_brier_ser_ge_0p05"]),
            "all_3_freqs_equal": per_freq_eq,
            "all_9_folds_equal": per_fold_eq,
        },
    ))

    # CTTC r_phi ECE bin-0 trap
    f433_snr0_rphi_ece = float(cttc_folds[0]["scores"]["r_phi"]["ece_10bin_ser_ge_0p05"])
    pooled_rphi_ece = float(cttc_pooled["r_phi"]["overall_ece_10bin_ser_ge_0p05"])
    pooled_b4_rphi_ece = float(cttc_pooled["b4_r_phi"]["overall_ece_10bin_ser_ge_0p05"])
    checks.append(_make_check(
        "part2b_cttc_r_phi_bin0_ece_trap",
        _close(f433_snr0_rphi_ece, 0.8272838011538577, tol=1e-12)
        and _close(pooled_rphi_ece, 0.23861272874519754, tol=1e-12)
        and _close(pooled_b4_rphi_ece, 0.024604940096158136, tol=1e-12)
        and _pbv2.SEC83_R_BIN_EDGES[:2] == (0.0, 0.05),
        {
            "f433_snr0_r_phi_ece": f433_snr0_rphi_ece,
            "pooled_r_phi_ece": pooled_rphi_ece,
            "pooled_b4_r_phi_ece": pooled_b4_rphi_ece,
            "sec83_bin0": list(_pbv2.SEC83_R_BIN_EDGES[:2]),
        },
    ))

    # CTTC coverage & matched_k saturation reconciliation
    mean_fold_cov = sum(float(f["test_effective_coverage_p1"]) for f in cttc_folds) / 9.0
    checks.append(_make_check(
        "part2b_cttc_coverage_and_f708_snr0_fail_closed",
        _close(mean_fold_cov, float(cttc_geom["effective_coverage_p1"]), tol=1e-12)
        and float(cttc_folds[3]["test_effective_coverage_p1"]) == 0.0
        and str(cttc_folds[3]["test_capture_id"]) == "f708_snr0_QPSK",
    ))

    cttc_mk = cttc["matched_k_billing_controls"]
    cttc_lg = cttc_mk["per_group_matched_k_ledger"]
    sum_k = sum(int(g["actual_k_billed"]) for g in cttc_lg)
    sum_n = sum(int(g["n_items"]) for g in cttc_lg)
    rec_no_read_ser = sum(int(g["n_items"]) * float(g["no_read_ser"]) for g in cttc_lg) / sum_n
    rec_wilson_ser = sum(int(g["n_items"]) * float(g["wilson_replay_ser"]) for g in cttc_lg) / sum_n
    rec_fixed_ser = sum(int(g["n_items"]) * float(g["fixed_first_k_ser"]) for g in cttc_lg) / sum_n
    rec_wor_ser = sum(int(g["n_items"]) * float(g["random_wor_1024_ser_mean"]) for g in cttc_lg) / sum_n
    rec_hind_ser = sum(int(g["n_items"]) * float(g["hindsight_true_gain_ser"]) for g in cttc_lg) / sum_n
    n_sat_full = sum(1 for g in cttc_lg if int(g["actual_k_billed"]) == int(g["n_items"]))
    n_sat_zero = sum(1 for g in cttc_lg if int(g["actual_k_billed"]) == 0)
    arms_c = cttc_mk["arms"]
    checks.append(_make_check(
        "part2b_cttc_matched_k_saturation_reconciled",
        sum_n == 2124
        and sum_k == 1416
        and n_sat_full == 6
        and n_sat_zero == 3
        and _close(rec_no_read_ser, float(arms_c["NO_READ"]["ser"]))
        and _close(rec_wilson_ser, float(arms_c["WILSON_REPLAY"]["ser"]))
        and _close(rec_fixed_ser, float(arms_c["FIXED_FIRST_K"]["ser"]))
        and _close(rec_wor_ser, float(arms_c["RANDOM_WOR_1024"]["ser_mean"]))
        and _close(rec_hind_ser, float(arms_c["HINDSIGHT_TRUE_GAIN_UPPER_BOUND"]["ser_upper_bound"]))
        and _close(float(arms_c["WILSON_REPLAY"]["ser"]), float(arms_c["RANDOM_WOR_1024"]["ser_mean"]), tol=1e-12),
        {"k_billed": sum_k, "n_total": sum_n, "n_full_236": n_sat_full, "n_zero_0": n_sat_zero, "trigger_rate": sum_k / sum_n},
    ))

    # --- E. Part 2c: Pluto 850 MHz 20-Col Clustered Forensic Audit ---
    pluto_nat = p2["o_corrected_sec7"]["pluto_850_20col_clustered"]["natural_unmodified_table"]
    pluto_st = p2["o_corrected_sec7"]["pluto_850_20col_clustered"]["calibrated_stress_table"]
    sec82_pl = p2["two_level_anti_shortcut_audit_sec82"]["pluto_850_stress"]

    checks.append(_make_check(
        "part2c_pluto_natural_unmodified",
        pluto_nat["n_fit"] == 4000
        and pluto_nat["n_calib"] == 1000
        and pluto_nat["n_test"] == 2040
        and pluto_nat["test_ser_p1"] == 0.0
        and pluto_nat["test_fer_p1"] == 0.0
        and pluto_nat["test_auroc_ser_ge_0p05"] == "NA"
        and pluto_nat["test_auroc_fer"] == "NA",
    ))

    pl_scores = pluto_st["scores"]
    pl_ser05_n_pos = int(sec82_pl["ser_ge_0p05"]["level1_fixed_window_operator_entry"]["zero_phase_dd_unit"]["n_pos"])
    pl_ser05_n_neg = int(sec82_pl["ser_ge_0p05"]["level1_fixed_window_operator_entry"]["zero_phase_dd_unit"]["n_neg"])
    pl_ser05_pairs = pl_ser05_n_pos * pl_ser05_n_neg
    pl_fer_n_pos = int(sec82_pl["fer"]["level1_fixed_window_operator_entry"]["zero_phase_dd_unit"]["n_pos"])
    pl_fer_n_neg = int(sec82_pl["fer"]["level1_fixed_window_operator_entry"]["zero_phase_dd_unit"]["n_neg"])
    pl_fer_pairs = pl_fer_n_pos * pl_fer_n_neg

    pl_ser05_diff = float(pl_scores["r"]["auroc_ser_ge_0p05"]) - float(pl_scores["r_mag"]["auroc_ser_ge_0p05"])
    pl_ser05_disc = pl_ser05_diff * pl_ser05_pairs
    pl_fer_diff = float(pl_scores["r"]["auroc_fer"]) - float(pl_scores["r_mag"]["auroc_fer"])
    pl_fer_disc = pl_fer_diff * pl_fer_pairs

    checks.append(_make_check(
        "part2c_pluto_r_vs_r_mag_discordant_pairs",
        pl_ser05_pairs == 966_959
        and abs(pl_ser05_disc - (-3.0)) < 1e-6
        and pl_fer_pairs == 762_671
        and abs(pl_fer_disc - 4.0) < 1e-6,
        {
            "ser05_pairs": pl_ser05_pairs,
            "ser05_discordant_approx": pl_ser05_disc,
            "ser05_auroc_diff": pl_ser05_diff,
            "fer_pairs": pl_fer_pairs,
            "fer_discordant_approx": pl_fer_disc,
            "fer_auroc_diff": pl_fer_diff,
        },
    ))

    # Pluto dd_evm Brier tradeoff (-20.705632% exact from archived JSON)
    r_brier = float(pl_scores["r"]["brier_ser_ge_0p05"])
    evm_brier = float(pl_scores["dd_evm"]["brier_ser_ge_0p05"])
    dd_evm_red_pct = (evm_brier - r_brier) / r_brier * 100.0
    r_inc_pct = (r_brier - evm_brier) / evm_brier * 100.0
    checks.append(_make_check(
        "part2c_pluto_dd_evm_brier_tradeoff",
        _close(r_brier, 0.08713489154780546, tol=1e-12)
        and _close(evm_brier, 0.06909306118692911, tol=1e-12)
        and _close(dd_evm_red_pct, -20.705632428517948, tol=1e-12)
        and _close(r_inc_pct, 26.112362154666652, tol=1e-12),
        {
            "r_brier_ser05": r_brier,
            "dd_evm_brier_ser05": evm_brier,
            "dd_evm_brier_reduction_pct": dd_evm_red_pct,
            "r_brier_relative_increase_vs_dd_evm_pct": r_inc_pct,
        },
    ))

    # Pluto WILSON_REPLAY vs RANDOM_WOR_1024 (SER -1.5024 pp, FER +3.0226 pp, y05 +3.3637 pp)
    pl_mk = pluto_st["matched_k_billing_controls"]
    pl_arms = pl_mk["arms"]
    pl_ser_delta_pp = (float(pl_arms["WILSON_REPLAY"]["ser"]) - float(pl_arms["RANDOM_WOR_1024"]["ser_mean"])) * 100.0
    pl_fer_delta_pp = (float(pl_arms["WILSON_REPLAY"]["fer"]) - float(pl_arms["RANDOM_WOR_1024"]["fer_mean"])) * 100.0
    pl_y05_delta_pp = (float(pl_arms["WILSON_REPLAY"]["y_ser_ge_0p05"]) - float(pl_arms["RANDOM_WOR_1024"]["y_ser_ge_0p05_mean"])) * 100.0
    n_sample_batches = len(pl_mk["per_group_matched_k_ledger_sample"])
    n_total_batches = int(pl_mk["per_group_matched_k_ledger_count"])
    wor_draws_present = "wor_draws" in pl_mk
    checks.append(_make_check(
        "part2c_pluto_wilson_fer_tradeoff_and_truncation",
        pl_mk["n_groups"] == 102
        and pl_mk["total_billed_reads_k"] == 474
        and _close(pl_ser_delta_pp, -1.5023834826899506, tol=1e-9)
        and _close(pl_fer_delta_pp, 3.0225566789215666, tol=1e-9)
        and _close(pl_y05_delta_pp, 3.363683363970593, tol=1e-9)
        and n_total_batches == 102
        and n_sample_batches == 10
        and not wor_draws_present,
        {
            "ser_delta_pp": pl_ser_delta_pp,
            "fer_delta_pp": pl_fer_delta_pp,
            "y05_delta_pp": pl_y05_delta_pp,
            "serialized_batches": n_sample_batches,
            "omitted_batches": n_total_batches - n_sample_batches,
            "wor_draws_serialized": wor_draws_present,
        },
    ))

    # --- F. Part 2d: Two-Level Anti-Shortcut Audit ---
    checks.append(_make_check(
        "part2d_two_level_antishortcut_audit",
        bool(sec82_cttc["ser_ge_0p05"]["level1_fixed_window_operator_entry"]["level1_pass"])
        and not bool(sec82_cttc["ser_ge_0p05"]["level2_raw_iq_full_sec82_receiver"]["level2_pass"])
        and bool(sec82_cttc["ser_ge_0p05"]["level2_diagnostic_phase_pure_receiver"]["diagnostic_phase_pure_pass"])
        and bool(sec82_cttc["fer"]["level1_fixed_window_operator_entry"]["level1_pass"])
        and not bool(sec82_cttc["fer"]["level2_raw_iq_full_sec82_receiver"]["level2_pass"])
        and bool(sec82_cttc["fer"]["level2_diagnostic_phase_pure_receiver"]["diagnostic_phase_pure_pass"])
        and not bool(sec82_pl["ser_ge_0p05"]["level2_raw_iq_full_sec82_receiver"]["level2_pass"])
        and not bool(sec82_pl["ser_ge_0p05"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["covers_0p5"])
        and "level2_diagnostic_phase_pure_receiver" not in sec82_pl["ser_ge_0p05"]
        and not bool(sec82_pl["fer"]["level2_raw_iq_full_sec82_receiver"]["level2_pass"])
        and "level2_diagnostic_phase_pure_receiver" not in sec82_pl["fer"],
        {
            "pluto_l2_ser05_zero_phase_auroc": float(sec82_pl["ser_ge_0p05"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["auroc"]),
            "pluto_l2_fer_zero_phase_auroc": float(sec82_pl["fer"]["level2_raw_iq_full_sec82_receiver"]["zero_phase_dd_unit"]["auroc"]),
            "pluto_phase_pure_missing_in_stage21_o": True,
        },
    ))

    c4 = p2["two_level_anti_shortcut_audit_sec82"]["digital_c4_twins_and_5page_stars"]
    checks.append(_make_check(
        "part2d_digital_c4_twins_and_5page_stars",
        bool(c4["cttc_f2450_snr20_c4_twins_and_stars"]["all_digital_c4_gates_passed"])
        and bool(c4["pluto_copy1_copy2_c4_twins_and_stars"]["all_digital_c4_gates_passed"]),
    ))

    # --- G. Part 3: LV5 Exact R22/R26/R27 & Real-USRP + Source Line Audit ---
    p3 = arch_data["part3_lv5_identifiability_and_frechet_sec91_sec92"]
    r22_ops = p3["sec_9_1_r22_r26_exact"]["r22_operating_points"]
    r22_ok = all(
        _close(abs(float(op["a_early_risk"]) - float(op["b_late_risk"])), float(op["delta"]))
        and _close(float(op["a_early_risk"]) + float(op["b_late_risk"]), float(op["Q_frechet_max"]))
        for op in r22_ops.values()
    )
    checks.append(_make_check("part3_r22_operating_points_identities", r22_ok))

    bh = p3["sec_9_1_r22_r26_exact"]["r26_frechet_and_bh_certificates"]
    checks.append(_make_check(
        "part3_r26_bh_and_frechet_certificates",
        bh["alpha_0p025"]["d_0p15"]["contract_N"] == 2703
        and bh["alpha_0p025"]["d_0p50"]["contract_N"] == 8689
        and bh["alpha_1_over_600"]["d_0p15"]["contract_N"] == 3630
        and bh["alpha_1_over_600"]["d_0p50"]["contract_N"] == 11746
        and bh["alpha_1_over_600"]["d_0p50"]["min_N_bh_ceil_mstar"] == 11747
        and bh["alpha_1_over_600"]["d_0p50"]["bh_cert_at_contract_N_ceil"]["certified_sufficient"] is False,
        {"note_alpha_1_600_d0p50_ceil_margin": float(bh["alpha_1_over_600"]["d_0p50"]["bh_cert_at_contract_N_ceil"]["margin"])},
    ))

    s92 = p3["sec_9_2_r27_and_falsification_exact"]
    checks.append(_make_check(
        "part3_r27_exact_counterexample_and_common_fault",
        s92["two_witness_nonidentifiability"]["common_2w_law_1600_num"] == [307, 333, 333, 627]
        and float(s92["two_witness_nonidentifiability"]["max_2w_law_diff"]) < 1e-15
        and bool(s92["f_w1_w2_postprocessing_invariance"]["strictly_invariant"])
        and bool(s92["wilson_loop_algebraic_witnesses"]["non_collinear_equals_1_plus_1i"])
        and bool(s92["common_fault_3copy_falsification"]["rejected_despite_100pct_agreement"]),
    ))

    ru = p3["real_usrp_x310_lv5_verification"]
    w_h = ru["r27_real_usrp_matched_2w_vs_3w"]["world_H_d50"]["inversion"]
    wk = ru["r27_real_usrp_weak_signal_matched_snr_honest_check"]["verdict"]
    fr_pc = ru["r26_real_usrp_paired_error_frechet_audit"]["per_capture"]
    rev_rows = ru["r22_real_usrp_within_coherence_early_late_reversal"]
    rev_ok = len(rev_rows) == 5 and all(
        int(r["sealed_bits_2bit_channel"]) == 35840
        and _close((float(r["late_arm_ser"]) - float(r["early_arm_ser"])) * 100.0, float(r["late_minus_early_pp"]), tol=1e-12)
        for r in rev_rows
    )
    f433_d0_gap_pp = float(rev_rows[0]["late_minus_early_pp"])
    checks.append(_make_check(
        "part3_real_usrp_r27_r26_and_r22_reversal",
        w_h["status"] == "IDENTIFIED"
        and _close(float(w_h["d_hat"]), 0.6386186632792258, tol=1e-12)
        and _close(float(w_h["B_third_moment"]), -0.0025944456018518513, tol=1e-12)
        and wk["status"] == "MODEL_UNKNOWN"
        and bool(wk["rejected"])
        and _close(float(wk["c13"]), -0.004898500000000012, tol=1e-12)
        and _close(float(wk["B_third_moment"]), 0.0018029124999999974, tol=1e-12)
        and _close(float(wk["agreement_3way"]), 0.2765, tol=1e-12)
        and len(fr_pc) == 9
        and all(bool(r["frechet_bounds_satisfied"]) for r in fr_pc)
        and rev_ok
        and _close(f433_d0_gap_pp, 4.478236607142856, tol=1e-12),
        {
            "world_H_d_hat": float(w_h["d_hat"]),
            "world_H_B": float(w_h["B_third_moment"]),
            "weak_signal_status": wk["status"],
            "f433_snr0_d0_late_minus_early_pp": f433_d0_gap_pp,
            "frechet_caps_satisfied": "9/9",
        },
    ))

    # --- H. Source-line confound audit of lv5_identifiability_and_frechet.py ---
    src_audit = audit_lv5_source_confounds(lv5_source_text)
    checks.append(_make_check(
        "source_audit_l996_l1014_l1018_confirmed",
        bool(src_audit["all_source_confounds_confirmed"]),
        src_audit,
    ))

    # --- I. Cross-Audit vs pb_v2_replay.build_honest_disclosures() & API contracts ---
    disc = _pbv2.build_honest_disclosures()
    cp0 = disc["cp0_dd_unit_collapse"]
    evm_d = disc["pluto_dd_evm_brier_tradeoff"]
    wr_d = disc["pluto_wilson_replay_fer_tradeoff"]
    phi_d = disc["cttc_r_phi_ece_bin0_trap"]
    l1014_d = disc["stage21_o_defects_fixed_in_pb_v2"]["l1014_3loop_preseal_confound"]
    r27_d = disc["r27_archive_disclosure"]

    dd_evm_red_lit_diff = float(evm_d["dd_evm_brier_reduction_pct"]) - dd_evm_red_pct
    r_inc_lit_diff = float(evm_d["r_brier_relative_increase_vs_dd_evm_pct"]) - r_inc_pct
    cross_ok = (
        cp0["cttc_r_minus_r_mag_ser05"] == cttc_ser05_diff
        and cp0["cttc_discordant_pairs_ser05"] == "0/1033595"
        and cp0["cttc_discordant_pairs_fer"] == "+3/1126163"
        and _close(cp0["cttc_r_ece_eq_r_mag_ece"], float(cttc_r["overall_ece_10bin_ser_ge_0p05"]))
        and _close(cp0["cttc_r_brier_eq_r_mag_brier"], float(cttc_r["overall_brier_ser_ge_0p05"]))
        and _close(cp0["pluto_stress_r_minus_r_mag_ser05"], pl_ser05_diff, tol=1e-12)
        and cp0["pluto_stress_discordant_pairs_ser05"] == "-3/966959"
        and _close(evm_d["r_brier_ser05"], r_brier)
        and _close(evm_d["dd_evm_brier_ser05"], evm_brier)
        and abs(dd_evm_red_lit_diff) <= 1e-5
        and abs(r_inc_lit_diff) <= 1e-5
        and _close(wr_d["wilson_replay_ser"], float(pl_arms["WILSON_REPLAY"]["ser"]))
        and _close(wr_d["random_wor_1024_ser_mean"], float(pl_arms["RANDOM_WOR_1024"]["ser_mean"]))
        and _close(wr_d["ser_delta_pp"], pl_ser_delta_pp)
        and _close(wr_d["wilson_replay_fer"], float(pl_arms["WILSON_REPLAY"]["fer"]))
        and _close(wr_d["random_wor_1024_fer_mean"], float(pl_arms["RANDOM_WOR_1024"]["fer_mean"]))
        and _close(wr_d["fer_delta_pp"], pl_fer_delta_pp)
        and _close(phi_d["f433_snr0_ece_fixed_sec83"], f433_snr0_rphi_ece)
        and _close(phi_d["pooled_r_phi_ece_fixed_sec83"], pooled_rphi_ece)
        and _close(phi_d["pooled_b4_r_phi_ece_fixed_sec83"], pooled_b4_rphi_ece)
        and l1014_d["legacy_early_loops"] == 3
        and l1014_d["legacy_late_loops"] == 1
        and _close(l1014_d["legacy_snr_advantage_db"], 10.0 * math.log10(3.0))
        and _close(l1014_d["legacy_f433_snr0_gap_pp"], f433_d0_gap_pp)
        and _close(r27_d["real_usrp_2v3_world_H_d50"]["d_hat"], float(w_h["d_hat"]))
        and _close(r27_d["real_usrp_2v3_world_H_d50"]["B_third_moment"], float(w_h["B_third_moment"]))
        and r27_d["real_usrp_weak_signal_matched_snr"]["status"] == wk["status"]
        and _close(r27_d["real_usrp_weak_signal_matched_snr"]["c13"], float(wk["c13"]))
        and _close(r27_d["real_usrp_weak_signal_matched_snr"]["B_third_moment"], float(wk["B_third_moment"]))
        and _close(r27_d["real_usrp_weak_signal_matched_snr"]["agreement_3way"], float(wk["agreement_3way"]))
    )
    checks.append(_make_check(
        "pb_v2_honest_disclosures_exact_match_archive_json",
        cross_ok,
        {
            "primary_metrics_exact_tol": 1e-12,
            "derived_pct_literal_tol": 1e-5,
            "pb_v2_dd_evm_reduction_pct_literal_minus_exact": dd_evm_red_lit_diff,
            "pb_v2_r_increase_pct_literal_minus_exact": r_inc_lit_diff,
            "note": "Minor 7th-digit rounding delta recorded read-only; stage21_realrf_v2 left untouched.",
        },
    ))

    # Inspect pb_v2_replay.py API contract signatures for all 6 required fixes
    sig_el = inspect.signature(_pbv2.run_loop_matched_early_late_replay)
    sig_l2 = inspect.signature(_pbv2.run_pluto_l2_ablation)
    sig_mk = inspect.signature(_pbv2.evaluate_full_matched_k_wor_and_wilcoxon)
    sig_voi = inspect.signature(_pbv2.run_nested_5fold_pareto_voi)
    api_ok = (
        sig_el.parameters["loop_matched_preseal"].default is True
        and "configs" in sig_l2.parameters
        and sig_mk.parameters["n_random_draws"].default == 1024
        and sig_mk.parameters["include_raw_wor_draws"].default is True
        and len(_pbv2.ESTIMATOR_NAMES) == 9
        and _pbv2.VOI_W_SER_PREREG == 0.5
        and len(_pbv2.VOI_W_SER_GRID) == 11
        and sig_voi.parameters["n_folds"].default == 5
        and sig_voi.parameters["n_wor_draws"].default == 1024
    )
    checks.append(_make_check("pb_v2_replay_six_fix_api_contracts", api_ok))

    summary = _summarize_checks(checks)
    summary["key_forensic_findings"] = {
        "cttc_r_minus_r_mag_ser05": cttc_ser05_diff,
        "cttc_discordant_ser05": "0/1033595",
        "cttc_discordant_fer": "+3/1126163",
        "pluto_discordant_ser05": "-3/966959",
        "pluto_discordant_fer": "+4/762671",
        "pluto_dd_evm_brier_reduction_pct": dd_evm_red_pct,
        "pluto_r_brier_increase_vs_dd_evm_pct": r_inc_pct,
        "pb_v2_dd_evm_reduction_pct_literal_minus_exact": dd_evm_red_lit_diff,
        "pb_v2_r_increase_pct_literal_minus_exact": r_inc_lit_diff,
        "pluto_wilson_replay_ser_delta_pp": pl_ser_delta_pp,
        "pluto_wilson_replay_fer_delta_pp": pl_fer_delta_pp,
        "pluto_wilson_replay_y05_delta_pp": pl_y05_delta_pp,
        "cttc_f433_snr0_r_phi_ece_fixed_sec83": f433_snr0_rphi_ece,
        "cttc_pooled_r_phi_ece_fixed_sec83": pooled_rphi_ece,
        "cttc_pooled_b4_r_phi_ece_fixed_sec83": pooled_b4_rphi_ece,
        "l1014_legacy_early_snr_advantage_db": float(10.0 * math.log10(3.0)),
        "l1014_f433_snr0_d0_gap_pp": f433_d0_gap_pp,
        "l996_ram_negate_confirmed": bool(src_audit["l996_confirmed"]),
        "pluto_archive_batches_omitted": 92,
        "pluto_archive_wor_draws_serialized": False,
        "pluto_archive_phase_pure_l2_present": False,
        "archive_readme_byte_count_typo_present": readme_mentions_4019724800,
        "archive_readme_byte_count_typo_delta": int(readme_byte_typo_delta),
    }
    return summary


# ---------------------------------------------------------------------------
# 6. PB-v2 Synthetic Parity Verification (When Raw IQ Is Absent)
# ---------------------------------------------------------------------------

def verify_pb_v2_synthetic_parity(
    v2_synth_path: Path,
    *,
    run_live_fast_parity: bool = True,
) -> dict[str, Any]:
    """Validate committed stage21_o_v2_synthetic_audit.json and run live deterministic parity."""
    raw = v2_synth_path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError("stage21_o_v2_synthetic_audit.json contains UTF-8 BOM")
    checkout_eol = "crlf_from_gitattributes" if b"\r\n" in raw else "lf"
    art = json.loads(raw.decode("utf-8"))
    assert_all_finite(art)

    pb = art["pb_v2_replay"]
    fix_a = pb["fix_a_loop_matched_preseal_early_late"]
    fix_b = pb["fix_b_pluto_l2_zero_crossing_ablation"]
    fix_c = pb["fix_c_pluto_full_batch_ledger_wor_wilcoxon"]
    fix_d = pb["fix_d_estimator_binning_2x2_matrix"]
    fix_e = pb["fix_e_nested_5fold_pareto_voi"]
    lv5a = art["lv5_ang_v1_protocol_verification"]

    checks: list[dict[str, Any]] = []
    checks.append(_make_check(
        "v2_artifact_honest_synthetic_stamps",
        art["spec_id"] == PB_V2_SPEC_ID
        and art["REAL_RF_VERIFIED"] is False
        and art["DATA_SOURCE"] == "SYNTHETIC_REPLAY_AUDIT_NO_RAW_SDR_CACHE"
        and art["ZERO_FABRICATED_JOULES"] is True
        and art["FRESH_SHIELDED_OTA_8_4_8_PENDING"] is True
        and pb["REAL_RF_VERIFIED"] is False,
    ))
    checks.append(_make_check(
        "v2_fix_a_loop_matched_1loop_vs_legacy_3loop",
        fix_a["loop_matched_d0p00"]["early_preseal_loops_used"] == 1
        and fix_a["loop_matched_d0p00"]["late_old_loops_used"] == 1
        and _close(float(fix_a["loop_matched_d0p00"]["early_snr_advantage_db"]), 0.0)
        and fix_a["legacy_3loop_confound_d0p00_audit"]["early_preseal_loops_used"] == 3
        and _close(float(fix_a["legacy_3loop_confound_d0p00_audit"]["early_snr_advantage_db"]), 10.0 * math.log10(3.0)),
    ))
    ab = fix_b["ablations"]
    checks.append(_make_check(
        "v2_fix_b_pluto_l2_phase_pure_pass",
        fix_b["n_test_columns"] == 2040
        and fix_b["n_clusters"] == 102
        and ab["literal_sec82_dcT_hdrT_ucfoF_stdBarker"]["config_pass"] is False
        and ab["ablation_dcT_hdrF_ucfoT_stdBarker"]["config_pass"] is False
        and ab["ablation_dcF_hdrF_ucfoT_stdBarker"]["config_pass"] is True
        and ab["ablation_dcF_hdrF_ucfoT_stdBarker"]["zero_phase_ser05"]["auroc"] == 0.5
        and ab["ablation_dcF_hdrF_ucfoT_stdBarker"]["zero_phase_uniq_scores"] == 1
        and _close(float(ab["ablation_dcF_hdrF_ucfoT_stdBarker"]["zero_phase_effective_coverage"]), 1.0)
        and ab["fixed_dcF_hdrF_ucfoT_unitBarker"]["config_pass"] is True
        and ab["fixed_dcF_hdrF_ucfoT_unitBarker"]["zero_phase_ser05"]["auroc"] == 0.5
        and ab["fixed_dcF_hdrF_ucfoT_unitBarker"]["zero_phase_uniq_scores"] == 1
        and _close(float(ab["fixed_dcF_hdrF_ucfoT_unitBarker"]["zero_phase_effective_coverage"]), 1.0),
    ))
    checks.append(_make_check(
        "v2_fix_c_102_batches_1024_wor_wilcoxon",
        fix_c["n_groups"] == 102
        and len(fix_c["per_group_matched_k_ledger"]) == 102
        and fix_c["n_wor_draws"] == 1024
        and len(fix_c["wor_draws"]["ser"]) == 1024
        and len(fix_c["wor_draws"]["fer"]) == 1024
        and fix_c["paired_cluster_tests_vs_random_wor"]["ser_wilcoxon_1s_less"]["n_total"] == 102
        and fix_c["paired_cluster_tests_vs_random_wor"]["fer_wilcoxon_1s_less"]["n_total"] == 102,
    ))
    checks.append(_make_check(
        "v2_fix_d_9x2_estimator_binning_matrix",
        set(fix_d["estimators"]) == set(_pbv2.ESTIMATOR_NAMES)
        and len(fix_d["cells"]) == 9
        and fix_d["binning_regimes"] == ["fixed_sec83_bins", "adaptive_8quantile_bins"],
    ))
    checks.append(_make_check(
        "v2_fix_e_nested_5fold_pareto_voi",
        fix_e["n_folds_outer"] == 5
        and fix_e["w_ser_preregistered"] == 0.5
        and len(fix_e["pareto_curve"]) == 11
        and fix_e["claim_status"] in ("SER_AND_FER_VERIFIED", "SER_TAIL_ONLY"),
    ))
    checks.append(_make_check(
        "v2_lv5_ang_v1_all_checks_passed",
        bool(lv5a["all_lv5_ang_v1_checks_passed"]),
    ))

    live_parity: dict[str, Any] = {"executed": False}
    if run_live_fast_parity:
        t0 = time.perf_counter()
        # Deterministic small-batch live replay verifying bit-exact fix_a parity & all 5 fix modules
        live = _pbv2.run_pb_v2_replay(
            mode="synthetic",
            n_wor_draws=128,
            n_boot=500,
            n_test_batches_synth=15,
            include_raw_wor_draws=True,
        )
        # fix_a uses the exact same 160-episode deterministic generator, so it must match bit-for-bit
        fix_a_exact_match = all(
            _close(
                float(live["fix_a_loop_matched_preseal_early_late"][k]["early_arm_ser"]),
                float(fix_a[k]["early_arm_ser"]),
                tol=1e-12,
            )
            and _close(
                float(live["fix_a_loop_matched_preseal_early_late"][k]["late_arm_ser"]),
                float(fix_a[k]["late_arm_ser"]),
                tol=1e-12,
            )
            for k in fix_a
        )
        lv_ab = live["fix_b_pluto_l2_zero_crossing_ablation"]["ablations"]
        live_l2_ok = (
            lv_ab["ablation_dcF_hdrF_ucfoT_stdBarker"]["config_pass"] is True
            and lv_ab["fixed_dcF_hdrF_ucfoT_unitBarker"]["config_pass"] is True
        )
        live_ok = (
            live["REAL_RF_VERIFIED"] is False
            and fix_a_exact_match
            and live_l2_ok
            and live["fix_c_pluto_full_batch_ledger_wor_wilcoxon"]["n_groups"] == 15
            and len(live["fix_d_estimator_binning_2x2_matrix"]["cells"]) == 9
            and len(live["fix_e_nested_5fold_pareto_voi"]["pareto_curve"]) == 11
        )
        checks.append(_make_check("v2_live_synthetic_parity_bit_exact_fix_a", live_ok))
        live_parity = {
            "executed": True,
            "elapsed_sec": float(time.perf_counter() - t0),
            "n_test_batches_synth": 15,
            "n_wor_draws": 128,
            "n_boot": 500,
            "real_rf_verified": bool(live["REAL_RF_VERIFIED"]),
            "fix_a_bit_exact_match_committed": bool(fix_a_exact_match),
            "fix_b_phase_pure_pass": bool(live_l2_ok),
            "fix_e_claim_status": str(live["fix_e_nested_5fold_pareto_voi"]["claim_status"]),
            "live_parity_passed": bool(live_ok),
        }

    summary = _summarize_checks(checks)
    summary["label"] = "SYNTHETIC_PARITY_CHECK_ONLY_ZERO_FABRICATED_RF_DATA"
    summary["REAL_RF_VERIFIED"] = False
    summary["v2_artifact_checkout_eol"] = checkout_eol
    summary["live_fast_parity_check"] = live_parity
    return summary


# ---------------------------------------------------------------------------
# 7. Orchestrator (Real Live PB-v2 Replay OR Honest Cache-Absent Manifest)
# ---------------------------------------------------------------------------

def run_live_realrf_audit(
    *,
    research_dir: Path | None = None,
    data_cache: Path | str | None = None,
    stage9a_dir: Path | str | None = None,
    repo_root: Path | str | None = None,
    extra_scan_roots: list[tuple[str, Path | str, int]] | None = None,
    skip_default_host_scans: bool = False,
    force_cache_absent: bool = False,
    run_live_fast_parity: bool = True,
    n_wor_draws: int = 1024,
    n_boot: int = 10_000,
    out_dir: Path | None = None,
) -> tuple[dict[str, Any], Path]:
    """Execute complete discovery + forensic audit and emit the honest receipt/manifest."""
    t0 = time.perf_counter()
    res_dir = Path(research_dir).resolve() if research_dir is not None else _RESEARCH_DIR
    rr = Path(repo_root).resolve() if repo_root is not None else res_dir.parent
    s9a = Path(stage9a_dir).resolve() if stage9a_dir is not None else (res_dir / "stage9a")
    out_root = Path(out_dir).resolve() if out_dir is not None else (_PKG_DIR / "results")

    # 1. Local cache discovery
    cache_rep, det = discover_local_sdr_cache(
        data_cache=data_cache,
        stage9a_dir=s9a,
        repo_root=rr,
        extra_scan_roots=extra_scan_roots,
        skip_default_host_scans=skip_default_host_scans,
    )

    # 2. Sibling read-only SHA256SUMS verification
    arch_dir = res_dir / "stage21_realrf_archive"
    v2_dir = res_dir / "stage21_realrf_v2"
    arch_sums = verify_package_sha256sums(arch_dir, "research/stage21_realrf_archive")
    v2_sums = verify_package_sha256sums(v2_dir, "research/stage21_realrf_v2")

    # 3. Load read-only inputs for deep forensic audit
    inputs_data = json.loads((s9a / "inputs.json").read_text(encoding="utf-8"))
    anchors_data = json.loads((s9a / "routing_anchors.json").read_text(encoding="utf-8"))
    arch_data = json.loads((arch_dir / "results" / "stage21_o_results.json").read_text(encoding="utf-8"))
    lv5_src = (arch_dir / "lv5_identifiability_and_frechet.py").read_text(encoding="utf-8")
    arch_readme = (arch_dir / "README.md").read_text(encoding="utf-8")

    req_manifest = build_required_files_manifest(inputs_data, anchors_data)
    forensics = audit_stage21_o_results_forensics(arch_data, inputs_data, anchors_data, lv5_src, arch_readme)

    # 4. Branch honestly on real local IQ availability
    use_real = bool(det["real_archive_available"]) and (not force_cache_absent)
    if use_real:
        live_pb_v2 = _pbv2.run_pb_v2_replay(
            mode="real",
            data_cache=det["resolved_data_cache"],
            stage9a_dir=det["resolved_stage9a_dir"],
            repo_root=rr,
            n_wor_draws=n_wor_draws,
            n_boot=n_boot,
            include_raw_wor_draws=True,
        )
        lv5_ang = _lv5ang.run_lv5_ang_v1_verification()
        status = LIVE_REPLAY_STATUS
        real_rf_verified = bool(live_pb_v2["REAL_RF_VERIFIED"])
        out_path = out_root / "live_pb_v2_receipt.json"
        payload: dict[str, Any] = {
            "spec_id": SPEC_ID,
            "package": "research/stage21_realrf_live_audit",
            "status": status,
            "PROVENANCE": PROVENANCE,
            "EVAL_MODE": EVAL_MODE,
            "FRESH_BENCH_STATUS": FRESH_BENCH_STATUS,
            "FRESH_SHIELDED_OTA_8_4_8_PENDING": FRESH_SHIELDED_OTA_8_4_8_PENDING,
            "STAGE21_GATE_STATUS": STAGE21_GATE_STATUS,
            "ZERO_FABRICATED_JOULES": ZERO_FABRICATED_JOULES,
            "ZERO_FABRICATED_RF_DATA": ZERO_FABRICATED_RF_DATA,
            "REAL_RF_VERIFIED": real_rf_verified,
            "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "total_wall_sec": float(time.perf_counter() - t0),
            "runtime_versions": {
                "python": platform.python_version(),
                "numpy": np.__version__,
            },
            "cache_discovery": cache_rep,
            "sibling_package_sha256_integrity": {
                "stage21_realrf_archive": arch_sums,
                "stage21_realrf_v2": v2_sums,
            },
            "required_files_manifest": req_manifest,
            "stage21_o_forensic_audit": forensics,
            "live_pb_v2_replay": live_pb_v2,
            "lv5_ang_v1_protocol_verification": lv5_ang,
        }
    else:
        v2_synth_path = v2_dir / "results" / "stage21_o_v2_synthetic_audit.json"
        synth_parity = verify_pb_v2_synthetic_parity(
            v2_synth_path,
            run_live_fast_parity=run_live_fast_parity,
        )
        status = CACHE_ABSENT_STATUS
        out_path = out_root / "cache_absent_archive_forensics_manifest.json"
        payload = {
            "spec_id": SPEC_ID,
            "package": "research/stage21_realrf_live_audit",
            "status": status,
            "PROVENANCE": PROVENANCE,
            "EVAL_MODE": EVAL_MODE,
            "FRESH_BENCH_STATUS": FRESH_BENCH_STATUS,
            "FRESH_SHIELDED_OTA_8_4_8_PENDING": FRESH_SHIELDED_OTA_8_4_8_PENDING,
            "STAGE21_GATE_STATUS": STAGE21_GATE_STATUS,
            "ZERO_FABRICATED_JOULES": ZERO_FABRICATED_JOULES,
            "ZERO_FABRICATED_RF_DATA": ZERO_FABRICATED_RF_DATA,
            "REAL_RF_VERIFIED": False,
            "live_pb_v2_replay_executed": False,
            "reason": (
                "EMFF_DATA_CACHE is unset and no raw SDR archive (.mat/.iq/QPSKlink.mat/"
                "source_QPSK.dat/file_1.dat/file_2.dat) was found on this host; emitting "
                "honest archive-forensics-only manifest with ZERO fabricated RF data."
            ),
            "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "total_wall_sec": float(time.perf_counter() - t0),
            "runtime_versions": {
                "python": platform.python_version(),
                "numpy": np.__version__,
            },
            "cache_discovery": cache_rep,
            "sibling_package_sha256_integrity": {
                "stage21_realrf_archive": arch_sums,
                "stage21_realrf_v2": v2_sums,
            },
            "required_files_manifest": req_manifest,
            "stage21_o_forensic_audit": forensics,
            "pb_v2_synthetic_parity_verification": synth_parity,
        }

    # Self-verify output JSON hygiene before returning
    raw_bytes_len = write_json_pure_lf(out_path, payload)
    hygiene_issues = scan_text_hygiene(out_path.read_text(encoding="utf-8"))
    if hygiene_issues:
        raise RuntimeError(f"Output failed hygiene scan: {hygiene_issues}")
    payload["_written_bytes"] = raw_bytes_len  # not persisted on disk
    return payload, out_path


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Discover local SDR cache and deeply audit Stage 21-O archive vs PB-v2."
    )
    parser.add_argument("--data-cache", type=Path, default=None, help="Optional read-only SDR archive cache dir.")
    parser.add_argument("--stage9a-dir", type=Path, default=None, help="Optional read-only research/stage9a dir.")
    parser.add_argument("--repo-root", type=Path, default=None, help="Optional read-only repo root dir.")
    parser.add_argument("--out-dir", type=Path, default=None, help="Output directory for JSON receipt/manifest.")
    parser.add_argument("--skip-live-fast-parity", action="store_true", help="Skip live synthetic PB-v2 check.")
    parser.add_argument("--force-cache-absent", action="store_true", help="Force CACHE_ABSENT manifest mode.")
    parser.add_argument("--n-wor-draws", type=int, default=1024, help="WOR draws when live real replay runs.")
    parser.add_argument("--n-boot", type=int, default=10_000, help="Bootstrap draws when live real replay runs.")
    args = parser.parse_args(argv)

    payload, out_path = run_live_realrf_audit(
        data_cache=args.data_cache,
        stage9a_dir=args.stage9a_dir,
        repo_root=args.repo_root,
        out_dir=args.out_dir,
        run_live_fast_parity=not args.skip_live_fast_parity,
        force_cache_absent=args.force_cache_absent,
        n_wor_draws=args.n_wor_draws,
        n_boot=args.n_boot,
    )
    forensics = payload["stage21_o_forensic_audit"]
    arch_ok = payload["sibling_package_sha256_integrity"]["stage21_realrf_archive"]["all_digests_verified"]
    v2_ok = payload["sibling_package_sha256_integrity"]["stage21_realrf_v2"]["all_verified"]
    print(
        f"STATUS={payload['status']} | REAL_RF_VERIFIED={payload['REAL_RF_VERIFIED']} | "
        f"RAW_SDR_HITS={payload['cache_discovery']['total_raw_sdr_hits']} | "
        f"ARCHIVE_DIGESTS={arch_ok} (posix_sorted={payload['sibling_package_sha256_integrity']['stage21_realrf_archive']['posix_sorted']}) | "
        f"V2_SUMS={v2_ok} | "
        f"FORENSICS={forensics['n_passed']}/{forensics['n_checks']} | "
        f"WROTE={out_path.name} ({payload['_written_bytes']:,} bytes)"
    )
    if not (arch_ok and v2_ok and forensics["all_passed"]):
        return 1
    if "pb_v2_synthetic_parity_verification" in payload:
        if not payload["pb_v2_synthetic_parity_verification"]["all_passed"]:
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
