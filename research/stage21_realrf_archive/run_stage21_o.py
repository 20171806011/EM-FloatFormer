#!/usr/bin/env python3
"""Stage 21-O (HISTORICAL_OFFLINE_ARCHIVE) full real-hardware archive verification runner.

Executes the complete EMFF-S20-21-A63-v1 Stage 21-O offline verification pipeline:
  1. Read-only fail-closed SHA-256 verification of all 30 Stage 9A corpus files
     (449,680,104 complex entries) + non-blind physical format fixtures.
  2. O-reproduction (M2 historical replay ledger) + O-corrected (exact sec. 7
     CTTC 9-fold cyclic LOCO & Pluto 20-col clustered natural/stress + exact matched-k
     billing controls with 1,024 WOR draws) + sec. 8.2 Two-Level Anti-Shortcut Audit.
  3. LV5 sec. 9.1 (R22/R26 Frechet infimum power, 2,703/8,689 & 3,630/11,746) and
     sec. 9.2 (R27 2-witness / 3-witness / F(W1,W2) / 1+i / common-fault rejection)
     plus real USRP X310 verification.

Zero absolute paths, usernames, or private directories are written to any output artifact.
"""
from __future__ import annotations

import argparse
import json
import platform
import sys
import time
from pathlib import Path

import numpy as np
import scipy

if __package__ in (None, ""):
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
    from research.stage21_realrf_archive.archive_intake import (
        EVAL_MODE,
        FRESH_BENCH_STATUS,
        PROVENANCE,
        SPEC_ID,
        STAGE21_GATE_STATUS,
        ZERO_FABRICATED_JOULES,
        load_stage9a_manifests,
        resolve_data_cache,
        resolve_stage9a_dir,
        run_archive_intake,
        sanitize_finite,
    )
    from research.stage21_realrf_archive.lv5_identifiability_and_frechet import run_all_lv5_checks
    from research.stage21_realrf_archive.o_reproduction_and_corrected import run_all_o_tables_and_antishortcut
else:
    from .archive_intake import (
        EVAL_MODE,
        FRESH_BENCH_STATUS,
        PROVENANCE,
        SPEC_ID,
        STAGE21_GATE_STATUS,
        ZERO_FABRICATED_JOULES,
        load_stage9a_manifests,
        resolve_data_cache,
        resolve_stage9a_dir,
        run_archive_intake,
        sanitize_finite,
    )
    from .lv5_identifiability_and_frechet import run_all_lv5_checks
    from .o_reproduction_and_corrected import run_all_o_tables_and_antishortcut


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run Stage 21-O (HISTORICAL_OFFLINE_ARCHIVE) verification on PlutoSDR & CTTC USRP X310."
    )
    parser.add_argument("--stage9a-dir", type=Path, default=None, help="Read-only research/stage9a directory")
    parser.add_argument("--repo-root", type=Path, default=None, help="Read-only repository root")
    parser.add_argument("--data-cache", type=Path, default=None, help="Read-only local SDR archive cache")
    parser.add_argument(
        "--out-json",
        type=Path,
        default=Path(__file__).resolve().parent / "results" / "stage21_o_results.json",
        help="Output JSON path (default: results/stage21_o_results.json)",
    )
    args = parser.parse_args()

    t_start = time.perf_counter()
    stage9a_dir = resolve_stage9a_dir(args.stage9a_dir, args.repo_root)
    data_cache = resolve_data_cache(args.data_cache)
    out_json = args.out_json.resolve()

    print(f"=== Stage 21-O ({PROVENANCE} / {EVAL_MODE}) Locked Verification ===")
    print(f"Contract Spec : {SPEC_ID}")
    print(f"Fresh Bench   : {FRESH_BENCH_STATUS}")
    print(f"Gate Status   : {STAGE21_GATE_STATUS}")

    print("[1/3] Verifying 30/30 Stage 9A SHA-256 digests and physical format fixtures...")
    t1 = time.perf_counter()
    intake_report, pluto_rx, pluto_tx, ordered_anchors, syms_even, syms_odd = run_archive_intake(
        stage9a_dir, data_cache, verify_all_hashes=True
    )
    _, raw_anchors = load_stage9a_manifests(stage9a_dir)
    print(
        f"      Intake PASSED: {intake_report['manifest_sha256_verification']['verified_file_count']}/30 files, "
        f"{intake_report['fixture_checks']['exact_complex_entry_counts']['combined_total_complex_entries']:,} complex entries "
        f"({time.perf_counter() - t1:.2f}s)."
    )

    print("[2/3] Running O-reproduction, O-corrected (sec. 7), and Two-Level Anti-Shortcut Audit (sec. 8.2)...")
    t2 = time.perf_counter()
    o_and_anti = run_all_o_tables_and_antishortcut(
        data_cache, pluto_rx, pluto_tx, raw_anchors, ordered_anchors, syms_even, syms_odd
    )
    print(f"      O-reproduction + O-corrected + Two-Level Anti-Shortcut complete ({time.perf_counter() - t2:.2f}s).")

    print("[3/3] Running LV5 sec. 9.1 (R22/R26 Frechet) + sec. 9.2 (R27/common-fault) + real USRP X310 checks...")
    t3 = time.perf_counter()
    lv5_report = run_all_lv5_checks(data_cache, ordered_anchors, syms_even, syms_odd)
    print(f"      LV5 identifiability & Frechet verification complete ({time.perf_counter() - t3:.2f}s).")

    total_wall = time.perf_counter() - t_start
    payload = sanitize_finite({
        "spec_id": SPEC_ID,
        "package": "research/stage21_realrf_archive",
        "output_artifact_relpath": "results/stage21_o_results.json",
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "FRESH_BENCH_STATUS": FRESH_BENCH_STATUS,
        "STAGE21_GATE_STATUS": STAGE21_GATE_STATUS,
        "ZERO_FABRICATED_JOULES": ZERO_FABRICATED_JOULES,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_wall_sec": total_wall,
        "runtime_versions": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
        },
        "part1_archive_intake_sec7": intake_report,
        "part2_o_tables_and_antishortcut_sec7_sec82": o_and_anti,
        "part3_lv5_identifiability_and_frechet_sec91_sec92": lv5_report,
    })

    out_json.parent.mkdir(parents=True, exist_ok=True)
    raw_bytes = (json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")
    out_json.write_bytes(raw_bytes)
    print(f"SUCCESS: Wrote results/stage21_o_results.json ({len(raw_bytes):,} bytes) in {total_wall:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
