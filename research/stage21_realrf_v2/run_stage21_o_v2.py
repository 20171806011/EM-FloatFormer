#!/usr/bin/env python3
"""CLI runner for Stage 21 Paper B v2 (PB-v2) Replay & LV5-ANG-v1 Coax Verification.

Writes a pure-LF, UTF-8 (no BOM), strictly finite JSON artifact containing:
  - Auto-detected real-RF archive replay (when EMFF_DATA_CACHE is present) OR
    deterministic synthetic/replay audit (stamped REAL_RF_VERIFIED=false).
  - Fixes (a)-(f) for all Stage 21-O defects identified by the Helium-16 Council.
  - Optional LV5-ANG-v1 protocol synthesis & numerical invariant summary.

Zero absolute host paths, usernames, or private directories are written to any output.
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
    _RESEARCH_DIR = Path(__file__).resolve().parent.parent
    if str(_RESEARCH_DIR) not in sys.path:
        sys.path.insert(0, str(_RESEARCH_DIR))
    from stage21_realrf_v2 import (
        COAX_PROTOCOL_MODE,
        EVAL_MODE,
        FRESH_BENCH_STATUS,
        FRESH_SHIELDED_OTA_8_4_8_PENDING,
        PROVENANCE,
        SPEC_ID,
        STAGE21_GATE_STATUS,
        ZERO_FABRICATED_JOULES,
    )
    from stage21_realrf_v2.lv5_ang_v1_spec import run_lv5_ang_v1_verification
    from stage21_realrf_v2.pb_v2_replay import run_pb_v2_replay
else:
    from . import (
        COAX_PROTOCOL_MODE,
        EVAL_MODE,
        FRESH_BENCH_STATUS,
        FRESH_SHIELDED_OTA_8_4_8_PENDING,
        PROVENANCE,
        SPEC_ID,
        STAGE21_GATE_STATUS,
        ZERO_FABRICATED_JOULES,
    )
    from .lv5_ang_v1_spec import run_lv5_ang_v1_verification
    from .pb_v2_replay import run_pb_v2_replay


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run Stage 21 PB-v2 replay (fixing all 3 Stage 21-O defects) & LV5-ANG-v1 verification."
    )
    parser.add_argument(
        "--mode",
        choices=("auto", "real", "synthetic"),
        default="auto",
        help="auto: use EMFF_DATA_CACHE if present, else deterministic synthetic replay audit.",
    )
    parser.add_argument("--data-cache", type=Path, default=None, help="Read-only SDR archive cache path.")
    parser.add_argument("--stage9a-dir", type=Path, default=None, help="Read-only research/stage9a path.")
    parser.add_argument("--repo-root", type=Path, default=None, help="Read-only repo root path.")
    parser.add_argument("--n-wor-draws", type=int, default=1024, help="WOR random draws (default: 1024).")
    parser.add_argument("--n-boot", type=int, default=10_000, help="Cluster bootstrap draws (default: 10000).")
    parser.add_argument(
        "--n-test-batches-synth",
        type=int,
        default=102,
        help="Synthetic Pluto test batches (default: 102 matching full archive).",
    )
    parser.add_argument(
        "--skip-lv5-ang",
        action="store_true",
        help="Skip LV5-ANG-v1 coax protocol synthesis & invariant verification.",
    )
    parser.add_argument(
        "--out-json",
        type=Path,
        default=None,
        help="Output JSON path (default: results/stage21_o_v2_<mode>.json).",
    )
    args = parser.parse_args(argv)

    t0 = time.perf_counter()
    print(f"=== Stage 21 PB-v2 ({SPEC_ID}) ===")
    print(f"PROVENANCE={PROVENANCE} | EVAL_MODE={EVAL_MODE} | COAX={COAX_PROTOCOL_MODE}")
    print(f"ZERO_FABRICATED_JOULES={ZERO_FABRICATED_JOULES} | OTA_8_4_8_PENDING={FRESH_SHIELDED_OTA_8_4_8_PENDING}")

    pb_v2 = run_pb_v2_replay(
        mode=args.mode,
        data_cache=args.data_cache,
        stage9a_dir=args.stage9a_dir,
        repo_root=args.repo_root,
        n_wor_draws=args.n_wor_draws,
        n_boot=args.n_boot,
        n_test_batches_synth=args.n_test_batches_synth,
    )

    lv5_ang = None if args.skip_lv5_ang else run_lv5_ang_v1_verification()
    total_wall = time.perf_counter() - t0

    suffix = "real" if pb_v2["REAL_RF_VERIFIED"] else "synthetic_audit"
    out_path = args.out_json
    if out_path is None:
        out_path = Path(__file__).resolve().parent / "results" / f"stage21_o_v2_{suffix}.json"
    out_path = out_path.resolve()

    payload = {
        "spec_id": SPEC_ID,
        "package": "research/stage21_realrf_v2",
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "COAX_PROTOCOL_MODE": COAX_PROTOCOL_MODE,
        "FRESH_BENCH_STATUS": FRESH_BENCH_STATUS,
        "FRESH_SHIELDED_OTA_8_4_8_PENDING": FRESH_SHIELDED_OTA_8_4_8_PENDING,
        "STAGE21_GATE_STATUS": STAGE21_GATE_STATUS,
        "ZERO_FABRICATED_JOULES": ZERO_FABRICATED_JOULES,
        "REAL_RF_VERIFIED": bool(pb_v2["REAL_RF_VERIFIED"]),
        "DATA_SOURCE": str(pb_v2["DATA_SOURCE"]),
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_wall_sec": float(total_wall),
        "runtime_versions": {
            "python": platform.python_version(),
            "numpy": np.__version__,
            "scipy": scipy.__version__,
        },
        "pb_v2_replay": pb_v2,
    }
    if lv5_ang is not None:
        payload["lv5_ang_v1_protocol_verification"] = lv5_ang

    out_path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")
    out_path.write_bytes(raw)
    voi = pb_v2["fix_e_nested_5fold_pareto_voi"]
    print(
        f"DONE ({total_wall:.2f}s) | DATA_SOURCE={pb_v2['DATA_SOURCE']} | "
        f"Batches={pb_v2['fix_c_pluto_full_batch_ledger_wor_wilcoxon']['n_groups']} | "
        f"VoI claim={voi['claim_status']} | Wrote {out_path.name} ({len(raw):,} bytes)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
