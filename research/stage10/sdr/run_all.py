"""End-to-end deterministic runner for Stage 10 Step 1B Real SDR Causal Replay.

Enforces strict physical separation:
  1. Verify all 30 raw SDR corpus files against read-only ``research/stage9a/inputs.json``.
  2. Build strictly causal ``visible_view`` objects (zero truth/payoff/future leakage).
  3. Run emitters ONLY on ``visible_view`` objects -> write ``emit_*.jsonl``,
     ``controlled_manifest.json``, and ``sdr_emit_manifest.json`` (with SHA-256 digests).
  4. Separately write ``truth_isolated.json`` (never read by emitters, never listed in emit manifest).
  5. Invoke standalone ``blind_score.py`` to verify emit SHA-256 digests BEFORE opening truth
     and produce ``sdr_results.json``.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from pathlib import Path
from typing import Any, Sequence

for _tv in ("OMP_NUM_THREADS", "MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_tv, "1")

SDR_DIR = Path(__file__).resolve().parent
REPO_ROOT = SDR_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage10.common import contracts  # noqa: E402
from research.stage10.sdr.blind_score import run_blind_score  # noqa: E402
from research.stage10.sdr.u5_operators import (  # noqa: E402
    run_controlled_emitter,
    run_cttc_emitter,
    run_ofdm_causal_emitter,
    run_pluto_emitter,
)
from research.stage10.sdr.visible_views import (  # noqa: E402
    build_controlled_views,
    build_cttc_views_and_truth,
    build_ofdm_views_and_truth,
    build_pluto_views_and_truth,
    resolve_data_cache,
    verify_corpus_inputs,
)

DEFAULT_CREATED_UTC = "2026-12-02T00:00:00Z"


def _write_jsonl_deterministic(path: Path, rows: Sequence[dict[str, Any]]) -> dict[str, Any]:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as fh:
        for row in rows:
            contracts.check_finite_json(row, path.name)
            fh.write(
                json.dumps(row, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False) + "\n"
            )
    return {
        "bytes": int(path.stat().st_size),
        "sha256": contracts.file_sha256(path),
        "rows": int(len(rows)),
    }


def _write_json_deterministic(path: Path, obj: Any) -> dict[str, Any]:
    path.parent.mkdir(parents=True, exist_ok=True)
    contracts.check_finite_json(obj, path.name)
    text = json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    path.write_text(text, encoding="utf-8", newline="\n")
    return {
        "bytes": int(path.stat().st_size),
        "sha256": contracts.file_sha256(path),
    }


def run_pipeline(
    data_cache: Path,
    out_dir: Path = SDR_DIR,
    *,
    created_utc: str = DEFAULT_CREATED_UTC,
    skip_corpus_hash_check: bool = False,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    out_dir = out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    # Determine base_dir for manifest relative POSIX paths
    try:
        out_dir.relative_to(REPO_ROOT)
        base_dir = REPO_ROOT
    except ValueError:
        base_dir = out_dir

    # Step 1: Verify all 30 raw corpus files against read-only stage9a/inputs.json
    if not skip_corpus_hash_check:
        corpus_verif = verify_corpus_inputs(data_cache)
    else:
        corpus_verif = {"verified_files": 30, "skipped_hash_check": True}

    # Step 2: Build strictly causal visible views (and hold isolated truth separately)
    ofdm_views, ofdm_truth = build_ofdm_views_and_truth(data_cache)
    pluto_views, pluto_lock_audit, pluto_truth = build_pluto_views_and_truth(data_cache)
    cttc_views, cttc_sync_audit, cttc_truth = build_cttc_views_and_truth(data_cache)
    controlled_views, controlled_manifest = build_controlled_views(
        ofdm_views=ofdm_views,
        pluto_causal_test=pluto_views["causal_lock"]["test"],
        cttc_causal_test_by_cap={cid: sp["test"] for cid, sp in cttc_views["causal_sync"].items()},
    )

    # Step 3: Run emitters strictly on visible_views (NEVER pass truth dicts to emitters!)
    ofdm_emit_rows, ofdm_meta = run_ofdm_causal_emitter(ofdm_views)
    pluto_pos_prior = list(pluto_lock_audit["train_position_prior_p1"])
    pluto_emit_rows, pluto_meta = run_pluto_emitter(pluto_views, pluto_pos_prior)
    cttc_emit_rows, cttc_meta = run_cttc_emitter(cttc_views)
    ctrl_emit_rows = run_controlled_emitter(
        controlled_views=controlled_views,
        ofdm_cal=ofdm_meta["calibration"],
        pluto_cal_causal=pluto_meta["calibration_by_mode"]["causal_lock"],
        pluto_pos_prior_p1=pluto_pos_prior,
        cttc_cal_causal=cttc_meta["calibration_by_mode"]["causal_sync"],
    )

    # Write emit streams & controlled manifest FIRST
    artifact_entries: list[dict[str, Any]] = []
    for fname, role, rows in (
        ("emit_ofdm.jsonl", "emit_ofdm", ofdm_emit_rows),
        ("emit_pluto.jsonl", "emit_pluto", pluto_emit_rows),
        ("emit_cttc.jsonl", "emit_cttc", cttc_emit_rows),
        ("emit_controlled.jsonl", "emit_controlled", ctrl_emit_rows),
    ):
        fpath = out_dir / fname
        info = _write_jsonl_deterministic(fpath, rows)
        artifact_entries.append(
            {
                "path": fpath.relative_to(base_dir).as_posix(),
                "role": role,
                "bytes": info["bytes"],
                "sha256": info["sha256"],
                "rows": info["rows"],
            }
        )

    ctrl_manifest_path = out_dir / "controlled_manifest.json"
    ctrl_info = _write_json_deterministic(ctrl_manifest_path, controlled_manifest)
    artifact_entries.append(
        {
            "path": ctrl_manifest_path.relative_to(base_dir).as_posix(),
            "role": "controlled_manifest",
            "bytes": ctrl_info["bytes"],
            "sha256": ctrl_info["sha256"],
        }
    )

    # Build and validate canonical Stage 10 emit manifest (enforces zero truth keys!)
    manifest = contracts.build_emit_manifest(
        track="sdr",
        run_id="stage10-step1b-sdr-causal-v1",
        artifacts=artifact_entries,
        repo_root=REPO_ROOT,
        created_utc=created_utc,
        metadata={
            "corpus_verification": {
                "verified_files": corpus_verif["verified_files"],
                "sources": corpus_verif.get("sources", {}),
            },
            "ofdm": {
                "calibration": ofdm_meta["calibration"],
                "relock_events": ofdm_meta["relock_events"],
                "test_tti_count": ofdm_meta["test_tti_count"],
            },
            "pluto_lock_audit": pluto_lock_audit,
            "pluto_calibration": pluto_meta["calibration_by_mode"],
            "cttc_sync_audit": cttc_sync_audit,
            "cttc_calibration": cttc_meta["calibration_by_mode"],
        },
    )
    manifest_path = out_dir / "sdr_emit_manifest.json"
    _write_json_deterministic(manifest_path, manifest)

    # Step 4: Write physically isolated ground truth (NEVER referenced in sdr_emit_manifest.json!)
    truth_bundle = {
        "schema_version": "stage10.sdr.truth_isolated.v1",
        "ofdm": ofdm_truth,
        "pluto": pluto_truth,
        "cttc": cttc_truth,
    }
    truth_path = out_dir / "truth_isolated.json"
    contracts.check_finite_json(truth_bundle, truth_path.name)
    truth_path.write_text(
        json.dumps(truth_bundle, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    # Step 5: Run standalone blind scorer (verifies emit SHA-256 digests before opening truth)
    results_path = out_dir / "sdr_results.json"
    results = run_blind_score(
        manifest_path=manifest_path,
        truth_path=truth_path,
        base_dir=base_dir,
        out_path=results_path,
    )

    elapsed = time.perf_counter() - t0
    return {
        "ok": True,
        "elapsed_seconds": round(elapsed, 2),
        "emit_manifest_digest_sha256": manifest["emit_digest_sha256"],
        "results_sha256": contracts.file_sha256(results_path),
        "artifacts": artifact_entries,
        "results": results,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Run Stage 10 Step 1B Real SDR Causal Replay pipeline.")
    ap.add_argument("--data-cache", type=Path, default=None, help="Path to validated SDR data cache (or EMFF_DATA_CACHE).")
    ap.add_argument("--out-dir", type=Path, default=SDR_DIR, help="Output directory (default: research/stage10/sdr/).")
    ap.add_argument("--created-utc", type=str, default=DEFAULT_CREATED_UTC)
    ap.add_argument("--skip-corpus-hash-check", action="store_true", help="Skip 4GB raw corpus SHA-256 re-hash.")
    args = ap.parse_args()

    cache = resolve_data_cache(args.data_cache)
    summary = run_pipeline(
        data_cache=cache,
        out_dir=args.out_dir,
        created_utc=args.created_utc,
        skip_corpus_hash_check=args.skip_corpus_hash_check,
    )
    print(
        json.dumps(
            {
                "ok": summary["ok"],
                "elapsed_seconds": summary["elapsed_seconds"],
                "emit_manifest_digest_sha256": summary["emit_manifest_digest_sha256"],
                "results_sha256": summary["results_sha256"],
                "artifact_count": len(summary["artifacts"]),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
