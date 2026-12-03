"""Deterministic self-verification & hygiene audit for Stage 10 Step 1B SDR.

Usage:
    python -B research/stage10/sdr/verify.py --check
    python -B research/stage10/sdr/verify.py --check --replay --data-cache "$EMFF_DATA_CACHE"
"""
from __future__ import annotations

import argparse
import dataclasses
import json
import math
import sys
import tempfile
from pathlib import Path
from typing import Any

import numpy as np

SDR_DIR = Path(__file__).resolve().parent
REPO_ROOT = SDR_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage10.common import contracts  # noqa: E402
from research.stage10.sdr.blind_score import (  # noqa: E402
    run_blind_score,
    verify_manifest_and_load_emits,
)
from research.stage10.sdr.u5_operators import u5_scalar_safe_shrink  # noqa: E402
from research.stage10.sdr.visible_views import assert_view_clean, resolve_data_cache  # noqa: E402


def _run_unit_invariants() -> dict[str, bool]:
    """Verify core mathematical & isolation invariants independent of dataset files."""
    # 1. Collinear pi phase jump gives Q == 0 identically while gain_innov_mag == 2.0, gain_innov_ang == pi
    x = np.array([1.0 + 0.5j, -0.3 + 0.8j, 0.7 - 0.2j, 0.4 + 0.4j], dtype=np.complex128)
    y_jump = -x
    res_jump = u5_scalar_safe_shrink(
        x_old_pilots=x,
        y_new_pilots=y_jump,
        w_old_target=x,
        b_fallback_target=y_jump,
        b_a=0.5,
        b_e=0.5,
        r_cone=2.0,
        lam_ridge=0.05,
    )
    assert res_jump["Q"] < 1e-24, f"Expected Q == 0 for collinear jump, got {res_jump['Q']}"
    assert abs(res_jump["gain_innov_mag"] - 2.0) < 1e-12
    assert abs(res_jump["gain_innov_ang"] - math.pi) < 1e-12

    # 2. U5 safety cone failure forces alpha_safe == 0.0 and exact fallback equality
    res_cone_fail = u5_scalar_safe_shrink(
        x_old_pilots=x * 1e-4,
        y_new_pilots=x * 1e-4,
        w_old_target=x,
        b_fallback_target=np.zeros_like(x),
        b_a=1.0,
        b_e=0.1,
        r_cone=1.0,
        lam_ridge=0.01,
    )
    assert not res_cone_fail["cone_pass"]
    assert res_cone_fail["alpha_safe"] == 0.0
    assert np.allclose(res_cone_fail["c_hat"], 0.0)

    # 3. Residual failure (Q > B_A^2) forces alpha_safe == 0.0
    y_orth = np.array([x[1], -x[0], x[3], -x[2]], dtype=np.complex128) * 5.0
    res_q_fail = u5_scalar_safe_shrink(
        x_old_pilots=x,
        y_new_pilots=y_orth,
        w_old_target=x,
        b_fallback_target=y_orth,
        b_a=0.1,
        b_e=0.1,
        r_cone=10.0,
        lam_ridge=0.01,
    )
    assert not res_q_fail["residual_pass"]
    assert res_q_fail["alpha_safe"] == 0.0
    assert np.allclose(res_q_fail["c_hat"], y_orth)

    # 4. d == 0 returns alpha_safe == 0.0 cleanly (no ZeroDivisionError)
    res_d0 = u5_scalar_safe_shrink(
        x_old_pilots=x,
        y_new_pilots=x,
        w_old_target=x,
        b_fallback_target=x,
        b_a=0.5,
        b_e=0.1,
        r_cone=2.0,
        lam_ridge=0.0,
    )
    assert res_d0["d"] < 1e-12 and res_d0["alpha_safe"] == 0.0

    # 5. Visible view guard rejects any dataclass containing truth or payoff
    @dataclasses.dataclass(frozen=True)
    class _BadView:
        capture_id: str
        truth: int

    rejected = False
    try:
        assert_view_clean(_BadView(capture_id="bad", truth=1))
    except RuntimeError:
        rejected = True
    assert rejected, "assert_view_clean failed to reject a dataclass containing `truth`"

    return {
        "collinear_Q_zero_gain_caught": True,
        "cone_failure_fallback": True,
        "residual_failure_fallback": True,
        "zero_distance_safe": True,
        "view_truth_guard": True,
    }


def check_committed_artifacts(sdr_dir: Path = SDR_DIR, base_dir: Path = REPO_ROOT) -> dict[str, Any]:
    """Run full deterministic verification on research/stage10/sdr/."""
    # 1. Stage 9A immutability guard
    stage9a_check = contracts.verify_stage9a_frozen(base_dir)
    assert stage9a_check["ok"]

    # 2. Unit invariants
    unit_ok = _run_unit_invariants()

    # 3. Manifest SHA-256 & emit purity verification
    manifest_path = sdr_dir / "sdr_emit_manifest.json"
    truth_path = sdr_dir / "truth_isolated.json"
    results_path = sdr_dir / "sdr_results.json"
    for req in (manifest_path, truth_path, results_path):
        if not req.is_file():
            raise FileNotFoundError(f"Missing required artifact: {req.name}")

    manifest, emits, aux = verify_manifest_and_load_emits(manifest_path, base_dir)
    meta = manifest["metadata"]

    # 4. Causal protocol invariants on actual emitted artifacts
    # 4a. Pluto causal_lock rows must ALL satisfy lock_sample_index_new < first_payload_sample_index_new
    pluto_causal_rows = [r for r in emits["pluto"] if r["sync_mode"] == "causal_lock"]
    assert len(pluto_causal_rows) == 560, f"Expected 560 Pluto causal rows, got {len(pluto_causal_rows)}"
    for r in pluto_causal_rows:
        assert r["causal_lock_ok"], f"Pluto causal lock failed on {r['pair_id']}"
        assert int(r["lock_sample_index_new"]) < int(r["first_payload_sample_index_new"]), (
            f"Pluto causality violated on {r['pair_id']}: {r['lock_sample_index_new']} >= {r['first_payload_sample_index_new']}"
        )

    # 4b. CTTC causal sync audit must be strictly causal on all 9 captures & match 9/9 bit alignments
    cttc_audit = meta["cttc_sync_audit"]
    assert len(cttc_audit) == 9, f"Expected 9 CTTC captures, got {len(cttc_audit)}"
    for cid, info in cttc_audit.items():
        assert info["strictly_causal_sync"], f"CTTC sync not strictly causal for {cid}"
        assert int(info["causal_cal_max_sample"]) < int(info["test_start_sample"])
        assert info["bit_alignment_match"], f"CTTC bit_alignment mismatch for {cid}"

    # 4c. OFDM relock events must satisfy strict 2-consecutive-independent-batch rule
    for ev in meta["ofdm"]["relock_events"]:
        q_ttis = ev["independent_qual_ttis"]
        assert len(q_ttis) == 2, f"Expected 2 independent qualifying batches, got {q_ttis}"
        assert all(int(q) > int(ev["fit_tti"]) for q in q_ttis)
        assert int(q_ttis[1]) == int(q_ttis[0]) + 1 == int(ev["relock_tti"])

    # 5. Re-run blind_score independently in memory & assert EXACT match with committed sdr_results.json
    recomputed = run_blind_score(
        manifest_path=manifest_path,
        truth_path=truth_path,
        base_dir=base_dir,
        out_path=None,
    )
    committed = json.loads(results_path.read_text(encoding="utf-8"))
    sha_recomputed = contracts.canonical_sha256(recomputed)
    sha_committed = contracts.canonical_sha256(committed)
    if sha_recomputed != sha_committed:
        raise RuntimeError(
            f"Blind score mismatch: recomputed={sha_recomputed} != committed={sha_committed}"
        )

    # 5b. Verify controlled OFDM collinear pi-jump caught 100% with Q == 0
    ofdm_ctrl_jump = committed["controlled_digital_intervention_arm"]["ofdm_collinear_pi_jump_audit"]["collinear_pi_jump"]
    assert ofdm_ctrl_jump["pure_Q_max"] < 1e-10
    assert ofdm_ctrl_jump["pure_trig_Q_rate"] == 0.0
    assert ofdm_ctrl_jump["pure_trig_gain_rate"] == 1.0

    # 6. Zero-leak hygiene audit on research/stage10/sdr/
    hygiene = contracts.check_hygiene(sdr_dir, repo_root=base_dir)
    if hygiene["hygiene_hits"] != 0:
        raise RuntimeError(f"HYGIENE VIOLATION: {hygiene['hygiene_hits']} hits: {hygiene['hits'][:10]}")

    return {
        "ok": True,
        "stage9a_frozen": stage9a_check["ok"],
        "unit_invariants": unit_ok,
        "emit_manifest_digest_sha256": aux["validation"]["emit_digest_sha256"],
        "emit_artifacts_verified": aux["validation"]["artifact_count"],
        "blind_score_exact_match": True,
        "results_canonical_sha256": sha_committed,
        "pluto_causal_rows_verified": len(pluto_causal_rows),
        "cttc_causal_captures_verified": len(cttc_audit),
        "ofdm_relock_events_verified": len(meta["ofdm"]["relock_events"]),
        "hygiene_hits": hygiene["hygiene_hits"],
        "hygiene_files_scanned": hygiene["files_scanned"],
    }


def check_full_replay(data_cache: Path) -> dict[str, Any]:
    """Re-run full end-to-end replay in an isolated temp dir and verify exact determinism."""
    from research.stage10.sdr.run_all import run_pipeline

    committed_manifest = json.loads((SDR_DIR / "sdr_emit_manifest.json").read_text(encoding="utf-8"))
    committed_results = json.loads((SDR_DIR / "sdr_results.json").read_text(encoding="utf-8"))
    created_utc = str(committed_manifest["created_utc"])

    with tempfile.TemporaryDirectory(prefix="stage10_sdr_replay_") as tmp:
        tmp_dir = Path(tmp)
        replay = run_pipeline(
            data_cache=data_cache,
            out_dir=tmp_dir,
            created_utc=created_utc,
            skip_corpus_hash_check=True,
        )
        # Compare every emit JSONL SHA-256 and canonical results SHA-256
        comm_by_role = {a["role"]: a["sha256"] for a in committed_manifest["artifacts"]}
        rep_by_role = {a["role"]: a["sha256"] for a in replay["artifacts"]}
        for role, expected_sha in comm_by_role.items():
            actual_sha = rep_by_role[role]
            if actual_sha != expected_sha:
                raise RuntimeError(f"Replay digest mismatch for {role}: {actual_sha} != {expected_sha}")

        # Strip emit_manifest_digest_sha256 (differs only in relative path prefix if outside repo) and compare all metrics
        rep_res = dict(replay["results"])
        comm_res = dict(committed_results)
        rep_res.pop("emit_manifest_digest_sha256", None)
        comm_res.pop("emit_manifest_digest_sha256", None)
        if contracts.canonical_sha256(rep_res) != contracts.canonical_sha256(comm_res):
            raise RuntimeError("Replay results differ from committed sdr_results.json")

        return {
            "replay_ok": True,
            "replay_elapsed_seconds": replay["elapsed_seconds"],
            "artifact_digests_matched": len(comm_by_role),
        }


def main() -> None:
    ap = argparse.ArgumentParser(description="Verify Stage 10 Step 1B SDR artifacts and invariants.")
    ap.add_argument("--check", action="store_true", help="Run all deterministic verification checks.")
    ap.add_argument("--replay", action="store_true", help="Also run full raw-corpus replay determinism check.")
    ap.add_argument("--data-cache", type=Path, default=None)
    args = ap.parse_args()

    if not args.check and not args.replay:
        args.check = True

    report: dict[str, Any] = {}
    if args.check:
        report["check"] = check_committed_artifacts()
    if args.replay:
        cache = resolve_data_cache(args.data_cache)
        report["replay"] = check_full_replay(cache)

    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
