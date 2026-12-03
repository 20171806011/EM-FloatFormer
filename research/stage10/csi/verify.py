"""Deterministic self-verification suite for Stage 10 Step 1A (Intel 5300 CSI).

Run:
    python -B research/stage10/csi/verify.py --check
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
from typing import Any

import numpy as np

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage10.common import contracts
from research.stage10.csi import eval_dual, predictor


def _check_zero_lookahead_isolation(test_records: list[dict[str, Any]], cfg: predictor.PreRegisteredConfig) -> None:
    """Perturb unseen C[E] with huge random noise; predictor outputs MUST be bit-identical."""
    rng = np.random.default_rng(20260419)
    for k in (1, 2, 3, 4):
        ak = set(predictor.anchor_set(k))
        real_pset = predictor.build_prediction_set(
            test_records, k=k, eval_domain=predictor.E_COMMON, domain_name="E_COMMON", config=cfg
        )
        perturbed_records: list[dict[str, Any]] = []
        for rec in test_records:
            c_pert = np.asarray(rec["C"], dtype=np.complex128).copy()
            for b in range(predictor.BINS):
                if b not in ak:
                    c_pert[b] = 1.0e6 * (rng.standard_normal() + 1j * rng.standard_normal())
            perturbed_records.append({**rec, "C": c_pert})

        pert_pset = predictor.build_prediction_set(
            perturbed_records, k=k, eval_domain=predictor.E_COMMON, domain_name="E_COMMON", config=cfg
        )
        for arm in predictor.ARM_NAMES:
            if real_pset["prediction_sha256"][arm] != pert_pset["prediction_sha256"][arm]:
                raise AssertionError(f"Zero-lookahead violation on K={k} arm={arm}")
            if real_pset["causal_certificates"][arm] != pert_pset["causal_certificates"][arm]:
                raise AssertionError(f"Causal certificate lookahead violation on K={k} arm={arm}")

    # Overlapping anchors and eval_domain MUST raise ValueError
    try:
        predictor.predict_packet_all_arms(
            W=test_records[0]["W"],
            visible_anchors=(15,),
            visible_values=test_records[0]["C"][[15]],
            eval_domain=(15, 0, 1),
            packet_id=73,
            write_packet=72,
            mode_ntx=1,
            config=cfg,
        )
    except ValueError:
        pass
    else:
        raise AssertionError("Predictor failed to reject overlapping visible_anchors and eval_domain")


def _check_theorem1_and_theorem2(test_records: list[dict[str, Any]], cfg: predictor.PreRegisteredConfig) -> None:
    """Verify Theorem 1 (K=1 unidentifiability & 2-bin counterexample) and Theorem 2 (collinear blind spot)."""
    # Two-bin dual-world counterexample: W=(1, M), C0=(1, 1), C1=(1, M)
    M = 100.0
    W = np.array([1.0 + 0j, M + 0j], dtype=np.complex128)
    C0 = np.array([1.0 + 0j, 1.0 + 0j], dtype=np.complex128)
    C1 = np.array([1.0 + 0j, M + 0j], dtype=np.complex128)
    x = W[:1]
    y0, y1 = C0[:1], C1[:1]
    assert np.array_equal(y0, y1)
    s = float(np.linalg.norm(x))
    c0_0 = complex(np.vdot(x, y0) / (s * s))
    c0_1 = complex(np.vdot(x, y1) / (s * s))
    q0 = float(np.sum(np.abs(y0 - c0_0 * x) ** 2))
    q1 = float(np.sum(np.abs(y1 - c0_1 * x) ** 2))
    assert q0 == 0.0 and q1 == 0.0
    # Any common prediction c_hat on bin 1 has worst-case error >= (M - 1) / 2
    for guess in (1.0, (1.0 + M) / 2.0, M, 0.0, 50.0 + 10j):
        worst = max(abs(guess - C0[1]), abs(guess - C1[1]))
        assert worst >= (M - 1.0) / 2.0 - 1e-12
    # Exact scaling predicts M on bin 1 -> error M - 1 vs 0 for flat in world C0
    assert abs(c0_0 * W[1] - C0[1]) == M - 1.0
    assert abs(y0[0] - C0[1]) == 0.0

    # Real Intel trace K=1 must have Q == 0 and UNIDENTIFIABLE on all 26 packets
    pset_k1 = predictor.build_prediction_set(
        test_records, k=1, eval_domain=predictor.E_COMMON, domain_name="E_COMMON", config=cfg
    )
    assert pset_k1["shape_identifiability"] == "UNIDENTIFIABLE"
    for cert in pset_k1["causal_certificates"]["u5_safe_flat"]:
        assert cert["shape_identifiability"] == "UNIDENTIFIABLE"
        assert cert["visible_orthogonal_complex_dims"] == 0
        assert cert["Q"] <= 1e-24

    # Theorem 2 collinear whole-band phase jump gives Q == 0 even at K=4
    W_real = test_records[0]["W"]
    ak4 = list(predictor.anchor_set(4))
    x4 = W_real[ak4]
    y4_collinear = np.exp(1j * 1.2345) * x4
    s4 = float(np.linalg.norm(x4))
    c0_4 = complex(np.vdot(x4, y4_collinear) / (s4 * s4))
    q4 = float(np.sum(np.abs(y4_collinear - c0_4 * x4) ** 2))
    assert q4 <= 1e-24


def _check_theorem3_unit() -> None:
    """Verify Theorem 3 exact boundary equality and all rejection branches."""
    x = np.array([3.0 + 4.0j, 5.0 - 2.0j], dtype=np.complex128)
    s = float(np.linalg.norm(x))
    W_E = np.array([10.0 + 1.0j, -4.0 + 7.0j, 2.0 - 6.0j], dtype=np.complex128)
    w_e_norm = float(np.linalg.norm(W_E))
    c_star = 1.2 - 0.3j
    B_A = 1.5
    B_E = 2.0
    # Construct e_A purely collinear with x (so Q = 0, |c0 - c_star| = B_A / s)
    b_E = np.array([1.0 + 0.0j, 1.0 + 0.0j, 1.0 + 0.0j], dtype=np.complex128)
    # Pick c0 - c_star aligned in phase with <W_E, p - b_E> after setting c_lam = c0 (lambda = 0)
    # Simpler exact worst-case check: pick arbitrary e_A of norm B_A aligned with x -> compute p, v=p-b_E,
    # then set C_E = p - (D/d)*v ONLY via true perturbation? Wait: u = (c0 - c_star)*W_E - e_E.
    # For collinear x, W_E = w * e_hat where ||e_hat||=1: take W_E proportional to v so triangle inequality is tight!
    W_E_tight = np.array([3.0 + 0j, 4.0 + 0j], dtype=np.complex128)  # norm 5
    b_E_tight = np.array([0.0 + 0j, 0.0 + 0j], dtype=np.complex128)
    c0_target = 10.0 + 0.0j
    e_A = (B_A / s) * x  # collinear with x, ||e_A|| = B_A, Q = 0, c0 - c_star = +B_A / s
    c_star_t = c0_target - (B_A / s)
    y_t = c_star_t * x + e_A  # so c0 = c0_target exactly
    p_t = c0_target * W_E_tight  # norm 50
    v_t = p_t - b_E_tight
    d_t = float(np.linalg.norm(v_t))  # 50
    # Choose e_E = -(B_E / d_t) * v_t so u = (c0 - c_star)*W_E - e_E = ((B_A/s)*5 + B_E) * (v_t/d_t) = (D/d_t)*v_t
    e_E = -(B_E / d_t) * v_t
    C_E_t = c_star_t * W_E_tight + e_E

    out = predictor.u5_safe_shrinkage_core(
        x=x, y=y_t, W_E=W_E_tight, b_E=b_E_tight, s_min=1.0, B_A=B_A, B_E=B_E, lambda_reg=0.0, mu_prior=0.0j
    )
    cert = out["certificate"]
    c_hat = out["prediction"]
    actual_diff = float(np.sum(np.abs(c_hat - C_E_t) ** 2) - np.sum(np.abs(b_E_tight - C_E_t) ** 2))
    ub = cert["certified_upper_bound_loss_diff"]
    assert cert["alpha_safe"] > 0.5
    assert abs(actual_diff - ub) <= 1e-9, f"Expected tight equality: actual={actual_diff}, ub={ub}"

    # Rejection branch 1: d == 0
    out_d0 = predictor.u5_safe_shrinkage_core(
        x=x, y=y_t, W_E=W_E_tight, b_E=p_t, s_min=1.0, B_A=B_A, B_E=B_E, lambda_reg=0.0, mu_prior=0.0j
    )
    assert out_d0["certificate"]["alpha_safe"] == 0.0 and out_d0["certificate"]["fallback_used"]

    # Rejection branch 2: Q > B_A^2
    x_orth = np.array([-x[1].conjugate(), x[0].conjugate()], dtype=np.complex128)
    y_bad_q = c0_target * x + (2.0 * B_A / float(np.linalg.norm(x_orth))) * x_orth
    out_q = predictor.u5_safe_shrinkage_core(
        x=x, y=y_bad_q, W_E=W_E, b_E=b_E, s_min=1.0, B_A=B_A, B_E=B_E, lambda_reg=0.0, mu_prior=0.0j
    )
    assert not out_q["certificate"]["residual_pass"]
    assert out_q["certificate"]["alpha_safe"] == 0.0 and out_q["certificate"]["fallback_used"]

    # Rejection branch 3: safe cone fails (s <= s_min)
    out_cone = predictor.u5_safe_shrinkage_core(
        x=x, y=y_t, W_E=W_E, b_E=b_E, s_min=s + 1.0, B_A=B_A, B_E=B_E, lambda_reg=0.0, mu_prior=0.0j
    )
    assert not out_cone["certificate"]["cone_pass"]
    assert out_cone["certificate"]["alpha_safe"] == 0.0 and out_cone["certificate"]["fallback_used"]

    # Rejection branch 4: B_E is None (no external B_E)
    out_nobe = predictor.u5_safe_shrinkage_core(
        x=x, y=y_t, W_E=W_E, b_E=b_E, s_min=1.0, B_A=B_A, B_E=None, lambda_reg=0.0, mu_prior=0.0j
    )
    assert not out_nobe["certificate"]["B_E_available"]
    assert out_nobe["certificate"]["alpha_safe"] == 0.0 and out_nobe["certificate"]["fallback_used"]

    # Rejection branch 5: D >= d
    out_bigD = predictor.u5_safe_shrinkage_core(
        x=x, y=y_t, W_E=W_E_tight, b_E=b_E_tight, s_min=1.0, B_A=B_A, B_E=100.0, lambda_reg=0.0, mu_prior=0.0j
    )
    assert out_bigD["certificate"]["D"] >= out_bigD["certificate"]["d"]
    assert out_bigD["certificate"]["alpha_safe"] == 0.0 and out_bigD["certificate"]["fallback_used"]


def _check_theorem4_unit() -> None:
    """Verify Theorem 4 margin classification (> eps) & ordering (> 2*eps) with tie-maps-up."""
    thr = np.array([10.0, 20.0], dtype=np.float64)
    # Equality maps up (side="right")
    assert int(np.searchsorted(thr, 10.0, side="right")) == 1
    assert int(np.searchsorted(thr, 20.0, side="right")) == 2
    assert int(np.searchsorted(thr, np.nextafter(10.0, 0.0), side="right")) == 0

    rng = np.random.default_rng(12345)
    eps = 2.0
    pred = (rng.uniform(-25.0, 25.0, 500) + 1j * rng.uniform(-25.0, 25.0, 500)).astype(np.complex128)
    angles = rng.uniform(0.0, 2.0 * math.pi, 500)
    radii = rng.uniform(0.0, eps, 500)
    truth = pred + radii * np.exp(1j * angles)

    a_hat = np.abs(pred)
    a_tru = np.abs(truth)
    q_hat = np.searchsorted(thr, a_hat, side="right")
    q_tru = np.searchsorted(thr, a_tru, side="right")
    margin = np.minimum(np.abs(a_hat - thr[0]), np.abs(a_hat - thr[1]))
    assert np.all(q_hat[margin > eps] == q_tru[margin > eps])

    for i in range(0, 200, 2):
        j = i + 1
        if abs(a_hat[i] - a_hat[j]) > 2.0 * eps:
            assert (a_hat[i] > a_hat[j]) == (a_tru[i] > a_tru[j])


def _check_legacy_330c452_parity(full_results: dict[str, Any]) -> None:
    """Verify bit-exact parity against committed 330c452 CSI & GPT JSON baselines."""
    legacy_dir = _REPO_ROOT / "research" / "observation_to_operator" / "real_replay"
    old_l2 = json.loads((legacy_dir / "csi_results.json").read_text(encoding="utf-8"))
    old_gpt = json.loads((legacy_dir / "csi_gpt_results.json").read_text(encoding="utf-8"))

    arm_map = {
        "old_weights": "old_weights",
        "late_one_bin": "unregularized_ls_AK",
        "flat_from_late": "flat_from_late",
        "erased": "zero",
        "halfband_rotated_plus_late": "halfband_rotated_plus_late",
    }

    ep1_u1 = full_results["endpoint1_complex_l2"]["U_K"]["K=1"]["arms"]
    for grp in ("all", "1", "2", "3"):
        for old_arm, new_arm in arm_map.items():
            ref = float(old_l2["relative_complex_l2"][grp][old_arm])
            got = float(ep1_u1[new_arm]["by_group"][grp]["relative_complex_l2"])
            if abs(got - ref) > 1e-12:
                raise AssertionError(f"Legacy L2 mismatch on {grp}/{old_arm}: got={got}, ref={ref}")

    ep2_leg = full_results["endpoint2_frozen_gpt"]["LEGACY_K1_754"]
    assert ep2_leg["panels"] == old_gpt["panels"] == 754
    assert ep2_leg["query_order_zero_based"] == old_gpt["query_order_zero_based"]
    assert ep2_leg["measured_target_histogram_with_panel_repetitions"] == old_gpt[
        "measured_target_histogram_with_panel_repetitions"
    ]
    for old_arm, new_arm in arm_map.items():
        for split in ("overall", "mode_1", "mode_2", "mode_3"):
            ref_s = old_gpt["results"][old_arm][split]
            got_s = ep2_leg["arms"][new_arm]["gpt_results"][split]
            assert got_s["unsorted_bins_correct"] == ref_s["unsorted_bins_correct"]
            assert got_s["gpt"]["full_panels_correct"] == ref_s["gpt"]["full_panels_correct"]
            assert got_s["gpt"]["rank_labels_correct"] == ref_s["gpt"]["rank_labels_correct"]
            assert got_s["gpt"]["correct_by_ascending_rank"] == ref_s["gpt"]["correct_by_ascending_rank"]
            assert got_s["gpt_vs_exact_sort_mismatched_labels"] == 0


def _check_no_forbidden_keys_recursive(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            if str(k).lower() in contracts.FORBIDDEN_EMIT_KEYS:
                raise AssertionError(f"Forbidden key `{k}` found in {ctx}")
            _check_no_forbidden_keys_recursive(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _check_no_forbidden_keys_recursive(v, f"{ctx}[{idx}]")


def run_check(*, data_path: Path | None = None, checkpoint_path: Path | None = None) -> dict[str, Any]:
    cfg = predictor.PreRegisteredConfig()
    raw_csi = predictor.load_csi_data(data_path)
    frames = predictor.parse_intel5300_frames(raw_csi)
    _, test_records = predictor.extract_mode_splits(frames)

    # 1. Unit & structural mathematical checks
    _check_zero_lookahead_isolation(test_records, cfg)
    _check_theorem1_and_theorem2(test_records, cfg)
    _check_theorem3_unit()
    _check_theorem4_unit()

    # 2. Full live deterministic recomputation
    live_emit, live_results = eval_dual.evaluate_all(
        data_path=data_path, checkpoint_path=checkpoint_path, config=cfg
    )
    _check_legacy_330c452_parity(live_results)

    # 3. Verify all scientific invariants across E_COMMON and U_K
    assert live_results["shared_predictor_parity"]["all_matched"] is True
    for dom in ("E_COMMON", "U_K"):
        for k in (1, 2, 3, 4):
            k_key = f"K={k}"
            ep1 = live_results["endpoint1_complex_l2"][dom][k_key]
            assert ep1["shape_identifiability"] == ("UNIDENTIFIABLE" if k == 1 else "IDENTIFIABLE_PARTIAL")
            for arm, a_info in ep1["arms"].items():
                g_all = a_info["by_group"]["all"]
                assert g_all["theorem3_violations"] == 0
            # Strict no-external-BE arms: 0 NT, 100% fallback across all K
            for strict_arm in ("safe_no_external_BE_flat", "safe_no_external_BE_anchor_interp"):
                g_all = ep1["arms"][strict_arm]["by_group"]["all"]
                assert g_all["negative_transfer_count"] == 0
                assert g_all["fallback_count"] == 26
            # Primary locked physics-budgeted arms at K >= 2: 0 negative transfer on Intel 5300 trace
            if k >= 2:
                for prim_arm in ("u5_safe_flat", "u5_safe_anchor_interp", "u5_safe_flat_ls"):
                    g_all = ep1["arms"][prim_arm]["by_group"]["all"]
                    assert g_all["negative_transfer_count"] == 0

    for k in (1, 2, 3, 4):
        ep2 = live_results["endpoint2_frozen_gpt"]["E_COMMON"][f"K={k}"]["arms"]
        for arm, a_info in ep2.items():
            for split_data in a_info["gpt_results"].values():
                assert split_data["gpt_vs_exact_sort_mismatched_labels"] == 0
            tm = a_info["theorem4_margins"]
            for reg in (tm["causal_l2_worst"], tm["causal_per_bin_budget"]):
                assert reg["thm4_class_violations"] == 0
                assert reg["thm4_pair_violations"] == 0
                assert reg["thm4_panel_violations"] == 0
            for reg in tm["uniform_threshold_gap_sweep"].values():
                assert reg["thm4_class_violations"] == 0
                assert reg["thm4_pair_violations"] == 0
                assert reg["thm4_panel_violations"] == 0

    # 4. On-disk deterministic match for csi_emit_predictions.json and csi_results.json
    emit_path = _THIS_DIR / "csi_emit_predictions.json"
    results_path = _THIS_DIR / "csi_results.json"
    manifest_path = _THIS_DIR / "csi_emit_manifest.json"
    for req_path in (emit_path, results_path, manifest_path):
        if not req_path.is_file():
            raise FileNotFoundError(f"Missing required Step 1A artifact: {req_path.name}")

    disk_emit = json.loads(emit_path.read_text(encoding="utf-8"))
    disk_results = json.loads(results_path.read_text(encoding="utf-8"))
    _check_no_forbidden_keys_recursive(disk_emit, "csi_emit_predictions")
    _check_no_forbidden_keys_recursive(disk_results, "csi_results")

    if contracts.canonical_json_bytes(live_emit) != contracts.canonical_json_bytes(disk_emit):
        raise AssertionError("On-disk csi_emit_predictions.json does not match deterministic live recomputation")
    if contracts.canonical_json_bytes(live_results) != contracts.canonical_json_bytes(disk_results):
        raise AssertionError("On-disk csi_results.json does not match deterministic live recomputation")

    # 5. Stage 10 manifest validation, Stage 9A immutability, and zero-leak hygiene
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    val_res = contracts.validate_emit_manifest(manifest, base_dir=_REPO_ROOT, check_hashes=True)
    immut_res = contracts.verify_stage9a_frozen(_REPO_ROOT)
    hyg_res = contracts.check_hygiene(_THIS_DIR, repo_root=_REPO_ROOT)
    if hyg_res["hygiene_hits"] != 0:
        raise AssertionError(f"Hygiene violations in research/stage10/csi: {hyg_res['hits']}")

    return {
        "status": "PASS",
        "zero_lookahead": True,
        "theorems_1_to_4_unit_and_live": True,
        "legacy_330c452_parity": True,
        "shared_predictor_parity_entries": live_results["shared_predictor_parity"]["checked_entries"],
        "manifest_digest_sha256": val_res["emit_digest_sha256"],
        "stage9a_tree_oid": immut_res["head_tree_oid"],
        "hygiene_hits": hyg_res["hygiene_hits"],
        "files_scanned": hyg_res["files_scanned"],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Run full verification suite and exit non-zero on failure")
    parser.add_argument("--data", type=Path, help="Optional path to pinned log.all_csi.6.7.6")
    parser.add_argument("--checkpoint", type=Path, help="Optional path to pinned gpt-nano-sort-model.json")
    args = parser.parse_args()
    if not args.check:
        parser.error("Pass --check to execute the verification suite")
    summary = run_check(data_path=args.data, checkpoint_path=args.checkpoint)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
