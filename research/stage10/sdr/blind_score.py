"""Standalone isolated blind scorer for Stage 10 Step 1B Real SDR Causal Replay.

Enforcement Order (Strict Blind Boundary)
-----------------------------------------
1. Load ``sdr_emit_manifest.json`` and verify EVERY emit artifact's SHA-256 digest,
   byte size, canonical manifest digest, and purity via ``contracts.validate_emit_manifest``.
2. Verify every single JSONL row in every emit file contains ZERO forbidden truth/payoff keys.
3. ONLY after steps 1-2 pass, open ``truth_isolated.json`` and compute exact Natural Arm
   and Controlled Digital Intervention Arm metrics.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import sys
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
from scipy.stats import t as student_t

SDR_DIR = Path(__file__).resolve().parent
REPO_ROOT = SDR_DIR.parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage10.common import contracts  # noqa: E402

LN2 = math.log(2.0)
BOOT_DRAWS = 10_000
BOOT_SEED = 101010


# ---------------------------------------------------------------------------
# Strict emit purity & SHA-256 verification
# ---------------------------------------------------------------------------


def _scan_no_forbidden_keys(obj: Any, ctx: str) -> None:
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            if str(k).lower() in contracts.FORBIDDEN_EMIT_KEYS:
                raise ValueError(f"Forbidden truth/payoff key `{k}` detected in emit stream at {ctx}")
            _scan_no_forbidden_keys(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _scan_no_forbidden_keys(v, f"{ctx}[{idx}]")


def _load_jsonl_checked(path: Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    with path.open("r", encoding="utf-8") as fh:
        for line_no, line in enumerate(fh, start=1):
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            _scan_no_forbidden_keys(obj, f"{path.name}:{line_no}")
            contracts.check_finite_json(obj, f"{path.name}:{line_no}")
            rows.append(obj)
    return rows


def verify_manifest_and_load_emits(
    manifest_path: Path,
    base_dir: Path,
) -> tuple[dict[str, Any], dict[str, list[dict[str, Any]]], dict[str, Any]]:
    """Verify manifest SHA-256 digests and load all emit streams BEFORE touching truth."""
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    val = contracts.validate_emit_manifest(manifest, base_dir=base_dir, check_hashes=True)

    by_role: dict[str, Path] = {}
    for art in manifest["artifacts"]:
        by_role[str(art["role"])] = (base_dir / str(art["path"])).resolve()

    required_roles = ("emit_ofdm", "emit_pluto", "emit_cttc", "emit_controlled", "controlled_manifest")
    for role in required_roles:
        if role not in by_role:
            raise ValueError(f"Missing required artifact role `{role}` in sdr_emit_manifest.json")

    emits = {
        "ofdm": _load_jsonl_checked(by_role["emit_ofdm"]),
        "pluto": _load_jsonl_checked(by_role["emit_pluto"]),
        "cttc": _load_jsonl_checked(by_role["emit_cttc"]),
        "controlled": _load_jsonl_checked(by_role["emit_controlled"]),
    }
    ctrl_manifest = json.loads(by_role["controlled_manifest"].read_text(encoding="utf-8"))
    _scan_no_forbidden_keys(ctrl_manifest, "controlled_manifest")
    return manifest, emits, {"validation": val, "controlled_manifest": ctrl_manifest}


# ---------------------------------------------------------------------------
# Exact binary scoring & cluster statistical helpers
# ---------------------------------------------------------------------------


def score_probs_against_bits(probs: np.ndarray, bits: np.ndarray) -> dict[str, Any]:
    """Exact bit-level NLL (nat/bit) and BER (tie-randomized & >=0.5)."""
    p = np.asarray(probs, dtype=np.float64).ravel()
    b = np.asarray(bits, dtype=np.int64).ravel()
    if p.shape != b.shape or len(p) == 0:
        return {"bits": 0, "nll": 0.0, "ber": 0.0, "acc": 0.0, "ber_ge_half": 0.0, "ties": 0}
    p_clip = np.clip(p, 1e-15, 1.0 - 1e-15)
    nll_arr = -(b * np.log(p_clip) + (1 - b) * np.log(1.0 - p_clip))
    ties = np.isclose(p, 0.5, atol=1e-12)
    err_non_tie = ((p > 0.5).astype(np.int64) != b) & (~ties)
    ber_tie_rand = float((np.sum(err_non_tie) + 0.5 * np.sum(ties)) / len(b))
    ber_ge_half = float(np.mean((p >= 0.5).astype(np.int64) != b))
    return {
        "bits": int(len(b)),
        "nll": float(np.mean(nll_arr)),
        "ber": ber_tie_rand,
        "acc": float(1.0 - ber_tie_rand),
        "ber_ge_half": ber_ge_half,
        "ties": int(np.sum(ties)),
    }


def cluster_paired_stats(deltas: Sequence[float], seed: int = BOOT_SEED) -> dict[str, Any]:
    """Capture-level (G=9) paired Student-t 95% LCB, 10k bootstrap LCB, and exact 2^G sign-flip p."""
    d = np.asarray(deltas, dtype=np.float64)
    g = len(d)
    mean_d = float(np.mean(d))
    sd_d = float(np.std(d, ddof=1)) if g > 1 else 0.0
    se_d = sd_d / math.sqrt(g) if g > 1 else 0.0
    t_crit = float(student_t.ppf(0.95, df=g - 1)) if g > 1 else 0.0
    t_lcb95 = mean_d - t_crit * se_d
    t_ucb95 = mean_d + t_crit * se_d

    rng = np.random.default_rng(seed)
    boot_idx = rng.integers(0, g, size=(BOOT_DRAWS, g))
    boot_means = np.mean(d[boot_idx], axis=1)
    boot_lcb95 = float(np.quantile(boot_means, 0.05))
    boot_ucb95 = float(np.quantile(boot_means, 0.95))

    # Exact 2^G sign-flip one-sided p-value (H1: mean > 0)
    if g <= 16:
        signs = np.array(list(itertools.product((-1.0, 1.0), repeat=g)), dtype=np.float64)
        perm_means = (signs @ d) / float(g)
        p_one_sided = float(np.mean(perm_means >= mean_d - 1e-15))
        p_two_sided = float(np.mean(np.abs(perm_means) >= abs(mean_d) - 1e-15))
    else:
        p_one_sided = 1.0
        p_two_sided = 1.0

    return {
        "n_clusters": int(g),
        "mean_delta": mean_d,
        "std_delta": sd_d,
        "se_delta": se_d,
        "student_t_lcb95": float(t_lcb95),
        "student_t_ucb95": float(t_ucb95),
        "boot_lcb95": boot_lcb95,
        "boot_ucb95": boot_ucb95,
        "sign_flip_p_one_sided": p_one_sided,
        "sign_flip_p_two_sided": p_two_sided,
        "positive_clusters": int(np.sum(d > 0.0)),
        "negative_clusters": int(np.sum(d < 0.0)),
    }


def three_way_verdict(stat_nll_gain: Mapping[str, Any], stat_acc_gain: Mapping[str, Any]) -> str:
    """Honest three-way verdict preserving INCONCLUSIVE when underpowered."""
    nll_pass = (
        stat_nll_gain["student_t_lcb95"] > 0.0
        and stat_nll_gain["boot_lcb95"] > 0.0
        and stat_nll_gain["sign_flip_p_one_sided"] < 0.05
    )
    acc_pass = (
        stat_acc_gain["student_t_lcb95"] > 0.0
        and stat_acc_gain["boot_lcb95"] > 0.0
        and stat_acc_gain["sign_flip_p_one_sided"] < 0.05
    )
    if nll_pass and acc_pass:
        return "PASS"
    if stat_acc_gain["student_t_ucb95"] < -0.002 or stat_nll_gain["student_t_ucb95"] < -0.005:
        return "FAIL"
    return "INCONCLUSIVE"


# ---------------------------------------------------------------------------
# 1. Score 435 MHz OFDM Per-TTI Causal Replay
# ---------------------------------------------------------------------------


def score_ofdm(
    emit_rows: Sequence[Mapping[str, Any]],
    ofdm_truth: Mapping[str, Any],
    ofdm_meta: Mapping[str, Any],
) -> dict[str, Any]:
    by_tti_truth = ofdm_truth["by_tti"]
    car4_pos = [int(x) for x in ofdm_truth["carriers_4_used_pos"]]
    models = (
        "online_u5_relock_fused",
        "online_u5_relock_shape",
        "frozen_old_pretest",
        "frozen_old_preburst",
        "same_budget_new_pilot_only",
        "constant_abstain",
    )

    rows_sorted = sorted(emit_rows, key=lambda r: int(r["tti"]))
    if len(rows_sorted) != 240 or rows_sorted[0]["tti"] != 502 or rows_sorted[-1]["tti"] != 741:
        raise ValueError(f"Expected 240 OFDM test TTIs (502..741), got {len(rows_sorted)}")

    # Identify burst abstention & first post-burst relock TTI (> 665)
    burst_rows = [r for r in rows_sorted if 655 <= int(r["tti"]) <= 665]
    first_burst_abstain_tti = next((int(r["tti"]) for r in burst_rows if r["abstained"]), None)
    post_burst_relocks = [int(r["tti"]) for r in rows_sorted if int(r["tti"]) > 665 and r["relocked_here"]]
    burst_relock_tti = post_burst_relocks[0] if post_burst_relocks else None

    relock_events = ofdm_meta.get("relock_events", [])
    burst_relock_event = next(
        (e for e in relock_events if burst_relock_tti is not None and int(e["relock_tti"]) == burst_relock_tti),
        None,
    )

    def eval_span(subset: Sequence[Mapping[str, Any]], use_4car: bool = False) -> dict[str, Any]:
        if not subset:
            return {"tti_count": 0, "coverage": 0.0, "abstain_rate": 0.0, "models": {}}
        n_tti = len(subset)
        acc_rows = [r for r in subset if not r["abstained"]]
        cov = float(len(acc_rows) / n_tti)
        out_models: dict[str, Any] = {}
        for m in models:
            p_all = []
            b_all = []
            p_acc = []
            b_acc = []
            for r in subset:
                t_key = str(int(r["tti"]))
                b_vec = by_tti_truth[t_key]["sym8_used_bit0"]
                p_vec = r["probs"][m]
                if use_4car:
                    b_vec = [b_vec[i] for i in car4_pos]
                    p_vec = [p_vec[i] for i in car4_pos]
                p_all.extend(p_vec)
                b_all.extend(b_vec)
                if not r["abstained"]:
                    p_acc.extend(p_vec)
                    b_acc.extend(b_vec)
            full_sc = score_probs_against_bits(np.asarray(p_all), np.asarray(b_all))
            acc_sc = score_probs_against_bits(np.asarray(p_acc), np.asarray(b_acc)) if p_acc else None
            out_models[m] = {
                "full_stream": full_sc,
                "accepted_only": acc_sc,
            }
        return {
            "tti_count": n_tti,
            "tti_range": [int(subset[0]["tti"]), int(subset[-1]["tti"])],
            "accepted_ttis": len(acc_rows),
            "abstained_ttis": n_tti - len(acc_rows),
            "coverage": cov,
            "abstain_rate": float(1.0 - cov),
            "mean_alpha_safe_accepted": float(np.mean([r["alpha_safe"] for r in acc_rows])) if acc_rows else 0.0,
            "models": out_models,
        }

    spans_def: dict[str, list[Mapping[str, Any]]] = {
        "full_test_502_741": rows_sorted,
        "pre_burst_502_654": [r for r in rows_sorted if 502 <= int(r["tti"]) <= 654],
        "pre_burst_635_654": [r for r in rows_sorted if 635 <= int(r["tti"]) <= 654],
        "burst_655_665": burst_rows,
        "post_burst_all_666_741": [r for r in rows_sorted if int(r["tti"]) >= 666],
    }
    if burst_relock_tti is not None:
        spans_def["post_burst_transition_666_to_relock"] = [
            r for r in rows_sorted if 666 <= int(r["tti"]) <= burst_relock_tti
        ]
        spans_def["post_relock_unseen_gt_relock_to_741"] = [
            r for r in rows_sorted if int(r["tti"]) > burst_relock_tti
        ]
        spans_def["post_relock_unseen_gt_relock_to_685"] = [
            r for r in rows_sorted if burst_relock_tti < int(r["tti"]) <= 685
        ]

    spans_101 = {name: eval_span(sub, use_4car=False) for name, sub in spans_def.items()}
    spans_4car = {name: eval_span(sub, use_4car=True) for name, sub in spans_def.items()}

    # Build faithful per-TTI event & recovery ledger on TTI 650..676 (and burst 655..665)
    ledger_650_676: list[dict[str, Any]] = []
    for r in rows_sorted:
        t = int(r["tti"])
        if 650 <= t <= 676:
            b_vec = np.asarray(by_tti_truth[str(t)]["sym8_used_bit0"], dtype=np.int64)
            per_m = {}
            for m in ("online_u5_relock_fused", "online_u5_relock_shape", "frozen_old_preburst", "same_budget_new_pilot_only", "constant_abstain"):
                sc = score_probs_against_bits(np.asarray(r["probs"][m]), b_vec)
                per_m[m] = {"nll": round(sc["nll"], 6), "ber": round(sc["ber"], 6)}
            ledger_650_676.append(
                {
                    "tti": t,
                    "state": r["state"],
                    "abstained": r["abstained"],
                    "relocked_here": r["relocked_here"],
                    "reacq_action": r["reacq_action"],
                    "operator_version": r["operator_version"],
                    "eo_score": r["eo_score"],
                    "Q_norm": r["Q_norm"],
                    "cone_pass": r["cone_pass"],
                    "alpha_safe": r["alpha_safe"],
                    "gain_innov_mag": r["gain_innov_mag"],
                    "gain_innov_ang": r["gain_innov_ang"],
                    "triggers": r["triggers"],
                    "metrics_101sc": per_m,
                }
            )

    # Compute exact post-relock unseen recovery gains (strictly TTI > burst_relock_tti!)
    recovery_gains: dict[str, Any] = {
        "burst_detected_any": bool(first_burst_abstain_tti is not None),
        "first_burst_abstain_tti": first_burst_abstain_tti,
        "burst_655_665_abstain_rate": spans_101["burst_655_665"]["abstain_rate"],
        "pre_burst_502_654_false_alarm_rate": spans_101["pre_burst_502_654"]["abstain_rate"],
        "pre_burst_635_654_false_alarm_rate": spans_101["pre_burst_635_654"]["abstain_rate"],
        "burst_relock_tti": burst_relock_tti,
        "burst_relock_event": burst_relock_event,
        "isolated_tti666_abstained_no_premature_relock": bool(
            next((r["abstained"] and not r["relocked_here"] for r in rows_sorted if int(r["tti"]) == 666), False)
        ),
    }

    if burst_relock_tti is not None:
        unseen = spans_101["post_relock_unseen_gt_relock_to_741"]["models"]
        unseen_685 = spans_101["post_relock_unseen_gt_relock_to_685"]["models"]
        for label, bucket in (("post_relock_unseen_to_741", unseen), ("post_relock_unseen_to_685", unseen_685)):
            gains_block = {}
            for cand in ("online_u5_relock_fused", "online_u5_relock_shape"):
                c_nll = bucket[cand]["full_stream"]["nll"]
                c_ber = bucket[cand]["full_stream"]["ber"]
                gains_block[cand] = {
                    "nll": c_nll,
                    "ber": c_ber,
                    "nll_gain_vs_frozen_old_preburst": float(bucket["frozen_old_preburst"]["full_stream"]["nll"] - c_nll),
                    "nll_gain_vs_frozen_old_pretest": float(bucket["frozen_old_pretest"]["full_stream"]["nll"] - c_nll),
                    "nll_gain_vs_constant_abstain": float(LN2 - c_nll),
                    "nll_gain_vs_same_budget_new_pilot_only": float(bucket["same_budget_new_pilot_only"]["full_stream"]["nll"] - c_nll),
                    "ber_gain_vs_frozen_old_preburst": float(bucket["frozen_old_preburst"]["full_stream"]["ber"] - c_ber),
                    "ber_gain_vs_constant_abstain": float(0.5 - c_ber),
                    "ber_gain_vs_same_budget_new_pilot_only": float(bucket["same_budget_new_pilot_only"]["full_stream"]["ber"] - c_ber),
                }
            recovery_gains[label] = gains_block

    return {
        "capture_id": "ofdm_435",
        "calibration": ofdm_meta.get("calibration", {}),
        "relock_events_in_test": relock_events,
        "recovery_summary": recovery_gains,
        "spans_sym8_all_101sc_bit0": spans_101,
        "spans_sym8_4car_subset_bit0": spans_4car,
        "per_tti_ledger_650_676": ledger_650_676,
    }


# ---------------------------------------------------------------------------
# 2. Score Pluto 850 MHz (Causal Lock vs Offline Upper Bound + Position Prior)
# ---------------------------------------------------------------------------


def score_pluto(
    emit_rows: Sequence[Mapping[str, Any]],
    pluto_truth: Mapping[str, Any],
    lock_audit: Mapping[str, Any],
) -> dict[str, Any]:
    by_pair = pluto_truth["by_pair"]
    models = (
        "frozen_old",
        "new_pilot_only",
        "u5_safe_gated",
        "u5_phase_tracked",
        "position_prior_control",
        "constant_abstain",
    )

    by_mode: dict[str, list[Mapping[str, Any]]] = {}
    for r in emit_rows:
        by_mode.setdefault(str(r["sync_mode"]), []).append(r)

    results_by_mode: dict[str, Any] = {}
    for mode_name, rows in by_mode.items():
        rows_sorted = sorted(rows, key=lambda r: str(r["pair_id"]))
        n_rows = len(rows_sorted)
        causal_ok_count = sum(1 for r in rows_sorted if r["causal_lock_ok"])
        abstain_count = sum(1 for r in rows_sorted if r["abstained"])
        margins = [int(r["causal_margin_samples"]) for r in rows_sorted]
        alphas = [float(r["alpha_safe"]) for r in rows_sorted]
        fallback_rate = float(np.mean([float(r["alpha_safe"]) <= 1e-12 for r in rows_sorted]))

        model_scores: dict[str, Any] = {}
        for m in models:
            p_all = []
            b_all = []
            for r in rows_sorted:
                p_all.extend(r["probs"][m])
                b_all.extend(by_pair[r["pair_id"]]["bits"])
            model_scores[m] = score_probs_against_bits(np.asarray(p_all), np.asarray(b_all))

        results_by_mode[mode_name] = {
            "role": "primary_online_causal" if mode_name == "causal_lock" else "offline_upper_bound_x2920",
            "n_pairs": n_rows,
            "abstained_pairs": abstain_count,
            "causal_lock_ok_count": causal_ok_count,
            "causal_lock_ok_rate": float(causal_ok_count / max(n_rows, 1)),
            "causal_margin_min_samples": int(min(margins)) if margins else -1,
            "causal_margin_median_samples": float(np.median(margins)) if margins else -1.0,
            "mean_alpha_safe": float(np.mean(alphas)) if alphas else 0.0,
            "fallback_rate": fallback_rate,
            "models": model_scores,
        }

    return {
        "capture_id": "pluto_850",
        "lock_audit": dict(lock_audit),
        "by_sync_mode": results_by_mode,
    }


# ---------------------------------------------------------------------------
# 3. Score CTTC X310 (9 Captures Individually & Pooled + Cluster Verdict)
# ---------------------------------------------------------------------------


def score_cttc(
    emit_rows: Sequence[Mapping[str, Any]],
    cttc_truth: Mapping[str, Any],
    sync_audit: Mapping[str, Any],
) -> dict[str, Any]:
    capture_order = list(cttc_truth["captures"])
    by_cap_truth = cttc_truth["by_capture"]
    models = (
        "frozen_old",
        "new_pilot_only",
        "u5_safe_gated",
        "ungated_phase_track",
        "swapped_old_control",
        "constant_abstain",
    )

    by_mode: dict[str, dict[str, list[Mapping[str, Any]]]] = {}
    for r in emit_rows:
        by_mode.setdefault(str(r["sync_mode"]), {}).setdefault(str(r["capture_id"]), []).append(r)

    results_by_mode: dict[str, Any] = {}
    for mode_name in ("causal_sync", "offline_upper_bound"):
        per_cap: dict[str, Any] = {}
        pooled_p: dict[str, list[float]] = {m: [] for m in models}
        pooled_b: list[int] = []

        cap_deltas_u5_vs_new_nll: list[float] = []
        cap_deltas_u5_vs_new_acc: list[float] = []
        cap_deltas_u5_vs_old_nll: list[float] = []
        cap_deltas_u5_vs_old_acc: list[float] = []
        cap_deltas_u5_vs_swap_nll: list[float] = []
        cap_deltas_u5_vs_swap_acc: list[float] = []
        cap_deltas_u5_vs_ungated_nll: list[float] = []
        cap_deltas_u5_vs_ungated_acc: list[float] = []

        for cid in capture_order:
            rows = sorted(by_mode[mode_name][cid], key=lambda r: str(r["packet_id"]))
            truth_pkts = by_cap_truth[cid]["packets"]
            b_cap: list[int] = []
            for r in rows:
                b_cap.extend(truth_pkts[r["packet_id"]]["bits"])
            b_cap_arr = np.asarray(b_cap, dtype=np.int64)
            pooled_b.extend(b_cap)

            m_scores: dict[str, Any] = {}
            for m in models:
                p_cap: list[float] = []
                for r in rows:
                    p_cap.extend(r["probs"][m])
                pooled_p[m].extend(p_cap)
                m_scores[m] = score_probs_against_bits(np.asarray(p_cap), b_cap_arr)

            alphas = [float(r["alpha_safe"]) for r in rows]
            fb_rate = float(np.mean([a <= 1e-12 for a in alphas]))
            cone_pass_rate = float(np.mean([bool(r["cone_pass"]) for r in rows]))

            d_new_nll = float(m_scores["new_pilot_only"]["nll"] - m_scores["u5_safe_gated"]["nll"])
            d_new_acc = float(m_scores["u5_safe_gated"]["acc"] - m_scores["new_pilot_only"]["acc"])
            d_old_nll = float(m_scores["frozen_old"]["nll"] - m_scores["u5_safe_gated"]["nll"])
            d_old_acc = float(m_scores["u5_safe_gated"]["acc"] - m_scores["frozen_old"]["acc"])
            d_swap_nll = float(m_scores["swapped_old_control"]["nll"] - m_scores["u5_safe_gated"]["nll"])
            d_swap_acc = float(m_scores["u5_safe_gated"]["acc"] - m_scores["swapped_old_control"]["acc"])
            d_ung_nll = float(m_scores["ungated_phase_track"]["nll"] - m_scores["u5_safe_gated"]["nll"])
            d_ung_acc = float(m_scores["u5_safe_gated"]["acc"] - m_scores["ungated_phase_track"]["acc"])

            cap_deltas_u5_vs_new_nll.append(d_new_nll)
            cap_deltas_u5_vs_new_acc.append(d_new_acc)
            cap_deltas_u5_vs_old_nll.append(d_old_nll)
            cap_deltas_u5_vs_old_acc.append(d_old_acc)
            cap_deltas_u5_vs_swap_nll.append(d_swap_nll)
            cap_deltas_u5_vs_swap_acc.append(d_swap_acc)
            cap_deltas_u5_vs_ungated_nll.append(d_ung_nll)
            cap_deltas_u5_vs_ungated_acc.append(d_ung_acc)

            per_cap[cid] = {
                "n_packets": len(rows),
                "n_bits": int(len(b_cap)),
                "bit_alignment": int(by_cap_truth[cid]["bit_alignment"]),
                "mean_alpha_safe": float(np.mean(alphas)),
                "fallback_rate": fb_rate,
                "cone_pass_rate": cone_pass_rate,
                "models": m_scores,
                "deltas_u5_safe_gated": {
                    "nll_gain_vs_new_pilot_only": d_new_nll,
                    "acc_gain_vs_new_pilot_only": d_new_acc,
                    "nll_gain_vs_frozen_old": d_old_nll,
                    "acc_gain_vs_frozen_old": d_old_acc,
                    "nll_gain_vs_swapped_old": d_swap_nll,
                    "acc_gain_vs_swapped_old": d_swap_acc,
                    "nll_gain_vs_ungated_phase_track": d_ung_nll,
                    "acc_gain_vs_ungated_phase_track": d_ung_acc,
                },
            }

        pooled_b_arr = np.asarray(pooled_b, dtype=np.int64)
        pooled_models = {
            m: score_probs_against_bits(np.asarray(pooled_p[m]), pooled_b_arr) for m in models
        }
        # Equal-weight capture macro averages
        macro_models = {
            m: {
                "nll_macro_9cap": float(np.mean([per_cap[cid]["models"][m]["nll"] for cid in capture_order])),
                "acc_macro_9cap": float(np.mean([per_cap[cid]["models"][m]["acc"] for cid in capture_order])),
                "ber_macro_9cap": float(np.mean([per_cap[cid]["models"][m]["ber"] for cid in capture_order])),
            }
            for m in models
        }

        stats_vs_new_nll = cluster_paired_stats(cap_deltas_u5_vs_new_nll)
        stats_vs_new_acc = cluster_paired_stats(cap_deltas_u5_vs_new_acc)
        stats_vs_old_nll = cluster_paired_stats(cap_deltas_u5_vs_old_nll)
        stats_vs_old_acc = cluster_paired_stats(cap_deltas_u5_vs_old_acc)
        stats_vs_swap_nll = cluster_paired_stats(cap_deltas_u5_vs_swap_nll)
        stats_vs_swap_acc = cluster_paired_stats(cap_deltas_u5_vs_swap_acc)
        stats_vs_ung_nll = cluster_paired_stats(cap_deltas_u5_vs_ungated_nll)
        stats_vs_ung_acc = cluster_paired_stats(cap_deltas_u5_vs_ungated_acc)

        verdict_vs_new = three_way_verdict(stats_vs_new_nll, stats_vs_new_acc)
        verdict_vs_old = three_way_verdict(stats_vs_old_nll, stats_vs_old_acc)
        verdict_vs_swap = three_way_verdict(stats_vs_swap_nll, stats_vs_swap_acc)
        overall_natural_verdict = (
            "PASS"
            if (verdict_vs_new == "PASS" and verdict_vs_swap == "PASS")
            else ("FAIL" if (verdict_vs_new == "FAIL" or verdict_vs_swap == "FAIL") else "INCONCLUSIVE")
        )

        results_by_mode[mode_name] = {
            "role": "primary_online_causal_sync" if mode_name == "causal_sync" else "offline_upper_bound_stage9a_anchors",
            "n_captures": len(capture_order),
            "pooled_models": pooled_models,
            "macro_9cap_models": macro_models,
            "cluster_inference_9cap": {
                "u5_vs_new_pilot_only_nll_gain": stats_vs_new_nll,
                "u5_vs_new_pilot_only_acc_gain": stats_vs_new_acc,
                "u5_vs_frozen_old_nll_gain": stats_vs_old_nll,
                "u5_vs_frozen_old_acc_gain": stats_vs_old_acc,
                "u5_vs_swapped_old_nll_gain": stats_vs_swap_nll,
                "u5_vs_swapped_old_acc_gain": stats_vs_swap_acc,
                "u5_vs_ungated_phase_track_nll_gain": stats_vs_ung_nll,
                "u5_vs_ungated_phase_track_acc_gain": stats_vs_ung_acc,
            },
            "verdicts": {
                "u5_vs_new_pilot_only": verdict_vs_new,
                "u5_vs_frozen_old": verdict_vs_old,
                "u5_vs_swapped_old": verdict_vs_swap,
                "natural_arm_overall": overall_natural_verdict,
            },
            "per_capture": per_cap,
        }

    return {
        "sync_causality_audit": dict(sync_audit),
        "by_sync_mode": results_by_mode,
    }


# ---------------------------------------------------------------------------
# 4. Score Physically Separate Controlled Digital Intervention Arm
# ---------------------------------------------------------------------------


def score_controlled(
    ctrl_rows: Sequence[Mapping[str, Any]],
    truth: Mapping[str, Any],
    ctrl_manifest: Mapping[str, Any],
) -> dict[str, Any]:
    pluto_truth = truth["pluto"]["by_pair"]
    cttc_truth = truth["cttc"]["by_capture"]
    ofdm_truth = truth["ofdm"]["by_tti"]

    # Partition by corpus and condition
    pluto_by_cond: dict[str, list[Mapping[str, Any]]] = {}
    cttc_by_cond: dict[str, dict[str, list[Mapping[str, Any]]]] = {}
    ofdm_by_cond: dict[str, list[Mapping[str, Any]]] = {}

    for r in ctrl_rows:
        corpus = str(r["corpus"])
        cond = str(r["condition"])
        if corpus == "pluto":
            pluto_by_cond.setdefault(cond, []).append(r)
        elif corpus == "cttc":
            cttc_by_cond.setdefault(cond, {}).setdefault(str(r["capture_id"]), []).append(r)
        elif corpus == "ofdm_collinear_audit":
            ofdm_by_cond.setdefault(cond, []).append(r)

    # A. Pluto controlled paired scoring
    pluto_models = ("frozen_old", "new_pilot_only", "u5_safe_gated", "u5_phase_tracked", "position_prior_control")
    pluto_out: dict[str, Any] = {}
    for cond, rows in pluto_by_cond.items():
        rows_s = sorted(rows, key=lambda r: str(r["mother_record_id"]))
        b_all = np.asarray([b for r in rows_s for b in pluto_truth[r["mother_record_id"]]["bits"]], dtype=np.int64)
        m_res = {}
        for m in pluto_models:
            p_all = np.asarray([p for r in rows_s for p in r["probs"][m]], dtype=np.float64)
            m_res[m] = score_probs_against_bits(p_all, b_all)
        pluto_out[cond] = {
            "mother_records": len(rows_s),
            "mean_alpha_safe": float(np.mean([r["alpha_safe"] for r in rows_s])),
            "mean_alpha_phase_trk": float(np.mean([r["alpha_phase_trk"] for r in rows_s])),
            "mean_gain_innov_mag": float(np.mean([r["gain_innov_mag"] for r in rows_s])),
            "mean_gain_innov_ang": float(np.mean([r["gain_innov_ang"] for r in rows_s])),
            "models": m_res,
        }

    # Add exact mother-record paired deltas vs identity_sham for Pluto
    if "identity_sham" in pluto_out:
        sham_m = pluto_out["identity_sham"]["models"]
        for cond, block in pluto_out.items():
            if cond == "identity_sham":
                continue
            block["paired_delta_vs_identity_sham"] = {
                m: {
                    "acc_delta": float(block["models"][m]["acc"] - sham_m[m]["acc"]),
                    "nll_delta": float(block["models"][m]["nll"] - sham_m[m]["nll"]),
                }
                for m in pluto_models
            }

    # B. CTTC controlled paired scoring (9 captures individually + pooled + cluster stats)
    cttc_models = ("frozen_old", "new_pilot_only", "u5_safe_gated", "ungated_phase_track", "swapped_old_control")
    capture_order = list(truth["cttc"]["captures"])
    cttc_out: dict[str, Any] = {}
    for cond, by_cap in cttc_by_cond.items():
        per_cap: dict[str, Any] = {}
        pooled_p: dict[str, list[float]] = {m: [] for m in cttc_models}
        pooled_b: list[int] = []
        d_u5_vs_new_acc: list[float] = []
        d_u5_vs_new_nll: list[float] = []
        for cid in capture_order:
            rows_s = sorted(by_cap[cid], key=lambda r: str(r["mother_record_id"]))
            truth_pkts = cttc_truth[cid]["packets"]
            b_cap = [b for r in rows_s for b in truth_pkts[r["mother_record_id"]]["bits"]]
            pooled_b.extend(b_cap)
            b_arr = np.asarray(b_cap, dtype=np.int64)
            m_res = {}
            for m in cttc_models:
                p_cap = [p for r in rows_s for p in r["probs"][m]]
                pooled_p[m].extend(p_cap)
                m_res[m] = score_probs_against_bits(np.asarray(p_cap), b_arr)
            d_u5_vs_new_acc.append(float(m_res["u5_safe_gated"]["acc"] - m_res["new_pilot_only"]["acc"]))
            d_u5_vs_new_nll.append(float(m_res["new_pilot_only"]["nll"] - m_res["u5_safe_gated"]["nll"]))
            per_cap[cid] = {
                "mother_records": len(rows_s),
                "mean_alpha_safe": float(np.mean([r["alpha_safe"] for r in rows_s])),
                "mean_gain_innov_mag": float(np.mean([r["gain_innov_mag"] for r in rows_s])),
                "models": m_res,
            }
        pooled_b_arr = np.asarray(pooled_b, dtype=np.int64)
        cttc_out[cond] = {
            "mother_records_total": int(sum(per_cap[c]["mother_records"] for c in capture_order)),
            "pooled_models": {m: score_probs_against_bits(np.asarray(pooled_p[m]), pooled_b_arr) for m in cttc_models},
            "cluster_u5_vs_new_acc_gain": cluster_paired_stats(d_u5_vs_new_acc),
            "cluster_u5_vs_new_nll_gain": cluster_paired_stats(d_u5_vs_new_nll),
            "per_capture": per_cap,
        }

    if "identity_sham" in cttc_out:
        sham_pooled = cttc_out["identity_sham"]["pooled_models"]
        for cond, block in cttc_out.items():
            if cond == "identity_sham":
                continue
            block["paired_pooled_delta_vs_identity_sham"] = {
                m: {
                    "acc_delta": float(block["pooled_models"][m]["acc"] - sham_pooled[m]["acc"]),
                    "nll_delta": float(block["pooled_models"][m]["nll"] - sham_pooled[m]["nll"]),
                }
                for m in cttc_models
            }

    # C. OFDM controlled collinear pi-jump audit
    ofdm_out: dict[str, Any] = {}
    for cond, rows in ofdm_by_cond.items():
        rows_s = sorted(rows, key=lambda r: int(r["tti"]))
        b_all = np.asarray([b for r in rows_s for b in ofdm_truth[str(int(r["tti"]))]["sym8_used_bit0"]], dtype=np.int64)
        m_res = {}
        for m in ("old_uncorrected", "new_pilot_only", "gain_gated_abstain"):
            p_all = np.asarray([p for r in rows_s for p in r["probs"][m]], dtype=np.float64)
            m_res[m] = score_probs_against_bits(p_all, b_all)
        ofdm_out[cond] = {
            "mother_ttis": len(rows_s),
            "pure_Q_max": float(max(r["pure_Q"] for r in rows_s)),
            "pure_Q_norm_max": float(max(r["pure_Q_norm"] for r in rows_s)),
            "pure_trig_Q_rate": float(np.mean([bool(r["pure_trig_Q"]) for r in rows_s])),
            "pure_trig_gain_rate": float(np.mean([bool(r["pure_trig_gain"]) for r in rows_s])),
            "pure_conflict_rate": float(np.mean([bool(r["pure_conflict"]) for r in rows_s])),
            "mean_pure_gain_innov_mag": float(np.mean([float(r["pure_gain_innov_mag"]) for r in rows_s])),
            "mean_pure_gain_innov_ang": float(np.mean([float(r["pure_gain_innov_ang"]) for r in rows_s])),
            "prev_tti_trig_gain_rate": float(np.mean([bool(r["prev_tti_trig_gain"]) for r in rows_s])),
            "models": m_res,
        }

    return {
        "arm": "controlled_digital_intervention",
        "physically_separated_from_natural_arm": True,
        "physical_ici_caveat": ctrl_manifest.get("physical_ici_caveat", ""),
        "pluto": pluto_out,
        "cttc": cttc_out,
        "ofdm_collinear_pi_jump_audit": ofdm_out,
    }


# ---------------------------------------------------------------------------
# Standalone entry point
# ---------------------------------------------------------------------------


def run_blind_score(
    *,
    manifest_path: Path = SDR_DIR / "sdr_emit_manifest.json",
    truth_path: Path = SDR_DIR / "truth_isolated.json",
    base_dir: Path = REPO_ROOT,
    out_path: Path | None = SDR_DIR / "sdr_results.json",
) -> dict[str, Any]:
    """Verify emit SHA-256 digests first, then score against isolated truth."""
    manifest, emits, aux = verify_manifest_and_load_emits(manifest_path, base_dir)

    # Only now open physically isolated truth
    truth = json.loads(truth_path.read_text(encoding="utf-8"))
    meta = manifest.get("metadata", {})

    ofdm_res = score_ofdm(emits["ofdm"], truth["ofdm"], meta.get("ofdm", {}))
    pluto_res = score_pluto(emits["pluto"], truth["pluto"], meta.get("pluto_lock_audit", {}))
    cttc_res = score_cttc(emits["cttc"], truth["cttc"], meta.get("cttc_sync_audit", {}))
    ctrl_res = score_controlled(emits["controlled"], truth, aux["controlled_manifest"])

    results = {
        "schema_version": "stage10.sdr.results.v1",
        "stage": "stage10",
        "track": "sdr",
        "emit_manifest_digest_sha256": aux["validation"]["emit_digest_sha256"],
        "emit_artifacts_verified": aux["validation"]["artifact_count"],
        "truth_sha256": contracts.file_sha256(truth_path),
        "natural_unmodified_arm": {
            "ofdm_435": ofdm_res,
            "pluto_850": pluto_res,
            "cttc_x310": cttc_res,
        },
        "controlled_digital_intervention_arm": ctrl_res,
    }
    contracts.check_finite_json(results, "sdr_results")
    if out_path is not None:
        out_path.write_text(
            json.dumps(results, indent=2, sort_keys=True, allow_nan=False) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return results


def main() -> None:
    ap = argparse.ArgumentParser(description="Standalone blind scorer for Stage 10 Step 1B SDR.")
    ap.add_argument("--manifest", type=Path, default=SDR_DIR / "sdr_emit_manifest.json")
    ap.add_argument("--truth", type=Path, default=SDR_DIR / "truth_isolated.json")
    ap.add_argument("--base-dir", type=Path, default=REPO_ROOT)
    ap.add_argument("--out", type=Path, default=SDR_DIR / "sdr_results.json")
    args = ap.parse_args()
    res = run_blind_score(
        manifest_path=args.manifest,
        truth_path=args.truth,
        base_dir=args.base_dir,
        out_path=args.out,
    )
    print(
        json.dumps(
            {
                "ok": True,
                "emit_manifest_digest_sha256": res["emit_manifest_digest_sha256"],
                "emit_artifacts_verified": res["emit_artifacts_verified"],
                "results_sha256": contracts.file_sha256(args.out),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
