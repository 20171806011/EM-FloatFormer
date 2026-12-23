"""Stage 19 Locked 30-Slot Bonferroni Statistical Engine, Clopper-Pearson CIs, Power & CE Baselines.

Contract (PREREG_CONTRACT.zh.md & SPEC.md Section 7):
- Fixed divisor = `30`, `ALPHA_SLOT = 0.05 / 30 = 0.0016666666666666668`:
  1. 12 Absolute one-sided exact binomial slots: `{A (19A), B (19B)} x {B1, B_ABST, B2} x {upper, lower}`
     at `n=64, p0=0.80`: `k >= 61 -> PASS`, `k <= 40 -> FAIL`, `41..60 -> INCONCLUSIVE`.
  2. 9 Paired two-sided exact McNemar slots: `{B1, B_ABST, B2} x {A vs A0, B vs B0, B vs A}`:
     significant iff `p <= ALPHA_SLOT` AND `|w - l| >= 8` (reports direction & `[n11, n10, n01, n00]`).
  3. 2 Independent Direction slots (`DIR-64`): `{A, B}` (`Y2+Yrev+Ysame+Yinv == 64`, `both_legal >= 60`,
     `flips >= 48`, `Y2 - Yrev >= 16`, `Pr[Bin(flips, 0.5) >= Y2] <= ALPHA_SLOT`, `hard_controls_ok`).
  4. 7 Permanent placeholder slots: `p = 1.0` forever (`12 + 9 + 2 + 7 = 30`).
- Explicit binomial power calculator (`power_at_p090 ~ 10.6%` at `n=64, k>=61`).
- Explicit distinction of CE text baselines:
  `CE_TEXT_BASELINE_EMPIRICAL_2_1 = 0.318257` vs `CE_TEXT_BASELINE_BALANCED_BINARY = 0.346574`.
"""
from __future__ import annotations

import math
from typing import Any, Sequence

from research.stage18_operator_host.stats_30slot import (
    ALPHA_SLOT,
    MIN_MCNEMAR_ADVANTAGE,
    TARGET_P0,
    TOTAL_BONFERRONI_SLOTS,
    clopper_pearson_ci95,
    evaluate_absolute_30slot,
    evaluate_direction_panel_30slot,
    exact_binom_lower_tail,
    exact_binom_upper_tail,
    exact_mcnemar_30slot,
)

PANELS_S19: tuple[str, ...] = ("B1", "B_ABST", "B2")

# Empirical minimum CE for 2:1 known-question group with equal-weight [letter, perfect EOS]:
# 0.5 * (-(2/3)*ln(2/3) - (1/3)*ln(1/3)) = 0.31825715...
CE_TEXT_BASELINE_EMPIRICAL_2_1: float = 0.318257
# Balanced binary half-weight entropy for independent balanced marginal labels on unseen roots:
# 0.5 * ln(2) = 0.34657359...
CE_TEXT_BASELINE_BALANCED_BINARY: float = 0.346574


def binomial_power_at_rate(n: int = 64, p_true: float = 0.90, k_thresh: int = 61) -> float:
    """Compute exact Pr[Bin(n, p_true) >= k_thresh]."""
    return float(exact_binom_upper_tail(int(k_thresh), int(n), float(p_true)))


def ce_baseline_reference_note() -> dict[str, Any]:
    """Explicitly distinguish the two CE text baselines per PREREG_CONTRACT.zh.md."""
    return {
        "empirical_known_2_to_1_half_eos": CE_TEXT_BASELINE_EMPIRICAL_2_1,
        "empirical_formula": "0.5 * h(2/3) = 0.5 * (-(2/3)*ln(2/3) - (1/3)*ln(1/3))",
        "balanced_binary_unseen_half_eos": CE_TEXT_BASELINE_BALANCED_BINARY,
        "balanced_formula": "0.5 * ln(2)",
        "note": (
            "0.318257 applies to a known 2:1 question group with equal-weight letter + perfect EOS; "
            "0.346574 applies to independent balanced binary marginal labels on unseen roots."
        ),
    }


def _enrich_abs_with_power(entry: dict[str, Any]) -> dict[str, Any]:
    out = dict(entry)
    n = int(out.get("n_roots") or 64)
    pass_k = int(out.get("threshold_pass_k") or 61)
    p90 = binomial_power_at_rate(n=max(1, n), p_true=0.90, k_thresh=pass_k)
    obs_rate = out.get("strict_rate")
    p_obs = binomial_power_at_rate(n=max(1, n), p_true=float(obs_rate), k_thresh=pass_k) if obs_rate is not None else None
    out["power_at_p090"] = round(p90, 6)
    out["power_at_observed_rate"] = round(p_obs, 6) if p_obs is not None else None
    return out


def evaluate_s19_30slot_summary(
    *,
    arm_a_prod: dict[str, Any] | None = None,
    arm_b_prod: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate the complete locked 30-slot (`12 + 9 + 2 + 7`) Bonferroni statistical report."""
    # Extract A & A0
    a_main = (arm_a_prod or {}).get("arms", {}).get("A")
    a0_main = (arm_a_prod or {}).get("arms", {}).get("A0")
    a_hard_ok = bool((arm_a_prod or {}).get("hard_controls_ok", False)) if a_main is not None else False
    a_eng_ok = bool((a_main or {}).get("eng_8", {}).get("selective_readout_engineering_accepted", False))
    a_dir = (a_main or {}).get("dir_64")

    # Extract B & B0_ref
    b_main = (arm_b_prod or {}).get("arms", {}).get("B")
    b0_main = (arm_b_prod or {}).get("arms", {}).get("B0_ref")
    b_hard_ok = bool((arm_b_prod or {}).get("hard_controls_ok", False)) if b_main is not None else False
    b_eng_ok = bool((b_main or {}).get("eng_8", {}).get("selective_readout_engineering_accepted", False))
    b_dir = (b_main or {}).get("dir_64")

    # 1. 12 Absolute one-sided binomial slots: {A, B} x {B1, B_ABST, B2} x {upper, lower}
    abs_panels: dict[str, dict[str, Any]] = {}
    abs_12_slots: list[dict[str, Any]] = []
    for arm_lbl, arm_data, h_ok in (("A", a_main, a_hard_ok), ("B", b_main, b_hard_ok)):
        for p_name in PANELS_S19:
            ep = f"{arm_lbl}_{p_name}"
            rp = (arm_data or {}).get(p_name, {}).get("root_passes") if arm_data is not None else None
            ev = _enrich_abs_with_power(
                evaluate_absolute_30slot(ep, rp, hard_controls_ok=h_ok, not_run_status="NOT_RUN")
            )
            abs_panels[ep] = ev
            abs_12_slots.append(
                {
                    "slot_id": f"{ep}_upper",
                    "endpoint": ep,
                    "tail": "upper",
                    "status": ev["status"],
                    "verdict": ev["verdict"],
                    "p_value": ev["p_upper"],
                    "alpha_slot": ALPHA_SLOT,
                }
            )
            abs_12_slots.append(
                {
                    "slot_id": f"{ep}_lower",
                    "endpoint": ep,
                    "tail": "lower",
                    "status": ev["status"],
                    "verdict": ev["verdict"],
                    "p_value": ev["p_lower"],
                    "alpha_slot": ALPHA_SLOT,
                }
            )

    # 2. 9 Paired two-sided exact McNemar slots: {B1, B_ABST, B2} x {A vs A0, B vs B0, B vs A}
    paired_9_slots: dict[str, dict[str, Any]] = {}
    for p_name in PANELS_S19:
        rp_a = (a_main or {}).get(p_name, {}).get("root_passes") if a_main is not None else None
        rp_a0 = (a0_main or {}).get(p_name, {}).get("root_passes") if a0_main is not None else None
        rp_b = (b_main or {}).get(p_name, {}).get("root_passes") if b_main is not None else None
        rp_b0 = (b0_main or {}).get(p_name, {}).get("root_passes") if b0_main is not None else None

        paired_9_slots[f"A_vs_A0_{p_name}"] = exact_mcnemar_30slot(f"A_vs_A0_{p_name}", rp_a0, rp_a)
        paired_9_slots[f"B_vs_B0_{p_name}"] = exact_mcnemar_30slot(f"B_vs_B0_{p_name}", rp_b0, rp_b)
        paired_9_slots[f"B_vs_A_{p_name}"] = exact_mcnemar_30slot(f"B_vs_A_{p_name}", rp_a, rp_b)

    # 3. 2 Independent Direction slots: {A, B}
    dir_2_slots: dict[str, dict[str, Any]] = {
        "A_DIR_64": a_dir
        if a_dir is not None
        else evaluate_direction_panel_30slot("A_DIR_64", None, hard_controls_ok=False, not_run_status="NOT_RUN"),
        "B_DIR_64": b_dir
        if b_dir is not None
        else evaluate_direction_panel_30slot("B_DIR_64", None, hard_controls_ok=False, not_run_status="NOT_RUN"),
    }

    # 4. 7 Permanent placeholder slots (p = 1.0 forever)
    placeholder_7_slots: list[dict[str, Any]] = [
        {
            "slot_id": f"PERMANENT_PLACEHOLDER_{i}",
            "status": "PERMANENT_PLACEHOLDER",
            "p_value": 1.0,
            "alpha_slot": ALPHA_SLOT,
        }
        for i in range(1, 8)
    ]

    total_slots = len(abs_12_slots) + len(paired_9_slots) + len(dir_2_slots) + len(placeholder_7_slots)
    assert total_slots == TOTAL_BONFERRONI_SLOTS, f"Expected 30 slots, got {total_slots}"

    a_confirmatory_pass = bool(
        a_main is not None
        and a_hard_ok
        and a_eng_ok
        and all(abs_panels[f"A_{p}"]["verdict"] == "PASS" for p in PANELS_S19)
        and dir_2_slots["A_DIR_64"].get("verdict") == "PASS"
    )
    b_confirmatory_pass = bool(
        b_main is not None
        and b_hard_ok
        and b_eng_ok
        and all(abs_panels[f"B_{p}"]["verdict"] == "PASS" for p in PANELS_S19)
        and dir_2_slots["B_DIR_64"].get("verdict") == "PASS"
    )

    return {
        "total_bonferroni_slots": TOTAL_BONFERRONI_SLOTS,
        "slot_breakdown": {"absolute": 12, "paired_mcnemar": 9, "direction": 2, "permanent_placeholders": 7},
        "alpha_slot": ALPHA_SLOT,
        "p0": TARGET_P0,
        "min_mcnemar_advantage": MIN_MCNEMAR_ADVANTAGE,
        "power_at_p090_k61_n64": round(binomial_power_at_rate(64, 0.90, 61), 6),
        "ce_text_baselines": ce_baseline_reference_note(),
        "absolute_panels": abs_panels,
        "absolute_12_slots": abs_12_slots,
        "paired_9_slots": paired_9_slots,
        "direction_2_slots": dir_2_slots,
        "placeholder_7_slots": placeholder_7_slots,
        "confirmatory_decisions": {
            "arm_19A_status": "EVALUATED" if a_main is not None else "NOT_RUN",
            "arm_19A_confirmatory_pass": a_confirmatory_pass,
            "arm_19A_hard_controls_ok": a_hard_ok,
            "arm_19A_eng8_pass": a_eng_ok,
            "arm_19B_status": "EVALUATED" if b_main is not None else "NOT_RUN",
            "arm_19B_confirmatory_pass": b_confirmatory_pass,
            "arm_19B_hard_controls_ok": b_hard_ok,
            "arm_19B_eng8_pass": b_eng_ok,
        },
    }


__all__ = [
    "ALPHA_SLOT",
    "CE_TEXT_BASELINE_BALANCED_BINARY",
    "CE_TEXT_BASELINE_EMPIRICAL_2_1",
    "MIN_MCNEMAR_ADVANTAGE",
    "PANELS_S19",
    "TARGET_P0",
    "TOTAL_BONFERRONI_SLOTS",
    "binomial_power_at_rate",
    "ce_baseline_reference_note",
    "clopper_pearson_ci95",
    "evaluate_absolute_30slot",
    "evaluate_direction_panel_30slot",
    "evaluate_s19_30slot_summary",
    "exact_binom_lower_tail",
    "exact_binom_upper_tail",
    "exact_mcnemar_30slot",
]
