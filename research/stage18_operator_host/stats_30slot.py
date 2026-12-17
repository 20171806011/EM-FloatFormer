"""Stage 18 Locked 30-Slot Bonferroni Statistical & Direction-Panel Gate Engine.

Contract (Dot x Astra 6.3 persistent, Stage 18):
- 30 total pre-registered hypothesis slots (FWER = 0.05, alpha_slot = 0.05 / 30 = 0.0016666666666666668):
  * 18 absolute one-sided exact binomial slots: {A, B, C} x {B1, B_ABST, B2} x {upper, lower}
    at p0 = 0.80, n = 64:
      - k in [61..64] -> PASS (upper tail at 61 = 0.0004984019 <= alpha; 60 = 0.0020563393 > alpha)
      - k in [0..40]  -> FAIL (lower tail at 40 = 0.0009098749 <= alpha)
      - k in [41..60] -> INCONCLUSIVE
  * 9 paired two-sided exact McNemar slots:
    {A_think vs A_nothink, B_lora vs B_frozen, B vs C} x {B1, B_ABST, B2}
    p = min(1, 2 * Pr[Bin(w+l, 0.5) <= min(w, l)]) <= alpha AND (w - l) >= 8
    (11:0 gives p = 0.00097656 PASS; 10:0 gives p = 0.00195313 NOT significant).
  * 3 independent Direction-Panel slots: {A, B, C} on n = 64 fresh counterfactual twin roots:
    4 cells summing to 64: Y2 (both legal & right), Yrev (both legal & reversed),
    Ysame (both legal & unchanged), Yinv (either side invalid).
    PASS requires ALL FOUR:
      1. Y2 + Yrev + Ysame >= 60 (both sides legal)
      2. Y2 + Yrev >= 48 (legal flips)
      3. Y2 - Yrev >= 16 (net directional advantage)
      4. one-sided Pr[Bin(Y2 + Yrev, 0.5) >= Y2] <= alpha_slot.
- Unrun slots (e.g. Route C = NOT_RUN, or gated arms) carry p = 1.0 and NEVER reallocate alpha.
"""
from __future__ import annotations

import math
from typing import Any, Sequence

TOTAL_BONFERRONI_SLOTS: int = 30
ALPHA_SLOT: float = 0.05 / float(TOTAL_BONFERRONI_SLOTS)
TARGET_P0: float = 0.80
MIN_MCNEMAR_ADVANTAGE: int = 8


def exact_binom_upper_tail(k: int, n: int, p0: float = TARGET_P0) -> float:
    """Exact P(Bin(n, p0) >= k)."""
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    q = 1.0 - p0
    return float(min(1.0, sum(math.comb(n, i) * (p0**i) * (q ** (n - i)) for i in range(k, n + 1))))


def exact_binom_lower_tail(k: int, n: int, p0: float = TARGET_P0) -> float:
    """Exact P(Bin(n, p0) <= k)."""
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    q = 1.0 - p0
    return float(min(1.0, sum(math.comb(n, i) * (p0**i) * (q ** (n - i)) for i in range(0, k + 1))))


def clopper_pearson_ci95(k: int, n: int) -> tuple[float, float]:
    """Exact 95% Clopper-Pearson confidence interval via binary search on binomial tails."""
    if n <= 0:
        return (0.0, 1.0)
    alpha_half = 0.025
    if k <= 0:
        lo = 0.0
    else:
        a, b = 0.0, 1.0
        for _ in range(80):
            m = 0.5 * (a + b)
            if exact_binom_upper_tail(k, n, m) < alpha_half:
                a = m
            else:
                b = m
        lo = 0.5 * (a + b)
    if k >= n:
        hi = 1.0
    else:
        a, b = 0.0, 1.0
        for _ in range(80):
            m = 0.5 * (a + b)
            if exact_binom_lower_tail(k, n, m) < alpha_half:
                b = m
            else:
                a = m
        hi = 0.5 * (a + b)
    return (round(lo, 6), round(hi, 6))


def evaluate_absolute_30slot(
    endpoint: str,
    root_passes: Sequence[bool] | None,
    *,
    hard_controls_ok: bool = True,
    p0: float = TARGET_P0,
    not_run_status: str = "NOT_RUN",
) -> dict[str, Any]:
    """Evaluate a single absolute endpoint under the locked 30-slot Bonferroni gate."""
    if root_passes is None:
        return {
            "endpoint": endpoint,
            "status": not_run_status,
            "verdict": not_run_status,
            "n_roots": 0,
            "k_pass_observed": None,
            "strict_rate": None,
            "ci_95_exact": None,
            "p0": p0,
            "alpha_slot": ALPHA_SLOT,
            "p_upper": 1.0,
            "p_lower": 1.0,
            "hard_controls_ok": bool(hard_controls_ok),
        }

    n = len(root_passes)
    k = sum(1 for x in root_passes if x)
    p_up = exact_binom_upper_tail(k, n, p0)
    p_lo = exact_binom_lower_tail(k, n, p0)

    # Exact thresholds for reporting
    pass_k = next((i for i in range(n + 1) if exact_binom_upper_tail(i, n, p0) <= ALPHA_SLOT), n + 1)
    fail_k = max((i for i in range(n + 1) if exact_binom_lower_tail(i, n, p0) <= ALPHA_SLOT), default=-1)

    if not hard_controls_ok:
        verdict = "HARD_CONTROL_FAIL"
    elif p_up <= ALPHA_SLOT:
        verdict = "PASS"
    elif p_lo <= ALPHA_SLOT:
        verdict = "FAIL"
    else:
        verdict = "INCONCLUSIVE"

    return {
        "endpoint": endpoint,
        "status": "EVALUATED",
        "verdict": verdict,
        "n_roots": n,
        "k_pass_observed": k,
        "strict_rate": round(k / n, 6) if n > 0 else 0.0,
        "ci_95_exact": list(clopper_pearson_ci95(k, n)),
        "p0": p0,
        "alpha_slot": ALPHA_SLOT,
        "threshold_pass_k": pass_k,
        "threshold_fail_k": fail_k,
        "p_upper": p_up,
        "p_lower": p_lo,
        "hard_controls_ok": bool(hard_controls_ok),
    }


def exact_mcnemar_30slot(
    contrast: str,
    arm_a_passes: Sequence[bool] | None,
    arm_b_passes: Sequence[bool] | None,
    *,
    min_advantage_roots: int = MIN_MCNEMAR_ADVANTAGE,
    not_run_status: str = "NOT_RUN",
) -> dict[str, Any]:
    """Paired two-sided exact McNemar test comparing Arm B (treatment) vs Arm A (reference).

    w = n01 (B passes, A fails), l = n10 (A passes, B fails).
    Requires p_two_sided <= ALPHA_SLOT AND |w - l| >= min_advantage_roots.
    """
    if arm_a_passes is None or arm_b_passes is None:
        return {
            "contrast": contrast,
            "status": not_run_status,
            "n_roots": 0,
            "w_b_only": None,
            "l_a_only": None,
            "net_b_minus_a": None,
            "p_two_sided": 1.0,
            "alpha_slot": ALPHA_SLOT,
            "min_advantage_roots": min_advantage_roots,
            "bonferroni_significant_and_material": False,
            "superior_arm": None,
        }
    if len(arm_a_passes) != len(arm_b_passes):
        raise ValueError(f"Mismatched lengths for {contrast}: {len(arm_a_passes)} vs {len(arm_b_passes)}")

    n11 = sum(1 for a, b in zip(arm_a_passes, arm_b_passes) if a and b)
    n10 = sum(1 for a, b in zip(arm_a_passes, arm_b_passes) if a and not b)
    n01 = sum(1 for a, b in zip(arm_a_passes, arm_b_passes) if (not a) and b)
    n00 = sum(1 for a, b in zip(arm_a_passes, arm_b_passes) if (not a) and (not b))

    disc = n10 + n01
    if disc == 0:
        p_two = 1.0
    else:
        lo = min(n10, n01)
        p_two = min(1.0, 2.0 * exact_binom_lower_tail(lo, disc, 0.5))

    net = n01 - n10
    sig = bool(p_two <= ALPHA_SLOT and abs(net) >= min_advantage_roots)
    superior = ("B" if net > 0 else "A") if sig else None

    return {
        "contrast": contrast,
        "status": "EVALUATED",
        "n_roots": len(arm_a_passes),
        "contingency_11_10_01_00": [n11, n10, n01, n00],
        "w_b_only": n01,
        "l_a_only": n10,
        "discordant": disc,
        "net_b_minus_a": net,
        "p_two_sided": p_two,
        "alpha_slot": ALPHA_SLOT,
        "min_advantage_roots": min_advantage_roots,
        "bonferroni_significant_and_material": sig,
        "superior_arm": superior,
    }


def evaluate_direction_panel_30slot(
    arm_name: str,
    twin_outcomes: Sequence[dict[str, Any]] | None,
    *,
    hard_controls_ok: bool = True,
    not_run_status: str = "NOT_RUN",
) -> dict[str, Any]:
    """Evaluate the independent 64-root counterfactual direction panel.

    Each item in `twin_outcomes` must contain:
      - pos_legal: bool, neg_legal: bool
      - pos_correct: bool, neg_correct: bool
    4 cells (denominator = n_roots = 64):
      - Y2:    both legal & both correct
      - Yrev:  both legal & both wrong (exact reversed flip)
      - Ysame: both legal & exactly one correct (unchanged output)
      - Yinv:  either side invalid
    PASS requires:
      1. hard_controls_ok
      2. Y2 + Yrev + Ysame >= 60
      3. Y2 + Yrev >= 48
      4. Y2 - Yrev >= 16
      5. one-sided Pr[Bin(Y2 + Yrev, 0.5) >= Y2] <= ALPHA_SLOT
    """
    if twin_outcomes is None:
        return {
            "arm": arm_name,
            "status": not_run_status,
            "verdict": not_run_status,
            "n_roots": 0,
            "Y2": None,
            "Yrev": None,
            "Ysame": None,
            "Yinv": None,
            "p_one_sided_direction": 1.0,
            "alpha_slot": ALPHA_SLOT,
        }

    n = len(twin_outcomes)
    y2 = yrev = ysame = yinv = 0
    for item in twin_outcomes:
        if not (item["pos_legal"] and item["neg_legal"]):
            yinv += 1
        elif item["pos_correct"] and item["neg_correct"]:
            y2 += 1
        elif (not item["pos_correct"]) and (not item["neg_correct"]):
            yrev += 1
        else:
            ysame += 1

    assert y2 + yrev + ysame + yinv == n
    both_legal = y2 + yrev + ysame
    flips = y2 + yrev
    net_dir = y2 - yrev
    p_one = exact_binom_upper_tail(y2, flips, 0.5) if flips > 0 else 1.0

    criteria = {
        "both_legal_ge_60": both_legal >= 60,
        "legal_flips_ge_48": flips >= 48,
        "net_direction_ge_16": net_dir >= 16,
        "binom_p_le_alpha": p_one <= ALPHA_SLOT,
        "hard_controls_ok": bool(hard_controls_ok),
    }
    passed = all(criteria.values())
    verdict = "PASS" if passed else ("HARD_CONTROL_FAIL" if not hard_controls_ok else "FAIL")

    return {
        "arm": arm_name,
        "status": "EVALUATED",
        "verdict": verdict,
        "n_roots": n,
        "Y2": y2,
        "Yrev": yrev,
        "Ysame": ysame,
        "Yinv": yinv,
        "both_legal": both_legal,
        "legal_flips": flips,
        "net_direction": net_dir,
        "p_one_sided_direction": p_one,
        "alpha_slot": ALPHA_SLOT,
        "criteria": criteria,
    }
