"""Stage 17 exact 24-slot Bonferroni statistical gates, McNemar paired tests, and failure taxonomy.

Locked contract (Dot x Astra 6.3 persistent):
- 8 absolute endpoints on official Qwen3.5-4B (A1, A2, Struct-B1, Struct-B2, Struct-B-ABST, Cont-B1, Cont-B2, Cont-B-ABST)
  x 2 binomial tails against p0 = 0.80 = 16 tests
- 8 two-sided exact McNemar paired contrasts = 8 tests
- Total = 24 hypothesis slots -> Bonferroni alpha = 0.05 / 24 = 0.0020833333...
- For n = 64 independent mother roots:
  - PASS: k >= 60 (P(Bin(64, 0.80) >= 60) = 0.001480 < 0.0020833)
  - FAIL: k <= 40 (P(Bin(64, 0.80) <= 40) = 0.001784 < 0.0020833)
  - UNRESOLVED: 41 <= k <= 59
- Paired McNemar superiority: p_two_sided <= 0.0020833 AND net advantage >= 8 roots (10:0 passes, 9:0 fails).
- Unrun endpoints/contrasts explicitly emit p = 1.0 and status = "NOT_RUN".
"""
from __future__ import annotations

import math
from typing import Any, Sequence

TOTAL_HYPOTHESIS_SLOTS: int = 24
BONFERRONI_ALPHA: float = 0.05 / float(TOTAL_HYPOTHESIS_SLOTS)  # 0.0020833333333333333
NULL_P0: float = 0.80
MIN_PAIRED_ADVANTAGE_ROOTS: int = 8


def exact_binom_upper_tail(k: int, n: int, p: float = NULL_P0) -> float:
    """P(X >= k) for X ~ Binomial(n, p)."""
    if k <= 0:
        return 1.0
    if k > n:
        return 0.0
    return float(sum(math.comb(n, i) * (p**i) * ((1.0 - p) ** (n - i)) for i in range(k, n + 1)))


def exact_binom_lower_tail(k: int, n: int, p: float = NULL_P0) -> float:
    """P(X <= k) for X ~ Binomial(n, p)."""
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    return float(sum(math.comb(n, i) * (p**i) * ((1.0 - p) ** (n - i)) for i in range(0, k + 1)))


def exact_clopper_pearson_ci(k: int, n: int, alpha: float = 0.05) -> tuple[float, float]:
    """Exact two-sided (1 - alpha) Clopper-Pearson confidence interval via bisection on binomial tails."""
    if n <= 0:
        return (0.0, 1.0)
    half = alpha / 2.0

    if k <= 0:
        lo = 0.0
    else:
        a, b = 0.0, 1.0
        for _ in range(80):
            mid = 0.5 * (a + b)
            if exact_binom_upper_tail(k, n, mid) > half:
                b = mid
            else:
                a = mid
        lo = 0.5 * (a + b)

    if k >= n:
        hi = 1.0
    else:
        a, b = 0.0, 1.0
        for _ in range(80):
            mid = 0.5 * (a + b)
            if exact_binom_lower_tail(k, n, mid) > half:
                a = mid
            else:
                b = mid
        hi = 0.5 * (a + b)
    return (float(lo), float(hi))


def compute_bonferroni_thresholds(n: int = 64, p0: float = NULL_P0, alpha: float = BONFERRONI_ALPHA) -> tuple[int, int]:
    """Return (k_pass, k_fail) for two-sided exact binomial test at Bonferroni alpha."""
    k_pass = n + 1
    for k in range(0, n + 1):
        if exact_binom_upper_tail(k, n, p0) <= alpha:
            k_pass = k
            break
    k_fail = -1
    for k in range(n, -1, -1):
        if exact_binom_lower_tail(k, n, p0) <= alpha:
            k_fail = k
            break
    return int(k_pass), int(k_fail)


def evaluate_absolute_endpoint(
    name: str,
    root_passes: Sequence[bool] | None,
    *,
    hard_controls_ok: bool = True,
    p0: float = NULL_P0,
    alpha: float = BONFERRONI_ALPHA,
) -> dict[str, Any]:
    """Score one of the 8 absolute Stage 17 endpoints."""
    if root_passes is None:
        return {
            "endpoint": name,
            "status": "NOT_RUN",
            "n_roots": 0,
            "k_pass_observed": None,
            "p_upper": 1.0,
            "p_lower": 1.0,
            "alpha_bonferroni": alpha,
            "verdict": "NOT_RUN",
        }
    n = len(root_passes)
    k = sum(1 for x in root_passes if x)
    k_pass, k_fail = compute_bonferroni_thresholds(n, p0=p0, alpha=alpha)
    p_up = exact_binom_upper_tail(k, n, p0)
    p_lo = exact_binom_lower_tail(k, n, p0)
    ci_lo, ci_hi = exact_clopper_pearson_ci(k, n, alpha=0.05)

    if not hard_controls_ok:
        verdict = "HARD_CONTROL_FAILED"
    elif k >= k_pass:
        verdict = "PASS"
    elif k <= k_fail:
        verdict = "FAIL"
    else:
        verdict = "UNRESOLVED"

    return {
        "endpoint": name,
        "status": "EVALUATED",
        "n_roots": n,
        "k_pass_observed": k,
        "strict_rate": float(k) / float(max(1, n)),
        "ci_95_exact": [ci_lo, ci_hi],
        "p0": p0,
        "alpha_bonferroni": alpha,
        "threshold_pass_k": k_pass,
        "threshold_fail_k": k_fail,
        "p_upper": p_up,
        "p_lower": p_lo,
        "hard_controls_ok": bool(hard_controls_ok),
        "verdict": verdict,
    }


def exact_mcnemar_paired(
    name: str,
    arm_a_passes: Sequence[bool] | None,
    arm_b_passes: Sequence[bool] | None,
    *,
    alpha: float = BONFERRONI_ALPHA,
    min_advantage: int = MIN_PAIRED_ADVANTAGE_ROOTS,
) -> dict[str, Any]:
    """Two-sided exact McNemar test on paired mother-root booleans (B minus A)."""
    if arm_a_passes is None or arm_b_passes is None:
        return {
            "contrast": name,
            "status": "NOT_RUN",
            "n_roots": 0,
            "p_two_sided": 1.0,
            "alpha_bonferroni": alpha,
            "superior_arm": None,
        }
    if len(arm_a_passes) != len(arm_b_passes):
        raise ValueError(f"Mismatched paired lengths: {len(arm_a_passes)} vs {len(arm_b_passes)}")

    n11 = sum(1 for a, b in zip(arm_a_passes, arm_b_passes) if a and b)
    n10 = sum(1 for a, b in zip(arm_a_passes, arm_b_passes) if a and not b)  # A only
    n01 = sum(1 for a, b in zip(arm_a_passes, arm_b_passes) if (not a) and b)  # B only
    n00 = sum(1 for a, b in zip(arm_a_passes, arm_b_passes) if (not a) and (not b))
    disc = n10 + n01
    if disc == 0:
        p_two = 1.0
    else:
        lo_k = min(n10, n01)
        p_two = min(1.0, 2.0 * exact_binom_lower_tail(lo_k, disc, 0.5))

    net_b_minus_a = n01 - n10
    sig = (p_two <= alpha) and (abs(net_b_minus_a) >= min_advantage)
    superior = None
    if sig:
        superior = "B" if net_b_minus_a > 0 else "A"

    return {
        "contrast": name,
        "status": "EVALUATED",
        "n_roots": len(arm_a_passes),
        "contingency_11_10_01_00": [n11, n10, n01, n00],
        "n10_a_only": n10,
        "n01_b_only": n01,
        "discordant": disc,
        "net_b_minus_a": net_b_minus_a,
        "p_two_sided": float(p_two),
        "alpha_bonferroni": alpha,
        "min_advantage_roots": min_advantage,
        "bonferroni_significant_and_material": bool(sig),
        "superior_arm": superior,
    }


def classify_stage17_failure_mode(
    *,
    raw_oracle_ok: bool,
    rule_program_ok: bool,
    struct_passed: bool | None,
    cont_passed: bool | None,
    causal_and_cache_ok: bool,
) -> str:
    """Dot Section 4 diagnostic failure localization table."""
    if not raw_oracle_ok:
        return "GENERATION_OR_OBSERVATION_FAIL"
    if not rule_program_ok:
        return "DETECTOR_OR_QUANTIZATION_FAIL"
    if struct_passed is False:
        return "STRUCT_SEMANTIC_OR_REASONING_FAIL"
    if struct_passed is True and cont_passed is False:
        return "CONT_INTERFACE_READOUT_GAP"
    if not causal_and_cache_ok:
        return "CAUSAL_OR_PARENT_CACHE_ISOLATION_FAIL"
    if struct_passed is True and cont_passed is True:
        return "BOTH_STRUCT_AND_CONT_VERIFIED"
    return "PARTIAL_OR_IN_PROGRESS"
