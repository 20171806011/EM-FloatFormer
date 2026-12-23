"""Stage 21-O LV5 Identifiability & Frechet Power Verification (EMFF-S20-21-A63-v1 sec. 9.1 & 9.2).

Implements:
  1. sec. 9.1 (R22 operating points & R26 exact Frechet correlated-error power):
     - Exact R22 A=0.8, d=0.15 / d=0.50 explicit risks, Delta, Q, and IQ_ONLINE crossings.
     - Exact O(N) integer-arithmetic critical values c_m(m, alpha_num, alpha_den) via Pascal tail
       recurrence (zero floating-point cutoff ambiguity).
     - Exact Frechet interval infimum power inf_{q_d in [Delta, Q]} Power(N, q_d) (searching the
       entire interval without assuming worst case is automatically at Q).
     - Exact R26 Bernstein-Hoeffding certificates verifying 2,703 / 8,689 at alpha=0.025 (1/40)
       and 3,630 / 11,746 at alpha=1/600.
  2. sec. 9.2 (R27 2-witness non-identifiability, 3-witness z-inversion, Wilson-loop falsification,
     and common-fault 3-copy rejection):
     - Exact rational (307, 333, 333, 627)/1600 2-witness counterexample + stable-state calibration
       formula d = h1*h2/(h1*h2 + C12).
     - Exact 3-witness z-inversion recovery (0.15 / 0.50) + fail-closed MODEL_UNKNOWN guards.
     - Exhaustive 16-function Boolean F(W1, W2) invariance verification.
     - Wilson-loop local C4/U(1) gauge invariance, rank-1 Wp=1, cycle-free NO_CYCLE, and exact
       non-collinear z1=(1,0), z2=(1,1), z3=(1,i) unnormalized loop = 1 + 1i.
     - Common-fault 3-copy falsification rejected as MODEL_UNKNOWN / REJECTED_COMMON_FAULT even at
       100% agreement, plus sec. 9.2.5 Clopper-Pearson 25-probability box admissibility gate.
  3. Real USRP X310 verification (adapted from Fleet-4, strictly HISTORICAL_OFFLINE_ARCHIVE /
     ARCHIVE_REPLAY, strict SealedMemoryChannel with zero stale soft-sample reuse).
"""
from __future__ import annotations

import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np
from scipy.stats import beta as beta_dist
from scipy.stats import binom, chi2_contingency, fisher_exact

from .archive_intake import (
    CTTC_PKT_LEN,
    CTTC_PREAMBLE_LEN,
    EVAL_MODE,
    FRESH_BENCH_STATUS,
    PROVENANCE,
    SPEC_ID,
    STAGE21_GATE_STATUS,
    ZERO_FABRICATED_JOULES,
    cttc_capture_layout,
    derive_public_rng,
    extract_cttc_fractional_symbols,
    sanitize_finite,
)
from .o_reproduction_and_corrected import (
    CTTC_TEST_SLICE,
    CTTC_FIT_SLICE,
    compute_auroc_tie_aware,
    make_zero_phase,
    normalized_coherence,
    sec82_cfo_estimate_with_pmr,
    unit_project,
    wilson_4seg_metrics,
)


# ---------------------------------------------------------------------------
# Strict Bounded-Bit Sealed Memory Channel (Zero Stale Soft-Sample Reuse)
# ---------------------------------------------------------------------------

class SealedMemoryChannel:
    """Programmatic barrier permitting ONLY bounded integers in [0, 2^b - 1] across the seal."""

    def __init__(self, bits_per_slot: int) -> None:
        if bits_per_slot not in (1, 2, 3):
            raise ValueError(f"Unsupported sealed bit width: {bits_per_slot}")
        self.bits_per_slot = int(bits_per_slot)
        self.max_code = (1 << self.bits_per_slot) - 1
        self._payload: tuple[int, ...] | None = None
        self.total_bits_sealed: int = 0

    def seal(self, codes: np.ndarray | list[int] | tuple[int, ...]) -> None:
        if isinstance(codes, np.ndarray):
            if np.issubdtype(codes.dtype, np.floating) or np.issubdtype(codes.dtype, np.complexfloating):
                raise TypeError("STALE_SOFT_SAMPLE_VIOLATION: floating/complex array cannot cross seal")
            raw = codes.tolist()
        else:
            raw = list(codes)
        cleaned: list[int] = []
        for v in raw:
            if isinstance(v, (float, complex, np.floating, np.complexfloating, bool, np.bool_)):
                raise TypeError(f"STALE_SOFT_SAMPLE_VIOLATION: non-integer {type(v).__name__} cannot cross seal")
            iv = int(v)
            if iv < 0 or iv > self.max_code:
                raise ValueError(f"SEALED_BIT_OVERFLOW: {iv} outside [0, {self.max_code}]")
            cleaned.append(iv)
        self._payload = tuple(cleaned)
        self.total_bits_sealed = len(cleaned) * self.bits_per_slot

    def unseal(self) -> np.ndarray:
        if self._payload is None:
            raise RuntimeError("SealedMemoryChannel read before seal()")
        return np.array(self._payload, dtype=np.int64)


# ---------------------------------------------------------------------------
# PART 1: sec. 9.1 Exact R22 Operating Points & R26 Frechet Infimum Power
# ---------------------------------------------------------------------------

def phi_cdf(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def r22_explicit_risks(A: float, d: float) -> dict[str, float]:
    """Exact R22 explicit-strategy formulas (sec. 9.1)."""
    p = phi_cdf(-A)
    q = phi_cdf(-4.0 * A)
    e = p + q - 2.0 * p * q
    b = 2.0 * q * (1.0 - q)
    g = 1.0 - 2.0 * e
    r_early = 0.5 * (b + e + g * d)
    r_late = e
    delta = abs(r_early - r_late)
    q_max = min(r_early + r_late, 2.0 - r_early - r_late)
    return {
        "A": float(A),
        "d": float(d),
        "p": p,
        "q": q,
        "e": e,
        "b": b,
        "g": g,
        "a_early_risk": r_early,
        "b_late_risk": r_late,
        "delta": delta,
        "Q_frechet_max": q_max,
        "d_star_crossing": (e - b) / g,
    }


_CRIT_CACHE: dict[tuple[int, int, int], np.ndarray] = {}


def exact_fair_coin_critical_table(max_m: int, alpha_num: int, alpha_den: int) -> np.ndarray:
    """Compute exact integer critical values c_m for all m=0..max_m via O(max_m) Pascal tail recurrence.

    c_m is the smallest integer c in [0, m+1] such that
        sum_{j=c}^m C(m, j) * alpha_den <= alpha_num * 2^m
    (with c_m = m + 1 when no c <= m satisfies the inequality). Zero float approximation!
    """
    key = (max_m, alpha_num, alpha_den)
    if key in _CRIT_CACHE:
        return _CRIT_CACHE[key]

    crits = np.empty(max_m + 1, dtype=np.int64)
    # m = 0: c=0 gives 1*alpha_den <= alpha_num? No (alpha < 1), so c_0 = 1 (= m+1)
    crits[0] = 1
    c = 1
    tail = 0  # sum_{j=c}^m C(m, j) at m=0, c=1 is 0
    binom_prev = 1  # C(m, c - 1) = C(0, 0) = 1
    pow2 = 1

    for m in range(1, max_m + 1):
        pow2 <<= 1
        # Update T(m, c) = 2*T(m-1, c) + C(m-1, c-1)
        tail = (tail << 1) + binom_prev
        # Update C(m, c-1) from C(m-1, c-1) = binom_prev
        # Since c <= m: C(m, c-1) = C(m-1, c-1) * m // (m - (c - 1))
        if c - 1 == m:
            binom_prev = 1
        else:
            binom_prev = (binom_prev * m) // (m - c + 1)

        # While tail * alpha_den > alpha_num * 2^m, increment c -> c + 1
        rhs = alpha_num * pow2
        while c <= m and tail * alpha_den > rhs:
            # Need C(m, c) = C(m, c-1) * (m - c + 1) // c
            binom_c = (binom_prev * (m - c + 1)) // c
            tail -= binom_c
            binom_prev = binom_c
            c += 1
        crits[m] = c

    _CRIT_CACHE[key] = crits
    return crits


def exact_conditional_mcnemar_power(
    N: int,
    delta: float,
    q_d: float,
    *,
    alpha_num: int = 1,
    alpha_den: int = 40,
) -> float:
    """Exact conditional McNemar power sum_m P(M=m) P(K >= c_m | M=m) using exact integer c_m."""
    if q_d <= 1e-15 or delta <= 1e-15 or q_d < delta - 1e-12:
        return 0.0
    q_eff = max(q_d, delta)
    p_fav = min(1.0, max(0.0, 0.5 * (1.0 + delta / q_eff)))
    mu = N * q_eff
    sd = math.sqrt(max(N * q_eff * (1.0 - q_eff), 1e-12))
    m_lo = max(0, int(math.floor(mu - 7.0 * sd)))
    m_hi = min(N, int(math.ceil(mu + 7.0 * sd)))
    crits = exact_fair_coin_critical_table(N, alpha_num, alpha_den)
    ms = np.arange(m_lo, m_hi + 1, dtype=np.int64)
    pmf = binom.pmf(ms, N, q_eff)
    cm = crits[ms]
    cond_pwr = np.where(cm <= ms, binom.sf(cm - 1, ms, p_fav), 0.0)
    return float(np.sum(pmf * cond_pwr))


def exact_frechet_infimum_power(
    N: int,
    a: float,
    b_prime: float,
    *,
    alpha_num: int = 1,
    alpha_den: int = 40,
    n_grid: int = 101,
) -> dict[str, Any]:
    """Compute exact inf_{q_d in [Delta, Q]} Power(N, q_d) without assuming worst case is at Q."""
    delta = abs(a - b_prime)
    q_ind = a * (1.0 - b_prime) + b_prime * (1.0 - a)
    q_max = min(a + b_prime, 2.0 - a - b_prime)
    grid = np.unique(np.concatenate([np.linspace(delta, q_max, n_grid), np.array([delta, q_ind, q_max])]))
    powers = [exact_conditional_mcnemar_power(N, delta, float(qv), alpha_num=alpha_num, alpha_den=alpha_den) for qv in grid]
    idx_min = int(np.argmin(powers))
    q_argmin = float(grid[idx_min])
    # Local refinement around argmin in case of discrete-cutoff non-monotonicity inside [Delta, Q]
    lo_ref = float(grid[max(0, idx_min - 1)])
    hi_ref = float(grid[min(len(grid) - 1, idx_min + 1)])
    ref_grid = np.linspace(lo_ref, hi_ref, 41)
    ref_pwrs = [exact_conditional_mcnemar_power(N, delta, float(qv), alpha_num=alpha_num, alpha_den=alpha_den) for qv in ref_grid]
    ref_min_idx = int(np.argmin(ref_pwrs))
    if ref_pwrs[ref_min_idx] < powers[idx_min]:
        inf_pwr = float(ref_pwrs[ref_min_idx])
        q_argmin = float(ref_grid[ref_min_idx])
    else:
        inf_pwr = float(powers[idx_min])

    return {
        "N": int(N),
        "alpha": f"{alpha_num}/{alpha_den}",
        "delta": delta,
        "q_indep": q_ind,
        "Q_frechet_max": q_max,
        "power_at_delta": float(powers[0]),
        "power_at_q_indep": exact_conditional_mcnemar_power(N, delta, q_ind, alpha_num=alpha_num, alpha_den=alpha_den),
        "power_at_Q_max": float(powers[-1]),
        "infimum_power_over_frechet_interval": inf_pwr,
        "q_d_at_infimum": q_argmin,
        "infimum_achieved_at_Q": bool(abs(q_argmin - q_max) <= 1e-6),
    }


def r26_bernstein_hoeffding_certificate(
    N: int,
    a: float,
    b_prime: float,
    *,
    alpha: float,
    ceil_mstar: bool = False,
) -> dict[str, Any]:
    """Evaluate exact sec. 9.1 R26 Bernstein-Hoeffding inequality at given N."""
    delta = abs(a - b_prime)
    q_max = min(a + b_prime, 2.0 - a - b_prime)
    L = math.log(20.0)
    raw_m = N * q_max + math.sqrt(N * L / 2.0)
    m_star = min(float(N), float(math.ceil(raw_m)) if ceil_mstar else raw_m)
    lhs = N * delta - math.sqrt(2.0 * N * q_max * L) - 4.0 * L / 3.0
    rhs = math.sqrt(2.0 * m_star * math.log(1.0 / alpha))
    return {
        "N": int(N),
        "ceil_mstar": bool(ceil_mstar),
        "m_star": float(m_star),
        "lhs": float(lhs),
        "rhs": float(rhs),
        "margin": float(lhs - rhs),
        "certified_sufficient": bool(lhs > rhs),
    }


def min_n_r26_bh(a: float, b_prime: float, *, alpha: float, ceil_mstar: bool = False) -> int:
    delta = abs(a - b_prime)
    if delta <= 1e-12:
        return 10_000_000
    lo, hi = 1, 2
    while not r26_bernstein_hoeffding_certificate(hi, a, b_prime, alpha=alpha, ceil_mstar=ceil_mstar)["certified_sufficient"]:
        lo = hi
        hi *= 2
        if hi > 5_000_000:
            return hi
    while lo < hi:
        mid = (lo + hi) // 2
        if r26_bernstein_hoeffding_certificate(mid, a, b_prime, alpha=alpha, ceil_mstar=ceil_mstar)["certified_sufficient"]:
            hi = mid
        else:
            lo = mid + 1
    return int(lo)


def min_n_frechet_exact_mcnemar(
    a: float,
    b_prime: float,
    *,
    alpha_num: int = 1,
    alpha_den: int = 40,
    target_power: float = 0.90,
) -> int:
    """Minimum N where inf_{q_d in [Delta, Q]} Power(N, q_d) >= target_power."""
    delta = abs(a - b_prime)
    q_max = min(a + b_prime, 2.0 - a - b_prime)
    if delta <= 1e-9:
        return 10_000_000
    alpha = alpha_num / float(alpha_den)
    # Normal-approx initial bracket using Q
    lo = max(20, int(0.5 * (2.0 * math.log(1.0 / alpha) * q_max) / (delta * delta)))
    hi = max(lo + 50, int(3.0 * lo))
    while exact_frechet_infimum_power(hi, a, b_prime, alpha_num=alpha_num, alpha_den=alpha_den, n_grid=25)["infimum_power_over_frechet_interval"] < target_power:
        lo = hi
        hi = int(hi * 1.5)
        if hi > 200_000:
            break
    while lo > 10 and exact_frechet_infimum_power(lo, a, b_prime, alpha_num=alpha_num, alpha_den=alpha_den, n_grid=25)["infimum_power_over_frechet_interval"] >= target_power:
        hi = lo
        lo = max(10, int(lo * 0.7))
    while lo < hi:
        mid = (lo + hi) // 2
        inf_p = exact_frechet_infimum_power(mid, a, b_prime, alpha_num=alpha_num, alpha_den=alpha_den, n_grid=25)["infimum_power_over_frechet_interval"]
        if inf_p >= target_power:
            hi = mid
        else:
            lo = mid + 1
    return int(lo)


def run_sec91_r22_r26_exact_verification() -> dict[str, Any]:
    """Full exact numerical verification of EMFF-S20-21-A63-v1 sec. 9.1."""
    pt_low = r22_explicit_risks(0.8, 0.15)
    pt_hi = r22_explicit_risks(0.8, 0.50)
    pt_orig = r22_explicit_risks(1.0, 0.04)

    # Verify contract R26 numbers: 2703 / 8689 at alpha=0.025 and 3630 / 11746 at alpha=1/600
    alpha_specs = [
        ("alpha_0p025", 1, 40, 0.025, 2703, 8689),
        ("alpha_1_over_600", 1, 600, 1.0 / 600.0, 3630, 11746),
    ]
    alpha_results: dict[str, Any] = {}
    for label, anum, aden, aval, n_low_contract, n_hi_contract in alpha_specs:
        a_l, b_l = pt_low["a_early_risk"], pt_low["b_late_risk"]
        a_h, b_h = pt_hi["a_early_risk"], pt_hi["b_late_risk"]

        alpha_results[label] = {
            "alpha_exact": f"{anum}/{aden}",
            "d_0p15": {
                "contract_N": n_low_contract,
                "min_N_bh_continuous_mstar": min_n_r26_bh(a_l, b_l, alpha=aval, ceil_mstar=False),
                "min_N_bh_ceil_mstar": min_n_r26_bh(a_l, b_l, alpha=aval, ceil_mstar=True),
                "bh_cert_at_contract_N_continuous": r26_bernstein_hoeffding_certificate(
                    n_low_contract, a_l, b_l, alpha=aval, ceil_mstar=False
                ),
                "bh_cert_at_contract_N_ceil": r26_bernstein_hoeffding_certificate(
                    n_low_contract, a_l, b_l, alpha=aval, ceil_mstar=True
                ),
                "exact_frechet_infimum_power_at_contract_N": exact_frechet_infimum_power(
                    n_low_contract, a_l, b_l, alpha_num=anum, alpha_den=aden
                ),
                "min_N_exact_frechet_mcnemar_90pct": min_n_frechet_exact_mcnemar(
                    a_l, b_l, alpha_num=anum, alpha_den=aden
                ),
            },
            "d_0p50": {
                "contract_N": n_hi_contract,
                "min_N_bh_continuous_mstar": min_n_r26_bh(a_h, b_h, alpha=aval, ceil_mstar=False),
                "min_N_bh_ceil_mstar": min_n_r26_bh(a_h, b_h, alpha=aval, ceil_mstar=True),
                "bh_cert_at_contract_N_continuous": r26_bernstein_hoeffding_certificate(
                    n_hi_contract, a_h, b_h, alpha=aval, ceil_mstar=False
                ),
                "bh_cert_at_contract_N_ceil": r26_bernstein_hoeffding_certificate(
                    n_hi_contract, a_h, b_h, alpha=aval, ceil_mstar=True
                ),
                "exact_frechet_infimum_power_at_contract_N": exact_frechet_infimum_power(
                    n_hi_contract, a_h, b_h, alpha_num=anum, alpha_den=aden
                ),
                "min_N_exact_frechet_mcnemar_90pct": min_n_frechet_exact_mcnemar(
                    a_h, b_h, alpha_num=anum, alpha_den=aden
                ),
            },
        }

    # Verify exact genie reference margins (explicitly flagged NOT used for fixed-strategy power)
    p08, q32 = phi_cdf(-0.8), phi_cdf(-3.2)
    early_upper_low = 0.5 * (p08 + 0.15 * (1.0 - 2.0 * p08)) + 1.5 * q32
    late_upper_hi = p08 + q32
    genie_ref = {
        "NOT_USED_FOR_FIXED_STRATEGY_POWER": True,
        "d_0p15_early_upper": early_upper_low,
        "d_0p15_late_genie_lower_ref": 0.164470,
        "d_0p15_genie_gap": 0.164470 - early_upper_low,
        "d_0p15_tv_sum_budget_0p147_0p153": 0.008,
        "d_0p50_late_upper": late_upper_hi,
        "d_0p50_early_lower_ref": 0.25,
        "d_0p50_genie_gap": 0.25 - late_upper_hi,
        "d_0p50_tv_sum_budget_0p48_0p50": 0.017,
    }

    return sanitize_finite({
        "spec_section": "sec_9_1_R22_R26_Frechet",
        "r22_operating_points": {
            "A0p8_d0p15": pt_low,
            "A0p8_d0p50": pt_hi,
            "A1p0_d0p04_reference": pt_orig,
        },
        "r22_protective_genie_reference": genie_ref,
        "r26_frechet_and_bh_certificates": alpha_results,
        "eight_blind_sessions_64_roots_512_sufficient_for_r22": False,
    })


# ---------------------------------------------------------------------------
# PART 2: sec. 9.2 Exact R27 2-Witness / 3-Witness / F(W1,W2) / 1+i / Common Fault
# ---------------------------------------------------------------------------

def invert_r27_3witness_fail_closed(
    w1: np.ndarray,
    w2: np.ndarray,
    w3: np.ndarray,
    *,
    cov_eps: float = 1e-6,
    independent_failure_chains_certified: bool = True,
    cond_indep_gate_passed: bool = True,
) -> dict[str, Any]:
    """Fail-closed R27 3-witness z-inversion returning MODEL_UNKNOWN on degeneracy or common fault."""
    x1 = np.asarray(w1, dtype=np.float64).ravel()
    x2 = np.asarray(w2, dtype=np.float64).ravel()
    x3 = np.asarray(w3, dtype=np.float64).ravel()
    m1, m2, m3 = float(np.mean(x1)), float(np.mean(x2)), float(np.mean(x3))
    c1, c2, c3 = x1 - m1, x2 - m2, x3 - m3
    c12 = float(np.mean(c1 * c2))
    c13 = float(np.mean(c1 * c3))
    c23 = float(np.mean(c2 * c3))
    B = float(np.mean(c1 * c2 * c3))
    agreement_3way = float(np.mean((x1 == x2) & (x2 == x3)))

    # Compute raw naive inversion ONLY for diagnostic display of why common faults fool naive formulas
    prod_c = c12 * c13 * c23
    if c12 > 1e-18 and c13 > 1e-18 and c23 > 1e-18:
        z_raw = B / math.sqrt(prod_c)
        d_raw = 0.5 * (1.0 - z_raw / math.sqrt(4.0 + z_raw * z_raw))
    else:
        z_raw = 0.0
        d_raw = -1.0

    # Strict sec. 9.2 fail-closed admissibility checks
    reasons: list[str] = []
    if not independent_failure_chains_certified:
        reasons.append("MISSING_EXTERNAL_FAILURE_CHAIN_INDEPENDENCE_CERTIFICATION")
    if not cond_indep_gate_passed:
        reasons.append("CONDITIONAL_INDEPENDENCE_BOX_TEST_FAILED")
    if min(c12, c13, c23) <= cov_eps:
        reasons.append("NON_POSITIVE_OR_NEAR_DEGENERATE_COVARIANCE")
    if reasons:
        return {
            "status": "MODEL_UNKNOWN",
            "rejected": True,
            "rejection_reasons": reasons,
            "d_hat": "MODEL_UNKNOWN",
            "naive_unadmitted_d_hat_diagnostic": float(d_raw) if d_raw >= 0.0 else "NA",
            "agreement_3way": agreement_3way,
            "m1": m1,
            "m2": m2,
            "m3": m3,
            "c12": c12,
            "c13": c13,
            "c23": c23,
            "B_third_moment": B,
        }

    return {
        "status": "IDENTIFIED",
        "rejected": False,
        "rejection_reasons": [],
        "d_hat": float(d_raw),
        "z_stat": float(z_raw),
        "agreement_3way": agreement_3way,
        "m1": m1,
        "m2": m2,
        "m3": m3,
        "c12": c12,
        "c13": c13,
        "c23": c23,
        "B_third_moment": B,
    }


def _clopper_pearson_interval(k: int, n: int, alpha_tail: float = 0.05 / 50.0) -> tuple[float, float]:
    """Exact two-sided Clopper-Pearson interval with alpha_tail per tail (sec. 9.2.5: 0.05/(2*25))."""
    if n <= 0:
        return 0.0, 1.0
    lo = 0.0 if k <= 0 else float(beta_dist.ppf(alpha_tail, k, n - k + 1))
    hi = 1.0 if k >= n else float(beta_dist.ppf(1.0 - alpha_tail, k + 1, n - k))
    return lo, hi


def _check_sec925_conditional_independence_box(
    w_mat: np.ndarray,
    *,
    alpha_tail: float = 0.05 / 50.0,
) -> dict[str, Any]:
    """Verify sec. 9.2.5 Clopper-Pearson box intersection between 8 joint cells & 3-marginal product."""
    w = np.asarray(w_mat, dtype=np.int64)
    n = len(w)
    # Per-witness marginal CP boxes for P(W_j = 1 | D) and P(W_j = 0 | D)
    m_boxes = []
    for j in range(3):
        kj = int(np.sum(w[:, j] == 1))
        lo1, hi1 = _clopper_pearson_interval(kj, n, alpha_tail=alpha_tail)
        m_boxes.append(((1.0 - hi1, 1.0 - lo1), (lo1, hi1)))

    idx8 = (w[:, 0] << 2) | (w[:, 1] << 1) | w[:, 2]
    all_intersect = True
    cell_details: list[dict[str, Any]] = []
    for cell in range(8):
        b0, b1, b2 = (cell >> 2) & 1, (cell >> 1) & 1, cell & 1
        kc = int(np.sum(idx8 == cell))
        c_lo, c_hi = _clopper_pearson_interval(kc, n, alpha_tail=alpha_tail)
        p_lo = m_boxes[0][b0][0] * m_boxes[1][b1][0] * m_boxes[2][b2][0]
        p_hi = m_boxes[0][b0][1] * m_boxes[1][b1][1] * m_boxes[2][b2][1]
        intersects = (c_lo <= p_hi + 1e-12) and (p_lo <= c_hi + 1e-12)
        if not intersects:
            all_intersect = False
        cell_details.append({
            "cell_bits": f"{b0}{b1}{b2}",
            "count": kc,
            "joint_cp_box": [c_lo, c_hi],
            "product_cp_box": [p_lo, p_hi],
            "intersects": intersects,
        })
    return {
        "n_calibration_events": n,
        "alpha_tail": alpha_tail,
        "all_8_cells_intersect_product_box": all_intersect,
        "cells": cell_details,
    }


def run_sec92_r27_and_falsification_checks() -> dict[str, Any]:
    """Exact algebraic & falsification verification of EMFF-S20-21-A63-v1 sec. 9.2."""
    # 1. Exact 2-witness counterexample: (307, 333, 333, 627)/1600
    m = Fraction(2, 5)
    C = Fraction(51, 1600)
    d_L = Fraction(3, 20)
    a_L = Fraction(13, 40)
    k_L = Fraction(1, 2)
    assert a_L + d_L * k_L == m
    assert d_L * (1 - d_L) * (k_L ** 2) == C
    p11_L = m * m + C
    p10_L = m - p11_L
    p01_L = m - p11_L
    p00_L = 1 - 2 * m + p11_L
    assert (p11_L, p10_L, p01_L, p00_L) == (
        Fraction(307, 1600),
        Fraction(333, 1600),
        Fraction(333, 1600),
        Fraction(627, 1600),
    )

    d_H = 0.5
    k_H = math.sqrt(51.0) / 20.0
    a_H = 0.4 - math.sqrt(51.0) / 40.0
    m_H = a_H + d_H * k_H
    C_H = d_H * (1.0 - d_H) * (k_H ** 2)
    p11_H = m_H * m_H + C_H
    law_L = [float(p11_L), float(p10_L), float(p01_L), float(p00_L)]
    law_H = [p11_H, m_H - p11_H, m_H - p11_H, 1.0 - 2.0 * m_H + p11_H]
    max_2w_diff = max(abs(x - y) for x, y in zip(law_L, law_H))

    # Stable-state pre-registered calibration formula d = h1*h2/(h1*h2 + C12)
    h_L = m - a_L  # 3/40
    d_L_calib = (h_L * h_L) / (h_L * h_L + C)
    assert d_L_calib == d_L
    h_H = m_H - a_H
    d_H_calib = (h_H * h_H) / (h_H * h_H + C_H)

    # 2. Exact 3-witness z-inversion recovery
    B_L = d_L * (1 - d_L) * (1 - 2 * d_L) * (k_L ** 3)  # 357/32000
    assert B_L == Fraction(357, 32000)
    B_H = d_H * (1.0 - d_H) * (1.0 - 2.0 * d_H) * (k_H ** 3)  # exact 0.0
    z_L = float(B_L) / (float(C) ** 1.5)
    d_L_rec = 0.5 * (1.0 - z_L / math.sqrt(4.0 + z_L * z_L))
    z_H = B_H / (C_H ** 1.5)
    d_H_rec = 0.5 * (1.0 - z_H / math.sqrt(4.0 + z_H * z_H))

    # 3. Exhaustive F(W1, W2) invariance across ALL 16 Boolean deterministic maps {0,1}^2 -> {0,1}
    states_2w = [(1, 1), (1, 0), (0, 1), (0, 0)]
    max_tv_all_16_f = 0.0
    for fn_bits in range(16):
        # Joint distribution over 8 triples (w1, w2, F(w1, w2))
        dist_L = [0.0] * 8
        dist_H = [0.0] * 8
        for s_idx, (w1_v, w2_v) in enumerate(states_2w):
            f_val = (fn_bits >> s_idx) & 1
            cell = (w1_v << 2) | (w2_v << 1) | f_val
            dist_L[cell] += law_L[s_idx]
            dist_H[cell] += law_H[s_idx]
        tv_f = 0.5 * sum(abs(x - y) for x, y in zip(dist_L, dist_H))
        max_tv_all_16_f = max(max_tv_all_16_f, tv_f)

    # 4. Wilson-loop gauge invariance, rank-1, tree NO_CYCLE, and exact 1+i non-collinear witness
    z1 = np.array([1.0 + 0.0j, 0.0 + 0.0j], dtype=np.complex128)
    z2 = np.array([1.0 + 0.0j, 1.0 + 0.0j], dtype=np.complex128)
    z3 = np.array([1.0 + 0.0j, 0.0 + 1.0j], dtype=np.complex128)
    w_unnorm = complex(np.vdot(z1, z2) * np.vdot(z2, z3) * np.vdot(z3, z1))
    w_norm = normalized_coherence(z1, z2) * normalized_coherence(z2, z3) * normalized_coherence(z3, z1)
    wp_noncol = w_norm / abs(w_norm)
    # Verify local U(1) gauge invariance on non-collinear witness
    rng_g = derive_public_rng("sec92_verification", "WILSON_GAUGE", 0, "phase")
    max_u1_err_noncol = 0.0
    for _ in range(32):
        u1, u2, u3 = np.exp(1j * rng_g.uniform(-math.pi, math.pi, size=3))
        wg = complex(np.vdot(u1 * z1, u2 * z2) * np.vdot(u2 * z2, u3 * z3) * np.vdot(u3 * z3, u1 * z1))
        max_u1_err_noncol = max(max_u1_err_noncol, abs(wg - w_unnorm))

    # Local node C4 gauge invariance on 4-segment vector + rank-1 collinear check
    v4 = rng_g.standard_normal(64) + 1j * rng_g.standard_normal(64)
    base_w4 = wilson_4seg_metrics(v4)
    c4_max_r_err = 0.0
    c4_max_phi_err = 0.0
    for _ in range(32):
        ks = rng_g.integers(0, 4, size=4)
        v4_rot = np.concatenate([v4[i * 16 : (i + 1) * 16] * (1j ** int(ks[i])) for i in range(4)])
        rot_w4 = wilson_4seg_metrics(v4_rot)
        c4_max_r_err = max(c4_max_r_err, abs(rot_w4["r"] - base_w4["r"]))
        c4_max_phi_err = max(c4_max_phi_err, abs(rot_w4["r_phi"] - base_w4["r_phi"]))

    # Rank-1 collinear check: z_m = c_m * u
    u_col = rng_g.standard_normal(16) + 1j * rng_g.standard_normal(16)
    c_scalars = [0.7 * np.exp(1j * 0.4), 1.3 * np.exp(-1j * 1.1), 0.9 * np.exp(1j * 2.2), 1.5 * np.exp(-1j * 0.5)]
    v_rank1 = np.concatenate([cs * u_col for cs in c_scalars])
    w_rank1 = wilson_4seg_metrics(v_rank1)

    # Tree (0-1, 1-2, 2-3): zero triangles => NO_CYCLE
    tree_edges = {(0, 1), (1, 2), (2, 3)}
    tree_triangles = [
        (i, j, k)
        for i in range(4)
        for j in range(i + 1, 4)
        for k in range(j + 1, 4)
        if (i, j) in tree_edges and (j, k) in tree_edges and (i, k) in tree_edges
    ]

    # 5. Common-fault 3-copy rejection (EVEN AT 100% AGREEMENT!) + sec. 9.2.5 CP box check
    rng_cf = derive_public_rng("sec92_verification", "COMMON_FAULT", 0, "noise")
    n_cal = 400
    # True world has d = 0.50, while single faulty reference W_fault ~ Bern(0.15) independent of D is copied 3 times!
    d_true_cf = 0.50
    w_fault_main = (rng_cf.random(2000) < 0.15).astype(np.int64)
    w_fault_d0 = (rng_cf.random(n_cal) < 0.15).astype(np.int64)
    w_fault_d1 = (rng_cf.random(n_cal) < 0.15).astype(np.int64)
    box_cf_d0 = _check_sec925_conditional_independence_box(np.column_stack([w_fault_d0, w_fault_d0, w_fault_d0]))
    box_cf_d1 = _check_sec925_conditional_independence_box(np.column_stack([w_fault_d1, w_fault_d1, w_fault_d1]))
    cf_cond_pass = bool(box_cf_d0["all_8_cells_intersect_product_box"] and box_cf_d1["all_8_cells_intersect_product_box"])
    cf_verdict = invert_r27_3witness_fail_closed(
        w_fault_main,
        w_fault_main,
        w_fault_main,
        independent_failure_chains_certified=False,
        cond_indep_gate_passed=cf_cond_pass,
    )
    # Even if an adversary falsely claims external certification, the conditional-independence box STILL rejects!
    cf_verdict_even_if_claimed_ext = invert_r27_3witness_fail_closed(
        w_fault_main,
        w_fault_main,
        w_fault_main,
        independent_failure_chains_certified=True,
        cond_indep_gate_passed=cf_cond_pass,
    )

    # Contrast with genuine independent 3-chain witness calibration (World L d=0.15, a=0.325, k=0.50)
    d_ind = (rng_cf.random(4000) < 0.15).astype(np.int64)
    p_ind = np.where(d_ind[:, None] == 1, 0.825, 0.325)
    w_ind_main = (rng_cf.random((4000, 3)) < p_ind).astype(np.int64)
    w_ind_d0 = (rng_cf.random((n_cal, 3)) < 0.325).astype(np.int64)
    w_ind_d1 = (rng_cf.random((n_cal, 3)) < 0.825).astype(np.int64)
    box_ind_d0 = _check_sec925_conditional_independence_box(w_ind_d0)
    box_ind_d1 = _check_sec925_conditional_independence_box(w_ind_d1)
    ind_cond_pass = bool(box_ind_d0["all_8_cells_intersect_product_box"] and box_ind_d1["all_8_cells_intersect_product_box"])
    ind_verdict = invert_r27_3witness_fail_closed(
        w_ind_main[:, 0],
        w_ind_main[:, 1],
        w_ind_main[:, 2],
        independent_failure_chains_certified=True,
        cond_indep_gate_passed=ind_cond_pass,
    )

    return sanitize_finite({
        "spec_section": "sec_9_2_R27_Identifiability_and_Falsification",
        "two_witness_nonidentifiability": {
            "m_exact": str(m),
            "C_exact": str(C),
            "common_2w_law_1600_num": [307, 333, 333, 627],
            "world_L": {
                "d": float(d_L),
                "a_false_pos": float(a_L),
                "k_slope": float(k_L),
                "false_neg": float(1 - a_L - k_L),
                "both_errors_lt_0p5": bool(a_L < Fraction(1, 2) and (1 - a_L - k_L) < Fraction(1, 2)),
                "law_11_10_01_00": law_L,
                "stable_state_calibrated_d": float(d_L_calib),
            },
            "world_H": {
                "d": float(d_H),
                "a_false_pos": float(a_H),
                "k_slope": float(k_H),
                "false_neg": float(1.0 - a_H - k_H),
                "both_errors_lt_0p5": bool(a_H < 0.5 and (1.0 - a_H - k_H) < 0.5),
                "law_11_10_01_00": law_H,
                "stable_state_calibrated_d": float(d_H_calib),
            },
            "max_2w_law_diff": float(max_2w_diff),
        },
        "three_witness_z_inversion": {
            "world_L_B_exact_frac": str(B_L),
            "world_L_B": float(B_L),
            "world_L_recovered_d": float(d_L_rec),
            "world_H_B": float(B_H),
            "world_H_recovered_d": float(d_H_rec),
        },
        "f_w1_w2_postprocessing_invariance": {
            "all_16_boolean_functions_checked": True,
            "max_tv_distance_world_L_vs_H": float(max_tv_all_16_f),
            "strictly_invariant": bool(max_tv_all_16_f < 1e-15),
        },
        "wilson_loop_algebraic_witnesses": {
            "non_collinear_z1_z2_z3_unnorm_loop_real": float(w_unnorm.real),
            "non_collinear_z1_z2_z3_unnorm_loop_imag": float(w_unnorm.imag),
            "non_collinear_equals_1_plus_1i": bool(abs(w_unnorm - (1.0 + 1.0j)) < 1e-15),
            "non_collinear_normalized_wp_real": float(wp_noncol.real),
            "non_collinear_normalized_wp_imag": float(wp_noncol.imag),
            "non_collinear_abs_1_minus_wp": float(abs(1.0 - wp_noncol)),
            "non_collinear_local_u1_gauge_max_err": float(max_u1_err_noncol),
            "four_seg_local_c4_gauge_max_r_err": float(c4_max_r_err),
            "four_seg_local_c4_gauge_max_rphi_err": float(c4_max_phi_err),
            "rank1_collinear_r_phi": float(w_rank1["r_phi"]),
            "rank1_collinear_wp_equals_1": bool(w_rank1["r_phi"] < 1e-12),
            "tree_01_12_23_triangle_count": len(tree_triangles),
            "tree_status": "NO_CYCLE" if len(tree_triangles) == 0 else "UNEXPECTED_CYCLE",
        },
        "common_fault_3copy_falsification": {
            "true_reset_rate_d": d_true_cf,
            "faulty_reference_rate": 0.15,
            "three_copy_agreement_rate": cf_verdict["agreement_3way"],
            "sec925_cp_box_D0_all_intersect": box_cf_d0["all_8_cells_intersect_product_box"],
            "sec925_cp_box_D1_all_intersect": box_cf_d1["all_8_cells_intersect_product_box"],
            "verdict_fail_closed": cf_verdict,
            "verdict_even_if_external_cert_falsely_claimed": cf_verdict_even_if_claimed_ext,
            "rejected_despite_100pct_agreement": bool(
                cf_verdict["agreement_3way"] == 1.0
                and cf_verdict["status"] == "MODEL_UNKNOWN"
                and cf_verdict_even_if_claimed_ext["status"] == "MODEL_UNKNOWN"
            ),
        },
        "independent_3chain_admissibility_positive_control": {
            "true_reset_rate_d": 0.15,
            "sec925_cp_box_D0_all_intersect": box_ind_d0["all_8_cells_intersect_product_box"],
            "sec925_cp_box_D1_all_intersect": box_ind_d1["all_8_cells_intersect_product_box"],
            "verdict": ind_verdict,
        },
    })


# ---------------------------------------------------------------------------
# PART 3: Real USRP X310 LV5 Verification (Fleet-4 Bridge, Zero Hardcoded Paths)
# ---------------------------------------------------------------------------

def _qpsk_hard_2bit(eq: np.ndarray) -> np.ndarray:
    b_re = (eq.real < 0.0).astype(np.int64)
    b_im = (eq.imag < 0.0).astype(np.int64)
    return (b_re << 1) | b_im


def _unit_decode_hard_2bit(
    rx: np.ndarray,
    tx_pre: np.ndarray,
    *,
    cfo_prior: float | None = None,
    override_phase_rad: float | None = None,
) -> dict[str, Any]:
    y_u = unit_project(rx)
    omega_b4, pmr = sec82_cfo_estimate_with_pmr(y_u, unit_modulus_z4=True)
    if pmr >= 12.0 and abs(omega_b4) <= 0.03:
        omega = omega_b4
    elif cfo_prior is not None:
        omega = float(cfo_prior)
    else:
        omega = 0.0
    y_derot = y_u * np.exp(-1j * omega * np.arange(len(y_u), dtype=np.float64))
    p_len = len(tx_pre)
    if override_phase_rad is None:
        h_hat = np.vdot(tx_pre, y_derot[:p_len])
        phi_hat = math.atan2(h_hat.imag, h_hat.real) if abs(h_hat) > 1e-15 else 0.0
    else:
        phi_hat = float(override_phase_rad)
    eq_pay = y_derot[p_len:] * np.exp(-1j * phi_hat)
    s_hat_pay = (np.where(eq_pay.real >= 0.0, 1.0, -1.0) + 1j * np.where(eq_pay.imag >= 0.0, 1.0, -1.0)) / math.sqrt(2.0)
    dd_u = unit_project(y_derot[p_len:] * np.conj(s_hat_pay))
    w_dd = wilson_4seg_metrics(dd_u)
    return {
        "hard_2bit_codes": _qpsk_hard_2bit(eq_pay),
        "phi_hat_rad": float(phi_hat),
        "r_dd": w_dd["r"],
    }


def _estimate_causal_cfo_prior_loop0(
    y2: np.ndarray,
    base: float,
    sps_eff: float,
    syms_ref: np.ndarray,
) -> float:
    rx = extract_cttc_fractional_symbols(y2, base, sps_eff, 0, CTTC_FIT_SLICE[0] + 4096, length=8192)
    tx = syms_ref[CTTC_FIT_SLICE[0] + 4096 : CTTC_FIT_SLICE[0] + 4096 + 8192]
    z = unit_project(rx) * np.conj(tx)
    nfft = 16384
    spec = np.abs(np.fft.fft(z * np.hanning(len(z)), n=nfft))
    pk = int(np.argmax(spec))
    if pk >= nfft // 2:
        pk -= nfft
    return float(2.0 * math.pi * pk / float(nfft))


def run_real_usrp_lv5_verification(
    data_cache: Path,
    ordered_anchors: list[dict[str, Any]],
    syms_even: np.ndarray,
    syms_odd: np.ndarray,
) -> dict[str, Any]:
    """Real CTTC USRP X310 verification of R27, R26 paired correlations, and R22 Early/Late reversal."""
    t0 = time.perf_counter()
    cttc_work = data_cache / "cttc" / "work"
    rng = derive_public_rng("stage21_o_lv5", "REAL_USRP", 0, "order")

    # 1. Real USRP R27 2-witness vs 3-witness/Wilson audit on f2450_snr20 (clean) vs f708_snr10 (beat spur)
    #    plus honest matched-SNR weak-signal audit (f2450_snr10 vs f708_snr10)
    cap_r3: dict[str, np.ndarray] = {}
    cap_pkts: dict[str, list[dict[str, Any]]] = {}
    starts_r27 = np.arange(CTTC_TEST_SLICE[0] + 64, CTTC_TEST_SLICE[1] - 512, 480, dtype=np.int64)[:200]

    for cid in ("f2450_snr20_QPSK", "f2450_snr10_QPSK", "f708_snr10_QPSK", "f433_snr0_QPSK"):
        anchor = next(a for a in ordered_anchors if a["capture_id"] == cid)
        y2 = np.memmap(cttc_work / "data" / cid / "file_2.dat", dtype="<c8", mode="r")
        syms_ref = syms_odd if int(anchor["bit_alignment"]) == 1 else syms_even
        base, sps_eff, n_loops = cttc_capture_layout(anchor, len(y2))
        cfo_prior = _estimate_causal_cfo_prior_loop0(y2, base, sps_eff, syms_ref)
        half_lp = n_loops // 2
        lps3 = [half_lp, half_lp + 1, half_lp + 2]
        r_mat = np.empty((len(starts_r27), 3), dtype=np.float64)
        pkts: list[dict[str, Any]] = []
        for pi, st in enumerate(starts_r27):
            tx_pkt = syms_ref[int(st) : int(st) + CTTC_PKT_LEN]
            rxs = [extract_cttc_fractional_symbols(y2, base, sps_eff, lp, int(st), length=CTTC_PKT_LEN) for lp in lps3]
            for li in range(3):
                r_mat[pi, li] = _unit_decode_hard_2bit(rxs[li], tx_pkt[:CTTC_PREAMBLE_LEN], cfo_prior=cfo_prior)["r_dd"]
            if pi < 160:
                pkts.append({"tx_pkt": tx_pkt, "rxs": rxs, "cfo_prior": cfo_prior})
        del y2
        cap_r3[cid] = r_mat
        cap_pkts[cid] = pkts

    # Matched 2-witness vs 3-witness test on real USRP f2450_snr20 vs f708_snr10
    def _emp_rank_u(arr_2d: np.ndarray) -> np.ndarray:
        out = np.empty_like(arr_2d)
        nr = arr_2d.shape[0]
        for col in range(arr_2d.shape[1]):
            ord_idx = np.argsort(arr_2d[:, col], kind="mergesort")
            rk = np.empty(nr, dtype=np.float64)
            rk[ord_idx] = (np.arange(nr, dtype=np.float64) + 0.5) / float(nr)
            out[:, col] = rk
        return out

    u_clean = _emp_rank_u(cap_r3["f2450_snr20_QPSK"])
    u_spur = _emp_rank_u(cap_r3["f708_snr10_QPSK"])
    n_ep = 2400

    def _draw_matched_world(d_true: float, a_fp: float, k_s: float) -> dict[str, Any]:
        D = (rng.random(n_ep) < d_true).astype(np.int64)
        ic = rng.integers(0, len(u_clean), size=(n_ep, 3))
        is_ = rng.integers(0, len(u_spur), size=(n_ep, 3))
        u_loop = np.empty((n_ep, 3), dtype=np.float64)
        for j in range(3):
            u_loop[:, j] = np.where(D == 1, u_spur[is_[:, j], j], u_clean[ic[:, j], j])
        u_jit = np.clip(u_loop + rng.uniform(-0.5 / len(u_clean), 0.5 / len(u_clean), size=(n_ep, 3)), 0.0, 1.0)
        thr = np.where(D[:, None] == 1, 1.0 - (a_fp + k_s), 1.0 - a_fp)
        W = (u_jit >= thr).astype(np.int64)
        c2 = [
            int(np.sum((W[:, 0] == 1) & (W[:, 1] == 1))),
            int(np.sum((W[:, 0] == 1) & (W[:, 1] == 0))),
            int(np.sum((W[:, 0] == 0) & (W[:, 1] == 1))),
            int(np.sum((W[:, 0] == 0) & (W[:, 1] == 0))),
        ]
        idx8 = (W[:, 0] << 2) | (W[:, 1] << 1) | W[:, 2]
        c8 = [int(np.sum(idx8 == k)) for k in range(8)]
        inv = invert_r27_3witness_fail_closed(W[:, 0], W[:, 1], W[:, 2])
        return {"d_true": d_true, "counts_2w": c2, "counts_3w": c8, "inversion": inv}

    w_L = _draw_matched_world(0.15, 13.0 / 40.0, 0.5)
    w_H = _draw_matched_world(0.50, 0.4 - math.sqrt(51.0) / 40.0, math.sqrt(51.0) / 20.0)
    chi2_2w, p_2w, _, _ = chi2_contingency(np.array([w_L["counts_2w"], w_H["counts_2w"]]))
    chi2_3w, p_3w, _, _ = chi2_contingency(np.array([w_L["counts_3w"], w_H["counts_3w"]]))
    _, fish_2w = fisher_exact(np.array([[w_L["counts_2w"][0], n_ep - w_L["counts_2w"][0]], [w_H["counts_2w"][0], n_ep - w_H["counts_2w"][0]]]))

    # Honest weak-signal check on unmodified real matched-SNR f2450_snr10 vs f708_snr10
    fc10, fs10 = cap_r3["f2450_snr10_QPSK"], cap_r3["f708_snr10_QPSK"]
    tau10 = float(np.median(np.concatenate([fc10.ravel(), fs10.ravel()])))
    Wc10, Ws10 = (fc10 >= tau10).astype(np.int64), (fs10 >= tau10).astype(np.int64)
    D10 = (rng.random(2000) < 0.15).astype(np.int64)
    W10 = np.where(D10[:, None] == 1, Ws10[rng.integers(0, len(Ws10), size=2000)], Wc10[rng.integers(0, len(Wc10), size=2000)])
    weak_signal_verdict = invert_r27_3witness_fail_closed(W10[:, 0], W10[:, 1], W10[:, 2], cov_eps=1e-4)

    # 2. Real USRP X310 unit-modulus paired-error correlation & exact Frechet inequality across ALL 9 captures
    frechet_real_caps: list[dict[str, Any]] = []
    pooled_e0, pooled_e1, pooled_pow0_s, pooled_pow0_y = [], [], [], []
    for anchor in ordered_anchors:
        cid = str(anchor["capture_id"])
        y2 = np.memmap(cttc_work / "data" / cid / "file_2.dat", dtype="<c8", mode="r")
        syms_ref = syms_odd if int(anchor["bit_alignment"]) == 1 else syms_even
        base, sps_eff, n_loops = cttc_capture_layout(anchor, len(y2))
        cfo_prior = _estimate_causal_cfo_prior_loop0(y2, base, sps_eff, syms_ref)
        lp0, lp1 = n_loops // 2, n_loops // 2 + 1
        sts = np.arange(CTTC_TEST_SLICE[0] + 128, CTTC_TEST_SLICE[1] - 512, 1024, dtype=np.int64)[:100]
        ea, eb = [], []
        for st in sts:
            tx_pkt = syms_ref[int(st) : int(st) + CTTC_PKT_LEN]
            gt = _qpsk_hard_2bit(tx_pkt[CTTC_PREAMBLE_LEN:])
            rx0 = extract_cttc_fractional_symbols(y2, base, sps_eff, lp0, int(st), length=CTTC_PKT_LEN)
            rx1 = extract_cttc_fractional_symbols(y2, base, sps_eff, lp1, int(st), length=CTTC_PKT_LEN)
            d0 = _unit_decode_hard_2bit(rx0, tx_pkt[:CTTC_PREAMBLE_LEN], cfo_prior=cfo_prior)
            d1 = _unit_decode_hard_2bit(rx1, tx_pkt[:CTTC_PREAMBLE_LEN], cfo_prior=cfo_prior)
            e0 = int(np.any(d0["hard_2bit_codes"] != gt))
            e1 = int(np.any(d1["hard_2bit_codes"] != gt))
            ea.append(e0)
            eb.append(e1)
            pooled_pow0_s.append(wilson_4seg_metrics(unit_project(make_zero_phase(rx0[CTTC_PREAMBLE_LEN:])))["r"])
            pooled_pow0_y.append(e0)
        del y2
        pooled_e0.extend(ea)
        pooled_e1.extend(eb)
        ea_a, eb_a = np.array(ea, dtype=np.int64), np.array(eb, dtype=np.int64)
        ma, mb = float(np.mean(ea_a)), float(np.mean(eb_a))
        q_emp = float(np.mean(ea_a != eb_a))
        delta_c = abs(ma - mb)
        q_max = min(ma + mb, 2.0 - ma - mb)
        p11 = float(np.mean((ea_a == 1) & (eb_a == 1)))
        denom = math.sqrt(max(ma * (1.0 - ma) * mb * (1.0 - mb), 0.0))
        rho = float((p11 - ma * mb) / denom) if denom > 1e-15 else 0.0
        frechet_real_caps.append({
            "capture_id": cid,
            "n_pairs": len(ea),
            "marginal_a": ma,
            "marginal_b": mb,
            "delta": delta_c,
            "q_emp": q_emp,
            "Q_frechet_max": q_max,
            "frechet_bounds_satisfied": bool(delta_c - 1e-12 <= q_emp <= q_max + 1e-12),
            "rho_pair": rho,
        })

    pe0, pe1 = np.array(pooled_e0, dtype=np.int64), np.array(pooled_e1, dtype=np.int64)
    p_ma, p_mb = float(np.mean(pe0)), float(np.mean(pe1))
    p_qemp = float(np.mean(pe0 != pe1))
    p_del = abs(p_ma - p_mb)
    p_qmax = min(p_ma + p_mb, 2.0 - p_ma - p_mb)
    p_den = math.sqrt(max(p_ma * (1.0 - p_ma) * p_mb * (1.0 - p_mb), 0.0))
    p_rho = float((float(np.mean((pe0 == 1) & (pe1 == 1))) - p_ma * p_mb) / p_den) if p_den > 1e-15 else 0.0

    # 3. Within-coherence-time (0.256 ms) real USRP R22 Early/Late Reversal with STRICT SealedMemoryChannel
    reversal_rows: list[dict[str, Any]] = []
    for label, cid, d_rst in (
        ("f433_snr0_coherent_d0p00", "f433_snr0_QPSK", 0.00),
        ("f433_snr0_coherent_d0p15", "f433_snr0_QPSK", 0.15),
        ("f433_snr0_coherent_d0p50", "f433_snr0_QPSK", 0.50),
        ("f708_snr10_spur_d0p00", "f708_snr10_QPSK", 0.00),
        ("f708_snr10_spur_d0p50", "f708_snr10_QPSK", 0.50),
    ):
        e_early, e_late = [], []
        total_sealed_bits = 0
        for pkt in cap_pkts[cid]:
            tx_p = pkt["tx_pkt"]
            tx_old, tx_new = tx_p[:128], tx_p[128:]
            gt0, gt1 = _qpsk_hard_2bit(tx_old[16:128]), _qpsk_hard_2bit(tx_new[16:128])
            cfo_p = pkt["cfo_prior"]

            y_u0 = unit_project(pkt["rxs"][0])
            om0, pmr0 = sec82_cfo_estimate_with_pmr(y_u0, unit_modulus_z4=True)
            use_om = om0 if (pmr0 >= 12.0 and abs(om0) <= 0.03) else cfo_p
            y_derot = y_u0 * np.exp(-1j * use_om * np.arange(len(y_u0), dtype=np.float64))
            y_old, y_new = y_derot[:128].copy(), y_derot[128:].copy()
            if d_rst > 0.0 and rng.random() < d_rst:
                y_new = -y_new

            he = np.vdot(tx_old[:16], y_old[:16])
            phi_e = math.atan2(he.imag, he.real) if abs(he) > 1e-15 else 0.0
            hl = np.vdot(tx_new[:16], y_new[:16])
            phi_l = math.atan2(hl.imag, hl.real) if abs(hl) > 1e-15 else 0.0

            aligned_old = []
            for r_lp in pkt["rxs"]:
                ru = unit_project(r_lp)[:128]
                oml, pmrl = sec82_cfo_estimate_with_pmr(ru, unit_modulus_z4=True)
                uo = oml if (pmrl >= 12.0 and abs(oml) <= 0.03) else cfo_p
                yd = ru * np.exp(-1j * uo * np.arange(128, dtype=np.float64))
                h_l = np.vdot(tx_old[:16], yd[:16])
                ph_l = math.atan2(h_l.imag, h_l.real) if abs(h_l) > 1e-15 else 0.0
                aligned_old.append(yd[16:128] * np.exp(-1j * ph_l))
            # Seal pre-seal Old Coord 0 strictly through 2-bit SealedMemoryChannel (ZERO soft reuse!)
            ch = SealedMemoryChannel(bits_per_slot=2)
            ch.seal(_qpsk_hard_2bit(np.mean(aligned_old, axis=0)))
            total_sealed_bits += ch.total_bits_sealed
            c0_sealed = ch.unseal()
            c1_early = _qpsk_hard_2bit(y_new[16:128] * np.exp(-1j * phi_e))
            c0_late = _qpsk_hard_2bit(aligned_old[1])
            c1_late = _qpsk_hard_2bit(y_new[16:128] * np.exp(-1j * phi_l))

            e_early.append(0.5 * float(np.mean(c0_sealed != gt0)) + 0.5 * float(np.mean(c1_early != gt1)))
            e_late.append(0.5 * float(np.mean(c0_late != gt0)) + 0.5 * float(np.mean(c1_late != gt1)))
        me, ml = float(np.mean(e_early)), float(np.mean(e_late))
        reversal_rows.append({
            "operating_point": label,
            "reset_prob_d": d_rst,
            "n_episodes": len(cap_pkts[cid]),
            "sealed_bits_2bit_channel": total_sealed_bits,
            "zero_stale_soft_sample_reuse": True,
            "early_arm_ser": me,
            "late_arm_ser": ml,
            "late_minus_early_pp": float((ml - me) * 100.0),
            "winner": "EARLY_PILOT" if me < ml else ("LATE_PILOT" if ml < me else "TIE"),
        })

    return sanitize_finite({
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "ZERO_FABRICATED_JOULES": ZERO_FABRICATED_JOULES,
        "elapsed_sec": float(time.perf_counter() - t0),
        "r27_real_usrp_matched_2w_vs_3w": {
            "clean_capture_D0": "f2450_snr20_QPSK",
            "spur_capture_D1": "f708_snr10_QPSK",
            "world_L_d15": w_L,
            "world_H_d50": w_H,
            "two_witness_chi2_p": float(p_2w),
            "two_witness_fisher_p11": float(fish_2w),
            "three_witness_chi2_p": float(p_3w),
        },
        "r27_real_usrp_weak_signal_matched_snr_honest_check": {
            "clean_capture": "f2450_snr10_QPSK",
            "spur_capture": "f708_snr10_QPSK",
            "verdict": weak_signal_verdict,
        },
        "r26_real_usrp_paired_error_frechet_audit": {
            "pooled_9captures": {
                "n_pairs": len(pooled_e0),
                "marginal_a": p_ma,
                "marginal_b": p_mb,
                "delta": p_del,
                "q_emp": p_qemp,
                "Q_frechet_max": p_qmax,
                "frechet_bounds_satisfied": bool(p_del - 1e-12 <= p_qemp <= p_qmax + 1e-12),
                "rho_pair": p_rho,
            },
            "unit_modulus_zero_phase_auroc": compute_auroc_tie_aware(
                np.array(pooled_pow0_y, dtype=np.int64), np.array(pooled_pow0_s, dtype=np.float64)
            ),
            "per_capture": frechet_real_caps,
        },
        "r22_real_usrp_within_coherence_early_late_reversal": reversal_rows,
    })


def run_all_lv5_checks(
    data_cache: Path | None = None,
    ordered_anchors: list[dict[str, Any]] | None = None,
    syms_even: np.ndarray | None = None,
    syms_odd: np.ndarray | None = None,
) -> dict[str, Any]:
    """Run exact sec. 9.1 + sec. 9.2 numerical proofs and optional real USRP X310 verification."""
    out: dict[str, Any] = {
        "spec_id": SPEC_ID,
        "PROVENANCE": PROVENANCE,
        "EVAL_MODE": EVAL_MODE,
        "FRESH_BENCH_STATUS": FRESH_BENCH_STATUS,
        "STAGE21_GATE_STATUS": STAGE21_GATE_STATUS,
        "ZERO_FABRICATED_JOULES": ZERO_FABRICATED_JOULES,
        "sec_9_1_r22_r26_exact": run_sec91_r22_r26_exact_verification(),
        "sec_9_2_r27_and_falsification_exact": run_sec92_r27_and_falsification_checks(),
    }
    if data_cache is not None and ordered_anchors is not None and syms_even is not None and syms_odd is not None:
        out["real_usrp_x310_lv5_verification"] = run_real_usrp_lv5_verification(
            data_cache, ordered_anchors, syms_even, syms_odd
        )
    return sanitize_finite(out)
