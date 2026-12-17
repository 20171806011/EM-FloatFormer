"""Pre-registered statistical contract for Stage 7 Phase I CPU experiments.

Implements exact Clopper-Pearson intervals, exact paired binary-difference intervals,
Empirical Bernstein intervals for bounded i.i.d. random variables, TOST equivalence /
directional / upper-budget verdicts, calibration interval propagation, and certified
1D numerical integration of F(s) = E[tanh^2(s + sqrt(s) * Z)].
"""
from __future__ import annotations

import math
from typing import Dict, Tuple

import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr
from scipy.stats import beta as beta_dist


ALPHA_CAL = 0.02
ALPHA_TEST = 0.03


def clopper_pearson_ci(k: int, n: int, alpha: float) -> Tuple[float, float]:
    """Exact two-sided Clopper-Pearson confidence interval at level 1 - alpha."""
    if n <= 0:
        return (0.0, 1.0)
    k = int(k)
    lo = 0.0 if k <= 0 else float(beta_dist.ppf(alpha / 2.0, k, n - k + 1))
    hi = 1.0 if k >= n else float(beta_dist.ppf(1.0 - alpha / 2.0, k + 1, n - k))
    return (lo, hi)


def paired_binary_diff_ci(a_err: np.ndarray, b_err: np.ndarray, alpha: float) -> Tuple[float, float, float]:
    """Exact distribution-free CI for E[a_err - b_err] on paired binary {0,1} indicators.

    Bounds p10 = P(a=1, b=0) and p01 = P(a=0, b=1) separately via Clopper-Pearson at alpha/2
    each, returning (point_est, lo, hi) where point_est = mean(a_err - b_err).
    """
    a = np.asarray(a_err, dtype=np.int64)
    b = np.asarray(b_err, dtype=np.int64)
    n = int(a.size)
    k10 = int(np.sum((a == 1) & (b == 0)))
    k01 = int(np.sum((a == 0) & (b == 1)))
    lo10, hi10 = clopper_pearson_ci(k10, n, alpha / 2.0)
    lo01, hi01 = clopper_pearson_ci(k01, n, alpha / 2.0)
    est = (k10 - k01) / float(n)
    return (est, lo10 - hi01, hi10 - lo01)


def empirical_bernstein_ci(
    x: np.ndarray,
    range_width: float,
    alpha_family: float,
    num_intervals: int,
) -> Tuple[float, float, float, float]:
    """Empirical Bernstein CI for i.i.d. samples bounded in an interval of full width R.

    Uses halfwidth = sqrt(2 * v_hat * log(4*L/alpha) / N) + 7 * R * log(4*L/alpha) / (3 * (N - 1)).
    Returns (mean, lo, hi, halfwidth).
    """
    arr = np.asarray(x, dtype=np.float64)
    n = int(arr.size)
    if n < 2:
        raise ValueError("Empirical Bernstein requires N >= 2")
    mean = float(np.mean(arr))
    v_hat = float(np.var(arr, ddof=1))
    log_term = math.log((4.0 * float(num_intervals)) / float(alpha_family))
    hw = math.sqrt(max(0.0, 2.0 * v_hat * log_term / float(n))) + (
        7.0 * float(range_width) * log_term / (3.0 * float(n - 1))
    )
    return (mean, mean - hw, mean + hw, hw)


def propagate_diff_interval(
    obs_ci: Tuple[float, float],
    pred_ci: Tuple[float, float],
) -> Tuple[float, float]:
    """Exact interval propagation for (obs - pred): [obs_lo - pred_hi, obs_hi - pred_lo]."""
    return (obs_ci[0] - pred_ci[1], obs_ci[1] - pred_ci[0])


def tost_verdict(diff_lo: float, diff_hi: float, delta: float) -> str:
    """TOST equivalence verdict against (-delta, +delta)."""
    if diff_lo > -delta and diff_hi < delta:
        return "PASS"
    if diff_lo >= delta or diff_hi <= -delta:
        return "FAIL"
    return "INCONCLUSIVE"


def directional_verdict(lo: float, hi: float, threshold: float) -> str:
    """Directional threshold verdict for testing d > threshold."""
    if lo > threshold:
        return "PASS"
    if hi <= threshold:
        return "FAIL"
    return "INCONCLUSIVE"


def upper_budget_verdict(lo: float, hi: float, upper_bound: float, delta: float) -> str:
    """One-sided upper-bound check: estimate must not exceed upper_bound + delta."""
    cap = upper_bound + delta
    if hi <= cap:
        return "PASS"
    if lo > cap:
        return "FAIL"
    return "INCONCLUSIVE"


def compute_F_certified(s: float) -> Tuple[float, float, float]:
    """Certified 1D integral for F(s) = E_{Z~N(0,1)}[tanh^2(s + sqrt(s)*Z)].

    Integrates over [-10, 10] and adds exact two-tail bound 2*Phi(-10) + quad error.
    Returns (val, lo, hi).
    """
    if s <= 0.0:
        return (0.0, 0.0, 0.0)
    rt = math.sqrt(s)
    inv_sqrt_2pi = 1.0 / math.sqrt(2.0 * math.pi)

    def integrand(z: float) -> float:
        t = math.tanh(s + rt * z)
        return (t * t) * inv_sqrt_2pi * math.exp(-0.5 * z * z)

    val, abserr = quad(integrand, -10.0, 10.0, epsabs=1e-13, epsrel=1e-13, limit=200)
    tail = 2.0 * float(ndtr(-10.0))  # tanh^2 in [0, 1]
    lo = max(0.0, val - abserr)
    hi = min(1.0, val + abserr + tail)
    return (val, lo, hi)


def water_fill_value(eigs: np.ndarray, q: int, lam: float) -> Tuple[float, np.ndarray]:
    """Exact rank-truncated water-filling D(H) and optimal precision allocation s_i.

    Args:
        eigs: 1D array of nonnegative eigenvalues (will be sorted descending).
        q: rank cap min(K, m).
        lam: trace budget K / sigma^2.
    Returns:
        (D_val, s_alloc) where s_alloc aligns with sorted descending eigenvalues.
    """
    d = np.sort(np.asarray(eigs, dtype=np.float64))[::-1]
    d = np.maximum(d, 0.0)
    m = d.size
    q_eff = min(int(q), m)
    s = np.zeros(m, dtype=np.float64)
    if lam <= 0.0 or q_eff <= 0 or d[0] <= 0.0:
        return (0.0, s)

    top = d[:q_eff]
    pos_mask = top > 0.0
    k_max = int(np.sum(pos_mask))
    if k_max == 0:
        return (0.0, s)

    sqrt_top = np.sqrt(top[:k_max])
    chosen_k = 1
    chosen_sqrt_nu = sqrt_top[0] / (lam + 1.0)
    for k in range(k_max, 0, -1):
        sqrt_nu = float(np.sum(sqrt_top[:k])) / (lam + float(k))
        if sqrt_top[k - 1] > sqrt_nu:
            chosen_k = k
            chosen_sqrt_nu = sqrt_nu
            break

    s[:chosen_k] = (sqrt_top[:chosen_k] / chosen_sqrt_nu) - 1.0
    s[:chosen_k] = np.maximum(s[:chosen_k], 0.0)
    val = float(np.sum(top[:chosen_k] * (s[:chosen_k] / (1.0 + s[:chosen_k]))))
    return (val, s)


def summary_verdict(verdicts: Dict[str, str]) -> str:
    vals = list(verdicts.values())
    if any(v == "FAIL" for v in vals):
        return "FAIL"
    if all(v == "PASS" for v in vals):
        return "PASS"
    return "INCONCLUSIVE"
