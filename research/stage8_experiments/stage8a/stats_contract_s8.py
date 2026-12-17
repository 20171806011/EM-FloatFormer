"""Locked Stage 8 pre-registered statistical contract (CPU + Real-SDR + GPU).

Extends Stage 7 stats_contract.py with:
- Exact Clopper-Pearson & paired binary-difference intervals
- Empirical Bernstein for strictly bounded i.i.d. random variables (L_test=128, alpha_test=0.03)
- Clamped Empirical Bernstein with explicit analytical tail margin (never passes unbounded values)
- Exact cluster sign-flip permutation tests (2^G exact for G<=16, Monte Carlo for G>16)
- Holm-Bonferroni FWER step-down adjustment
- Cluster-block bootstrap 95% CI (10,000 resamples)
- Paired Student-t CI (nominal + Bonferroni adjusted)
- Strict three-way verdict (PASS / FAIL / INCONCLUSIVE)
"""
from __future__ import annotations

import math
from typing import Dict, List, Sequence, Tuple

import numpy as np
from scipy.stats import beta as beta_dist, t as student_t


MASTER_SEED = 20260801
ALPHA_CAL = 0.02
ALPHA_TEST = 0.03
L_CAL_MAX = 64
L_TEST = 128
N_BINARY_TOST = 131072
N_BOUNDED_CONT_TOST = 262144
N_SEARCH_TRIALS = 16384


def make_rng(module_id: int, sub_id: int, arm_id: int = 0) -> np.random.Generator:
    """Disjoint deterministic SeedSequence stream per (module, sub, arm)."""
    ss = np.random.SeedSequence([MASTER_SEED, int(module_id), int(sub_id), int(arm_id)])
    return np.random.default_rng(ss)


def clopper_pearson_ci(k: int, n: int, alpha: float) -> Tuple[float, float]:
    """Exact two-sided Clopper-Pearson confidence interval at level 1 - alpha."""
    if n <= 0:
        return (0.0, 1.0)
    k = int(k)
    lo = 0.0 if k <= 0 else float(beta_dist.ppf(alpha / 2.0, k, n - k + 1))
    hi = 1.0 if k >= n else float(beta_dist.ppf(1.0 - alpha / 2.0, k + 1, n - k))
    return (lo, hi)


def paired_binary_diff_ci(a_err: np.ndarray, b_err: np.ndarray, alpha: float) -> Tuple[float, float, float]:
    """Exact distribution-free CI for E[a_err - b_err] on paired binary {0,1} indicators."""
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
    alpha_family: float = ALPHA_TEST,
    num_intervals: int = L_TEST,
    lo_bound: float | None = None,
    hi_bound: float | None = None,
) -> Tuple[float, float, float, float]:
    """Empirical Bernstein CI for strictly bounded i.i.d. samples of full width R."""
    arr = np.asarray(x, dtype=np.float64)
    n = int(arr.size)
    if n < 2:
        raise ValueError("Empirical Bernstein requires N >= 2")
    if lo_bound is not None and hi_bound is not None:
        if float(np.min(arr)) < lo_bound - 1e-12 or float(np.max(arr)) > hi_bound + 1e-12:
            raise ValueError(
                f"Unbounded sample passed to Empirical Bernstein: [{np.min(arr)}, {np.max(arr)}] "
                f"outside [{lo_bound}, {hi_bound}]"
            )
    mean = float(np.mean(arr))
    v_hat = float(np.var(arr, ddof=1))
    log_term = math.log((4.0 * float(num_intervals)) / float(alpha_family))
    hw = math.sqrt(max(0.0, 2.0 * v_hat * log_term / float(n))) + (
        7.0 * float(range_width) * log_term / (3.0 * float(n - 1))
    )
    return (mean, mean - hw, mean + hw, hw)


def clamped_bernstein_ci(
    x: np.ndarray,
    clamp_lo: float,
    clamp_hi: float,
    tail_margin_lo: float,
    tail_margin_hi: float,
    alpha_family: float = ALPHA_TEST,
    num_intervals: int = L_TEST,
) -> Tuple[float, float, float, float]:
    """Empirical Bernstein on explicitly clamped samples + certified analytical tail margin."""
    arr = np.clip(np.asarray(x, dtype=np.float64), clamp_lo, clamp_hi)
    mean, lo, hi, hw = empirical_bernstein_ci(
        arr,
        range_width=clamp_hi - clamp_lo,
        alpha_family=alpha_family,
        num_intervals=num_intervals,
        lo_bound=clamp_lo,
        hi_bound=clamp_hi,
    )
    return (mean, lo - float(tail_margin_lo), hi + float(tail_margin_hi), hw)


def paired_t_ci(diffs: np.ndarray, alpha: float = 0.05) -> Tuple[float, float, float, float]:
    """Two-sided paired Student-t CI and two-sided p-value."""
    d = np.asarray(diffs, dtype=np.float64)
    n = int(d.size)
    if n < 2:
        m = float(np.mean(d)) if n == 1 else 0.0
        return (m, -math.inf, math.inf, 1.0)
    mean = float(np.mean(d))
    sd = float(np.std(d, ddof=1))
    se = sd / math.sqrt(n)
    if se == 0.0:
        p = 0.0 if mean != 0.0 else 1.0
        return (mean, mean, mean, p)
    t_crit = float(student_t.ppf(1.0 - alpha / 2.0, df=n - 1))
    t_stat = abs(mean / se)
    p_val = float(2.0 * student_t.sf(t_stat, df=n - 1))
    return (mean, mean - t_crit * se, mean + t_crit * se, p_val)


def cluster_sign_flip_test(
    cluster_diffs: Sequence[float],
    alternative: str = "greater",
    mc_draws: int = 50000,
    seed: int = 20260899,
) -> Dict[str, float]:
    """Exact cluster sign-flip permutation test (exact 2^G for G<=16, MC for G>16).

    Also returns cluster bootstrap 95% CI (10,000 resamples).
    """
    d = np.asarray(cluster_diffs, dtype=np.float64)
    g = int(d.size)
    obs = float(np.mean(d))
    if g <= 16:
        n_states = 1 << g
        idx = np.arange(n_states, dtype=np.uint32)[:, None]
        bits = (idx >> np.arange(g, dtype=np.uint32)[None, :]) & 1
        signs = np.where(bits == 1, 1.0, -1.0)
        null_means = (signs @ d) / float(g)
        exact = True
    else:
        rng = np.random.default_rng(seed)
        signs = rng.choice(np.array([-1.0, 1.0]), size=(mc_draws, g))
        null_means = (signs @ d) / float(g)
        n_states = mc_draws
        exact = False

    if alternative == "greater":
        count = int(np.sum(null_means >= obs - 1e-15))
    elif alternative == "less":
        count = int(np.sum(null_means <= obs + 1e-15))
    else:
        count = int(np.sum(np.abs(null_means) >= abs(obs) - 1e-15))

    p_val = float(count / n_states) if exact else float((count + 1) / (n_states + 1))

    # Cluster bootstrap 95% CI (10,000 resamples)
    rng_b = np.random.default_rng(seed + 17)
    b_idx = rng_b.integers(0, g, size=(10000, g))
    b_means = np.mean(d[b_idx], axis=1)
    ci_lo, ci_hi = float(np.percentile(b_means, 2.5)), float(np.percentile(b_means, 97.5))

    return {
        "G": g,
        "exact": exact,
        "n_states": int(n_states),
        "mean_diff": obs,
        "p_value": p_val,
        "boot95_lo": ci_lo,
        "boot95_hi": ci_hi,
    }


def holm_bonferroni(p_values: Dict[str, float], alpha: float = 0.05) -> Dict[str, Dict[str, float | bool]]:
    """Holm-Bonferroni step-down FWER adjustment."""
    items = sorted(p_values.items(), key=lambda kv: kv[1])
    m = len(items)
    out: Dict[str, Dict[str, float | bool]] = {}
    running_max = 0.0
    rejected_so_far = True
    for rank, (name, p) in enumerate(items):
        adj = min(1.0, p * (m - rank))
        running_max = max(running_max, adj)
        rej = rejected_so_far and (running_max <= alpha)
        if not rej:
            rejected_so_far = False
        out[name] = {
            "p_raw": float(p),
            "p_holm": float(running_max),
            "reject_fwer": bool(rej),
        }
    return out


def tost_verdict(diff_lo: float, diff_hi: float, delta: float) -> str:
    if diff_lo > -delta and diff_hi < delta:
        return "PASS"
    if diff_lo >= delta or diff_hi <= -delta:
        return "FAIL"
    return "INCONCLUSIVE"


def directional_verdict(lo: float, hi: float, threshold: float) -> str:
    if lo > threshold:
        return "PASS"
    if hi <= threshold:
        return "FAIL"
    return "INCONCLUSIVE"


def upper_budget_verdict(lo: float, hi: float, upper_bound: float, delta: float) -> str:
    cap = upper_bound + delta
    if hi <= cap:
        return "PASS"
    if lo > cap:
        return "FAIL"
    return "INCONCLUSIVE"


def summary_verdict(verdicts: Dict[str, str]) -> str:
    vals = list(verdicts.values())
    if any(v == "FAIL" for v in vals):
        return "FAIL"
    if all(v == "PASS" for v in vals):
        return "PASS"
    return "INCONCLUSIVE"
