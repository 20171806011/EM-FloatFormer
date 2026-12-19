"""Root-level paired non-zero margin inference (Dot2API #58 Amendment #4).

Provides finite-sample valid confidence intervals, test inversions, and strictly
separated multiplicity / decision rules for Stage 22 primary comparisons:

1. Explicit refusal of conditional zero-difference McNemar for non-zero margins
   (`delta_min = +0.20`, `delta_NI = -0.05` public / `-0.08` blind).
2. Paired binary non-zero risk-difference inference:
   - Exact Tango (1998) constrained MLE & asymptotic score test inversion.
   - Exact finite-sample unconditional supremum p-value & CI inversion over the
     full nuisance parameter interval `theta = p01 in [max(0, -delta0), (1-delta0)/2]`
     (Chan 1998 / Berger-Boos 1994 style using Tango's score ordering statistic).
3. General root-level / cluster-level paired difference inference:
   - Studentized cluster bootstrap-t (bootstrap-t + percentile side-by-side,
     root-level clustering with DEFF / ICC diagnostics & zero-SE guard).
   - Shifted paired sign-flip permutation test & inversion (exact 2^n enumeration
     for n <= 14; deterministic PCG64 Phipson-Smyth Monte Carlo for n > 14), with
     explicit symmetry-assumption annotation for binary data.
4. Exact Clopper-Pearson binomial bounds (`0/64 -> 4.57%`, `0/128 -> 2.31%`,
   `0/256 -> 1.16%`).
5. Strictly separated decision frameworks:
   - Intersection-Union Test (IUT): simultaneous conjunction only (no single-claim
     inference without multiplicity adjustment).
   - Holm-Bonferroni step-down (`0.025 / 0.05` for `K=2, FWER=0.05`).
   - Bonferroni (`0.025 / 0.025` for `K=2, FWER=0.05`).
   - Role separation enforcing `K=2` primary (`EM2 - B0` degraded + clean NI)
     distinct from mechanism/diagnostic arms and separate `HOL` family locking.

All JSON outputs produced by CLI or helpers contain finite numbers only.
"""
from __future__ import annotations

import argparse
import heapq
import json
import math
from typing import Any, Literal, Mapping, Sequence

import numpy as np
from scipy.special import gammaln
from scipy.stats import beta as scipy_beta
from scipy.stats import norm as scipy_norm

from . import (
    DEFAULT_ALPHA_ONE_SIDED,
    DEFAULT_DELTA_MIN_DEGRADED,
    DEFAULT_DELTA_NI_BLIND,
    DEFAULT_DELTA_NI_PUBLIC,
    DEFAULT_FWER_ONE_SIDED,
    STATS_V2_SPEC_ID,
)

Alternative = Literal["greater", "less", "two-sided"]
ClusterWeighting = Literal["equal_root", "proportional"]
SplitRole = Literal["public_confirm", "blind", "pub_dev_reused", "diagnostic"]
ArmRole = Literal["primary_degraded", "primary_clean_ni", "mechanism", "diagnostic", "hol_mechanism"]

DEFAULT_BOOTSTRAP_RESAMPLES: int = 10_000
DEFAULT_PERM_RESAMPLES: int = 10_000
DEFAULT_SEED: int = 22058
DEFAULT_EXACT_ENUM_MAX_N: int = 14
DEFAULT_MAX_EXACT_TRINOMIAL_N: int = 256
CERTIFIED_BOUND_METHOD: str = "exact_trinomial_monotone_interval_enclosure_bnb"
DEFAULT_BNB_TOL: float = 1e-4
DEFAULT_MAX_BNB_INTERVALS: int = 20_000
_FP_REL_SLACK: float = 1e-10
_FP_PROB_PAD: float = 2e-15


# =============================================================================
# 0. Input Validation & JSON Hygiene Helpers
# =============================================================================

def assert_finite_json_obj(obj: Any, context: str = "root") -> None:
    """Recursively verify that a JSON-serializable structure has only finite numbers."""
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            assert_finite_json_obj(v, f"{context}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_finite_json_obj(v, f"{context}[{i}]")
    elif isinstance(obj, bool) or obj is None or isinstance(obj, (str, int)):
        return
    elif isinstance(obj, (float, np.floating)):
        if not math.isfinite(float(obj)):
            raise ValueError(f"Non-finite float at {context}: {obj!r}")
    elif isinstance(obj, np.integer):
        return
    else:
        raise TypeError(f"Unsupported JSON value type at {context}: {type(obj).__name__}")


def _safe_json_float(val: float, *, cap: float = 1e300) -> float | None:
    """Convert internal +/-inf sentinels cleanly without emitting non-finite JSON."""
    f = float(val)
    if math.isnan(f):
        raise ValueError("Unexpected NaN encountered during statistical calculation")
    if math.isinf(f):
        return None if abs(f) > cap else f
    return f


def _as_binary_pair(
    arm_a_ok: Sequence[bool | int],
    arm_b_ok: Sequence[bool | int],
) -> tuple[np.ndarray, np.ndarray]:
    a = np.asarray(arm_a_ok)
    b = np.asarray(arm_b_ok)
    if a.ndim != 1 or b.ndim != 1 or a.shape != b.shape:
        raise ValueError(f"Paired binary vectors must be 1D with matching shape, got {a.shape} vs {b.shape}")
    if a.size == 0:
        raise ValueError("Paired binary vectors must be non-empty")
    for name, arr in (("arm_a_ok", a), ("arm_b_ok", b)):
        if arr.dtype.kind == "b":
            continue
        if arr.dtype.kind in ("i", "u"):
            if not np.all((arr == 0) | (arr == 1)):
                raise ValueError(f"{name} must contain only 0/1 or bool values")
            continue
        raise ValueError(f"{name} must be boolean or integer 0/1, got dtype={arr.dtype}")
    return a.astype(np.int64, copy=False), b.astype(np.int64, copy=False)


def _paired_counts(a: np.ndarray, b: np.ndarray) -> tuple[int, int, int, int, int]:
    n = int(a.size)
    n11 = int(np.sum((a == 1) & (b == 1)))
    n10 = int(np.sum((a == 1) & (b == 0)))
    n01 = int(np.sum((a == 0) & (b == 1)))
    n00 = int(np.sum((a == 0) & (b == 0)))
    assert n11 + n10 + n01 + n00 == n
    return n, n11, n10, n01, n00


def _validate_counts(n: int, n10: int, n01: int) -> None:
    if n <= 0:
        raise ValueError(f"n must be positive, got {n}")
    if n10 < 0 or n01 < 0 or n10 + n01 > n:
        raise ValueError(f"Invalid paired discordant counts: n={n}, n10={n10}, n01={n01}")


def _validate_margin(margin: float) -> float:
    m = float(margin)
    if not math.isfinite(m) or m < -1.0 or m > 1.0:
        raise ValueError(f"Binary risk-difference margin must be in [-1, 1], got {margin!r}")
    return m


def _validate_alpha(alpha: float, name: str = "alpha") -> float:
    a = float(alpha)
    if not math.isfinite(a) or a <= 0.0 or a >= 1.0:
        raise ValueError(f"{name} must be strictly in (0, 1), got {alpha!r}")
    return a


def _validate_root_alignment(
    root_ids_a: Sequence[str] | None,
    root_ids_b: Sequence[str] | None,
    n_expected: int,
) -> None:
    if (root_ids_a is None) != (root_ids_b is None):
        raise ValueError("Both root_ids_a and root_ids_b must be provided together or both omitted")
    if root_ids_a is None or root_ids_b is None:
        return
    ids_a = list(root_ids_a)
    ids_b = list(root_ids_b)
    if len(ids_a) != n_expected or len(ids_b) != n_expected:
        raise ValueError(f"root_ids length mismatch: expected {n_expected}, got {len(ids_a)} and {len(ids_b)}")
    if len(set(ids_a)) != n_expected:
        raise ValueError("Duplicate root IDs detected; root-level paired tests require unique root IDs")
    if ids_a != ids_b:
        raise ValueError("Paired root_ids alignment mismatch between arm_a and arm_b")


# =============================================================================
# 1. Exact Clopper-Pearson Binomial Bounds
# =============================================================================

def clopper_pearson_bounds(k: int, n: int, *, alpha: float = DEFAULT_ALPHA_ONE_SIDED) -> dict[str, Any]:
    """Compute exact Clopper-Pearson one-sided and two-sided confidence bounds.

    Reproduces Dot2API #58 Amendment #2/#4 zero-event upper bounds:
    - `0/64 -> 0.045730` (`4.57%`)
    - `0/128 -> 0.023132` (`2.31%`)
    - `0/256 -> 0.011634` (`1.16%`)
    """
    a = _validate_alpha(alpha)
    if n <= 0:
        raise ValueError(f"n must be positive, got {n}")
    if k < 0 or k > n:
        raise ValueError(f"k must be in [0, n], got k={k}, n={n}")

    # Exact closed forms for k=0 and k=n prevent numerical tail artifacts.
    if k == 0:
        one_sided_lb = 0.0
        one_sided_ub = 1.0 - (a ** (1.0 / n))
        two_sided_lb = 0.0
        two_sided_ub = 1.0 - ((0.5 * a) ** (1.0 / n))
    elif k == n:
        one_sided_lb = a ** (1.0 / n)
        one_sided_ub = 1.0
        two_sided_lb = (0.5 * a) ** (1.0 / n)
        two_sided_ub = 1.0
    else:
        one_sided_lb = float(scipy_beta.ppf(a, k, n - k + 1))
        one_sided_ub = float(scipy_beta.ppf(1.0 - a, k + 1, n - k))
        two_sided_lb = float(scipy_beta.ppf(0.5 * a, k, n - k + 1))
        two_sided_ub = float(scipy_beta.ppf(1.0 - 0.5 * a, k + 1, n - k))

    return {
        "k": int(k),
        "n": int(n),
        "rate": float(k / n),
        "alpha": a,
        "one_sided_lower": float(one_sided_lb),
        "one_sided_upper": float(one_sided_ub),
        "two_sided_ci": [float(two_sided_lb), float(two_sided_ub)],
        "independence_note": "Assumes n independent Bernoulli roots; invalid for repeated queries or shared roots.",
    }


# =============================================================================
# 2. Explicit Zero-Diff McNemar Gate (Refuses Non-Zero Margins!)
# =============================================================================

def exact_mcnemar_zero_diff(
    arm_a_ok: Sequence[bool | int],
    arm_b_ok: Sequence[bool | int],
    *,
    margin: float = 0.0,
    alternative: Alternative = "greater",
) -> dict[str, Any]:
    """Exact conditional McNemar test STRICTLY for `margin == 0.0`.

    Raises `ValueError` for any non-zero margin because conditioning on total
    discordant count `m = n10 + n01` eliminates `p11 + p00` and tests strictly
    `H0: p10 = p01` (`delta = 0`), NOT `H0: p10 - p01 <= delta0` when `delta0 != 0`.
    """
    m_val = float(margin)
    if not math.isfinite(m_val) or m_val != 0.0:
        raise ValueError(
            f"Exact zero-difference McNemar CANNOT test non-zero margin={margin!r} "
            "(Dot2API #58 Amendment #4). Conditioning on m = n10 + n01 tests strictly "
            "H0: p10 - p01 = 0. Use `exact_unconditional_paired_diff_test` or "
            "`tango_score_test_and_ci` for non-zero margins such as +0.20, -0.05, or -0.08."
        )
    if alternative not in ("greater", "less", "two-sided"):
        raise ValueError(f"Unsupported alternative: {alternative!r}")

    a, b = _as_binary_pair(arm_a_ok, arm_b_ok)
    n, n11, n10, n01, n00 = _paired_counts(a, b)
    disc = n10 + n01
    if disc == 0:
        p_val = 1.0
    elif alternative == "greater":
        p_val = _binom_half_upper_tail(disc, n10)
    elif alternative == "less":
        p_val = _binom_half_upper_tail(disc, n01)
    else:
        k_min = min(n10, n01)
        p_val = min(1.0, 2.0 * _binom_half_upper_tail(disc, disc - k_min))

    return {
        "method": "exact_mcnemar_zero_diff_ONLY",
        "margin": 0.0,
        "alternative": alternative,
        "n": n,
        "n11": n11,
        "n10": n10,
        "n01": n01,
        "n00": n00,
        "discordant_m": disc,
        "delta_hat": float((n10 - n01) / n),
        "p_value": float(p_val),
    }


def _binom_half_upper_tail(m: int, k: int) -> float:
    """Exact Pr(Bin(m, 0.5) >= k) computed stably in log-space for arbitrarily large m."""
    if k <= 0:
        return 1.0
    if k > m:
        return 0.0
    log_denom = m * math.log(2.0)
    j = np.arange(k, m + 1, dtype=np.float64)
    log_terms = gammaln(m + 1.0) - gammaln(j + 1.0) - gammaln(m - j + 1.0) - log_denom
    max_lt = float(np.max(log_terms))
    val = math.exp(max_lt) * float(np.sum(np.exp(log_terms - max_lt)))
    return float(min(1.0, max(0.0, val)))


# =============================================================================
# 3. Tango (1998) Constrained MLE & Score Statistic (Scalar + Vectorized)
# =============================================================================

def _tango_ll_scalar(n: int, b: int, c: int, delta0: float, th: float) -> float:
    """Trinomial profile log-likelihood up to additive constant at `theta = p01`."""
    p10 = th + delta0
    p01 = th
    pdiag = 1.0 - 2.0 * th - delta0
    # Allow tiny floating-point rounding overshoot only right at exact domain boundaries.
    if p10 < -1e-14 or p01 < -1e-14 or pdiag < -1e-14:
        return -math.inf
    p10 = max(0.0, p10)
    p01 = max(0.0, p01)
    pdiag = max(0.0, pdiag)
    ad = n - b - c
    s = 0.0
    if b > 0:
        if p10 <= 0.0:
            return -math.inf
        s += b * math.log(p10)
    if c > 0:
        if p01 <= 0.0:
            return -math.inf
        s += c * math.log(p01)
    if ad > 0:
        if pdiag <= 0.0:
            return -math.inf
        s += ad * math.log(pdiag)
    return s


def tango_constrained_q01(n: int, n10: int, n01: int, delta0: float) -> float:
    """Exact constrained MLE of `q01 = p01` under `H0: p10 - p01 = delta0`.

    Follows Tango (1998, Stat. Med. 17:891-908) by maximizing
    `b*log(theta + delta0) + c*log(theta) + (n-b-c)*log(1 - 2*theta - delta0)`
    over `theta in [max(0, -delta0), (1 - delta0)/2]`.
    """
    _validate_counts(n, n10, n01)
    d0 = _validate_margin(delta0)
    b = n10
    c = n01
    ad = n - b - c

    lo = max(0.0, -d0)
    hi = (1.0 - d0) / 2.0
    if hi <= lo:
        return float(lo)

    # Exact closed-form boundary solutions avoid floating-point cancellation at corners.
    if b == 0 and c == 0:
        return float(lo)
    if ad == 0:
        return float(hi)
    if c == 0 and d0 >= 0.0:
        th_star = (b - (2 * n - b) * d0) / (2.0 * n)
        return float(min(hi, max(lo, th_star)))
    if b == 0 and d0 <= 0.0:
        th_star = (c * (1.0 - d0)) / (2.0 * n)
        return float(min(hi, max(lo, th_star)))

    # General quadratic: A*theta^2 + B*theta + C = 0
    A = 2.0 * float(n)
    B = 2.0 * float(n) * d0 - float(b) * (1.0 + d0) - float(c) * (1.0 - d0)
    C = -float(c) * d0 * (1.0 - d0)
    disc = max(0.0, B * B - 4.0 * A * C)
    sqrt_disc = math.sqrt(disc)

    # Numerically stable quadratic roots (Citardauq form avoids catastrophic cancellation).
    if B >= 0.0:
        r1 = (-B - sqrt_disc) / (2.0 * A)
        r2 = (2.0 * C) / (-B - sqrt_disc) if (B + sqrt_disc) != 0.0 else 0.0
    else:
        r1 = (-B + sqrt_disc) / (2.0 * A)
        r2 = (2.0 * C) / (-B + sqrt_disc) if (-B + sqrt_disc) != 0.0 else 0.0

    cands = [lo, hi]
    for r in (r1, r2):
        if lo <= r <= hi:
            cands.append(r)
        elif r < lo and lo - r < 1e-13:
            cands.append(lo)
        elif r > hi and r - hi < 1e-13:
            cands.append(hi)
    return float(max(cands, key=lambda th: _tango_ll_scalar(n, b, c, d0, th)))


def tango_score_statistic_counts(n: int, n10: int, n01: int, delta0: float) -> float:
    """Tango (1998) score statistic `Z_T(delta0) = (d_hat - delta0) / sqrt(V0(delta0))`."""
    _validate_counts(n, n10, n01)
    d0 = _validate_margin(delta0)
    d_hat = (n10 - n01) / float(n)
    q01 = tango_constrained_q01(n, n10, n01, d0)
    v_num = max(0.0, 2.0 * q01 + d0 - d0 * d0)
    if v_num <= 0.0:
        if abs(d_hat - d0) <= 1e-15:
            return 0.0
        return math.inf if d_hat > d0 else -math.inf
    return float((d_hat - d0) / math.sqrt(v_num / float(n)))


def _tango_score_statistic_grid(n: int, b: np.ndarray, c: np.ndarray, delta0: float) -> np.ndarray:
    """Vectorized Tango (1998) score statistic across an entire (b, c) trinomial lattice."""
    d0 = float(delta0)
    nf = float(n)
    bf = b.astype(np.float64)
    cf = c.astype(np.float64)
    ad = nf - bf - cf
    lo = max(0.0, -d0)
    hi = 0.5 * (1.0 - d0)

    A = 2.0 * nf
    B = 2.0 * nf * d0 - bf * (1.0 + d0) - cf * (1.0 - d0)
    C = -cf * d0 * (1.0 - d0)
    disc = np.maximum(0.0, B * B - 4.0 * A * C)
    sd = np.sqrt(disc)

    # For interior points (b > 0, c > 0, ad > 0), the unique root in (lo, hi) is
    # always the larger root `(-B + sqrt(disc)) / (2*A)` because A > 0 and at theta=lo
    # the quadratic evaluates <= 0 while at theta=hi it evaluates >= 0.
    q01 = np.clip((-B + sd) / (2.0 * A), lo, hi)

    # Exact closed-form overrides on boundary edges:
    mask_bc0 = (b == 0) & (c == 0)
    if np.any(mask_bc0):
        q01[mask_bc0] = lo
    mask_ad0 = ad <= 0.0
    if np.any(mask_ad0):
        q01[mask_ad0] = hi
    if d0 >= 0.0:
        mask_c0 = (c == 0) & (~mask_bc0) & (~mask_ad0)
        if np.any(mask_c0):
            q01[mask_c0] = np.clip((bf[mask_c0] - (2.0 * nf - bf[mask_c0]) * d0) / (2.0 * nf), lo, hi)
    if d0 <= 0.0:
        mask_b0 = (b == 0) & (~mask_bc0) & (~mask_ad0)
        if np.any(mask_b0):
            q01[mask_b0] = np.clip((cf[mask_b0] * (1.0 - d0)) / (2.0 * nf), lo, hi)

    d_hat = (bf - cf) / nf
    v_num = np.maximum(0.0, 2.0 * q01 + d0 - d0 * d0)
    z = np.empty_like(d_hat)
    pos = v_num > 0.0
    z[pos] = (d_hat[pos] - d0) / np.sqrt(v_num[pos] / nf)
    if not np.all(pos):
        zero_diff = (~pos) & (np.abs(d_hat - d0) <= 1e-15)
        z[zero_diff] = 0.0
        z[(~pos) & (~zero_diff) & (d_hat > d0)] = np.inf
        z[(~pos) & (~zero_diff) & (d_hat < d0)] = -np.inf
    return z


def tango_score_p_value_counts(
    n: int,
    n10: int,
    n01: int,
    delta0: float,
    *,
    alternative: Alternative = "greater",
) -> float:
    """Asymptotic Tango (1998) score test p-value for `H0: p10 - p01 = delta0`."""
    if alternative not in ("greater", "less", "two-sided"):
        raise ValueError(f"Unsupported alternative: {alternative!r}")
    z = tango_score_statistic_counts(n, n10, n01, delta0)
    if math.isinf(z):
        if alternative == "greater":
            return 0.0 if z > 0 else 1.0
        if alternative == "less":
            return 0.0 if z < 0 else 1.0
        return 0.0
    if alternative == "greater":
        return float(scipy_norm.sf(z))
    if alternative == "less":
        return float(scipy_norm.cdf(z))
    return float(min(1.0, 2.0 * scipy_norm.sf(abs(z))))


def _invert_monotone_p_lower(
    p_fn: Any,
    target_alpha: float,
    lo: float = -1.0,
    hi: float = 1.0,
    tol: float = 1e-6,
    max_iter: int = 56,
) -> float:
    """Solve `sup {d in [lo, hi] : p_gt(d) <= target_alpha}` via bisection."""
    if p_fn(hi) <= target_alpha:
        return float(hi)
    if p_fn(lo) > target_alpha:
        return float(lo)
    a, b = float(lo), float(hi)
    for _ in range(max_iter):
        mid = 0.5 * (a + b)
        if p_fn(mid) <= target_alpha:
            a = mid
        else:
            b = mid
        if b - a <= tol:
            break
    return float(a)


def _invert_monotone_p_upper(
    p_fn: Any,
    target_alpha: float,
    lo: float = -1.0,
    hi: float = 1.0,
    tol: float = 1e-6,
    max_iter: int = 56,
) -> float:
    """Solve `inf {d in [lo, hi] : p_lt(d) <= target_alpha}` via bisection."""
    if p_fn(lo) <= target_alpha:
        return float(lo)
    if p_fn(hi) > target_alpha:
        return float(hi)
    a, b = float(lo), float(hi)
    for _ in range(max_iter):
        mid = 0.5 * (a + b)
        if p_fn(mid) <= target_alpha:
            b = mid
        else:
            a = mid
        if b - a <= tol:
            break
    return float(b)


def tango_score_test_and_ci(
    arm_a_ok: Sequence[bool | int],
    arm_b_ok: Sequence[bool | int],
    *,
    margin: float = 0.0,
    alpha: float = DEFAULT_ALPHA_ONE_SIDED,
    alternative: Alternative = "greater",
    root_ids_a: Sequence[str] | None = None,
    root_ids_b: Sequence[str] | None = None,
    ci_tol: float = 1e-6,
) -> dict[str, Any]:
    """Tango (1998) score test and inverted CI for arbitrary margin `delta0 in [-1, 1]`."""
    a_bin, b_bin = _as_binary_pair(arm_a_ok, arm_b_ok)
    n, n11, n10, n01, n00 = _paired_counts(a_bin, b_bin)
    _validate_root_alignment(root_ids_a, root_ids_b, n)
    d0 = _validate_margin(margin)
    al = _validate_alpha(alpha)

    q01_hat = tango_constrained_q01(n, n10, n01, d0)
    z_obs = tango_score_statistic_counts(n, n10, n01, d0)
    p_val = tango_score_p_value_counts(n, n10, n01, d0, alternative=alternative)

    p_gt = lambda d: tango_score_p_value_counts(n, n10, n01, d, alternative="greater")
    p_lt = lambda d: tango_score_p_value_counts(n, n10, n01, d, alternative="less")

    lb_1s = _invert_monotone_p_lower(p_gt, al, -1.0, 1.0, tol=ci_tol)
    ub_1s = _invert_monotone_p_upper(p_lt, al, -1.0, 1.0, tol=ci_tol)
    lb_2s = _invert_monotone_p_lower(p_gt, 0.5 * al, -1.0, 1.0, tol=ci_tol)
    ub_2s = _invert_monotone_p_upper(p_lt, 0.5 * al, -1.0, 1.0, tol=ci_tol)

    return {
        "method": "tango_1998_score_inversion_asymptotic",
        "zero_diff_mcnemar_used": False,
        "margin": d0,
        "alpha": al,
        "alternative": alternative,
        "n_roots": n,
        "counts": {"n11": n11, "n10": n10, "n01": n01, "n00": n00, "discordant_m": n10 + n01},
        "delta_hat": float((n10 - n01) / n),
        "constrained_q01_mle": float(q01_hat),
        "z_stat": _safe_json_float(z_obs),
        "p_value": float(p_val),
        "one_sided_lower": float(lb_1s),
        "one_sided_upper": float(ub_1s),
        "two_sided_ci": [float(lb_2s), float(ub_2s)],
        "reject_null": bool(p_val < al),
    }


# =============================================================================
# 4. Exact Finite-Sample Unconditional Paired Diff Test & Inversion (Chan/Tango)
# =============================================================================

_LOG_FACT_CACHE: dict[int, np.ndarray] = {}
_TRINOMIAL_LATTICE_CACHE: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]] = {}


def _get_log_factorials(n: int) -> np.ndarray:
    cached = _LOG_FACT_CACHE.get(n)
    if cached is not None:
        return cached
    arr = np.array([math.lgamma(k + 1.0) for k in range(n + 1)], dtype=np.float64)
    if n <= 256:
        _LOG_FACT_CACHE[n] = arr
    return arr


def _get_trinomial_lattice(n: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    if n < 0:
        raise ValueError(f"Lattice size n must be non-negative, got {n}")
    cached = _TRINOMIAL_LATTICE_CACHE.get(n)
    if cached is not None:
        return cached
    if n == 0:
        z_i = np.array([0], dtype=np.int32)
        z_f = np.array([0.0], dtype=np.float64)
        res = (z_i, z_i, z_i, z_f)
        _TRINOMIAL_LATTICE_CACHE[0] = res
        return res
    # Build all (b, c) with 0 <= b, c and b + c <= n.
    b_list = []
    c_list = []
    for bi in range(n + 1):
        rem = n - bi
        b_list.append(np.full(rem + 1, bi, dtype=np.int32))
        c_list.append(np.arange(rem + 1, dtype=np.int32))
    b_arr = np.concatenate(b_list)
    c_arr = np.concatenate(c_list)
    ad_arr = (n - b_arr - c_arr).astype(np.int32)
    # Exact log-space multinomial coefficients via math.lgamma (zero overflow for n <= 256).
    lf = _get_log_factorials(n)
    log_mult = lf[n] - lf[b_arr] - lf[c_arr] - lf[ad_arr]
    res = (b_arr, c_arr, ad_arr, log_mult)
    if n <= 256:
        _TRINOMIAL_LATTICE_CACHE[n] = res
    return res


def _outward_prob_box(a: float, b_hi: float, d0: float) -> tuple[tuple[float, float, float], tuple[float, float, float]]:
    """Return outward-rounded factor bounds `(p_lo, p_hi)` on sub-interval `[a, b_hi]`.

    For `u in [a, b_hi]` under `H0: p10 - p01 = d0`:
    - `p10 = u + d0` is nondecreasing -> in `[a + d0, b_hi + d0]`
    - `p01 = u` is nondecreasing -> in `[a, b_hi]`
    - `p_tie = 1 - 2u - d0` is nonincreasing -> in `[1 - 2*b_hi - d0, 1 - 2*a - d0]`
    """
    raw_1l = a + d0
    raw_1h = b_hi + d0
    raw_3l = 1.0 - 2.0 * b_hi - d0
    raw_3h = 1.0 - 2.0 * a - d0
    p1l = max(0.0, raw_1l - _FP_PROB_PAD) if raw_1l > 0.0 else 0.0
    p1h = min(1.0, raw_1h + _FP_PROB_PAD) if raw_1h > -_FP_PROB_PAD else 0.0
    p2l = max(0.0, a - _FP_PROB_PAD) if a > 0.0 else 0.0
    p2h = min(1.0, b_hi + _FP_PROB_PAD) if b_hi > 0.0 else 0.0
    p3l = max(0.0, raw_3l - _FP_PROB_PAD) if raw_3l > 0.0 else 0.0
    p3h = min(1.0, raw_3h + _FP_PROB_PAD) if raw_3h > -_FP_PROB_PAD else 0.0
    return (p1l, p2l, p3l), (p1h, p2h, p3h)


def _eval_trinomial_factor_sum_logs(
    lp1: float,
    lp2: float,
    lp3: float,
    b: np.ndarray,
    c: np.ndarray,
    ad: np.ndarray,
    log_coeff: np.ndarray,
) -> float:
    """Fast interior evaluation using precomputed `(log(p1), log(p2), log(p3))`.

    For `n <= 256`, `p1 + p2 + p3 <= 2.5` implies every exponent stays far below
    float64 overflow (`256 * log(2.5) + log(4) < 236 << 709`). Falls back to
    max-shifted log-sum-exp only when direct `exp` underflows to zero.
    """
    if b.size == 0:
        return 0.0
    lp = log_coeff + b * lp1 + c * lp2 + ad * lp3
    s = float(np.exp(lp).sum())
    if s > 0.0:
        return s
    max_lp = float(lp.max())
    if max_lp < -745.0:
        return 0.0
    return float(math.exp(max_lp) * float(np.exp(lp - max_lp).sum()))


def _eval_trinomial_factor_sum(
    p1: float,
    p2: float,
    p3: float,
    b: np.ndarray,
    c: np.ndarray,
    ad: np.ndarray,
    log_coeff: np.ndarray,
) -> float:
    """Evaluate `sum exp(log_coeff) * p1^b * p2^c * p3^ad` safely with `0^0 = 1`."""
    if b.size == 0:
        return 0.0
    if p1 > 0.0 and p2 > 0.0 and p3 > 0.0:
        return _eval_trinomial_factor_sum_logs(math.log(p1), math.log(p2), math.log(p3), b, c, ad, log_coeff)
    valid = np.ones(b.shape[0], dtype=bool)
    lp = log_coeff
    if p1 == 0.0:
        valid &= b == 0.0
    else:
        lp = lp + b * math.log(p1)
    if p2 == 0.0:
        valid &= c == 0.0
    else:
        lp = lp + c * math.log(p2)
    if p3 == 0.0:
        valid &= ad == 0.0
    else:
        lp = lp + ad * math.log(p3)
    if not np.any(valid):
        return 0.0
    lp_v = lp[valid]
    s = float(np.exp(lp_v).sum())
    if s > 0.0:
        return s
    max_lp = float(lp_v.max())
    if max_lp < -745.0:
        return 0.0
    return float(math.exp(max_lp) * float(np.exp(lp_v - max_lp).sum()))


def _eval_trinomial_factor_batch(
    us: np.ndarray,
    d0: float,
    b: np.ndarray,
    c: np.ndarray,
    ad: np.ndarray,
    log_coeff: np.ndarray,
) -> np.ndarray:
    """Vectorized evaluation of `sum exp(log_coeff) * (u+d0)^b * u^c * (1-2u-d0)^ad`."""
    out = np.zeros(us.shape[0], dtype=np.float64)
    if b.size == 0 or us.size == 0:
        return out
    p1 = np.maximum(0.0, us + d0)
    p2 = np.maximum(0.0, us)
    p3 = np.maximum(0.0, 1.0 - 2.0 * us - d0)
    interior = (p1 > 0.0) & (p2 > 0.0) & (p3 > 0.0)
    if np.any(interior):
        idx_int = np.nonzero(interior)[0]
        lp1 = np.log(p1[idx_int])
        lp2 = np.log(p2[idx_int])
        lp3 = np.log(p3[idx_int])
        chunk = 32
        for start in range(0, idx_int.size, chunk):
            end = min(idx_int.size, start + chunk)
            lp = (
                log_coeff[:, None]
                + b[:, None] * lp1[None, start:end]
                + c[:, None] * lp2[None, start:end]
                + ad[:, None] * lp3[None, start:end]
            )
            max_lp = np.max(lp, axis=0)
            safe = np.exp(lp - max_lp[None, :])
            sums = np.sum(safe, axis=0)
            out[idx_int[start:end]] = np.where(max_lp < -745.0, 0.0, np.exp(np.maximum(max_lp, -745.0)) * sums)
    for i in np.nonzero(~interior)[0]:
        out[i] = _eval_trinomial_factor_sum(float(p1[i]), float(p2[i]), float(p3[i]), b, c, ad, log_coeff)
    return out


def _build_signed_trinomial_arrays(
    b: np.ndarray,
    c: np.ndarray,
    ad: np.ndarray,
    log_mult: np.ndarray,
    weights: np.ndarray,
) -> tuple[tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray], tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]]:
    """Split signed integer finite-difference weights into positive and negative log-scaled tuples."""
    pos = weights > 0
    neg = weights < 0
    if np.any(pos):
        p_tup = (
            b[pos].astype(np.float64),
            c[pos].astype(np.float64),
            ad[pos].astype(np.float64),
            log_mult[pos] + np.log(weights[pos].astype(np.float64)),
        )
    else:
        empty = np.empty(0, dtype=np.float64)
        p_tup = (empty, empty, empty, empty)
    if np.any(neg):
        n_tup = (
            b[neg].astype(np.float64),
            c[neg].astype(np.float64),
            ad[neg].astype(np.float64),
            log_mult[neg] + np.log((-weights[neg]).astype(np.float64)),
        )
    else:
        empty = np.empty(0, dtype=np.float64)
        n_tup = (empty, empty, empty, empty)
    return p_tup, n_tup


def _build_trinomial_derivative_boundaries(
    n: int,
    mask: np.ndarray,
    b_arr: np.ndarray,
    c_arr: np.ndarray,
) -> tuple[
    tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray],
    tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray],
    tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray],
    tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray],
]:
    """Construct exact sparse boundary lattices for `d/du P_u(R)` and `d^2/du^2 P_u(R)`.

    By the exact trinomial derivative shift identity (zero division by zero at boundaries):
      d/du   P_u(R) = n * sum_{t in Delta_{n-1}} w1(t) * P_{u, n-1}(t),
      d^2/du^2 P_u(R) = n(n-1) * sum_{s in Delta_{n-2}} w2(s) * P_{u, n-2}(s),
    where w1(t) = 1[t+e1 in R] + 1[t+e2 in R] - 2*1[t+e3 in R] vanishes identically
    outside the O(n) boundary strip of R, and w2(s) = w1(s+e1) + w1(s+e2) - 2*w1(s+e3).
    """
    r_mat = np.zeros((n + 1, n + 1), dtype=np.int8)
    r_mat[b_arr, c_arr] = mask.astype(np.int8)

    b1, c1, ad1, lm1 = _get_trinomial_lattice(n - 1)
    w1_all = r_mat[b1 + 1, c1] + r_mat[b1, c1 + 1] - 2 * r_mat[b1, c1]
    b1_p, b1_n = _build_signed_trinomial_arrays(b1, c1, ad1, lm1, w1_all)

    if n >= 2:
        w1_mat = np.zeros((n + 1, n + 1), dtype=np.int8)
        w1_mat[b1, c1] = w1_all
        b2, c2, ad2, lm2 = _get_trinomial_lattice(n - 2)
        w2_all = w1_mat[b2 + 1, c2] + w1_mat[b2, c2 + 1] - 2 * w1_mat[b2, c2]
        b2_p, b2_n = _build_signed_trinomial_arrays(b2, c2, ad2, lm2, w2_all)
    else:
        empty = np.empty(0, dtype=np.float64)
        b2_p = (empty, empty, empty, empty)
        b2_n = (empty, empty, empty, empty)
    return b1_p, b1_n, b2_p, b2_n


def _tail_prob_at_theta(
    theta: float,
    delta0: float,
    bt: np.ndarray,
    ct: np.ndarray,
    adt: np.ndarray,
    log_ct: np.ndarray,
) -> float:
    """Exact trinomial tail probability at a single nuisance parameter `theta = p01`."""
    p10 = max(0.0, theta + delta0)
    p01 = max(0.0, theta)
    pdiag = max(0.0, 1.0 - 2.0 * theta - delta0)
    total = p10 + p01 + pdiag
    if total <= 0.0:
        return 0.0
    if abs(total - 1.0) > 1e-12:
        p10 /= total
        p01 /= total
        pdiag /= total
    return float(min(1.0, max(0.0, _eval_trinomial_factor_sum(p10, p01, pdiag, bt, ct, adt, log_ct))))


def exact_unconditional_p_value_certified(
    n: int,
    n10: int,
    n01: int,
    delta0: float,
    *,
    alternative: Alternative = "greater",
    theta_grid_size: int = 201,
    berger_boos_gamma: float = 0.0,
    bnb_tol: float = DEFAULT_BNB_TOL,
    max_bnb_intervals: int = DEFAULT_MAX_BNB_INTERVALS,
    early_stop_alpha: float | None = None,
) -> dict[str, Any]:
    """Certified global supremum upper bound for paired binary unconditional p-value.

    Over the full feasible nuisance interval `u = p01 in [max(0, -delta0), (1 - delta0)/2]`
    (or Berger-Boos `(1 - gamma)` Clopper-Pearson sub-interval with exact `+gamma` penalty),
    every trinomial probability term
      `P_u(k10, k01) = C(n; k10, k01) * (u + delta0)^k10 * u^k01 * (1 - 2u - delta0)^(n - k10 - k01)`
    is a product of three nonnegative monotone factors on any sub-interval `[a, b]`.

    Adaptive branch-and-bound combines:
    1. Exact 0th-order monotone-factor interval enclosure `U_0([a, b])` over `R`:
       `sum_{k in R} C(n; k) * (b + delta0)^k10 * b^k01 * (1 - 2a - delta0)^(n - k10 - k01)`;
    2. Exact 1st- and 2nd-order trinomial finite-difference monotone-factor enclosures
       over the O(n) boundary lattices `B_1 subset Delta_{n-1}` and `B_2 subset Delta_{n-2}`,
       providing exact monotonicity pruning (`M1+ <= 0` or `M1- >= 0`) and exact quadratic
       Taylor enclosure `U_2([a, b])` with outward IEEE-754 rounding.

    Returns a dictionary whose `p_value` is guaranteed `>= sup_{u in interval} P_u(R) + gamma`
    with `certification_gap = p_value - p_value_lower_bound <= bnb_tol` upon convergence.
    """
    _validate_counts(n, n10, n01)
    d0 = _validate_margin(delta0)
    if alternative not in ("greater", "less", "two-sided"):
        raise ValueError(f"Unsupported alternative: {alternative!r}")
    if theta_grid_size < 17:
        raise ValueError(f"theta_grid_size must be >= 17, got {theta_grid_size}")
    gamma = float(berger_boos_gamma)
    if not math.isfinite(gamma) or gamma < 0.0 or gamma >= 0.5:
        raise ValueError(f"berger_boos_gamma must be in [0, 0.5), got {berger_boos_gamma!r}")
    tol = float(bnb_tol)
    if not math.isfinite(tol) or tol <= 0.0 or tol >= 0.5:
        raise ValueError(f"bnb_tol must be strictly in (0, 0.5), got {bnb_tol!r}")
    max_iv = int(max_bnb_intervals)
    if max_iv < 32:
        raise ValueError(f"max_bnb_intervals must be >= 32, got {max_bnb_intervals!r}")

    lo = max(0.0, -d0)
    hi = 0.5 * (1.0 - d0)

    def _cert_dict(
        ub: float,
        lb: float,
        best_u: float,
        eff_lo_: float,
        eff_hi_: float,
        n_intervals: int,
        n_splits: int,
        n_heap: int,
        converged: bool,
    ) -> dict[str, Any]:
        ub_c = float(min(1.0, max(0.0, ub + gamma)))
        lb_c = float(min(ub_c, max(0.0, lb + gamma)))
        gap = float(max(0.0, ub_c - lb_c))
        return {
            "p_value": ub_c,
            "p_value_lower_bound": lb_c,
            "nuisance_argmax_theta_p01": float(best_u),
            "certified_global_supremum": bool(converged),
            "valid_outer_upper_bound": True,
            "certification_gap": gap,
            "bound_method": CERTIFIED_BOUND_METHOD,
            "nuisance_interval": [float(eff_lo_), float(eff_hi_)],
            "full_nuisance_interval": [float(lo), float(hi)],
            "n_bnb_intervals": int(n_intervals),
            "n_bnb_splits": int(n_splits),
            "n_active_heap_intervals": int(n_heap),
            "bnb_converged": bool(converged),
            "bnb_tol": tol,
        }

    # Degenerate margin endpoints delta0 = +/-1 collapse the trinomial to a point mass.
    if d0 >= 1.0:
        pv = 1.0 if alternative == "greater" else (0.0 if n10 < n else 1.0)
        return _cert_dict(pv, pv, lo, lo, lo, 1, 0, 0, True)
    if d0 <= -1.0:
        pv = 1.0 if alternative == "less" else (0.0 if n01 < n else 1.0)
        return _cert_dict(pv, pv, lo, lo, lo, 1, 0, 0, True)

    # Optional Berger-Boos nuisance restriction (strictly valid via +gamma penalty).
    eff_lo, eff_hi = lo, hi
    if gamma > 0.0:
        cp_obs = clopper_pearson_bounds(n01, n, alpha=gamma)
        ci_lo, ci_hi = cp_obs["two_sided_ci"]
        eff_lo = max(lo, float(ci_lo))
        eff_hi = min(hi, float(ci_hi))
        if eff_lo > eff_hi:
            eff_lo, eff_hi = lo, hi

    if early_stop_alpha is not None:
        es_raw = float(early_stop_alpha)
        if es_raw < gamma:
            # Even if sup == 0, p_value = gamma > early_stop_alpha.
            return _cert_dict(1.0, 0.0, 0.5 * (eff_lo + eff_hi), eff_lo, eff_hi, 1, 0, 0, True)
        eff_es: float | None = es_raw - gamma
    else:
        eff_es = None

    b_arr, c_arr, ad_arr, log_mult = _get_trinomial_lattice(n)
    z_grid = _tango_score_statistic_grid(n, b_arr, c_arr, d0)
    z_obs = tango_score_statistic_counts(n, n10, n01, d0)

    if alternative == "greater":
        if math.isinf(z_obs):
            mask = z_grid == z_obs if z_obs > 0 else np.ones_like(z_grid, dtype=bool)
        else:
            tol_z = 1e-12 * max(1.0, abs(z_obs))
            mask = z_grid >= (z_obs - tol_z)
    elif alternative == "less":
        if math.isinf(z_obs):
            mask = z_grid == z_obs if z_obs < 0 else np.ones_like(z_grid, dtype=bool)
        else:
            tol_z = 1e-12 * max(1.0, abs(z_obs))
            mask = z_grid <= (z_obs + tol_z)
    else:
        if math.isinf(z_obs):
            mask = np.isinf(z_grid)
        else:
            abs_obs = abs(z_obs)
            tol_z = 1e-12 * max(1.0, abs_obs)
            mask = np.abs(z_grid) >= (abs_obs - tol_z)

    if np.all(mask):
        return _cert_dict(1.0, 1.0, 0.5 * (eff_lo + eff_hi), eff_lo, eff_hi, 1, 0, 0, True)
    if not np.any(mask):
        return _cert_dict(0.0, 0.0, 0.5 * (eff_lo + eff_hi), eff_lo, eff_hi, 1, 0, 0, True)

    bt = b_arr[mask].astype(np.float64)
    ct = c_arr[mask].astype(np.float64)
    adt = ad_arr[mask].astype(np.float64)
    log_ct = log_mult[mask]

    ep = 1.0 + _FP_REL_SLACK
    em = 1.0 - _FP_REL_SLACK

    if eff_hi <= eff_lo:
        pL0, pU0 = _outward_prob_box(eff_lo, eff_lo, d0)
        lb0 = max(0.0, _eval_trinomial_factor_sum(*pL0, bt, ct, adt, log_ct) * em)
        ub0 = min(1.0, _eval_trinomial_factor_sum(*pU0, bt, ct, adt, log_ct) * ep)
        return _cert_dict(ub0, lb0, eff_lo, eff_lo, eff_hi, 1, 0, 0, ub0 - lb0 <= tol)

    # For n = 1, P_u(R) is affine in u so the exact global supremum sits at an endpoint.
    if n == 1:
        pLa, pUa = _outward_prob_box(eff_lo, eff_lo, d0)
        pLb, pUb = _outward_prob_box(eff_hi, eff_hi, d0)
        la = _eval_trinomial_factor_sum(*pLa, bt, ct, adt, log_ct) * em
        ua = _eval_trinomial_factor_sum(*pUa, bt, ct, adt, log_ct) * ep
        lb_ = _eval_trinomial_factor_sum(*pLb, bt, ct, adt, log_ct) * em
        ub_ = _eval_trinomial_factor_sum(*pUb, bt, ct, adt, log_ct) * ep
        best_u = eff_lo if la >= lb_ else eff_hi
        return _cert_dict(min(1.0, max(ua, ub_)), max(0.0, max(la, lb_)), best_u, eff_lo, eff_hi, 1, 0, 0, True)

    b1p, b1n, b2p, b2n = _build_trinomial_derivative_boundaries(n, mask, b_arr, c_arr)
    n1 = float(n)
    n2 = float(n * (n - 1))

    # Vectorized initial partition (64 panels by default when theta_grid_size >= 121).
    n_init = max(32, min(64, int(theta_grid_size) - 1))
    edges = np.linspace(eff_lo, eff_hi, n_init + 1, dtype=np.float64)
    mids = 0.5 * (edges[:-1] + edges[1:])
    all_u = np.concatenate([edges, mids])
    p_all = _eval_trinomial_factor_batch(all_u, d0, bt, ct, adt, log_ct)
    p_edges = p_all[: n_init + 1]
    p_mids = p_all[n_init + 1 :]

    best_idx = int(np.argmax(p_all))
    best_p_raw = float(min(1.0, max(0.0, p_all[best_idx])))
    best_u = float(all_u[best_idx])

    def _safe_point_ub(u: float, p_nom: float) -> float:
        p1 = u + d0
        p2 = u
        p3 = 1.0 - 2.0 * u - d0
        min_p = min(p1, p2, p3)
        if min_p < 1e-3:
            _, pU_pt = _outward_prob_box(u, u, d0)
            return min(1.0, _eval_trinomial_factor_sum(*pU_pt, bt, ct, adt, log_ct) * ep)
        rel = max(_FP_REL_SLACK, 4.0 * n1 * _FP_PROB_PAD / min_p)
        return min(1.0, p_nom * (1.0 + rel))

    def _safe_point_lb(u: float, p_nom: float) -> float:
        p1 = u + d0
        p2 = u
        p3 = 1.0 - 2.0 * u - d0
        min_p = min(p1, p2, p3)
        if min_p < 1e-3:
            pL_pt, _ = _outward_prob_box(u, u, d0)
            return max(0.0, _eval_trinomial_factor_sum(*pL_pt, bt, ct, adt, log_ct) * em)
        rel = max(_FP_REL_SLACK, 4.0 * n1 * _FP_PROB_PAD / min_p)
        return max(0.0, p_nom * max(0.0, 1.0 - rel))

    best_p_lb = _safe_point_lb(best_u, best_p_raw)
    best_p_ub = _safe_point_ub(best_u, best_p_raw)

    def _eval_pt(u: float) -> float:
        p1 = max(0.0, u + d0)
        p2 = max(0.0, u)
        p3 = max(0.0, 1.0 - 2.0 * u - d0)
        return float(min(1.0, max(0.0, _eval_trinomial_factor_sum(p1, p2, p3, bt, ct, adt, log_ct))))

    def _bound_interval(a: float, b_hi: float, pa: float, pb: float, m: float, pm: float) -> tuple[float, bool]:
        """Compute exact certified upper bound on `[a, b_hi]` and whether it is exact-monotone."""
        hh = 0.5 * (b_hi - a)
        pL, pU = _outward_prob_box(a, b_hi, d0)
        int_L = pL[0] > 0.0 and pL[1] > 0.0 and pL[2] > 0.0
        int_U = pU[0] > 0.0 and pU[1] > 0.0 and pU[2] > 0.0

        if int_L and int_U:
            l1L, l2L, l3L = math.log(pL[0]), math.log(pL[1]), math.log(pL[2])
            l1U, l2U, l3U = math.log(pU[0]), math.log(pU[1]), math.log(pU[2])
            s1p_U = _eval_trinomial_factor_sum_logs(l1U, l2U, l3U, *b1p)
            s1n_L = _eval_trinomial_factor_sum_logs(l1L, l2L, l3L, *b1n)
            m1_hi = n1 * (s1p_U * ep - s1n_L * em)
            if m1_hi <= 0.0:
                return _safe_point_ub(a, pa), True
            s1p_L = _eval_trinomial_factor_sum_logs(l1L, l2L, l3L, *b1p)
            s1n_U = _eval_trinomial_factor_sum_logs(l1U, l2U, l3U, *b1n)
            m1_lo = n1 * (s1p_L * em - s1n_U * ep)
            if m1_lo >= 0.0:
                return _safe_point_ub(b_hi, pb), True

            # Midpoint derivative enclosure (fast 2-call path when safely interior).
            p1m, p2m, p3m = m + d0, m, 1.0 - 2.0 * m - d0
            min_pm = min(p1m, p2m, p3m)
            if min_pm >= 1e-3:
                l1m, l2m, l3m = math.log(p1m), math.log(p2m), math.log(p3m)
                rel_m = max(_FP_REL_SLACK, 4.0 * n1 * _FP_PROB_PAD / min_pm)
                sp_m = _eval_trinomial_factor_sum_logs(l1m, l2m, l3m, *b1p)
                sn_m = _eval_trinomial_factor_sum_logs(l1m, l2m, l3m, *b1n)
                d1_lo = n1 * (sp_m * (1.0 - rel_m) - sn_m * (1.0 + rel_m))
                d1_hi = n1 * (sp_m * (1.0 + rel_m) - sn_m * (1.0 - rel_m))
            else:
                pLm, pUm = _outward_prob_box(m, m, d0)
                d1_lo = n1 * (
                    _eval_trinomial_factor_sum(*pLm, *b1p) * em
                    - _eval_trinomial_factor_sum(*pUm, *b1n) * ep
                )
                d1_hi = n1 * (
                    _eval_trinomial_factor_sum(*pUm, *b1p) * ep
                    - _eval_trinomial_factor_sum(*pLm, *b1n) * em
                )

            m2_hi = n2 * (
                _eval_trinomial_factor_sum_logs(l1U, l2U, l3U, *b2p) * ep
                - _eval_trinomial_factor_sum_logs(l1L, l2L, l3L, *b2n) * em
            )
        else:
            # 1. Exact first-derivative interval enclosure on O(n) boundary B_1 (monotonicity pruning).
            m1_hi = n1 * (
                _eval_trinomial_factor_sum(*pU, *b1p) * ep
                - _eval_trinomial_factor_sum(*pL, *b1n) * em
            )
            if m1_hi <= 0.0:
                return _safe_point_ub(a, pa), True
            m1_lo = n1 * (
                _eval_trinomial_factor_sum(*pL, *b1p) * em
                - _eval_trinomial_factor_sum(*pU, *b1n) * ep
            )
            if m1_lo >= 0.0:
                return _safe_point_ub(b_hi, pb), True

            # 2. Exact midpoint derivative + second-derivative upper enclosure on O(n) boundary B_2.
            pLm, pUm = _outward_prob_box(m, m, d0)
            sp_m_lo = _eval_trinomial_factor_sum(*pLm, *b1p) * em
            sp_m_hi = _eval_trinomial_factor_sum(*pUm, *b1p) * ep
            sn_m_lo = _eval_trinomial_factor_sum(*pLm, *b1n) * em
            sn_m_hi = _eval_trinomial_factor_sum(*pUm, *b1n) * ep
            d1_lo = n1 * (sp_m_lo - sn_m_hi)
            d1_hi = n1 * (sp_m_hi - sn_m_lo)

            m2_hi = n2 * (
                _eval_trinomial_factor_sum(*pU, *b2p) * ep
                - _eval_trinomial_factor_sum(*pL, *b2n) * em
            )

        # Exact quadratic Taylor upper bound over delta = u - m in [-hh, hh] and d1 in [d1_lo, d1_hi].
        pm_ub = _safe_point_ub(m, pm)
        if m2_hi >= 0.0:
            u2 = pm_ub + hh * max(abs(d1_lo), abs(d1_hi)) + 0.5 * m2_hi * hh * hh
        else:
            # Concave in delta, linear in d1 -> max achieved at one of d1 endpoints.
            ds_lo = max(-hh, min(hh, -d1_lo / m2_hi))
            ds_hi = max(-hh, min(hh, -d1_hi / m2_hi))
            u2 = max(
                pm_ub + d1_lo * ds_lo + 0.5 * m2_hi * ds_lo * ds_lo,
                pm_ub + d1_hi * ds_hi + 0.5 * m2_hi * ds_hi * ds_hi,
            )

        # 3. Combine with exact 0th-order monotone-factor enclosure U_0([a, b_hi]) on R when sharp/needed.
        if u2 > 1.0 or pm < 1e-5 or min(pL) < 1e-3:
            u0 = min(1.0, _eval_trinomial_factor_sum(*pU, bt, ct, adt, log_ct) * ep)
            return min(1.0, u0, u2), False
        return min(1.0, u2), False

    if eff_es is not None and best_p_lb > eff_es:
        return _cert_dict(1.0, best_p_lb, best_u, eff_lo, eff_hi, n_init, 0, 0, True)

    heap: list[tuple[float, float, float, float, float, float, float]] = []
    for i in range(n_init):
        ea = float(edges[i])
        eb = float(edges[i + 1])
        m = float(mids[i])
        pa = float(min(1.0, max(0.0, p_edges[i])))
        pb = float(min(1.0, max(0.0, p_edges[i + 1])))
        pm = float(min(1.0, max(0.0, p_mids[i])))
        ub_iv, exact_mono = _bound_interval(ea, eb, pa, pb, m, pm)
        if exact_mono:
            if ub_iv > best_p_ub:
                best_p_ub = ub_iv
        elif ub_iv > best_p_lb:
            heapq.heappush(heap, (-ub_iv, ea, eb, pa, pb, m, pm))

    max_splits = max(0, (max_iv - n_init) // 2)
    splits = 0
    while heap and splits < max_splits:
        gub = max(best_p_ub, -heap[0][0])
        if gub - best_p_lb <= tol:
            break
        if eff_es is not None and (best_p_lb > eff_es or gub <= eff_es):
            break
        _, a, b_hi, pa, pb, m, pm = heapq.heappop(heap)
        if b_hi - a <= 1e-14 * max(1.0, abs(a)):
            # At IEEE-754 float64 resolution limit; retain outward enclosure without infinite looping.
            ub_leaf, _ = _bound_interval(a, b_hi, pa, pb, m, pm)
            if ub_leaf > best_p_ub:
                best_p_ub = ub_leaf
            continue
        splits += 1

        m1 = 0.5 * (a + m)
        pm1 = _eval_pt(m1)
        if pm1 > best_p_raw:
            best_p_raw = pm1
            best_u = m1
            cand_lb = _safe_point_lb(m1, pm1)
            if cand_lb > best_p_lb:
                best_p_lb = cand_lb
            best_p_ub = max(best_p_ub, _safe_point_ub(m1, pm1))
        ub1, ex1 = _bound_interval(a, m, pa, pm, m1, pm1)
        if ex1:
            if ub1 > best_p_ub:
                best_p_ub = ub1
        elif ub1 > best_p_lb:
            heapq.heappush(heap, (-ub1, a, m, pa, pm, m1, pm1))

        m2 = 0.5 * (m + b_hi)
        pm2 = _eval_pt(m2)
        if pm2 > best_p_raw:
            best_p_raw = pm2
            best_u = m2
            cand_lb = _safe_point_lb(m2, pm2)
            if cand_lb > best_p_lb:
                best_p_lb = cand_lb
            best_p_ub = max(best_p_ub, _safe_point_ub(m2, pm2))
        ub2, ex2 = _bound_interval(m, b_hi, pm, pb, m2, pm2)
        if ex2:
            if ub2 > best_p_ub:
                best_p_ub = ub2
        elif ub2 > best_p_lb:
            heapq.heappush(heap, (-ub2, m, b_hi, pm, pb, m2, pm2))

    final_ub = min(1.0, max(best_p_ub, -heap[0][0] if heap else best_p_ub))
    n_intervals = n_init + 2 * splits
    early_done = eff_es is not None and (best_p_lb > eff_es or final_ub <= eff_es)
    converged = bool((final_ub - best_p_lb <= tol) or early_done)
    return _cert_dict(final_ub, best_p_lb, best_u, eff_lo, eff_hi, n_intervals, splits, len(heap), converged)


def exact_unconditional_p_value_counts(
    n: int,
    n10: int,
    n01: int,
    delta0: float,
    *,
    alternative: Alternative = "greater",
    theta_grid_size: int = 201,
    berger_boos_gamma: float = 0.0,
    refine_local_maxima: bool = True,
    bnb_tol: float = DEFAULT_BNB_TOL,
    max_bnb_intervals: int = DEFAULT_MAX_BNB_INTERVALS,
) -> tuple[float, float]:
    """Certified finite-sample unconditional supremum p-value over `theta = p01`.

    Uses Tango's (1998) score statistic `Z_T(B, C; delta0)` to order the sample
    space `(B, C)` under the trinomial null `(theta + delta0, theta, 1 - 2*theta - delta0)`,
    then computes a rigorously certified global upper bound over the full nuisance
    interval `[max(0, -delta0), (1 - delta0)/2]` (or Berger-Boos `(1 - gamma)`
    interval with exact `+gamma` penalty) via adaptive branch-and-bound.

    `refine_local_maxima` is retained solely for signature backwards compatibility;
    global supremum certification is always enforced.
    Returns `(certified_p_value_upper_bound, argmax_theta)`.
    """
    _ = refine_local_maxima
    cert = exact_unconditional_p_value_certified(
        n,
        n10,
        n01,
        delta0,
        alternative=alternative,
        theta_grid_size=theta_grid_size,
        berger_boos_gamma=berger_boos_gamma,
        bnb_tol=bnb_tol,
        max_bnb_intervals=max_bnb_intervals,
    )
    return (float(cert["p_value"]), float(cert["nuisance_argmax_theta_p01"]))


def exact_unconditional_paired_diff_test(
    arm_a_ok: Sequence[bool | int],
    arm_b_ok: Sequence[bool | int],
    *,
    margin: float = 0.0,
    alpha: float = DEFAULT_ALPHA_ONE_SIDED,
    alternative: Alternative = "greater",
    root_ids_a: Sequence[str] | None = None,
    root_ids_b: Sequence[str] | None = None,
    theta_grid_size: int = 121,
    berger_boos_gamma: float = 0.0,
    compute_ci: bool = True,
    ci_tol: float = 5e-4,
    max_exact_n: int = DEFAULT_MAX_EXACT_TRINOMIAL_N,
    bnb_tol: float = DEFAULT_BNB_TOL,
    max_bnb_intervals: int = DEFAULT_MAX_BNB_INTERVALS,
) -> dict[str, Any]:
    """Certified exact finite-sample unconditional test & inverted CI for paired binary diff.

    Valid without symmetry assumptions for ANY margin `delta0 in [-1, 1]`, including
    `+0.20`, `-0.05`, and `-0.08`, and properly yields bounds strictly inside `(-1, 1)`
    even when `n10 = n, n01 = 0` or `n10 = 0, n01 = 0`.

    `p_value` is a mathematically certified global upper bound over the entire feasible
    nuisance interval `[max(0, -delta0), (1 - delta0)/2]` (never a raw finite-grid max),
    computed via exact trinomial monotone-factor interval enclosure branch-and-bound.
    """
    a_bin, b_bin = _as_binary_pair(arm_a_ok, arm_b_ok)
    n, n11, n10, n01, n00 = _paired_counts(a_bin, b_bin)
    _validate_root_alignment(root_ids_a, root_ids_b, n)
    if n > max_exact_n:
        raise ValueError(
            f"Exact trinomial lattice inversion capped at n <= {max_exact_n} (got n={n}). "
            "Use `tango_score_test_and_ci` explicitly for larger samples."
        )
    d0 = _validate_margin(margin)
    al = _validate_alpha(alpha)

    cert = exact_unconditional_p_value_certified(
        n,
        n10,
        n01,
        d0,
        alternative=alternative,
        theta_grid_size=theta_grid_size,
        berger_boos_gamma=berger_boos_gamma,
        bnb_tol=bnb_tol,
        max_bnb_intervals=max_bnb_intervals,
    )
    p_val = float(cert["p_value"])

    out: dict[str, Any] = {
        "method": "exact_unconditional_chan_tango_supremum",
        "zero_diff_mcnemar_used": False,
        "margin": d0,
        "alpha": al,
        "alternative": alternative,
        "berger_boos_gamma": float(berger_boos_gamma),
        "theta_grid_size": int(theta_grid_size),
        "n_roots": n,
        "counts": {"n11": n11, "n10": n10, "n01": n01, "n00": n00, "discordant_m": n10 + n01},
        "delta_hat": float((n10 - n01) / n),
        "p_value": p_val,
        "p_value_lower_bound": float(cert["p_value_lower_bound"]),
        "certified_global_supremum": bool(cert["certified_global_supremum"]),
        "certification_gap": float(cert["certification_gap"]),
        "bound_method": str(cert["bound_method"]),
        "nuisance_interval": list(cert["nuisance_interval"]),
        "full_nuisance_interval": list(cert["full_nuisance_interval"]),
        "n_bnb_intervals": int(cert["n_bnb_intervals"]),
        "n_bnb_splits": int(cert["n_bnb_splits"]),
        "n_active_heap_intervals": int(cert["n_active_heap_intervals"]),
        "bnb_converged": bool(cert["bnb_converged"]),
        "bnb_tol": float(cert["bnb_tol"]),
        "nuisance_argmax_theta_p01": float(cert["nuisance_argmax_theta_p01"]),
        "reject_null": bool(p_val < al),
    }

    if compute_ci:
        inv_grid = max(65, min(int(theta_grid_size), 101))
        lb_1s = _invert_exact_uncond_lower(
            n, n10, n01, al, theta_grid_size=inv_grid, berger_boos_gamma=berger_boos_gamma,
            tol=ci_tol, bnb_tol=bnb_tol, max_bnb_intervals=max_bnb_intervals,
        )
        ub_1s = _invert_exact_uncond_upper(
            n, n10, n01, al, theta_grid_size=inv_grid, berger_boos_gamma=berger_boos_gamma,
            tol=ci_tol, bnb_tol=bnb_tol, max_bnb_intervals=max_bnb_intervals,
        )
        lb_2s = _invert_exact_uncond_lower(
            n, n10, n01, 0.5 * al, theta_grid_size=inv_grid, berger_boos_gamma=berger_boos_gamma,
            tol=ci_tol, bnb_tol=bnb_tol, max_bnb_intervals=max_bnb_intervals,
        )
        ub_2s = _invert_exact_uncond_upper(
            n, n10, n01, 0.5 * al, theta_grid_size=inv_grid, berger_boos_gamma=berger_boos_gamma,
            tol=ci_tol, bnb_tol=bnb_tol, max_bnb_intervals=max_bnb_intervals,
        )
        out["one_sided_lower"] = float(lb_1s)
        out["one_sided_upper"] = float(ub_1s)
        out["two_sided_ci"] = [float(lb_2s), float(ub_2s)]

    return out


def _invert_exact_uncond_lower(
    n: int,
    n10: int,
    n01: int,
    target_alpha: float,
    *,
    theta_grid_size: int,
    berger_boos_gamma: float,
    tol: float,
    bnb_tol: float = DEFAULT_BNB_TOL,
    max_bnb_intervals: int = DEFAULT_MAX_BNB_INTERVALS,
) -> float:
    def p_le_alpha(d: float) -> bool:
        cert = exact_unconditional_p_value_certified(
            n, n10, n01, d, alternative="greater",
            theta_grid_size=theta_grid_size, berger_boos_gamma=berger_boos_gamma,
            bnb_tol=bnb_tol, max_bnb_intervals=max_bnb_intervals,
            early_stop_alpha=target_alpha,
        )
        return bool(cert["p_value"] <= target_alpha)

    d_hat = (n10 - n01) / float(n)
    if p_le_alpha(d_hat):
        return float(d_hat)
    lo = -1.0
    hi = min(1.0, d_hat)
    if not p_le_alpha(lo):
        return float(lo)
    grid = np.linspace(lo, hi, 21)
    a, b = lo, hi
    for i in range(1, len(grid)):
        if not p_le_alpha(float(grid[i])):
            a = float(grid[i - 1])
            b = float(grid[i])
            break
    while b - a > tol:
        mid = 0.5 * (a + b)
        if p_le_alpha(mid):
            a = mid
        else:
            b = mid
    return float(a)


def _invert_exact_uncond_upper(
    n: int,
    n10: int,
    n01: int,
    target_alpha: float,
    *,
    theta_grid_size: int,
    berger_boos_gamma: float,
    tol: float,
    bnb_tol: float = DEFAULT_BNB_TOL,
    max_bnb_intervals: int = DEFAULT_MAX_BNB_INTERVALS,
) -> float:
    def p_le_alpha(d: float) -> bool:
        cert = exact_unconditional_p_value_certified(
            n, n10, n01, d, alternative="less",
            theta_grid_size=theta_grid_size, berger_boos_gamma=berger_boos_gamma,
            bnb_tol=bnb_tol, max_bnb_intervals=max_bnb_intervals,
            early_stop_alpha=target_alpha,
        )
        return bool(cert["p_value"] <= target_alpha)

    d_hat = (n10 - n01) / float(n)
    if p_le_alpha(d_hat):
        return float(d_hat)
    lo = max(-1.0, d_hat)
    hi = 1.0
    if not p_le_alpha(hi):
        return float(hi)
    grid = np.linspace(lo, hi, 21)
    a, b = lo, hi
    for i in range(len(grid) - 2, -1, -1):
        if not p_le_alpha(float(grid[i])):
            a = float(grid[i])
            b = float(grid[i + 1])
            break
    while b - a > tol:
        mid = 0.5 * (a + b)
        if p_le_alpha(mid):
            b = mid
        else:
            a = mid
    return float(b)


# =============================================================================
# 5. Studentized Cluster Bootstrap-t (Root-Level Clustering + DEFF/ICC)
# =============================================================================

def _aggregate_clusters(
    diffs: np.ndarray,
    cluster_ids: Sequence[str] | None,
    cluster_weighting: ClusterWeighting,
) -> tuple[np.ndarray, np.ndarray, dict[str, Any]]:
    """Collapse observation-level paired diffs to root-cluster means & compute DEFF/ICC."""
    d = np.asarray(diffs, dtype=np.float64).ravel()
    if d.size == 0 or not np.all(np.isfinite(d)):
        raise ValueError("diffs must be non-empty and contain only finite values")

    if cluster_ids is None:
        return d, np.ones(d.size, dtype=np.float64), {
            "n_observations": int(d.size),
            "n_clusters": int(d.size),
            "repeated_obs_per_cluster": False,
            "mean_cluster_size": 1.0,
            "max_cluster_size": 1,
            "deff": 1.0,
            "icc_anova": 0.0,
            "cluster_weighting": cluster_weighting,
        }

    c_ids = list(cluster_ids)
    if len(c_ids) != int(d.size):
        raise ValueError(f"cluster_ids length {len(c_ids)} != diffs length {d.size}")

    groups: dict[str, list[float]] = {}
    for cid, val in zip(c_ids, d.tolist()):
        groups.setdefault(str(cid), []).append(float(val))

    keys = sorted(groups.keys())
    means = np.array([float(np.mean(groups[k])) for k in keys], dtype=np.float64)
    sizes = np.array([float(len(groups[k])) for k in keys], dtype=np.float64)
    k_clusters = int(len(keys))
    n_obs = int(d.size)

    # Naive observation SE vs exact cluster SE (computed on equal-root or proportional weights).
    se_naive = float(np.std(d, ddof=1) / math.sqrt(n_obs)) if n_obs > 1 else 0.0
    if k_clusters > 1:
        if cluster_weighting == "equal_root":
            se_cluster = float(np.std(means, ddof=1) / math.sqrt(k_clusters))
        elif cluster_weighting == "proportional":
            w = sizes / float(np.sum(sizes))
            mu_w = float(np.sum(w * means))
            se_cluster = math.sqrt(
                float((k_clusters / (k_clusters - 1.0)) * np.sum((w * (means - mu_w)) ** 2))
            )
        else:
            raise ValueError(f"Unknown cluster_weighting: {cluster_weighting!r}")
    else:
        se_cluster = 0.0

    if se_naive > 0.0 and se_cluster > 0.0:
        deff = float((se_cluster / se_naive) ** 2)
    else:
        deff = 1.0

    # One-way random-effects ANOVA ICC estimate for unequal cluster sizes.
    icc = 0.0
    if n_obs > k_clusters and k_clusters > 1:
        grand = float(np.mean(d))
        ss_between = float(np.sum(sizes * (means - grand) ** 2))
        ss_within = float(sum(np.sum((np.asarray(groups[k]) - float(np.mean(groups[k]))) ** 2) for k in keys))
        ms_between = ss_between / float(k_clusters - 1)
        ms_within = ss_within / float(n_obs - k_clusters)
        n0 = (float(n_obs) - float(np.sum(sizes ** 2)) / float(n_obs)) / float(k_clusters - 1)
        denom = ms_between + (n0 - 1.0) * ms_within
        if denom > 0.0:
            icc = float((ms_between - ms_within) / denom)

    return means, sizes, {
        "n_observations": n_obs,
        "n_clusters": k_clusters,
        "repeated_obs_per_cluster": bool(np.max(sizes) > 1.0),
        "mean_cluster_size": float(np.mean(sizes)),
        "max_cluster_size": int(np.max(sizes)),
        "se_naive_obs_invalid_if_clustered": float(se_naive),
        "se_cluster": float(se_cluster),
        "deff": float(deff),
        "icc_anova": float(icc),
        "cluster_weighting": cluster_weighting,
    }


def studentized_cluster_bootstrap_ci(
    diffs: Sequence[float | int | bool],
    *,
    margin: float = 0.0,
    alpha: float = DEFAULT_ALPHA_ONE_SIDED,
    alternative: Alternative = "greater",
    cluster_ids: Sequence[str] | None = None,
    cluster_weighting: ClusterWeighting = "equal_root",
    n_boot: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    seed: int = DEFAULT_SEED,
) -> dict[str, Any]:
    """Studentized cluster bootstrap-t CI and test inversion at arbitrary `margin`.

    Always resamples at the root/cluster level (never individual queries).
    Reports percentile CI alongside bootstrap-t CI plus exact degenerate zero-SE
    counts so zero-variance boundary samples (e.g., `64:0`) are flagged loudly.
    """
    al = _validate_alpha(alpha)
    d0 = float(margin)
    if not math.isfinite(d0):
        raise ValueError(f"margin must be finite, got {margin!r}")
    if alternative not in ("greater", "less", "two-sided"):
        raise ValueError(f"Unsupported alternative: {alternative!r}")
    if n_boot < 199:
        raise ValueError(f"n_boot must be >= 199, got {n_boot}")

    c_means, c_sizes, c_meta = _aggregate_clusters(np.asarray(diffs, dtype=np.float64), cluster_ids, cluster_weighting)
    k = int(c_means.size)
    if k < 2:
        raise ValueError(f"Need at least 2 clusters for studentized cluster bootstrap, got {k}")

    if cluster_weighting == "equal_root":
        obs_mean = float(np.mean(c_means))
        obs_se = float(np.std(c_means, ddof=1) / math.sqrt(k))
    else:
        w0 = c_sizes / float(np.sum(c_sizes))
        obs_mean = float(np.sum(w0 * c_means))
        obs_se = math.sqrt(float((k / (k - 1.0)) * np.sum((w0 * (c_means - obs_mean)) ** 2)))

    warnings: list[str] = []
    if c_meta["repeated_obs_per_cluster"]:
        warnings.append(
            "REPEATED_OBS_CLUSTERED_BY_ROOT: naive observation-level SE is invalid; "
            f"cluster DEFF={c_meta['deff']:.3f}."
        )

    if obs_se == 0.0:
        warnings.append("ZERO_OBSERVED_SE_USE_EXACT_UNCONDITIONAL")
        if abs(obs_mean - d0) <= 1e-15:
            p_val = 1.0
        elif alternative == "greater":
            p_val = 0.0 if obs_mean > d0 else 1.0
        elif alternative == "less":
            p_val = 0.0 if obs_mean < d0 else 1.0
        else:
            p_val = 0.0
        return {
            "method": "studentized_cluster_bootstrap_t",
            "zero_diff_mcnemar_used": False,
            "margin": d0,
            "alpha": al,
            "alternative": alternative,
            "n_boot": int(n_boot),
            "seed": int(seed),
            "cluster_summary": c_meta,
            "delta_hat": obs_mean,
            "obs_se": 0.0,
            "t_obs": _safe_json_float(0.0 if abs(obs_mean - d0) <= 1e-15 else (math.inf if obs_mean > d0 else -math.inf)),
            "p_value": float(p_val),
            "one_sided_lower": obs_mean,
            "one_sided_upper": obs_mean,
            "two_sided_ci": [obs_mean, obs_mean],
            "percentile_one_sided_lower": obs_mean,
            "percentile_one_sided_upper": obs_mean,
            "percentile_two_sided_ci": [obs_mean, obs_mean],
            "degenerate_zero_se_count": int(n_boot),
            "degenerate_zero_se_rate": 1.0,
            "obs_se_is_zero": True,
            "warnings": warnings,
            "reject_null": bool(p_val < al),
        }

    rng = np.random.Generator(np.random.PCG64(int(seed)))
    b_means = np.empty(int(n_boot), dtype=np.float64)
    b_ses = np.empty(int(n_boot), dtype=np.float64)
    chunk = max(1, min(int(n_boot), 2000))
    pos = 0
    while pos < int(n_boot):
        cur = min(chunk, int(n_boot) - pos)
        idx = rng.integers(0, k, size=(cur, k))
        samp_m = c_means[idx]
        if cluster_weighting == "equal_root":
            mu = samp_m.mean(axis=1)
            se = samp_m.std(axis=1, ddof=1) / math.sqrt(k)
        else:
            samp_s = c_sizes[idx]
            w = samp_s / samp_s.sum(axis=1, keepdims=True)
            mu = (w * samp_m).sum(axis=1)
            se = np.sqrt((k / (k - 1.0)) * np.sum((w * (samp_m - mu[:, None])) ** 2, axis=1))
        b_means[pos : pos + cur] = mu
        b_ses[pos : pos + cur] = se
        pos += cur

    zero_se = b_ses <= 1e-15
    deg_count = int(np.sum(zero_se))
    deg_rate = float(deg_count / float(n_boot))
    if deg_rate > 0.01:
        warnings.append(
            f"DEGENERATE_ZERO_SE_RESAMPLES: {deg_count}/{n_boot} ({deg_rate:.3%}); "
            "pair with exact unconditional inversion for binary outcomes."
        )

    # Pivotal studentized statistic t* = (mu* - delta_hat) / se* (finite masking for degenerate draws).
    valid = ~zero_se
    t_star = np.empty(int(n_boot), dtype=np.float64)
    t_star[valid] = (b_means[valid] - obs_mean) / b_ses[valid]
    if deg_count > 0:
        diff_deg = b_means[zero_se] - obs_mean
        t_star[zero_se] = np.where(np.abs(diff_deg) <= 1e-15, 0.0, np.where(diff_deg > 0.0, np.inf, -np.inf))

    # Quantiles of finite pivot draws (if >99% finite, standard Hall 1988 bootstrap-t).
    # For infinite sentinels, np.quantile preserves ordering cleanly unless tails saturate.
    t_obs = (obs_mean - d0) / obs_se
    if alternative == "greater":
        p_val = float((1 + int(np.sum(t_star >= t_obs))) / (1 + int(n_boot)))
    elif alternative == "less":
        p_val = float((1 + int(np.sum(t_star <= t_obs))) / (1 + int(n_boot)))
    else:
        p_val = float((1 + int(np.sum(np.abs(t_star) >= abs(t_obs)))) / (1 + int(n_boot)))

    # Order-statistic inversion from finite draws (fallback to percentile if a quantile is infinite).
    t_finite = t_star[np.isfinite(t_star)]
    pct_lo1 = float(np.quantile(b_means, al))
    pct_hi1 = float(np.quantile(b_means, 1.0 - al))
    pct_lo2 = float(np.quantile(b_means, 0.5 * al))
    pct_hi2 = float(np.quantile(b_means, 1.0 - 0.5 * al))

    if t_finite.size >= max(10, int(0.5 * n_boot)):
        q_al = float(np.quantile(t_finite, al))
        q_1mal = float(np.quantile(t_finite, 1.0 - al))
        q_half = float(np.quantile(t_finite, 0.5 * al))
        q_1mhalf = float(np.quantile(t_finite, 1.0 - 0.5 * al))
        bt_lo1 = obs_mean - q_1mal * obs_se
        bt_hi1 = obs_mean - q_al * obs_se
        bt_lo2 = obs_mean - q_1mhalf * obs_se
        bt_hi2 = obs_mean - q_half * obs_se
    else:
        warnings.append("BOOTSTRAP_T_FALLBACK_TO_PERCENTILE_EXCESS_ZERO_SE")
        bt_lo1, bt_hi1, bt_lo2, bt_hi2 = pct_lo1, pct_hi1, pct_lo2, pct_hi2

    return {
        "method": "studentized_cluster_bootstrap_t",
        "zero_diff_mcnemar_used": False,
        "margin": d0,
        "alpha": al,
        "alternative": alternative,
        "n_boot": int(n_boot),
        "seed": int(seed),
        "cluster_summary": c_meta,
        "delta_hat": obs_mean,
        "obs_se": obs_se,
        "t_obs": float(t_obs),
        "p_value": p_val,
        "one_sided_lower": float(bt_lo1),
        "one_sided_upper": float(bt_hi1),
        "two_sided_ci": [float(bt_lo2), float(bt_hi2)],
        "percentile_one_sided_lower": pct_lo1,
        "percentile_one_sided_upper": pct_hi1,
        "percentile_two_sided_ci": [pct_lo2, pct_hi2],
        "degenerate_zero_se_count": deg_count,
        "degenerate_zero_se_rate": deg_rate,
        "obs_se_is_zero": False,
        "warnings": warnings,
        "reject_null": bool(p_val < al),
    }


# =============================================================================
# 6. Shifted Paired Sign-Flip Permutation Test & Inversion
# =============================================================================

def _sign_flip_p_value_given_signs(
    y_shifted: np.ndarray,
    signs: np.ndarray,
    *,
    studentized: bool,
    alternative: Alternative,
    exact_enum: bool,
) -> tuple[float, float]:
    """Compute sign-flip p-value and observed statistic for pre-drawn sign matrix."""
    n = int(y_shifted.size)
    y_mean = float(np.mean(y_shifted))
    y_std = float(np.std(y_shifted, ddof=1)) if n > 1 else 0.0
    if studentized:
        if y_std <= 1e-15:
            t_obs = 0.0 if abs(y_mean) <= 1e-15 else (math.inf if y_mean > 0.0 else -math.inf)
        else:
            t_obs = y_mean / (y_std / math.sqrt(n))
        ys = signs * y_shifted[None, :]
        mus = ys.mean(axis=1)
        sds = ys.std(axis=1, ddof=1)
        t_null = np.empty_like(mus)
        ok = sds > 1e-15
        t_null[ok] = mus[ok] / (sds[ok] / math.sqrt(n))
        if not np.all(ok):
            zd = (~ok) & (np.abs(mus) <= 1e-15)
            t_null[zd] = 0.0
            t_null[(~ok) & (~zd) & (mus > 0.0)] = np.inf
            t_null[(~ok) & (~zd) & (mus < 0.0)] = -np.inf
    else:
        t_obs = y_mean
        t_null = (signs * y_shifted[None, :]).mean(axis=1)

    tol = 1e-12 * max(1.0, abs(t_obs)) if math.isfinite(t_obs) else 0.0
    if alternative == "greater":
        hits = int(np.sum(t_null >= (t_obs - tol)))
    elif alternative == "less":
        hits = int(np.sum(t_null <= (t_obs + tol)))
    else:
        hits = int(np.sum(np.abs(t_null) >= (abs(t_obs) - tol)))

    if exact_enum:
        return float(hits / float(signs.shape[0])), float(t_obs)
    # Phipson & Smyth (2010) finite-sample valid Monte Carlo permutation p-value.
    return float((1 + hits) / float(1 + signs.shape[0])), float(t_obs)


def _generate_sign_matrix(n: int, *, exact_enum_max_n: int, n_perm: int, seed: int) -> tuple[np.ndarray, bool]:
    if n <= exact_enum_max_n:
        total = 1 << n
        bits = (np.arange(total, dtype=np.uint32)[:, None] >> np.arange(n, dtype=np.uint32)[None, :]) & 1
        return (2.0 * bits.astype(np.float64) - 1.0), True
    rng = np.random.Generator(np.random.PCG64(int(seed)))
    signs = rng.choice(np.array([-1.0, 1.0], dtype=np.float64), size=(int(n_perm), n))
    return signs, False


def shifted_sign_flip_permutation_test_and_ci(
    diffs: Sequence[float | int | bool],
    *,
    margin: float = 0.0,
    alpha: float = DEFAULT_ALPHA_ONE_SIDED,
    alternative: Alternative = "greater",
    studentized: bool = True,
    exact_enum_max_n: int = DEFAULT_EXACT_ENUM_MAX_N,
    n_perm: int = DEFAULT_PERM_RESAMPLES,
    seed: int = DEFAULT_SEED,
    compute_ci: bool = True,
    ci_tol: float = 1e-4,
) -> dict[str, Any]:
    """Finite-sample shifted paired sign-flip permutation test & CI inversion.

    Forms `Y_i(delta0) = D_i - delta0` and flips signs independently across roots.
    - Uses exact `2^n` enumeration when `n <= exact_enum_max_n`.
    - Uses deterministic PCG64 Monte Carlo `(1 + hits) / (1 + n_perm)` otherwise.
    - Explicitly warns when `D_i` is ternary binary (`{-1, 0, +1}`) with `margin != 0`,
      because `D_i - margin` is asymmetric; for binary paired differences, prefer
      `exact_unconditional_paired_diff_test`.
    """
    d = np.asarray(diffs, dtype=np.float64).ravel()
    if d.size < 2 or not np.all(np.isfinite(d)):
        raise ValueError("diffs must have length >= 2 and contain only finite values")
    d0 = float(margin)
    if not math.isfinite(d0):
        raise ValueError(f"margin must be finite, got {margin!r}")
    al = _validate_alpha(alpha)
    if alternative not in ("greater", "less", "two-sided"):
        raise ValueError(f"Unsupported alternative: {alternative!r}")

    n = int(d.size)
    signs, is_exact = _generate_sign_matrix(n, exact_enum_max_n=exact_enum_max_n, n_perm=n_perm, seed=seed)
    p_val, t_obs = _sign_flip_p_value_given_signs(
        d - d0, signs, studentized=studentized, alternative=alternative, exact_enum=is_exact
    )

    warnings: list[str] = []
    is_ternary_binary = bool(np.all((d == -1.0) | (d == 0.0) | (d == 1.0)))
    if is_ternary_binary and d0 != 0.0:
        warnings.append(
            "ASYMMETRIC_SHIFTED_BINARY_RESIDUALS: D_i - margin is not symmetric around 0 "
            "for D_i in {-1,0,+1} and margin != 0; use `exact_unconditional_paired_diff_test` "
            "for exact assumption-free binary inference."
        )

    out: dict[str, Any] = {
        "method": "shifted_sign_flip_permutation_exact_enum" if is_exact else "shifted_sign_flip_permutation_mc_phipson_smyth",
        "zero_diff_mcnemar_used": False,
        "studentized": bool(studentized),
        "exact_enumeration": bool(is_exact),
        "n_permutations": int(signs.shape[0]),
        "symmetry_assumption": "EXACT_UNDER_SYMMETRIC_SHIFTED_RESIDUALS_ONLY",
        "margin": d0,
        "alpha": al,
        "alternative": alternative,
        "n_roots": n,
        "delta_hat": float(np.mean(d)),
        "t_obs": _safe_json_float(t_obs),
        "p_value": float(p_val),
        "warnings": warnings,
        "reject_null": bool(p_val < al),
    }

    if compute_ci:
        span = max(1e-3, float(np.max(d) - np.min(d)))
        lo_bound = float(np.min(d) - 0.1 * span)
        hi_bound = float(np.max(d) + 0.1 * span)
        if np.max(d) == np.min(d):
            val = float(d[0])
            out["one_sided_lower"] = val
            out["one_sided_upper"] = val
            out["two_sided_ci"] = [val, val]
        else:
            def _p_gt(x: float) -> float:
                pv, _ = _sign_flip_p_value_given_signs(
                    d - x, signs, studentized=studentized, alternative="greater", exact_enum=is_exact
                )
                return pv

            def _p_lt(x: float) -> float:
                pv, _ = _sign_flip_p_value_given_signs(
                    d - x, signs, studentized=studentized, alternative="less", exact_enum=is_exact
                )
                return pv

            # Scan to bracket safely even under mild studentized non-monotonicity.
            lb_1s = _invert_scan_lower(_p_gt, al, lo_bound, hi_bound, tol=ci_tol)
            ub_1s = _invert_scan_upper(_p_lt, al, lo_bound, hi_bound, tol=ci_tol)
            lb_2s = _invert_scan_lower(_p_gt, 0.5 * al, lo_bound, hi_bound, tol=ci_tol)
            ub_2s = _invert_scan_upper(_p_lt, 0.5 * al, lo_bound, hi_bound, tol=ci_tol)
            out["one_sided_lower"] = float(lb_1s)
            out["one_sided_upper"] = float(ub_1s)
            out["two_sided_ci"] = [float(lb_2s), float(ub_2s)]

    return out


def _invert_scan_lower(p_fn: Any, target_alpha: float, lo: float, hi: float, tol: float) -> float:
    if p_fn(hi) <= target_alpha:
        return float(hi)
    if p_fn(lo) > target_alpha:
        return float(lo)
    grid = np.linspace(lo, hi, 25)
    a, b = lo, hi
    for i in range(1, len(grid)):
        if p_fn(float(grid[i])) > target_alpha:
            a, b = float(grid[i - 1]), float(grid[i])
            break
    while b - a > tol:
        mid = 0.5 * (a + b)
        if p_fn(mid) <= target_alpha:
            a = mid
        else:
            b = mid
    return float(a)


def _invert_scan_upper(p_fn: Any, target_alpha: float, lo: float, hi: float, tol: float) -> float:
    if p_fn(lo) <= target_alpha:
        return float(lo)
    if p_fn(hi) > target_alpha:
        return float(hi)
    grid = np.linspace(lo, hi, 25)
    a, b = lo, hi
    for i in range(len(grid) - 2, -1, -1):
        if p_fn(float(grid[i])) > target_alpha:
            a, b = float(grid[i]), float(grid[i + 1])
            break
    while b - a > tol:
        mid = 0.5 * (a + b)
        if p_fn(mid) <= target_alpha:
            b = mid
        else:
            a = mid
    return float(b)


# =============================================================================
# 7. Strictly Separated Multiplicity Frameworks (IUT vs Holm vs Bonferroni)
# =============================================================================

def evaluate_iut_simultaneous(
    p_values: Mapping[str, float],
    *,
    alpha: float = DEFAULT_ALPHA_ONE_SIDED,
    one_sided_lowers: Mapping[str, float] | None = None,
    margins: Mapping[str, float] | None = None,
) -> dict[str, Any]:
    """Intersection-Union Test (Berger 1982) for SIMULTANEOUS conjunction only.

    Tests `H0: union_j H0_j` vs `H1: intersection_j H1_j` at level `alpha` with
    `p_IUT = max_j p_j`. Passing IUT licenses claiming ALL hypotheses hold
    simultaneously, NOT cherry-picking an individual component as a standalone
    discovery without multiplicity adjustment.
    """
    al = _validate_alpha(alpha)
    if not p_values:
        raise ValueError("p_values must be non-empty")
    clean_p = {k: float(v) for k, v in p_values.items()}
    for k, v in clean_p.items():
        if not math.isfinite(v) or v < 0.0 or v > 1.0:
            raise ValueError(f"Invalid p-value for {k}: {v!r}")
    p_iut = max(clean_p.values())
    passed = bool(all(v < al for v in clean_p.values()))
    ci_check = None
    if one_sided_lowers is not None and margins is not None:
        ci_check = {
            k: {
                "one_sided_lower": float(one_sided_lowers[k]),
                "margin": float(margins[k]),
                "strictly_exceeds_margin": bool(float(one_sided_lowers[k]) > float(margins[k])),
            }
            for k in clean_p
        }
    return {
        "framework": "IUT_INTERSECTION_UNION",
        "claim_scope": "SIMULTANEOUS_CONJUNCTION_ONLY",
        "allows_individual_discovery_claims": False,
        "per_component_alpha": al,
        "p_values": clean_p,
        "p_iut_max": float(p_iut),
        "all_components_pass": passed,
        "ci_margin_check": ci_check,
    }


def evaluate_holm_stepdown(
    p_values: Mapping[str, float],
    *,
    alpha_fwer: float = DEFAULT_FWER_ONE_SIDED,
) -> dict[str, Any]:
    """Holm-Bonferroni step-down procedure controlling FWER across K hypotheses.

    For `K=2, alpha_fwer=0.05`: smaller p must be `< 0.025`, larger p `< 0.05`.
    """
    al = _validate_alpha(alpha_fwer, name="alpha_fwer")
    if not p_values:
        raise ValueError("p_values must be non-empty")
    for k, v in p_values.items():
        if not math.isfinite(float(v)) or float(v) < 0.0 or float(v) > 1.0:
            raise ValueError(f"Invalid p-value for {k}: {v!r}")

    ordered = sorted(((k, float(v)) for k, v in p_values.items()), key=lambda kv: (kv[1], kv[0]))
    k_total = len(ordered)
    per_hyp: dict[str, dict[str, Any]] = {}
    running_adj = 0.0
    stopped = False
    for rank0, (name, p_raw) in enumerate(ordered):
        divisor = k_total - rank0
        step_threshold = al / float(divisor)
        adj = min(1.0, max(running_adj, p_raw * float(divisor)))
        running_adj = adj
        if not stopped and p_raw < step_threshold:
            rej = True
        else:
            stopped = True
            rej = False
        per_hyp[name] = {
            "raw_p": p_raw,
            "holm_rank_1based": rank0 + 1,
            "step_threshold": float(step_threshold),
            "holm_adjusted_p": float(adj),
            "rejected": rej,
        }
    return {
        "framework": "HOLM_BONFERRONI_STEPDOWN",
        "claim_scope": "INDIVIDUAL_OR_JOINT_FWER_CONTROLLED",
        "allows_individual_discovery_claims": True,
        "alpha_fwer": al,
        "family_size_k": k_total,
        "step_thresholds_ordered": [float(al / (k_total - r)) for r in range(k_total)],
        "results": per_hyp,
        "n_rejected": int(sum(1 for r in per_hyp.values() if r["rejected"])),
        "all_rejected": bool(all(r["rejected"] for r in per_hyp.values())),
    }


def evaluate_bonferroni(
    p_values: Mapping[str, float],
    *,
    alpha_fwer: float = DEFAULT_FWER_ONE_SIDED,
) -> dict[str, Any]:
    """Fixed-threshold Bonferroni procedure controlling FWER across K hypotheses.

    For `K=2, alpha_fwer=0.05`: both hypotheses tested at `0.025 / 0.025`.
    """
    al = _validate_alpha(alpha_fwer, name="alpha_fwer")
    if not p_values:
        raise ValueError("p_values must be non-empty")
    for k, v in p_values.items():
        if not math.isfinite(float(v)) or float(v) < 0.0 or float(v) > 1.0:
            raise ValueError(f"Invalid p-value for {k}: {v!r}")

    k_total = len(p_values)
    per_test = al / float(k_total)
    per_hyp: dict[str, dict[str, Any]] = {}
    for name in sorted(p_values.keys()):
        p_raw = float(p_values[name])
        per_hyp[name] = {
            "raw_p": p_raw,
            "threshold": float(per_test),
            "bonferroni_adjusted_p": float(min(1.0, p_raw * float(k_total))),
            "rejected": bool(p_raw < per_test),
        }
    return {
        "framework": "BONFERRONI_FIXED",
        "claim_scope": "INDIVIDUAL_OR_JOINT_FWER_CONTROLLED",
        "allows_individual_discovery_claims": True,
        "alpha_fwer": al,
        "family_size_k": k_total,
        "per_test_alpha": float(per_test),
        "results": per_hyp,
        "n_rejected": int(sum(1 for r in per_hyp.values() if r["rejected"])),
        "all_rejected": bool(all(r["rejected"] for r in per_hyp.values())),
    }


# =============================================================================
# 8. Endpoint-Role Enforcement & Primary K=2 Evaluation Orchestrator
# =============================================================================

def validate_endpoint_family(
    arms: Sequence[Mapping[str, Any]],
    *,
    split_role: SplitRole,
    delta_ni: float,
    blind_ni_rationale: str | None = None,
) -> dict[str, Any]:
    """Enforce Dot2API #58 Amendment #4 endpoint roles and confirmatory split rules.

    - Primary confirmatory family is STRICTLY `K = 2`:
      exactly one `primary_degraded` (`EM2 - B0`) and one `primary_clean_ni` (`EM2 - B0`).
    - Mechanism, diagnostic, and `1B-T-HOL` arms MUST NOT be labeled `co_primary` inside `K=2`.
    - `pub_dev_reused` splits cannot be used for confirmatory claims.
    - Blind-domain `delta_NI = -0.08` requires an explicit pre-specified rationale.
    """
    if split_role == "pub_dev_reused":
        raise ValueError(
            "A development-reused split (`pub_dev_reused`, e.g. dev-tuned pub128) "
            "CANNOT be re-claimed as confirmatory (Dot2API #58 Amendment #4)."
        )

    primary_deg = []
    primary_clean = []
    segregated = []
    for arm in arms:
        role = str(arm.get("role", ""))
        name = str(arm.get("name", "<unnamed>"))
        if arm.get("co_primary", False) and role not in ("primary_degraded", "primary_clean_ni"):
            raise ValueError(
                f"Arm {name!r} has role={role!r} and cannot be flagged `co_primary=True` "
                "inside the locked K=2 primary family (Dot2API #58 Amendment #4)."
            )
        if role == "primary_degraded":
            primary_deg.append(name)
        elif role == "primary_clean_ni":
            primary_clean.append(name)
        elif role in ("mechanism", "diagnostic", "hol_mechanism"):
            segregated.append({"name": name, "role": role})
        else:
            raise ValueError(f"Unknown arm role {role!r} for arm {name!r}")

    if len(primary_deg) != 1 or len(primary_clean) != 1:
        raise ValueError(
            "Primary confirmatory family MUST contain exactly 1 `primary_degraded` and "
            f"1 `primary_clean_ni` EM2-B0 contrast (K=2); got degraded={primary_deg}, clean={primary_clean}."
        )

    d_ni = float(delta_ni)
    if split_role == "public_confirm" and d_ni < DEFAULT_DELTA_NI_PUBLIC - 1e-12:
        raise ValueError(
            f"Public confirmatory split requires delta_NI >= {DEFAULT_DELTA_NI_PUBLIC}, got {d_ni}"
        )
    if split_role == "blind" and d_ni < DEFAULT_DELTA_NI_BLIND - 1e-12:
        raise ValueError(
            f"Blind confirmatory split requires delta_NI >= {DEFAULT_DELTA_NI_BLIND}, got {d_ni}"
        )
    if split_role == "blind" and d_ni < DEFAULT_DELTA_NI_PUBLIC - 1e-12:
        if not blind_ni_rationale or not str(blind_ni_rationale).strip():
            raise ValueError(
                "Using relaxed blind-domain delta_NI < -0.05 (e.g. -0.08) requires a "
                "non-empty pre-specified `blind_ni_rationale` (Dot2API #58 Amendment #4)."
            )

    return {
        "primary_family_size_k": 2,
        "primary_degraded_arm": primary_deg[0],
        "primary_clean_ni_arm": primary_clean[0],
        "segregated_non_primary_arms": segregated,
        "split_role": split_role,
        "delta_ni_locked": d_ni,
        "blind_ni_rationale": str(blind_ni_rationale).strip() if blind_ni_rationale else None,
        "validated": True,
    }


def evaluate_primary_k2_family(
    *,
    degraded_em2_ok: Sequence[bool | int],
    degraded_b0_ok: Sequence[bool | int],
    clean_em2_ok: Sequence[bool | int],
    clean_b0_ok: Sequence[bool | int],
    degraded_label: str = "degraded_em2_minus_b0",
    clean_label: str = "clean_ni_em2_minus_b0",
    delta_min_degraded: float = DEFAULT_DELTA_MIN_DEGRADED,
    delta_ni_clean: float | None = None,
    split_role: SplitRole = "public_confirm",
    blind_ni_rationale: str | None = None,
    alpha_fwer: float = DEFAULT_FWER_ONE_SIDED,
    backend_tuple_em2: tuple[Any, ...] | None = None,
    backend_tuple_b0: tuple[Any, ...] | None = None,
    degraded_root_ids_em2: Sequence[str] | None = None,
    degraded_root_ids_b0: Sequence[str] | None = None,
    clean_root_ids_em2: Sequence[str] | None = None,
    clean_root_ids_b0: Sequence[str] | None = None,
    non_primary_arms: Sequence[Mapping[str, Any]] = (),
    primary_test_method: Literal["exact_unconditional", "tango_score"] = "exact_unconditional",
    n_boot: int = DEFAULT_BOOTSTRAP_RESAMPLES,
    n_perm: int = DEFAULT_PERM_RESAMPLES,
    seed: int = DEFAULT_SEED,
) -> dict[str, Any]:
    """Run the complete Dot2API #58 Amendment #4 `K=2` paired non-zero inference bundle.

    Evaluates the two primary comparisons (`EM2 - B0` on one prespecified degraded
    cell vs `delta_min`, and `EM2 - B0` on clean cell vs `delta_NI`) using exact
    unconditional Chan-Tango inversion, Tango score inversion, studentized cluster
    bootstrap-t, and shifted sign-flip permutation, while returning IUT, Holm, and
    Bonferroni strictly separated.
    """
    if (backend_tuple_em2 is None) != (backend_tuple_b0 is None):
        raise ValueError("Both backend tuples must be provided together or both omitted")
    if backend_tuple_em2 is not None and backend_tuple_em2 != backend_tuple_b0:
        raise ValueError(f"Cross-backend paired comparison forbidden: {backend_tuple_em2!r} != {backend_tuple_b0!r}")

    if delta_ni_clean is None:
        delta_ni_clean = DEFAULT_DELTA_NI_BLIND if split_role == "blind" else DEFAULT_DELTA_NI_PUBLIC

    arm_registry = [
        {"name": degraded_label, "role": "primary_degraded", "co_primary": True},
        {"name": clean_label, "role": "primary_clean_ni", "co_primary": True},
        *list(non_primary_arms),
    ]
    role_audit = validate_endpoint_family(
        arm_registry,
        split_role=split_role,
        delta_ni=delta_ni_clean,
        blind_ni_rationale=blind_ni_rationale,
    )

    deg_a, deg_b = _as_binary_pair(degraded_em2_ok, degraded_b0_ok)
    cln_a, cln_b = _as_binary_pair(clean_em2_ok, clean_b0_ok)
    _validate_root_alignment(degraded_root_ids_em2, degraded_root_ids_b0, int(deg_a.size))
    _validate_root_alignment(clean_root_ids_em2, clean_root_ids_b0, int(cln_a.size))

    deg_diffs = (deg_a - deg_b).astype(np.float64)
    cln_diffs = (cln_a - cln_b).astype(np.float64)

    def _run_suite(
        a_vec: np.ndarray,
        b_vec: np.ndarray,
        d_vec: np.ndarray,
        margin: float,
        s_off: int,
    ) -> dict[str, Any]:
        suite: dict[str, Any] = {
            "tango_score": tango_score_test_and_ci(
                a_vec, b_vec, margin=margin, alpha=alpha_fwer, alternative="greater"
            ),
            "studentized_cluster_bootstrap": studentized_cluster_bootstrap_ci(
                d_vec, margin=margin, alpha=alpha_fwer, alternative="greater", n_boot=n_boot, seed=seed + s_off
            ),
            "shifted_sign_flip_permutation": shifted_sign_flip_permutation_test_and_ci(
                d_vec, margin=margin, alpha=alpha_fwer, alternative="greater",
                studentized=True, n_perm=n_perm, seed=seed + s_off + 1, compute_ci=True,
            ),
        }
        if int(a_vec.size) <= DEFAULT_MAX_EXACT_TRINOMIAL_N:
            suite["exact_unconditional"] = exact_unconditional_paired_diff_test(
                a_vec, b_vec, margin=margin, alpha=alpha_fwer, alternative="greater", compute_ci=True
            )
        else:
            suite["exact_unconditional"] = None
        return suite

    deg_suite = _run_suite(deg_a, deg_b, deg_diffs, float(delta_min_degraded), 0)
    cln_suite = _run_suite(cln_a, cln_b, cln_diffs, float(delta_ni_clean), 100)

    chosen_key = primary_test_method
    if chosen_key == "exact_unconditional" and (
        deg_suite["exact_unconditional"] is None or cln_suite["exact_unconditional"] is None
    ):
        raise ValueError(
            f"exact_unconditional unavailable above n={DEFAULT_MAX_EXACT_TRINOMIAL_N}; "
            "pass primary_test_method='tango_score' explicitly"
        )

    deg_primary = deg_suite[chosen_key]
    cln_primary = cln_suite[chosen_key]

    p_map = {
        degraded_label: float(deg_primary["p_value"]),
        clean_label: float(cln_primary["p_value"]),
    }
    lb_map = {
        degraded_label: float(deg_primary["one_sided_lower"]),
        clean_label: float(cln_primary["one_sided_lower"]),
    }
    margin_map = {
        degraded_label: float(delta_min_degraded),
        clean_label: float(delta_ni_clean),
    }

    result = {
        "spec_id": STATS_V2_SPEC_ID,
        "amendment": "DOT58_AMEND_4",
        "zero_diff_mcnemar_used": False,
        "zero_diff_mcnemar_policy": "REJECTED_FOR_NONZERO_MARGINS",
        "primary_inference_method": chosen_key,
        "endpoint_role_audit": role_audit,
        "backend_tuple_verified_equal": backend_tuple_em2 is not None,
        "contrasts": {
            degraded_label: {
                "margin": float(delta_min_degraded),
                "hypothesis": f"H1: delta_EM2_minus_B0_degraded > {delta_min_degraded:+.2f}",
                "methods": deg_suite,
            },
            clean_label: {
                "margin": float(delta_ni_clean),
                "hypothesis": f"H1: delta_EM2_minus_B0_clean > {delta_ni_clean:+.2f}",
                "methods": cln_suite,
            },
        },
        "decision_frameworks": {
            "iut_simultaneous": evaluate_iut_simultaneous(
                p_map, alpha=alpha_fwer, one_sided_lowers=lb_map, margins=margin_map
            ),
            "holm_stepdown_k2": evaluate_holm_stepdown(p_map, alpha_fwer=alpha_fwer),
            "bonferroni_k2": evaluate_bonferroni(p_map, alpha_fwer=alpha_fwer),
        },
    }
    assert_finite_json_obj(result, "evaluate_primary_k2_family")
    return result


def evaluate_hol_mechanism_family(
    contrast_p_values: Mapping[str, float],
    *,
    method: Literal["holm", "bonferroni"] = "holm",
    alpha_fwer: float = DEFAULT_FWER_ONE_SIDED,
) -> dict[str, Any]:
    """Separate multiplicity-locked evaluation for `EM2`-unique `1B-T-HOL` mechanism claims."""
    if not contrast_p_values:
        raise ValueError("contrast_p_values must be non-empty")
    if method == "holm":
        adj = evaluate_holm_stepdown(contrast_p_values, alpha_fwer=alpha_fwer)
    elif method == "bonferroni":
        adj = evaluate_bonferroni(contrast_p_values, alpha_fwer=alpha_fwer)
    else:
        raise ValueError(f"Unsupported mechanism multiplicity method: {method!r}")
    return {
        "family_role": "HOL_MECHANISM_FAMILY_SEPARATE_FROM_PRIMARY_K2",
        "primary_k2_contaminated": False,
        "adjustment": adj,
    }


def _extract_hol_subpanel_spec(name: str, spec: Any) -> tuple[Any, Any, Sequence[str] | None, Sequence[str] | None, float | None, Alternative | None]:
    """Extract and strictly validate root-level paired vectors for one HOL subpanel."""
    if spec is None or isinstance(spec, (bool, np.bool_, int, np.integer, float, np.floating, str, bytes)):
        raise ValueError(
            f"HOL subpanel {name!r} must supply root-level paired binary vectors "
            "(arm_a_ok, arm_b_ok), NOT a scalar boolean/number/string (Dot2API #59 Blocker #4)."
        )
    if isinstance(spec, Mapping):
        if "arm_a_ok" not in spec or "arm_b_ok" not in spec:
            raise ValueError(f"HOL subpanel {name!r} mapping must contain 'arm_a_ok' and 'arm_b_ok'")
        raw_a = spec["arm_a_ok"]
        raw_b = spec["arm_b_ok"]
        ids_a = spec.get("root_ids_a")
        ids_b = spec.get("root_ids_b")
        margin_ov = float(spec["margin"]) if "margin" in spec and spec["margin"] is not None else None
        alt_ov = spec.get("alternative")
    elif isinstance(spec, (tuple, list)) and len(spec) == 2:
        raw_a, raw_b = spec
        ids_a, ids_b = None, None
        margin_ov, alt_ov = None, None
    else:
        raise ValueError(
            f"HOL subpanel {name!r} must be a 2-tuple (arm_a_ok, arm_b_ok) or mapping with "
            "'arm_a_ok'/'arm_b_ok' root-level 0/1 sequences."
        )

    for label, vec in (("arm_a_ok", raw_a), ("arm_b_ok", raw_b)):
        if vec is None or isinstance(vec, (bool, np.bool_, int, np.integer, float, np.floating, str, bytes)):
            raise ValueError(
                f"HOL subpanel {name!r}.{label} must be a 1D sequence of per-root 0/1 or bool values, "
                f"NOT scalar {type(vec).__name__} (Dot2API #59 Blocker #4)."
            )
    return raw_a, raw_b, ids_a, ids_b, margin_ov, alt_ov


def evaluate_hol_paired_root_family(
    subpanel_vectors: Mapping[str, Any],
    *,
    method: Literal["holm", "bonferroni"] = "holm",
    alpha_fwer: float = DEFAULT_FWER_ONE_SIDED,
    paired_test: Literal["exact_mcnemar_zero_diff", "exact_unconditional"] = "exact_mcnemar_zero_diff",
    margin: float = 0.0,
    alternative: Alternative = "greater",
    bnb_tol: float = DEFAULT_BNB_TOL,
    max_bnb_intervals: int = DEFAULT_MAX_BNB_INTERVALS,
) -> dict[str, Any]:
    """Evaluate `1B-T-HOL` mechanism family from genuine root-level paired 0/1 vectors.

    Refuses scalar booleans or bool-to-0/1 p-value fabrication (Dot2API #59 Blocker #4).
    Each entry of `subpanel_vectors` maps `subpanel_name` to either:
    - `(arm_a_ok, arm_b_ok)` 1D root-level binary sequences, or
    - `{"arm_a_ok": ..., "arm_b_ok": ..., "root_ids_a": ..., "root_ids_b": ..., ...}`.

    Computes real exact paired p-values (`exact_mcnemar_zero_diff` strictly for
    `margin == 0.0`, or certified global-supremum `exact_unconditional_paired_diff_test`
    for arbitrary margins) plus exact Clopper-Pearson bounds for each arm, then applies
    Holm step-down (or Bonferroni) across the real subpanel p-values.
    """
    al = _validate_alpha(alpha_fwer, name="alpha_fwer")
    if not isinstance(subpanel_vectors, Mapping) or not subpanel_vectors:
        raise ValueError("subpanel_vectors must be a non-empty mapping of subpanel_name -> (arm_a_ok, arm_b_ok)")
    if method not in ("holm", "bonferroni"):
        raise ValueError(f"Unsupported mechanism multiplicity method: {method!r}")
    if paired_test not in ("exact_mcnemar_zero_diff", "exact_unconditional"):
        raise ValueError(f"Unsupported paired_test: {paired_test!r}")
    if alternative not in ("greater", "less", "two-sided"):
        raise ValueError(f"Unsupported alternative: {alternative!r}")
    default_margin = _validate_margin(margin)

    per_subpanel: dict[str, dict[str, Any]] = {}
    raw_p_map: dict[str, float] = {}
    for name in sorted(subpanel_vectors.keys()):
        raw_a, raw_b, ids_a, ids_b, margin_ov, alt_ov = _extract_hol_subpanel_spec(
            str(name), subpanel_vectors[name]
        )
        a_bin, b_bin = _as_binary_pair(raw_a, raw_b)
        n, n11, n10, n01, n00 = _paired_counts(a_bin, b_bin)
        _validate_root_alignment(ids_a, ids_b, n)
        sub_margin = default_margin if margin_ov is None else _validate_margin(margin_ov)
        sub_alt = alternative if alt_ov is None else alt_ov
        if sub_alt not in ("greater", "less", "two-sided"):
            raise ValueError(f"Unsupported alternative for subpanel {name!r}: {sub_alt!r}")

        if paired_test == "exact_mcnemar_zero_diff":
            test_res = exact_mcnemar_zero_diff(a_bin, b_bin, margin=sub_margin, alternative=sub_alt)
        else:
            test_res = exact_unconditional_paired_diff_test(
                a_bin,
                b_bin,
                margin=sub_margin,
                alpha=al,
                alternative=sub_alt,
                root_ids_a=ids_a,
                root_ids_b=ids_b,
                compute_ci=True,
                bnb_tol=bnb_tol,
                max_bnb_intervals=max_bnb_intervals,
            )

        k_a = int(np.sum(a_bin))
        k_b = int(np.sum(b_bin))
        cp_a = clopper_pearson_bounds(k_a, n, alpha=al)
        cp_b = clopper_pearson_bounds(k_b, n, alpha=al)
        p_raw = float(test_res["p_value"])
        raw_p_map[str(name)] = p_raw
        sub_entry: dict[str, Any] = {
            "n_roots": n,
            "counts": {"n11": n11, "n10": n10, "n01": n01, "n00": n00, "discordant_m": n10 + n01},
            "delta_hat": float((n10 - n01) / n),
            "margin": sub_margin,
            "alternative": sub_alt,
            "paired_test": paired_test,
            "p_value": p_raw,
            "arm_a_clopper_pearson": cp_a,
            "arm_b_clopper_pearson": cp_b,
            "paired_test_result": test_res,
        }
        if paired_test == "exact_unconditional":
            sub_entry["certified_global_supremum"] = bool(test_res["certified_global_supremum"])
            sub_entry["certification_gap"] = float(test_res["certification_gap"])
            sub_entry["bound_method"] = str(test_res["bound_method"])
        per_subpanel[str(name)] = sub_entry

    adj = evaluate_hol_mechanism_family(raw_p_map, method=method, alpha_fwer=al)
    out = {
        "family_role": "HOL_MECHANISM_FAMILY_SEPARATE_FROM_PRIMARY_K2",
        "primary_k2_contaminated": False,
        "input_mode": "ROOT_LEVEL_PAIRED_BINARY_VECTORS",
        "bool_to_p_conversion_used": False,
        "paired_test": paired_test,
        "margin": default_margin,
        "alternative": alternative,
        "alpha_fwer": al,
        "subpanel_results": per_subpanel,
        "raw_p_values": raw_p_map,
        "adjustment": adj["adjustment"],
    }
    assert_finite_json_obj(out, "evaluate_hol_paired_root_family")
    return out


def evaluate_independent_control_events(
    root_events_by_id: Mapping[str, bool] | Sequence[tuple[str, bool]],
    *,
    alpha: float = DEFAULT_ALPHA_ONE_SIDED,
) -> dict[str, Any]:
    """Independent negative-control event accounting strictly deduplicated by `root_id`.

    Accepts a mapping `root_id -> bool` (or sequence of `(root_id, bool)` rows from
    multi-arm evaluations), where `True` denotes that ANY false admission or
    non-rejection occurred on that independent negative-control root.
    Logical-OR merges any whitespace-duplicate or multi-arm entries for the same
    `root_id` so multi-arm evaluations NEVER double-count roots or silently drop a
    failure event, then computes exact one-sided and two-sided Clopper-Pearson bounds
    using the true observed `(k_events, n_independent_roots)`.
    """
    al = _validate_alpha(alpha)
    if isinstance(root_events_by_id, Mapping):
        raw_items = list(root_events_by_id.items())
    elif isinstance(root_events_by_id, (str, bytes)) or not isinstance(root_events_by_id, Sequence):
        raise ValueError("root_events_by_id must be a non-empty mapping root_id -> bool or sequence of (root_id, bool)")
    else:
        raw_items = []
        for entry in root_events_by_id:
            if not isinstance(entry, (tuple, list)) or len(entry) != 2:
                raise ValueError("Sequence entries for root_events_by_id must be 2-tuples (root_id, bool)")
            raw_items.append((entry[0], entry[1]))

    if not raw_items:
        raise ValueError("root_events_by_id must be non-empty")

    dedup: dict[str, bool] = {}
    for raw_rid, raw_ev in raw_items:
        if not isinstance(raw_rid, str) or not raw_rid.strip():
            raise ValueError(f"Invalid negative-control root_id: {raw_rid!r}")
        if not isinstance(raw_ev, (bool, np.bool_)):
            raise ValueError(
                f"Negative-control event for root_id={raw_rid!r} must be a strict bool, "
                f"got {type(raw_ev).__name__}={raw_ev!r}"
            )
        rid = raw_rid.strip()
        ev = bool(raw_ev)
        dedup[rid] = dedup.get(rid, False) or ev

    n_raw = len(raw_items)
    n_indep = len(dedup)
    event_roots = sorted(rid for rid, ev in dedup.items() if ev)
    k_events = len(event_roots)
    cp = clopper_pearson_bounds(k_events, n_indep, alpha=al)

    out = {
        "k_events": k_events,
        "n_independent_roots": n_indep,
        "n_raw_entries": n_raw,
        "n_duplicate_entries_collapsed": n_raw - n_indep,
        "false_admission_rate": float(k_events / n_indep),
        "alpha": al,
        "clopper_pearson": cp,
        "one_sided_upper": float(cp["one_sided_upper"]),
        "two_sided_ci": list(cp["two_sided_ci"]),
        "zero_events": bool(k_events == 0),
        "controls_passed": bool(k_events == 0),
        "hardcoded_zero_used": False,
        "deduplicated_by_root_id": True,
        "event_definition": "true_iff_any_false_admission_or_non_rejection_on_independent_root",
        "event_root_ids": event_roots,
    }
    assert_finite_json_obj(out, "evaluate_independent_control_events")
    return out


def _cli() -> None:
    parser = argparse.ArgumentParser(description="Stage 22 Stats v2 paired non-zero inference self-check.")
    parser.add_argument("--self-check", action="store_true", help="Emit deterministic numerical self-check JSON.")
    args = parser.parse_args()
    if not args.self_check:
        parser.print_help()
        return

    # Illustrative synthetic check demonstrating non-zero margin separation & CP bounds.
    deg_e = [1] * 56 + [0] * 8
    deg_b = [1] * 21 + [0] * 43
    cln_e = [1] * 61 + [0] * 3
    cln_b = [1] * 62 + [0] * 2
    bundle = evaluate_primary_k2_family(
        degraded_em2_ok=deg_e,
        degraded_b0_ok=deg_b,
        clean_em2_ok=cln_e,
        clean_b0_ok=cln_b,
        split_role="public_confirm",
        delta_min_degraded=DEFAULT_DELTA_MIN_DEGRADED,
        delta_ni_clean=DEFAULT_DELTA_NI_PUBLIC,
        n_boot=2000,
        n_perm=2000,
    )
    payload = {
        "spec_id": STATS_V2_SPEC_ID,
        "clopper_pearson_zero_bounds_1s95": {
            f"0/{n}": clopper_pearson_bounds(0, n, alpha=0.05)["one_sided_upper"]
            for n in (4, 12, 32, 64, 128, 256)
        },
        "example_k2_bundle_decisions": bundle["decision_frameworks"],
    }
    assert_finite_json_obj(payload, "cli_self_check")
    print(json.dumps(payload, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    _cli()
