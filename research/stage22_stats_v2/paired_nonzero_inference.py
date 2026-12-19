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
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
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
CERT_OUTWARD_METHOD: str = "directed_rounding_decimal_zero_log_exp"
DEFAULT_CERT_DECIMAL_PREC: int = 50
DEFAULT_BNB_TOL: float = 1e-4
DEFAULT_MAX_BNB_INTERVALS: int = 20_000
_FP_REL_SLACK: float = 1e-10
_FP_PROB_PAD: float = 2e-15
_DEC_ZERO: Decimal = Decimal(0)
_DEC_ONE: Decimal = Decimal(1)
_DEC_TWO: Decimal = Decimal(2)
_DEC_HALF: Decimal = Decimal("0.5")
_INT_FACT_CACHE: dict[int, tuple[int, ...]] = {}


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


def _get_int_factorials(n: int) -> tuple[int, ...]:
    """Return exact arbitrary-precision Python `int` factorials `(0!, ..., n!)`."""
    cached = _INT_FACT_CACHE.get(n)
    if cached is not None:
        return cached
    vals = [1] * (n + 1)
    acc = 1
    for k in range(1, n + 1):
        acc *= k
        vals[k] = acc
    tup = tuple(vals)
    if n <= 256:
        _INT_FACT_CACHE[n] = tup
    return tup


def _to_decimal_interval(
    val: float | int | Decimal | Fraction,
    ctx_floor: Context,
    ctx_ceil: Context,
    *,
    widen_float_str: bool = False,
) -> tuple[Decimal, Decimal]:
    """Enclose a numeric scalar in an exact outward `Decimal` interval `(lo, hi)`."""
    if isinstance(val, bool):
        raise TypeError(f"Boolean is not a valid numeric value: {val!r}")
    if isinstance(val, (int, np.integer)):
        d = Decimal(int(val))
        return d, d
    if isinstance(val, Decimal):
        if not val.is_finite():
            raise ValueError(f"Non-finite Decimal value: {val!r}")
        return val, val
    if isinstance(val, Fraction):
        num = Decimal(val.numerator)
        den = Decimal(val.denominator)
        return ctx_floor.divide(num, den), ctx_ceil.divide(num, den)
    if isinstance(val, (float, np.floating)):
        fv = float(val)
        if not math.isfinite(fv):
            raise ValueError(f"Non-finite float value: {val!r}")
        df = Decimal.from_float(fv)
        if widen_float_str:
            ds = Decimal(str(fv))
            return (df, ds) if df <= ds else (ds, df)
        return df, df
    raise TypeError(f"Unsupported scalar type for directed-rounding enclosure: {type(val).__name__}")


def _decimal_to_float_ceil(val: Decimal) -> float:
    """Convert a `Decimal` in `[0, 1]` to Python `float` with guaranteed outward ceiling."""
    if val <= _DEC_ZERO:
        return 0.0
    if val >= _DEC_ONE:
        return 1.0
    f = float(val)
    if f == 0.0:
        f = math.nextafter(0.0, math.inf)
    while f < 1.0 and Decimal.from_float(f) < val:
        f = math.nextafter(f, math.inf)
    return float(min(1.0, f))


def _decimal_to_float_floor(val: Decimal) -> float:
    """Convert a `Decimal` in `[0, 1]` to Python `float` with guaranteed outward floor."""
    if val <= _DEC_ZERO:
        return 0.0
    if val >= _DEC_ONE:
        return 1.0
    f = float(val)
    while f > 0.0 and Decimal.from_float(f) > val:
        f = math.nextafter(f, -math.inf)
    return float(max(0.0, f))


def _dec_power_table_in_ctx(p: Decimal, max_exp: int) -> list[Decimal]:
    """Compute directed-rounded powers `[p^0, ..., p^max_exp]` using the active `localcontext`."""
    if max_exp < 0:
        return []
    if p == _DEC_ZERO:
        out = [_DEC_ZERO] * (max_exp + 1)
        out[0] = _DEC_ONE
        return out
    if p == _DEC_ONE:
        return [_DEC_ONE] * (max_exp + 1)
    pows = [_DEC_ONE] * (max_exp + 1)
    cur = _DEC_ONE
    for k in range(1, max_exp + 1):
        cur = cur * p
        pows[k] = cur
    return pows


def _dec_power_table(p: Decimal, max_exp: int, ctx: Context) -> list[Decimal]:
    """Compute exact directed-rounded powers `[p^0, ..., p^max_exp]` for `p >= 0` (`0^0 = 1`)."""
    if max_exp < 0:
        return []
    if p == _DEC_ZERO:
        out = [_DEC_ZERO] * (max_exp + 1)
        out[0] = _DEC_ONE
        return out
    if p == _DEC_ONE:
        return [_DEC_ONE] * (max_exp + 1)
    with localcontext(ctx):
        return _dec_power_table_in_ctx(p, max_exp)


def _dec_eval_grouped_in_ctx(
    groups: tuple[list[tuple[int, int, int, Decimal]], list[tuple[int, list[tuple[int, int, Decimal]]]]]
    | list[tuple[int, list[tuple[int, int, Decimal]]]],
    p1_pow: list[Decimal],
    p2_pow: list[Decimal],
    p3_pow: list[Decimal],
    p1_zero: bool,
    p2_zero: bool,
    p3_zero: bool,
) -> Decimal:
    """Evaluate sum of nonnegative trinomial monomials under the active `localcontext` (bit-exact)."""
    if not groups:
        return _DEC_ZERO
    if isinstance(groups, tuple):
        singles, multis = groups
        if not singles and not multis:
            return _DEC_ZERO
        total = _DEC_ZERO
        if not (p1_zero or p2_zero or p3_zero):
            for b, c, ad, c_dec in singles:
                total += ((c_dec * p2_pow[c]) * p3_pow[ad]) * p1_pow[b]
            for b, terms in multis:
                inner = _DEC_ZERO
                for c, ad, c_dec in terms:
                    inner += (c_dec * p2_pow[c]) * p3_pow[ad]
                total += inner * p1_pow[b]
            return total
        for b, c, ad, c_dec in singles:
            if (p1_zero and b != 0) or (p2_zero and c != 0) or (p3_zero and ad != 0):
                continue
            total += ((c_dec * p2_pow[c]) * p3_pow[ad]) * p1_pow[b]
        for b, terms in multis:
            if p1_zero and b != 0:
                continue
            inner = _DEC_ZERO
            for c, ad, c_dec in terms:
                if (p2_zero and c != 0) or (p3_zero and ad != 0):
                    continue
                inner += (c_dec * p2_pow[c]) * p3_pow[ad]
            if inner != _DEC_ZERO:
                total += inner * p1_pow[b]
        return total

    total = _DEC_ZERO
    if not (p1_zero or p2_zero or p3_zero):
        for b, terms in groups:
            if len(terms) == 1:
                c, ad, c_dec = terms[0]
                total += ((c_dec * p2_pow[c]) * p3_pow[ad]) * p1_pow[b]
            else:
                inner = _DEC_ZERO
                for c, ad, c_dec in terms:
                    inner += (c_dec * p2_pow[c]) * p3_pow[ad]
                total += inner * p1_pow[b]
        return total
    for b, terms in groups:
        if p1_zero and b != 0:
            continue
        inner = _DEC_ZERO
        for c, ad, c_dec in terms:
            if (p2_zero and c != 0) or (p3_zero and ad != 0):
                continue
            inner += (c_dec * p2_pow[c]) * p3_pow[ad]
        if inner != _DEC_ZERO:
            total += inner * p1_pow[b]
    return total


def _dec_eval_grouped(
    groups: tuple[list[tuple[int, int, int, Decimal]], list[tuple[int, list[tuple[int, int, Decimal]]]]]
    | list[tuple[int, list[tuple[int, int, Decimal]]]],
    p1_pow: list[Decimal],
    p2_pow: list[Decimal],
    p3_pow: list[Decimal],
    p1_zero: bool,
    p2_zero: bool,
    p3_zero: bool,
    ctx: Context,
) -> Decimal:
    """Evaluate sum of nonnegative trinomial monomials under directed-rounding `ctx` (bit-exact)."""
    if not groups:
        return _DEC_ZERO
    with localcontext(ctx):
        return _dec_eval_grouped_in_ctx(groups, p1_pow, p2_pow, p3_pow, p1_zero, p2_zero, p3_zero)


def _dec_prob_box(
    a: Decimal,
    b: Decimal,
    d0_lo: Decimal,
    d0_hi: Decimal,
    ctx_floor: Context,
    ctx_ceil: Context,
) -> tuple[tuple[Decimal, Decimal, Decimal], tuple[Decimal, Decimal, Decimal], bool]:
    """Return directed-rounded `(p_lo, p_hi, strictly_feasible)` for `u in [a, b]`, `d in [d0_lo, d0_hi]`."""
    raw_1l = ctx_floor.add(a, d0_lo)
    raw_1h = ctx_ceil.add(b, d0_hi)
    raw_3l = ctx_floor.subtract(ctx_floor.subtract(_DEC_ONE, ctx_ceil.multiply(_DEC_TWO, b)), d0_hi)
    raw_3h = ctx_ceil.subtract(ctx_ceil.subtract(_DEC_ONE, ctx_floor.multiply(_DEC_TWO, a)), d0_lo)
    p1l = raw_1l if raw_1l > _DEC_ZERO else _DEC_ZERO
    p1h = _DEC_ONE if raw_1h >= _DEC_ONE else (raw_1h if raw_1h > _DEC_ZERO else _DEC_ZERO)
    p2l = a if a > _DEC_ZERO else _DEC_ZERO
    p2h = _DEC_ONE if b >= _DEC_ONE else (b if b > _DEC_ZERO else _DEC_ZERO)
    p3l = raw_3l if raw_3l > _DEC_ZERO else _DEC_ZERO
    p3h = _DEC_ONE if raw_3h >= _DEC_ONE else (raw_3h if raw_3h > _DEC_ZERO else _DEC_ZERO)
    strictly_feasible = (a >= _DEC_ZERO) and (raw_1l >= _DEC_ZERO) and (raw_3l >= _DEC_ZERO)
    return (p1l, p2l, p3l), (p1h, p2h, p3h), strictly_feasible


def _build_dec_row_spec(
    n: int,
    r_mat: np.ndarray,
    fact: tuple[int, ...],
) -> tuple[list[tuple[int, int, int, list[tuple[int, int, Decimal]]]], list[Decimal], int]:
    """Build exact row-compressed `Decimal` representation of `R` (zero log/exp).

    For each row `b in 0..n` (`m = n - b`):
    - `kind = 0`: row empty in `R`
    - `kind = 1`: row full in `R` -> exact binomial `C(n, b) * p1^b * (p2 + p3)^m`
    - `kind = 2`: store `R_b` directly (smaller half)
    - `kind = 3`: store `R_b^c` directly (complement, smaller half)
    `tail_mode`: `0` = arbitrary, `1` = prefix `[0..c_hi]` (stored descending),
    `2` = suffix `[c_lo..m]` (stored ascending).
    """
    fn = fact[n]
    comb_n = [Decimal(math.comb(n, b)) for b in range(n + 1)]
    rows: list[tuple[int, int, int, list[tuple[int, int, Decimal]]]] = []
    mixed_terms = 0
    for b in range(n + 1):
        row_len = n - b + 1
        row = r_mat[b, :row_len]
        cnt = int(row.sum())
        if cnt == 0:
            rows.append((b, 0, 0, []))
        elif cnt == row_len:
            rows.append((b, 1, 0, []))
        elif cnt <= row_len // 2:
            ts = [
                (c, n - b - c, Decimal(fn // (fact[b] * fact[c] * fact[n - b - c])))
                for c in range(row_len)
                if row[c]
            ]
            tail_mode = 0
            if bool(np.all(row[:cnt] == 1)):
                tail_mode = 1
                ts.reverse()
            elif bool(np.all(row[-cnt:] == 1)):
                tail_mode = 2
            mixed_terms += len(ts)
            rows.append((b, 2, tail_mode, ts))
        else:
            ts = [
                (c, n - b - c, Decimal(fn // (fact[b] * fact[c] * fact[n - b - c])))
                for c in range(row_len)
                if not row[c]
            ]
            tail_mode = 0
            if bool(np.all(row[-cnt:] == 1)):
                tail_mode = 1
                ts.reverse()
            elif bool(np.all(row[:cnt] == 1)):
                tail_mode = 2
            mixed_terms += len(ts)
            rows.append((b, 3, tail_mode, ts))
    return rows, comb_n, mixed_terms


def _dec_eval_rows(
    n: int,
    rows: list[tuple[int, int, int, list[tuple[int, int, Decimal]]]],
    comb_n: list[Decimal],
    dec_ints: list[Decimal],
    pL: tuple[Decimal, Decimal, Decimal],
    pU: tuple[Decimal, Decimal, Decimal],
    pL_pows: tuple[list[Decimal], list[Decimal], list[Decimal]],
    pU_pows: tuple[list[Decimal], list[Decimal], list[Decimal]],
    ctx_floor: Context,
    ctx_ceil: Context,
    eps_row: Decimal,
    *,
    want_ub: bool = True,
    want_lb: bool = False,
    p23_cache: tuple[list[Decimal], list[Decimal]] | None = None,
) -> tuple[Decimal, Decimal, tuple[list[Decimal], list[Decimal]]]:
    """Exact directed-rounding `(lb, ub, p23_cache)` on `P_u(R)` using row compression & geometric tails."""
    mul_c, add_c, div_c, sub_c = ctx_ceil.multiply, ctx_ceil.add, ctx_ceil.divide, ctx_ceil.subtract
    mul_f, add_f, sub_f = ctx_floor.multiply, ctx_floor.add, ctx_floor.subtract

    p1L, p2L, p3L = pL
    p1U, p2U, p3U = pU
    p1L_p, p2L_p, p3L_p = pL_pows
    p1U_p, p2U_p, p3U_p = pU_pows
    p1zL, p2zL, p3zL = (p1L == _DEC_ZERO, p2L == _DEC_ZERO, p3L == _DEC_ZERO)
    p1zU, p2zU, p3zU = (p1U == _DEC_ZERO, p2U == _DEC_ZERO, p3U == _DEC_ZERO)
    all_pos_U = not (p2zU or p3zU)
    all_pos_L = not (p2zL or p3zL)

    if p23_cache is not None:
        p23L_p, p23U_p = p23_cache
        if want_lb and not p23L_p:
            s23_l_raw = add_f(p2L, p3L)
            s23_l_1m = sub_f(_DEC_ONE, p1U)
            p23L = s23_l_raw if s23_l_raw >= s23_l_1m else s23_l_1m
            if p23L < _DEC_ZERO:
                p23L = _DEC_ZERO
            p23L_p = _dec_power_table(p23L, n, ctx_floor)
            p23_cache = (p23L_p, p23U_p)
    else:
        s23_u_raw = add_c(p2U, p3U)
        s23_u_1m = sub_c(_DEC_ONE, p1L)
        p23U = s23_u_raw if s23_u_raw <= s23_u_1m else s23_u_1m
        if p23U > _DEC_ONE:
            p23U = _DEC_ONE
        elif p23U < _DEC_ZERO:
            p23U = _DEC_ZERO
        p23U_p = _dec_power_table(p23U, n, ctx_ceil)
        if want_lb:
            s23_l_raw = add_f(p2L, p3L)
            s23_l_1m = sub_f(_DEC_ONE, p1U)
            p23L = s23_l_raw if s23_l_raw >= s23_l_1m else s23_l_1m
            if p23L < _DEC_ZERO:
                p23L = _DEC_ZERO
            p23L_p = _dec_power_table(p23L, n, ctx_floor)
        else:
            p23L_p = []
        p23_cache = (p23L_p, p23U_p)

    use_tail = eps_row > _DEC_ZERO
    tot_ub = _DEC_ZERO
    tot_lb = _DEC_ZERO

    def _can_break_tail(
        tail_mode: int, c: int, ad: int, t_up: Decimal, pb_U: Decimal, eps_in_hi: Decimal
    ) -> Decimal | None:
        if tail_mode == 1 and not p2zL:
            num = mul_c(dec_ints[c], p3U)
            den = mul_f(dec_ints[ad + 1], p2L)
            if den > _DEC_ZERO and num < den:
                # Fast division-free reject: if t_up / (1 - num/den) > eps_row / pb_U, skip both 50-digit divisions.
                if mul_f(t_up, den) > mul_c(eps_in_hi, sub_c(den, num)):
                    return None
                r = div_c(num, den)
                if r < _DEC_ONE:
                    dg = sub_f(_DEC_ONE, r)
                    if dg > _DEC_ZERO:
                        tail = div_c(t_up, dg)
                        if mul_c(tail, pb_U) <= eps_row:
                            return tail
        elif tail_mode == 2 and not p3zL:
            num = mul_c(dec_ints[ad], p2U)
            den = mul_f(dec_ints[c + 1], p3L)
            if den > _DEC_ZERO and num < den:
                if mul_f(t_up, den) > mul_c(eps_in_hi, sub_c(den, num)):
                    return None
                r = div_c(num, den)
                if r < _DEC_ONE:
                    dg = sub_f(_DEC_ONE, r)
                    if dg > _DEC_ZERO:
                        tail = div_c(t_up, dg)
                        if mul_c(tail, pb_U) <= eps_row:
                            return tail
        return None

    def _sum_upper_in_ctx(
        tail_mode: int,
        pb_U: Decimal,
        ts: list[tuple[int, int, Decimal]],
        eps_in: Decimal,
        eps_in_hi: Decimal,
        c_thresh: int,
    ) -> Decimal:
        """Assumes active thread-local context is `ctx_ceil`."""
        inner = _DEC_ZERO
        check_tail = use_tail and tail_mode != 0
        if all_pos_U:
            if not check_tail:
                for c, ad, cd in ts:
                    inner += (cd * p2U_p[c]) * p3U_p[ad]
            elif tail_mode == 1:
                for c, ad, cd in ts:
                    t_in = (cd * p2U_p[c]) * p3U_p[ad]
                    if c <= c_thresh and t_in <= eps_in:
                        tail = _can_break_tail(1, c, ad, t_in, pb_U, eps_in_hi)
                        if tail is not None:
                            inner += tail
                            break
                    inner += t_in
            else:
                for c, ad, cd in ts:
                    t_in = (cd * p2U_p[c]) * p3U_p[ad]
                    if c >= c_thresh and t_in <= eps_in:
                        tail = _can_break_tail(2, c, ad, t_in, pb_U, eps_in_hi)
                        if tail is not None:
                            inner += tail
                            break
                    inner += t_in
        else:
            for c, ad, cd in ts:
                if (p2zU and c != 0) or (p3zU and ad != 0):
                    continue
                t_in = (cd * p2U_p[c]) * p3U_p[ad]
                if check_tail and t_in <= eps_in and (
                    (tail_mode == 1 and c <= c_thresh) or (tail_mode == 2 and c >= c_thresh)
                ):
                    tail = _can_break_tail(tail_mode, c, ad, t_in, pb_U, eps_in_hi)
                    if tail is not None:
                        inner += tail
                        break
                inner += t_in
        return inner * pb_U

    def _sum_lower_in_ctx(
        tail_mode: int,
        pb_L: Decimal,
        pb_U: Decimal,
        ts: list[tuple[int, int, Decimal]],
        eps_in_l: Decimal,
        eps_in_u: Decimal,
        eps_in_hi: Decimal,
        c_thresh: int,
    ) -> Decimal:
        """Assumes active thread-local context is `ctx_floor`."""
        inner = _DEC_ZERO
        check_tail = use_tail and tail_mode != 0
        if all_pos_L:
            if not check_tail:
                for c, ad, cd in ts:
                    inner += (cd * p2L_p[c]) * p3L_p[ad]
            elif tail_mode == 1:
                for c, ad, cd in ts:
                    t_in = (cd * p2L_p[c]) * p3L_p[ad]
                    if c <= c_thresh and t_in <= eps_in_l:
                        t_up = mul_c(mul_c(cd, p2U_p[c]), p3U_p[ad])
                        if t_up <= eps_in_u:
                            if _can_break_tail(1, c, ad, t_up, pb_U, eps_in_hi) is not None:
                                break
                    inner += t_in
            else:
                for c, ad, cd in ts:
                    t_in = (cd * p2L_p[c]) * p3L_p[ad]
                    if c >= c_thresh and t_in <= eps_in_l:
                        t_up = mul_c(mul_c(cd, p2U_p[c]), p3U_p[ad])
                        if t_up <= eps_in_u:
                            if _can_break_tail(2, c, ad, t_up, pb_U, eps_in_hi) is not None:
                                break
                    inner += t_in
        else:
            for c, ad, cd in ts:
                if (p2zL and c != 0) or (p3zL and ad != 0):
                    continue
                t_in = (cd * p2L_p[c]) * p3L_p[ad]
                if (
                    check_tail
                    and t_in <= eps_in_l
                    and ((tail_mode == 1 and c <= c_thresh) or (tail_mode == 2 and c >= c_thresh))
                    and not (p2zU and c != 0)
                    and not (p3zU and ad != 0)
                ):
                    t_up = mul_c(mul_c(cd, p2U_p[c]), p3U_p[ad])
                    if t_up <= eps_in_u:
                        if _can_break_tail(tail_mode, c, ad, t_up, pb_U, eps_in_hi) is not None:
                            break
                inner += t_in
        return inner * pb_L

    # Hoist pure-Decimal mode cutoff ratios ONCE outside the row loop (zero per-row divisions for tail cutoffs).
    den_m1 = add_f(p2L, p3U)
    den_m2 = add_f(p2U, p3L)
    div_f = ctx_floor.divide
    r1_hi = div_c(p2L, den_m1) if (use_tail and (not p2zL) and den_m1 > _DEC_ZERO) else None
    r2_lo = div_f(p2U, den_m2) if (use_tail and (not p3zL) and den_m2 > _DEC_ZERO) else None
    r2_sub = div_c(p3L, den_m2) if r2_lo is not None else _DEC_ZERO

    # Batch rows needing `ctx_ceil` vs `ctx_floor` so `localcontext` is entered at most TWICE per call!
    floor_jobs: list[tuple[int, int, int, Decimal, Decimal, Decimal, Decimal, int, list[tuple[int, int, Decimal]]]] = []

    with localcontext(ctx_ceil):
        for b, kind, tail_mode, ts in rows:
            if kind == 0 or (p1zU and b != 0):
                continue
            m = n - b
            pb_U = p1U_p[b]
            qb_U = (comb_n[b] * pb_U) * p23U_p[m]
            if kind == 1:
                if want_ub:
                    tot_ub += qb_U
                if want_lb and not (p1zL and b != 0):
                    tot_lb = add_f(tot_lb, mul_f(mul_f(comb_n[b], p1L_p[b]), p23L_p[m]))
                continue
            if use_tail and qb_U <= eps_row:
                if want_ub:
                    tot_ub += qb_U
                continue

            eps_in_u = div_f(eps_row, pb_U) if (use_tail and pb_U > _DEC_ZERO) else _DEC_ZERO
            eps_in_hi = div_c(eps_row, pb_U) if (use_tail and pb_U > _DEC_ZERO) else _DEC_ZERO
            c_thresh = m if tail_mode == 1 else 0
            if tail_mode == 1:
                c_thresh = int(dec_ints[m + 1] * r1_hi) if r1_hi is not None else -1
            elif tail_mode == 2:
                if r2_lo is not None:
                    c_raw = sub_f(mul_f(dec_ints[m], r2_lo), r2_sub)
                    c_thresh = int(c_raw) if c_raw > _DEC_ZERO else 0
                else:
                    c_thresh = m + 1

            if kind == 2:
                if want_ub:
                    r_ub = _sum_upper_in_ctx(tail_mode, pb_U, ts, eps_in_u, eps_in_hi, c_thresh)
                    tot_ub += r_ub if r_ub <= qb_U else qb_U
                if want_lb and not (p1zL and b != 0):
                    pb_L = p1L_p[b]
                    eps_in_l = div_f(eps_row, pb_L) if (use_tail and pb_L > _DEC_ZERO) else _DEC_ZERO
                    floor_jobs.append((2, tail_mode, b, qb_U, pb_U, pb_L, eps_in_l, c_thresh, ts))
            else:
                if want_ub:
                    if p1zL and b != 0:
                        tot_ub += qb_U
                    else:
                        pb_L = p1L_p[b]
                        eps_in_l = div_f(eps_row, pb_L) if (use_tail and pb_L > _DEC_ZERO) else _DEC_ZERO
                        floor_jobs.append((3, tail_mode, b, qb_U, pb_U, pb_L, eps_in_l, c_thresh, ts))
                if want_lb and not (p1zL and b != 0):
                    qb_L = mul_f(mul_f(comb_n[b], p1L_p[b]), p23L_p[m])
                    comp_ub = _sum_upper_in_ctx(tail_mode, pb_U, ts, eps_in_u, eps_in_hi, c_thresh)
                    r_lb = sub_f(qb_L, comp_ub)
                    if r_lb > _DEC_ZERO:
                        tot_lb = add_f(tot_lb, r_lb)

    if floor_jobs:
        with localcontext(ctx_floor):
            for fkind, tail_mode, _b, qb_U, pb_U, pb_L, eps_in_l, c_thresh, ts in floor_jobs:
                eps_in_u = div_f(eps_row, pb_U) if (use_tail and pb_U > _DEC_ZERO) else _DEC_ZERO
                eps_in_hi = div_c(eps_row, pb_U) if (use_tail and pb_U > _DEC_ZERO) else _DEC_ZERO
                s_lo = _sum_lower_in_ctx(tail_mode, pb_L, pb_U, ts, eps_in_l, eps_in_u, eps_in_hi, c_thresh)
                if fkind == 2:
                    tot_lb += s_lo
                else:
                    r_ub = sub_c(qb_U, s_lo)
                    if r_ub > _DEC_ZERO:
                        tot_ub = add_c(tot_ub, r_ub if r_ub <= qb_U else qb_U)

    if want_ub and tot_ub > _DEC_ONE:
        tot_ub = _DEC_ONE
    if want_lb:
        if tot_lb < _DEC_ZERO:
            tot_lb = _DEC_ZERO
        elif want_ub and tot_lb > tot_ub:
            tot_lb = tot_ub
    return tot_lb, tot_ub, p23_cache


def _dec_quad_max_0_to_h(
    slope_hi: Decimal,
    m2_hi: Decimal,
    h: Decimal,
    ctx_floor: Context,
    ctx_ceil: Context,
) -> Decimal:
    """Strictly outward `Decimal` upper bound on `max_{t in [0, h]} (slope_hi*t + 0.5*m2_hi*t^2)` (`h >= 0`)."""
    if h <= _DEC_ZERO:
        return _DEC_ZERO
    if m2_hi >= _DEC_ZERO:
        # Convex on [0, h]: maximum is attained at t = 0 (value 0) or t = h.
        lin = ctx_ceil.multiply(slope_hi, h)
        if m2_hi == _DEC_ZERO:
            return lin if lin > _DEC_ZERO else _DEC_ZERO
        quad = ctx_ceil.multiply(ctx_ceil.multiply(_DEC_HALF, m2_hi), ctx_ceil.multiply(h, h))
        end_v = ctx_ceil.add(lin, quad)
        return end_v if end_v > _DEC_ZERO else _DEC_ZERO
    # m2_hi < 0: strictly concave on [0, h].
    if slope_hi <= _DEC_ZERO:
        return _DEC_ZERO
    neg_m2 = m2_hi.copy_negate()
    t_lo = ctx_floor.divide(slope_hi, neg_m2)
    if t_lo >= h:
        # Vertex lies at or beyond h -> increasing on [0, h], max at t = h.
        lin = ctx_ceil.multiply(slope_hi, h)
        neg_quad = ctx_ceil.multiply(ctx_ceil.multiply(_DEC_HALF, m2_hi), ctx_floor.multiply(h, h))
        end_v = ctx_ceil.add(lin, neg_quad)
        return end_v if end_v > _DEC_ZERO else _DEC_ZERO
    lin_cap = ctx_ceil.multiply(slope_hi, h)
    neg_2m2 = ctx_floor.multiply(_DEC_TWO, neg_m2)
    if neg_2m2 > _DEC_ZERO:
        v_ub = ctx_ceil.divide(ctx_ceil.multiply(slope_hi, slope_hi), neg_2m2)
        return v_ub if v_ub < lin_cap else lin_cap
    return lin_cap


def _dec_quadratic_max_upper(
    d1: Decimal,
    m2_hi: Decimal,
    h_left: Decimal,
    h_right: Decimal,
    ctx_floor: Context,
    ctx_ceil: Context,
) -> Decimal:
    """Strictly outward `Decimal` upper bound on `max_{ds in [-h_left, h_right]} (d1*ds + 0.5*m2_hi*ds^2)`."""
    if d1 == _DEC_ZERO:
        if m2_hi <= _DEC_ZERO:
            return _DEC_ZERO
        hh = h_left if h_left >= h_right else h_right
        return ctx_ceil.multiply(ctx_ceil.multiply(_DEC_HALF, m2_hi), ctx_ceil.multiply(hh, hh))
    if d1 > _DEC_ZERO:
        ad1, h_pos = d1, h_right
    else:
        ad1, h_pos = d1.copy_negate(), h_left
    if m2_hi >= _DEC_ZERO:
        if m2_hi == _DEC_ZERO:
            return ctx_ceil.multiply(ad1, h_pos)
        hh = h_left if h_left >= h_right else h_right
        lin = ctx_ceil.multiply(ad1, hh)
        quad = ctx_ceil.multiply(ctx_ceil.multiply(_DEC_HALF, m2_hi), ctx_ceil.multiply(hh, hh))
        return ctx_ceil.add(lin, quad)
    # m2_hi < 0: strictly concave, unconstrained maximizer v = ad1 / (-m2_hi) > 0.
    neg_m2 = m2_hi.copy_negate()
    v_lo = ctx_floor.divide(ad1, neg_m2)
    if v_lo >= h_pos:
        # Vertex lies at or beyond h_pos -> increasing on [0, h_pos], max at delta = h_pos.
        lin = ctx_ceil.multiply(ad1, h_pos)
        # m2_hi < 0, so using floor(h_pos^2) <= h_pos^2 gives a strictly valid upper bound!
        neg_quad = ctx_ceil.multiply(ctx_ceil.multiply(_DEC_HALF, m2_hi), ctx_floor.multiply(h_pos, h_pos))
        return ctx_ceil.add(lin, neg_quad)
    # Otherwise bound by exact unconstrained vertex value ad1^2 / (2 * (-m2_hi)), capped by linear term ad1 * h_pos.
    lin_cap = ctx_ceil.multiply(ad1, h_pos)
    neg_2m2 = ctx_floor.multiply(_DEC_TWO, neg_m2)
    if neg_2m2 > _DEC_ZERO:
        v_ub = ctx_ceil.divide(ctx_ceil.multiply(ad1, ad1), neg_2m2)
        return v_ub if v_ub < lin_cap else lin_cap
    return lin_cap


def _build_dec_boundary_groups(
    n: int,
    r_mat: np.ndarray,
    fact: tuple[int, ...],
) -> tuple[
    list[tuple[int, list[tuple[int, int, Decimal]]]],
    list[tuple[int, list[tuple[int, int, Decimal]]]],
    list[tuple[int, list[tuple[int, int, Decimal]]]],
    list[tuple[int, list[tuple[int, int, Decimal]]]],
]:
    """Build exact `Decimal` monomial groups for `B_1^+, B_1^-, B_2^+, B_2^-` (zero log/exp)."""
    b1_arr, c1_arr, ad1_arr, _ = _get_trinomial_lattice(n - 1)
    w1_all = r_mat[b1_arr + 1, c1_arr] + r_mat[b1_arr, c1_arr + 1] - 2 * r_mat[b1_arr, c1_arr]
    b1_pos: dict[int, list[tuple[int, int, Decimal]]] = {}
    b1_neg: dict[int, list[tuple[int, int, Decimal]]] = {}
    fn1 = fact[n - 1]
    nz1 = np.nonzero(w1_all)[0]
    for idx in nz1:
        bi = int(b1_arr[idx])
        ci = int(c1_arr[idx])
        adi = int(ad1_arr[idx])
        wi = int(w1_all[idx])
        coeff = Decimal((fn1 // (fact[bi] * fact[ci] * fact[adi])) * abs(wi))
        (b1_pos if wi > 0 else b1_neg).setdefault(bi, []).append((ci, adi, coeff))

    b2_pos: dict[int, list[tuple[int, int, Decimal]]] = {}
    b2_neg: dict[int, list[tuple[int, int, Decimal]]] = {}
    if n >= 2:
        w1_mat = np.zeros((n + 1, n + 1), dtype=np.int8)
        if nz1.size:
            w1_mat[b1_arr[nz1], c1_arr[nz1]] = w1_all[nz1]
        b2_arr, c2_arr, ad2_arr, _ = _get_trinomial_lattice(n - 2)
        w2_all = w1_mat[b2_arr + 1, c2_arr] + w1_mat[b2_arr, c2_arr + 1] - 2 * w1_mat[b2_arr, c2_arr]
        fn2 = fact[n - 2]
        for idx in np.nonzero(w2_all)[0]:
            bi = int(b2_arr[idx])
            ci = int(c2_arr[idx])
            adi = int(ad2_arr[idx])
            wi = int(w2_all[idx])
            coeff = Decimal((fn2 // (fact[bi] * fact[ci] * fact[adi])) * abs(wi))
            (b2_pos if wi > 0 else b2_neg).setdefault(bi, []).append((ci, adi, coeff))

    def _pack_groups(d: dict[int, list[tuple[int, int, Decimal]]]) -> tuple[list[tuple[int, int, int, Decimal]], list[tuple[int, list[tuple[int, int, Decimal]]]]]:
        singles: list[tuple[int, int, int, Decimal]] = []
        multis: list[tuple[int, list[tuple[int, int, Decimal]]]] = []
        for bi, terms in sorted(d.items()):
            if len(terms) == 1:
                ci, adi, coeff = terms[0]
                singles.append((bi, ci, adi, coeff))
            else:
                multis.append((bi, terms))
        return singles, multis

    return _pack_groups(b1_pos), _pack_groups(b1_neg), _pack_groups(b2_pos), _pack_groups(b2_neg)


def _verify_partition_cover(
    covered: Mapping[Decimal, Decimal],
    start_edge: Decimal,
    dom_lo: Decimal,
    dom_hi: Decimal,
) -> bool:
    """Verify exact gap-free contiguous coverage of `[dom_lo, dom_hi]` by `Decimal` intervals."""
    if not covered or start_edge > dom_lo:
        return False
    cur = start_edge
    visited = 0
    limit = len(covered)
    while cur in covered:
        nxt = covered[cur]
        if nxt < cur:
            return False
        cur = nxt
        visited += 1
        if visited > limit:
            return False
    return visited == limit and cur >= dom_hi


def certify_trinomial_supremum_directed_rounding(
    n: int,
    delta0: float | int | Decimal | Fraction,
    rejection_region: np.ndarray | Sequence[tuple[int, int]],
    *,
    delta0_interval: tuple[float | int | Decimal | Fraction, float | int | Decimal | Fraction] | None = None,
    k_obs: tuple[int, int] | None = None,
    eff_lo: float | int | Decimal | Fraction | None = None,
    eff_hi: float | int | Decimal | Fraction | None = None,
    initial_edges: Sequence[float | int | Decimal | Fraction] | None = None,
    hint_argmax: float | int | Decimal | Fraction | None = None,
    hint_direct_u2_intervals: set[tuple[float, float]] | None = None,
    tol: float | Decimal = DEFAULT_BNB_TOL,
    early_stop_alpha: float | Decimal | None = None,
    gamma: float | Decimal = 0.0,
    decimal_prec: int = DEFAULT_CERT_DECIMAL_PREC,
    max_cert_subdivisions: int = DEFAULT_MAX_BNB_INTERVALS,
) -> dict[str, Any]:
    """Independently certify `sup_{u in domain} P_u(R)` via directed-rounding `Decimal`.

    Uses ONLY Python stdlib `Decimal` (`ROUND_FLOOR` / `ROUND_CEILING`) and exact
    arbitrary-precision Python `int` factorials / multinomial coefficients — ZERO
    `math.log`, ZERO `math.exp`, ZERO float padding heuristics.

    For `float` margins `delta0`, the verifier encloses both `Decimal.from_float(delta0)`
    and `Decimal(str(delta0))` simultaneously so the returned upper bound dominates
    exact `Decimal` evaluations under either binary64 or decimal-literal semantics.
    """
    if isinstance(n, bool) or not isinstance(n, (int, np.integer)) or int(n) <= 0:
        raise ValueError(f"n must be a positive integer, got {n!r}")
    n_int = int(n)
    if k_obs is not None:
        if len(k_obs) != 2:
            raise ValueError(f"k_obs must be a 2-tuple (n10, n01), got {k_obs!r}")
        _validate_counts(n_int, int(k_obs[0]), int(k_obs[1]))
    prec = int(decimal_prec)
    if prec < 28:
        raise ValueError(f"decimal_prec must be >= 28, got {decimal_prec!r}")
    max_iv = int(max_cert_subdivisions)
    if max_iv < 1:
        raise ValueError(f"max_cert_subdivisions must be >= 1, got {max_cert_subdivisions!r}")

    ctx_floor = Context(prec=prec, rounding=ROUND_FLOOR)
    ctx_ceil = Context(prec=prec, rounding=ROUND_CEILING)

    if delta0_interval is not None:
        if len(delta0_interval) != 2:
            raise ValueError(f"delta0_interval must be a 2-tuple (lo, hi), got {delta0_interval!r}")
        d0_lo, _ = _to_decimal_interval(delta0_interval[0], ctx_floor, ctx_ceil, widen_float_str=True)
        _, d0_hi = _to_decimal_interval(delta0_interval[1], ctx_floor, ctx_ceil, widen_float_str=True)
        if d0_lo > d0_hi:
            raise ValueError(f"delta0_interval must satisfy lo <= hi, got {delta0_interval!r}")
    else:
        d0_lo, d0_hi = _to_decimal_interval(delta0, ctx_floor, ctx_ceil, widen_float_str=True)
    if d0_lo < -_DEC_ONE or d0_hi > _DEC_ONE:
        raise ValueError(f"delta0 must be in [-1, 1], got {delta0!r}")

    tol_lo, _ = _to_decimal_interval(tol, ctx_floor, ctx_ceil, widen_float_str=False)
    if tol_lo <= _DEC_ZERO or tol_lo >= _DEC_HALF:
        raise ValueError(f"tol must be strictly in (0, 0.5), got {tol!r}")
    tol_float = float(tol)

    gamma_lo, gamma_hi = _to_decimal_interval(gamma, ctx_floor, ctx_ceil, widen_float_str=True)
    if gamma_lo < _DEC_ZERO or gamma_hi >= _DEC_HALF:
        raise ValueError(f"gamma must be in [0, 0.5), got {gamma!r}")
    berger_boos_restricted = bool(eff_lo is not None or eff_hi is not None)

    es_lo: Decimal | None = None
    es_float: float | None = None
    if early_stop_alpha is not None:
        es_lo, _ = _to_decimal_interval(early_stop_alpha, ctx_floor, ctx_ceil, widen_float_str=False)
        es_float = float(early_stop_alpha)

    # Full feasible domain enclosure covering every d in [d0_lo, d0_hi].
    full_dom_lo = _DEC_ZERO if d0_hi >= _DEC_ZERO else ctx_floor.plus(d0_hi.copy_negate())
    full_dom_hi = ctx_ceil.divide(ctx_ceil.subtract(_DEC_ONE, d0_lo), _DEC_TWO)
    u_min_strict = _DEC_ZERO if d0_lo >= _DEC_ZERO else ctx_ceil.plus(d0_lo.copy_negate())
    u_max_strict = ctx_floor.divide(ctx_floor.subtract(_DEC_ONE, d0_hi), _DEC_TWO)

    if eff_lo is not None:
        elo_l, _ = _to_decimal_interval(eff_lo, ctx_floor, ctx_ceil, widen_float_str=True)
        dom_lo = elo_l if elo_l > full_dom_lo else full_dom_lo
    else:
        dom_lo = full_dom_lo
    if eff_hi is not None:
        _, ehi_h = _to_decimal_interval(eff_hi, ctx_floor, ctx_ceil, widen_float_str=True)
        dom_hi = ehi_h if ehi_h < full_dom_hi else full_dom_hi
    else:
        dom_hi = full_dom_hi
    if dom_hi < dom_lo:
        dom_hi = dom_lo

    def _finalize(
        raw_ub: Decimal,
        raw_lb: Decimal,
        best_u_dec: Decimal,
        partition_ok: bool,
        n_intervals: int,
        n_splits: int,
        n_heap: int,
        converged_raw: bool,
    ) -> dict[str, Any]:
        ub_clamped = _DEC_ONE if raw_ub >= _DEC_ONE else (raw_ub if raw_ub > _DEC_ZERO else _DEC_ZERO)
        lb_clamped = _DEC_ZERO if raw_lb <= _DEC_ZERO else (raw_lb if raw_lb <= ub_clamped else ub_clamped)
        ub_total = _DEC_ONE if ctx_ceil.add(ub_clamped, gamma_hi) >= _DEC_ONE else ctx_ceil.add(ub_clamped, gamma_hi)
        lb_sum = ctx_floor.add(lb_clamped, gamma_lo)
        lb_total = _DEC_ZERO if lb_sum <= _DEC_ZERO else (lb_sum if lb_sum <= ub_total else ub_total)
        gap_dec = ctx_ceil.subtract(ub_total, lb_total)
        if gap_dec < _DEC_ZERO:
            gap_dec = _DEC_ZERO

        p_ub_f = _decimal_to_float_ceil(ub_total)
        p_lb_f = _decimal_to_float_floor(lb_total)
        if p_lb_f > p_ub_f:
            p_lb_f = p_ub_f
        gap_f = float(max(0.0, p_ub_f - p_lb_f))
        outward_ok = bool(
            Decimal.from_float(p_ub_f) >= ub_total and Decimal.from_float(p_lb_f) <= lb_total
        )
        valid_outer = bool(partition_ok and outward_ok)
        certified = bool(converged_raw and valid_outer)
        cert_meta = {
            "method": CERT_OUTWARD_METHOD,
            "decimal_prec": prec,
            "zero_float_log_exp_used": True,
            "partition_covers_domain": bool(partition_ok),
            "n_certified_intervals": int(n_intervals),
            "p_upper_decimal_str": str(ub_total),
            "p_lower_decimal_str": str(lb_total),
            "outward_float_verified": outward_ok,
            "max_gap_decimal_str": str(gap_dec),
            "berger_boos_restricted": berger_boos_restricted,
        }
        if delta0_interval is not None:
            cert_meta["delta_interval_decimal_str"] = [str(d0_lo), str(d0_hi)]
        return {
            "p_value": p_ub_f,
            "p_value_lower_bound": p_lb_f,
            "p_upper_decimal": ub_total,
            "p_lower_decimal": lb_total,
            "nuisance_argmax_theta_p01": float(best_u_dec),
            "certified_global_supremum": certified,
            "valid_outer_upper_bound": valid_outer,
            "certification_gap": gap_f,
            "n_bnb_intervals": int(n_intervals),
            "n_bnb_splits": int(n_splits),
            "n_active_heap_intervals": int(n_heap),
            "bnb_converged": bool(converged_raw and partition_ok),
            "outward_rounding_certificate": cert_meta,
        }

    # Early return if gamma alone already exceeds early_stop_alpha.
    if es_lo is not None and es_float is not None and gamma_lo > es_lo:
        mid_d = ctx_floor.divide(ctx_floor.add(dom_lo, dom_hi), _DEC_TWO)
        return _finalize(_DEC_ONE, _DEC_ZERO, mid_d, True, 1, 0, 0, True)

    b_arr, c_arr, ad_arr, _ = _get_trinomial_lattice(n_int)
    if isinstance(rejection_region, np.ndarray) and rejection_region.dtype == bool:
        if rejection_region.shape != b_arr.shape:
            raise ValueError(
                f"rejection_region mask shape {rejection_region.shape} != lattice shape {b_arr.shape}"
            )
        mask = rejection_region
    else:
        r_set = {(int(bi), int(ci)) for bi, ci in rejection_region}
        for bi, ci in r_set:
            _validate_counts(n_int, bi, ci)
        mask = np.array([(int(bi), int(ci)) in r_set for bi, ci in zip(b_arr, c_arr)], dtype=bool)

    n_true = int(np.count_nonzero(mask))
    total_states = int(b_arr.size)
    if n_true == total_states:
        mid_d = ctx_floor.divide(ctx_floor.add(dom_lo, dom_hi), _DEC_TWO)
        return _finalize(_DEC_ONE, _DEC_ONE, mid_d, True, 1, 0, 0, True)
    if n_true == 0:
        mid_d = ctx_floor.divide(ctx_floor.add(dom_lo, dom_hi), _DEC_TWO)
        return _finalize(_DEC_ZERO, _DEC_ZERO, mid_d, True, 1, 0, 0, True)

    fact = _get_int_factorials(n_int)
    r_mat = np.zeros((n_int + 1, n_int + 1), dtype=np.int8)
    r_mat[b_arr[mask], c_arr[mask]] = 1
    rows, comb_n, mixed_terms = _build_dec_row_spec(n_int, r_mat, fact)
    dec_ints = [Decimal(k) for k in range(n_int + 2)]
    eps_row = (
        ctx_floor.divide(tol_lo, Decimal(50 * (n_int + 1)))
        if mixed_terms > 256
        else _DEC_ZERO
    )

    # Per-call cache deduplicating repeated box/point `_dec_eval_rows` evaluations (bit-exact).
    row_eval_cache: dict[
        tuple[tuple[Decimal, Decimal, Decimal], tuple[Decimal, Decimal, Decimal]],
        tuple[Decimal, Decimal, bool, tuple[list[Decimal], list[Decimal]]],
    ] = {}

    def _eval_box_r(
        pL: tuple[Decimal, Decimal, Decimal],
        pU: tuple[Decimal, Decimal, Decimal],
        pL_pows: tuple[list[Decimal], list[Decimal], list[Decimal]],
        pU_pows: tuple[list[Decimal], list[Decimal], list[Decimal]],
        *,
        need_lb: bool = False,
    ) -> tuple[Decimal, Decimal]:
        """Return `(lb, ub)` on `P_u(R)` over box `(pL, pU)` using exact `Decimal` only (cached)."""
        key = (pL, pU)
        got = row_eval_cache.get(key)
        if got is not None:
            lb_c, ub_c, has_lb_c, p23_c = got
            if (not need_lb) or has_lb_c:
                return (lb_c if need_lb else _DEC_ZERO), ub_c
            lb_v, _, p23_c = _dec_eval_rows(
                n_int, rows, comb_n, dec_ints, pL, pU, pL_pows, pU_pows, ctx_floor, ctx_ceil, eps_row,
                want_ub=False, want_lb=True, p23_cache=p23_c,
            )
            if lb_v > ub_c:
                lb_v = ub_c
            if len(row_eval_cache) < 2048:
                row_eval_cache[key] = (lb_v, ub_c, True, p23_c)
            return lb_v, ub_c

        lb_v, ub_v, p23_c = _dec_eval_rows(
            n_int, rows, comb_n, dec_ints, pL, pU, pL_pows, pU_pows, ctx_floor, ctx_ceil, eps_row,
            want_ub=True, want_lb=need_lb,
        )
        if len(row_eval_cache) < 2048:
            row_eval_cache[key] = (lb_v, ub_v, bool(need_lb), p23_c)
        return (lb_v if need_lb else _DEC_ZERO), ub_v

    # Sliding per-edge power cache shared across Pass 1, midpoint B_1, and P(u).
    edge_pow_cache: dict[Decimal, tuple[tuple[Decimal, Decimal, Decimal], tuple[Decimal, Decimal, Decimal], tuple[list[Decimal], list[Decimal], list[Decimal]], tuple[list[Decimal], list[Decimal], list[Decimal]], bool]] = {}

    def _edge_pows(u: Decimal) -> tuple[tuple[Decimal, Decimal, Decimal], tuple[Decimal, Decimal, Decimal], tuple[list[Decimal], list[Decimal], list[Decimal]], tuple[list[Decimal], list[Decimal], list[Decimal]], bool]:
        got = edge_pow_cache.get(u)
        if got is not None:
            return got
        pLu, pUu, ok_f = _dec_prob_box(u, u, d0_lo, d0_hi, ctx_floor, ctx_ceil)
        with localcontext(ctx_floor):
            pLp = (
                _dec_power_table_in_ctx(pLu[0], n_int),
                _dec_power_table_in_ctx(pLu[1], n_int),
                _dec_power_table_in_ctx(pLu[2], n_int),
            )
        with localcontext(ctx_ceil):
            pUp = (
                _dec_power_table_in_ctx(pUu[0], n_int),
                _dec_power_table_in_ctx(pUu[1], n_int),
                _dec_power_table_in_ctx(pUu[2], n_int),
            )
        res = (pLu, pUu, pLp, pUp, ok_f)
        if len(edge_pow_cache) < 1024:
            edge_pow_cache[u] = res
        return res

    def _eval_pt_bounds(u: Decimal, *, need_lb: bool = True) -> tuple[Decimal, Decimal, bool]:
        pL, pU, pL_pows, pU_pows, ok_feas = _edge_pows(u)
        want_lb = bool(need_lb and ok_feas)
        lb_v, ub_v = _eval_box_r(pL, pU, pL_pows, pU_pows, need_lb=want_lb)
        return (lb_v if want_lb else _DEC_ZERO), ub_v, ok_feas

    # Singleton domain case (e.g., degenerate delta0 or point-collapsed Berger-Boos).
    if dom_hi <= dom_lo:
        lb0, ub0, _ = _eval_pt_bounds(dom_lo)
        gap0 = ctx_ceil.subtract(ub0, lb0)
        return _finalize(ub0, lb0, dom_lo, True, 1, 0, 0, bool(gap0 <= tol_lo))

    # Build contiguous exact Decimal initial edges covering [dom_lo, dom_hi].
    edge_set: set[Decimal] = {dom_lo, dom_hi}
    if dom_lo < u_min_strict < dom_hi:
        edge_set.add(u_min_strict)
    if dom_lo < u_max_strict < dom_hi:
        edge_set.add(u_max_strict)
    float_edge_map: dict[float, Decimal] = {}
    if initial_edges is not None:
        raw_list = list(initial_edges)
        # Snap strictly-interior float edges to short 6-digit exact Decimals when well-spaced,
        # dramatically speeding up exact Decimal power-table multiplications with zero soundness loss.
        min_gap_by_idx: dict[int, float] = {}
        if len(raw_list) >= 2 and all(isinstance(x, float) for x in raw_list):
            for idx in range(len(raw_list)):
                g_l = abs(float(raw_list[idx]) - float(raw_list[idx - 1])) if idx > 0 else 1.0
                g_r = abs(float(raw_list[idx + 1]) - float(raw_list[idx])) if idx + 1 < len(raw_list) else 1.0
                min_gap_by_idx[idx] = min(g_l, g_r)
        for idx, raw_e in enumerate(raw_list):
            if isinstance(raw_e, float) and min_gap_by_idx.get(idx, 0.0) >= 1e-4:
                snapped = Decimal(f"{raw_e:.6f}")
                if dom_lo < snapped < dom_hi:
                    edge_set.add(snapped)
                    float_edge_map[raw_e] = snapped
                    continue
            el, eh = _to_decimal_interval(raw_e, ctx_floor, ctx_ceil, widen_float_str=False)
            for cand in (el, eh):
                if dom_lo <= cand <= dom_hi:
                    edge_set.add(cand)
            if isinstance(raw_e, float) and el == eh and dom_lo <= el <= dom_hi:
                float_edge_map[raw_e] = el
    else:
        n_init_panels = 64
        span = ctx_ceil.subtract(dom_hi, dom_lo)
        n_dec = Decimal(n_init_panels)
        for i in range(1, n_init_panels):
            cand = ctx_floor.add(dom_lo, ctx_floor.divide(ctx_floor.multiply(span, Decimal(i)), n_dec))
            if dom_lo < cand < dom_hi:
                edge_set.add(cand)

    edges = sorted(edge_set)
    n_init_iv = len(edges) - 1
    covered: dict[Decimal, Decimal] = {edges[i]: edges[i + 1] for i in range(n_init_iv)}
    start_edge = edges[0]

    def _is_early_lb_exceeded(lb_cand: Decimal) -> bool:
        if es_lo is None or es_float is None:
            return False
        return ctx_floor.add(lb_cand, gamma_lo) > es_lo

    def _is_early_ub_below(ub_cand: Decimal) -> bool:
        if es_lo is None or es_float is None:
            return False
        tot = _DEC_ONE if ctx_ceil.add(ub_cand, gamma_hi) >= _DEC_ONE else ctx_ceil.add(ub_cand, gamma_hi)
        return _decimal_to_float_ceil(tot) <= es_float

    def _is_gap_closed(ub_cand: Decimal, lb_cand: Decimal) -> bool:
        ub_tot = _DEC_ONE if ctx_ceil.add(ub_cand, gamma_hi) >= _DEC_ONE else ctx_ceil.add(ub_cand, gamma_hi)
        lb_sum = ctx_floor.add(lb_cand, gamma_lo)
        lb_tot = _DEC_ZERO if lb_sum <= _DEC_ZERO else (lb_sum if lb_sum <= ub_tot else ub_tot)
        gap_d = ctx_ceil.subtract(ub_tot, lb_tot)
        if gap_d > tol_lo:
            return False
        return (_decimal_to_float_ceil(ub_tot) - _decimal_to_float_floor(lb_tot)) <= tol_float

    # Affine exact case n = 1: global supremum is attained at an endpoint of [u_min(d), u_max(d)].
    if n_int == 1:
        end_boxes = [(dom_lo, min(dom_hi, u_min_strict) if dom_lo < u_min_strict else dom_lo)]
        hi_left = max(dom_lo, u_max_strict) if u_max_strict < dom_hi else dom_hi
        end_boxes.append((hi_left, dom_hi))
        best_lb = _DEC_ZERO
        best_ub = _DEC_ZERO
        best_u = dom_lo
        for ba, bb in end_boxes:
            pL_b, pU_b, _ = _dec_prob_box(ba, bb, d0_lo, d0_hi, ctx_floor, ctx_ceil)
            pL_bp = (_dec_power_table(pL_b[0], 1, ctx_floor), _dec_power_table(pL_b[1], 1, ctx_floor), _dec_power_table(pL_b[2], 1, ctx_floor))
            pU_bp = (_dec_power_table(pU_b[0], 1, ctx_ceil), _dec_power_table(pU_b[1], 1, ctx_ceil), _dec_power_table(pU_b[2], 1, ctx_ceil))
            _, ub_b = _eval_box_r(pL_b, pU_b, pL_bp, pU_bp, need_lb=False)
            if ub_b > best_ub:
                best_ub = ub_b
        for pt in (max(dom_lo, u_min_strict), min(dom_hi, u_max_strict)):
            if dom_lo <= pt <= dom_hi:
                lb_pt, ub_pt, ok_pt = _eval_pt_bounds(pt)
                if ok_pt and lb_pt > best_lb:
                    best_lb = lb_pt
                    best_u = pt
                if ub_pt > best_ub:
                    best_ub = ub_pt
        cov_ok = _verify_partition_cover(covered, start_edge, dom_lo, dom_hi)
        return _finalize(best_ub, best_lb, best_u, cov_ok, n_init_iv, 0, 0, True)

    best_lb = _DEC_ZERO
    best_ub = _DEC_ZERO
    best_u = dom_lo

    # Always seed feasible domain endpoints first (catches boundary peaks like (64,0,0,-0.05) immediately!)
    seed_pts: list[Decimal] = []
    if hint_argmax is not None:
        hl, hh_ = _to_decimal_interval(hint_argmax, ctx_floor, ctx_ceil, widen_float_str=False)
        for h_pt in (hl, hh_):
            if dom_lo <= h_pt <= dom_hi:
                seed_pts.append(h_pt)
    for ep_pt in (max(dom_lo, u_min_strict), min(dom_hi, u_max_strict)):
        if dom_lo <= ep_pt <= dom_hi:
            seed_pts.append(ep_pt)

    seen_seeds: set[Decimal] = set()
    for s_pt in seed_pts:
        if s_pt in seen_seeds:
            continue
        seen_seeds.add(s_pt)
        lb_h, _, ok_h = _eval_pt_bounds(s_pt, need_lb=True)
        if ok_h and lb_h > best_lb:
            best_lb = lb_h
            best_u = s_pt
            if _is_early_lb_exceeded(best_lb):
                cov_ok = _verify_partition_cover(covered, start_edge, dom_lo, dom_hi)
                return _finalize(_DEC_ONE, best_lb, best_u, cov_ok, n_init_iv, 0, 0, True)

    b1p, b1n, b2p, b2n = _build_dec_boundary_groups(n_int, r_mat, fact)
    n1_dec = Decimal(n_int)
    n2_dec = Decimal(n_int * (n_int - 1))

    pt_cache: dict[Decimal, tuple[Decimal, Decimal, bool, bool]] = {}
    pt_d1_cache: dict[Decimal, tuple[Decimal, Decimal]] = {}

    def _register_pt(u: Decimal, *, skip_lb_if_dominated: bool = True) -> tuple[Decimal, Decimal]:
        nonlocal best_lb, best_ub, best_u
        got = pt_cache.get(u)
        if got is None:
            pL, pU, pL_pows, pU_pows, ok_feas = _edge_pows(u)
            want_lb = (not skip_lb_if_dominated) and ok_feas
            lb_v, ub_v = _eval_box_r(pL, pU, pL_pows, pU_pows, need_lb=want_lb)
            has_lb = bool(want_lb or not ok_feas)
            if skip_lb_if_dominated and ok_feas and ub_v > best_lb:
                lb_v, ub_v = _eval_box_r(pL, pU, pL_pows, pU_pows, need_lb=True)
                has_lb = True
            if len(pt_cache) < 2048:
                pt_cache[u] = (lb_v, ub_v, ok_feas, has_lb)
        else:
            lb_v, ub_v, ok_feas, has_lb = got
            if (not has_lb) and ok_feas and ((not skip_lb_if_dominated) or ub_v > best_lb):
                pL, pU, pL_pows, pU_pows, _ = _edge_pows(u)
                lb_v, ub_v = _eval_box_r(pL, pU, pL_pows, pU_pows, need_lb=True)
                if len(pt_cache) < 2048:
                    pt_cache[u] = (lb_v, ub_v, ok_feas, True)
        if ok_feas and lb_v > best_lb:
            best_lb = lb_v
            best_u = u
        if ub_v > best_ub:
            best_ub = ub_v
        return lb_v, ub_v

    def _pt_d1_bounds(u: Decimal) -> tuple[Decimal, Decimal]:
        """Exact directed-rounded `(d1_lo, d1_hi)` for `P'(u)` at edge `u`, cached across adjacent intervals."""
        got = pt_d1_cache.get(u)
        if got is not None:
            return got
        pLu, pUu, pLp, pUp, _ = _edge_pows(u)
        p1L_p, p2L_p, p3L_p = pLp
        p1U_p, p2U_p, p3U_p = pUp
        p1zL, p2zL, p3zL = (pLu[0] == _DEC_ZERO, pLu[1] == _DEC_ZERO, pLu[2] == _DEC_ZERO)
        p1zU, p2zU, p3zU = (pUu[0] == _DEC_ZERO, pUu[1] == _DEC_ZERO, pUu[2] == _DEC_ZERO)
        with localcontext(ctx_floor):
            sp_L = _dec_eval_grouped_in_ctx(b1p, p1L_p, p2L_p, p3L_p, p1zL, p2zL, p3zL)
            sn_L = _dec_eval_grouped_in_ctx(b1n, p1L_p, p2L_p, p3L_p, p1zL, p2zL, p3zL)
        with localcontext(ctx_ceil):
            sp_U = _dec_eval_grouped_in_ctx(b1p, p1U_p, p2U_p, p3U_p, p1zU, p2zU, p3zU)
            sn_U = _dec_eval_grouped_in_ctx(b1n, p1U_p, p2U_p, p3U_p, p1zU, p2zU, p3zU)
        d1_lo = ctx_floor.multiply(n1_dec, ctx_floor.subtract(sp_L, sn_U))
        d1_hi = ctx_ceil.multiply(n1_dec, ctx_ceil.subtract(sp_U, sn_L))
        res = (d1_lo, d1_hi)
        if len(pt_d1_cache) < 2048:
            pt_d1_cache[u] = res
        return res

    def _interval_box_pows(
        a: Decimal, b: Decimal
    ) -> tuple[
        tuple[Decimal, Decimal, Decimal],
        tuple[Decimal, Decimal, Decimal],
        list[Decimal],
        list[Decimal],
        list[Decimal],
        list[Decimal],
        list[Decimal],
        list[Decimal],
        bool,
    ]:
        pLa, pUa, pLap, pUap, _ = _edge_pows(a)
        pLb, pUb, pLbp, pUbp, _ = _edge_pows(b)
        raw_1l = ctx_floor.add(a, d0_lo)
        raw_3l = ctx_floor.subtract(ctx_floor.subtract(_DEC_ONE, ctx_ceil.multiply(_DEC_TWO, b)), d0_hi)
        ok_feas = (a >= _DEC_ZERO) and (raw_1l >= _DEC_ZERO) and (raw_3l >= _DEC_ZERO)
        pL = (pLa[0], pLa[1], pLb[2])
        pU = (pUb[0], pUb[1], pUa[2])
        return pL, pU, pLap[0], pLap[1], pLbp[2], pUbp[0], pUbp[1], pUap[2], ok_feas

    def _classify_interval(a: Decimal, b: Decimal) -> tuple[int, tuple[Decimal, Decimal, Decimal], tuple[Decimal, Decimal, Decimal], list[Decimal], list[Decimal], list[Decimal], list[Decimal], list[Decimal], list[Decimal], bool, Decimal, Decimal]:
        """Classify `[a, b]` using exact `Decimal` `B_1`: `1=INC`, `-1=DEC`, `0=UNK`, plus `(m1_lo, m1_hi)`."""
        pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, ok_feas = _interval_box_pows(a, b)
        if not ok_feas:
            return 0, pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, False, _DEC_ZERO, _DEC_ZERO
        p1zL, p2zL, p3zL = (pL[0] == _DEC_ZERO, pL[1] == _DEC_ZERO, pL[2] == _DEC_ZERO)
        p1zU, p2zU, p3zU = (pU[0] == _DEC_ZERO, pU[1] == _DEC_ZERO, pU[2] == _DEC_ZERO)
        s1p_U = _dec_eval_grouped(b1p, p1U_p, p2U_p, p3U_p, p1zU, p2zU, p3zU, ctx_ceil)
        s1n_L = _dec_eval_grouped(b1n, p1L_p, p2L_p, p3L_p, p1zL, p2zL, p3zL, ctx_floor)
        m1_hi = ctx_ceil.multiply(n1_dec, ctx_ceil.subtract(s1p_U, s1n_L))
        if m1_hi <= _DEC_ZERO:
            return -1, pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, True, _DEC_ZERO, m1_hi
        s1p_L = _dec_eval_grouped(b1p, p1L_p, p2L_p, p3L_p, p1zL, p2zL, p3zL, ctx_floor)
        s1n_U = _dec_eval_grouped(b1n, p1U_p, p2U_p, p3U_p, p1zU, p2zU, p3zU, ctx_ceil)
        m1_lo = ctx_floor.multiply(n1_dec, ctx_floor.subtract(s1p_L, s1n_U))
        if m1_lo >= _DEC_ZERO:
            return 1, pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, True, m1_lo, m1_hi
        return 0, pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, True, m1_lo, m1_hi

    def _bound_unk_interval(
        a: Decimal,
        b: Decimal,
        pL: tuple[Decimal, Decimal, Decimal],
        pU: tuple[Decimal, Decimal, Decimal],
        p1L_p: list[Decimal],
        p2L_p: list[Decimal],
        p3L_p: list[Decimal],
        p1U_p: list[Decimal],
        p2U_p: list[Decimal],
        p3U_p: list[Decimal],
        ok_feas: bool,
        m1_lo: Decimal | None,
        m1_hi: Decimal | None,
    ) -> Decimal:
        """Compute strictly outward `Decimal` upper bound using shared two-endpoint Taylor (zero midpoint evals)."""
        if not ok_feas:
            _, u0 = _eval_box_r(pL, pU, (p1L_p, p2L_p, p3L_p), (p1U_p, p2U_p, p3U_p), need_lb=False)
            return u0

        _, pa_ub = _register_pt(a, skip_lb_if_dominated=True)
        _, pb_ub = _register_pt(b, skip_lb_if_dominated=True)
        u_best = _DEC_ONE

        # Zero-extra-cost cached-endpoint MVT when `(m1_lo, m1_hi)` were computed in `_classify_interval`.
        if m1_lo is not None and m1_hi is not None:
            w_hi = ctx_ceil.subtract(b, a)
            u_pos = m1_hi if m1_hi > _DEC_ZERO else _DEC_ZERO
            l_pos = m1_lo.copy_negate() if m1_lo < _DEC_ZERO else _DEC_ZERO
            u1_a = ctx_ceil.add(pa_ub, ctx_ceil.multiply(u_pos, w_hi))
            u1_b = ctx_ceil.add(pb_ub, ctx_ceil.multiply(l_pos, w_hi))
            u_ep = u1_a if u1_a <= u1_b else u1_b
            if u_pos > _DEC_ZERO and l_pos > _DEC_ZERO:
                den_lo = ctx_floor.add(u_pos, l_pos)
                if den_lo > _DEC_ZERO:
                    num_hi = ctx_ceil.add(
                        ctx_ceil.add(ctx_ceil.multiply(l_pos, pa_ub), ctx_ceil.multiply(u_pos, pb_ub)),
                        ctx_ceil.multiply(ctx_ceil.multiply(u_pos, l_pos), w_hi),
                    )
                    u_cross = ctx_ceil.divide(num_hi, den_lo)
                    if u_cross < u_ep:
                        u_ep = u_cross
            if u_ep < u_best:
                u_best = u_ep
            if u_best <= best_lb or _is_gap_closed(u_best, best_lb) or _is_early_ub_below(u_best):
                return u_best

        m = ctx_floor.divide(ctx_floor.add(a, b), _DEC_TWO)
        if not (a < m < b):
            _, u0 = _eval_box_r(pL, pU, (p1L_p, p2L_p, p3L_p), (p1U_p, p2U_p, p3U_p), need_lb=False)
            return u_best if u_best < u0 else u0

        # Exact two-endpoint Taylor on [a, m] (from a, t in [0, h_left]) U [m, b] (from b, t in [0, h_right]).
        # Uses ONLY shared grid endpoints `a` and `b` — zero midpoint power tables or midpoint row sums!
        h_left = ctx_ceil.subtract(m, a)
        h_right = ctx_ceil.subtract(b, m)
        _, d1_hi_a = _pt_d1_bounds(a)
        d1_lo_b, _ = _pt_d1_bounds(b)

        p1zL, p2zL, p3zL = (pL[0] == _DEC_ZERO, pL[1] == _DEC_ZERO, pL[2] == _DEC_ZERO)
        p1zU, p2zU, p3zU = (pU[0] == _DEC_ZERO, pU[1] == _DEC_ZERO, pU[2] == _DEC_ZERO)
        s2p_U = _dec_eval_grouped(b2p, p1U_p, p2U_p, p3U_p, p1zU, p2zU, p3zU, ctx_ceil)
        s2n_L = _dec_eval_grouped(b2n, p1L_p, p2L_p, p3L_p, p1zL, p2zL, p3zL, ctx_floor)
        m2_hi = ctx_ceil.multiply(n2_dec, ctx_ceil.subtract(s2p_U, s2n_L))

        u2_left = ctx_ceil.add(pa_ub, _dec_quad_max_0_to_h(d1_hi_a, m2_hi, h_left, ctx_floor, ctx_ceil))
        u2_right = ctx_ceil.add(pb_ub, _dec_quad_max_0_to_h(d1_lo_b.copy_negate(), m2_hi, h_right, ctx_floor, ctx_ceil))
        u2 = u2_left if u2_left >= u2_right else u2_right
        if u2 < u_best:
            u_best = u2

        # Call U_0 lazily only when bound is loose near boundary.
        if u_best >= _DEC_ONE or (
            u_best > best_lb
            and (not _is_early_ub_below(u_best))
            and (pL[0] < Decimal("1e-3") or pL[1] < Decimal("1e-3") or pL[2] < Decimal("1e-3"))
        ):
            _, u0 = _eval_box_r(pL, pU, (p1L_p, p2L_p, p3L_p), (p1U_p, p2U_p, p3U_p), need_lb=False)
            return u_best if u_best < u0 else u0
        return u_best

    # Pass 1: exact O(n) derivative monotonicity classification (skipping B_1 box calls on Stage-A direct-U2 hints).
    labels: list[int] = []
    iv_data: list[tuple[Decimal, Decimal, Any]] = []
    direct_u2_dec: set[tuple[Decimal, Decimal]] = set()
    if hint_direct_u2_intervals:
        for fa, fb in hint_direct_u2_intervals:
            ad = float_edge_map.get(fa)
            bd = float_edge_map.get(fb)
            if ad is None:
                al_d, _ = _to_decimal_interval(fa, ctx_floor, ctx_ceil, widen_float_str=False)
                ad = al_d
            if bd is None:
                bl_d, _ = _to_decimal_interval(fb, ctx_floor, ctx_ceil, widen_float_str=False)
                bd = bl_d
            direct_u2_dec.add((ad, bd))
    for i in range(n_init_iv):
        ea, eb = edges[i], edges[i + 1]
        if es_lo is None and (ea, eb) in direct_u2_dec:
            pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, ok_f = _interval_box_pows(ea, eb)
            cls: Any = (0, pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, ok_f, None, None)
        else:
            cls = _classify_interval(ea, eb)
        labels.append(cls[0])
        iv_data.append((ea, eb, cls))

    # Monotone chain reduction: evaluate O(n^2) P(u) only at local monotone-run peaks.
    peak_pts: set[Decimal] = set()
    if labels[0] == -1:
        peak_pts.add(edges[0])
    if labels[-1] == 1:
        peak_pts.add(edges[-1])
    for i in range(n_init_iv - 1):
        if labels[i] == 1 and labels[i + 1] == -1:
            peak_pts.add(edges[i + 1])

    for pt in sorted(peak_pts):
        _register_pt(pt, skip_lb_if_dominated=True)
        if _is_early_lb_exceeded(best_lb):
            cov_ok = _verify_partition_cover(covered, start_edge, dom_lo, dom_hi)
            return _finalize(_DEC_ONE, best_lb, best_u, cov_ok, n_init_iv, 0, 0, True)

    # Bound every non-monotone (UNK) interval and push active ones onto max-heap (key = ub.copy_negate()).
    heap: list[tuple[Decimal, Decimal, Decimal]] = []
    for i in range(n_init_iv):
        if labels[i] != 0:
            continue
        ea, eb, cls = iv_data[i]
        _, pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, ok_f, m1_lo, m1_hi = cls
        ub_iv = _bound_unk_interval(ea, eb, pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, ok_f, m1_lo, m1_hi)
        if _is_early_lb_exceeded(best_lb):
            cov_ok = _verify_partition_cover(covered, start_edge, dom_lo, dom_hi)
            return _finalize(_DEC_ONE, best_lb, best_u, cov_ok, n_init_iv, 0, 0, True)
        if ub_iv > best_lb:
            heapq.heappush(heap, (ub_iv.copy_negate(), ea, eb))
        elif ub_iv > best_ub:
            best_ub = ub_iv

    # Pass 2: adaptive exact Decimal subdivision on remaining high-UB intervals.
    max_splits = max(0, (max_iv - n_init_iv) // 2)
    splits = 0
    while heap and splits < max_splits:
        top_ub = heap[0][0].copy_negate()
        gub = top_ub if top_ub >= best_ub else best_ub
        if _is_gap_closed(gub, best_lb) or _is_early_ub_below(gub) or _is_early_lb_exceeded(best_lb):
            break
        neg_ub_cur, a, b = heapq.heappop(heap)
        ub_cur = neg_ub_cur.copy_negate()
        m = ctx_floor.divide(ctx_floor.add(a, b), _DEC_TWO)
        if not (a < m < b):
            if ub_cur > best_ub:
                best_ub = ub_cur
            continue
        covered[a] = m
        covered[m] = b
        splits += 1

        for ca, cb in ((a, m), (m, b)):
            cls = _classify_interval(ca, cb)
            lbl, pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, ok_f, m1_lo, m1_hi = cls
            if lbl == -1:
                _, ub_c = _register_pt(ca, skip_lb_if_dominated=True)
                if ub_c > best_ub:
                    best_ub = ub_c
            elif lbl == 1:
                _, ub_c = _register_pt(cb, skip_lb_if_dominated=True)
                if ub_c > best_ub:
                    best_ub = ub_c
            else:
                ub_c = _bound_unk_interval(ca, cb, pL, pU, p1L_p, p2L_p, p3L_p, p1U_p, p2U_p, p3U_p, ok_f, m1_lo, m1_hi)
                if ub_c > best_lb:
                    heapq.heappush(heap, (ub_c.copy_negate(), ca, cb))
                elif ub_c > best_ub:
                    best_ub = ub_c
            if _is_early_lb_exceeded(best_lb):
                n_iv_now = n_init_iv + 2 * splits
                cov_ok = _verify_partition_cover(covered, start_edge, dom_lo, dom_hi)
                return _finalize(_DEC_ONE, best_lb, best_u, cov_ok, n_iv_now, splits, len(heap), True)

    top_rem = heap[0][0].copy_negate() if heap else best_ub
    final_ub = top_rem if top_rem >= best_ub else best_ub
    n_intervals = n_init_iv + 2 * splits
    cov_ok = _verify_partition_cover(covered, start_edge, dom_lo, dom_hi)
    converged = bool(
        _is_gap_closed(final_ub, best_lb)
        or _is_early_ub_below(final_ub)
        or _is_early_lb_exceeded(best_lb)
    )
    return _finalize(final_ub, best_lb, best_u, cov_ok, n_intervals, splits, len(heap), converged)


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
    decimal_prec: int = DEFAULT_CERT_DECIMAL_PREC,
    mask_override: np.ndarray | None = None,
    eff_bounds_override: tuple[float, float] | None = None,
) -> dict[str, Any]:
    """Certified global supremum upper bound for paired binary unconditional p-value.

    Architecture (two-stage, Dot2API #60 Item 4b):
    1. Fast float64 proposer locates the approximate argmax and proposes an adaptive
       initial partition covering `[max(0, -delta0), (1 - delta0)/2]` (or Berger-Boos
       `(1 - gamma)` Clopper-Pearson sub-interval).
    2. Independent directed-rounding `Decimal` verifier
       (`certify_trinomial_supremum_directed_rounding`) checks gap-free coverage and
       encloses every subinterval with ONLY `Decimal(ROUND_FLOOR / ROUND_CEILING)`
       and exact Python `int` multinomial coefficients — ZERO `math.log`, ZERO
       `math.exp`, and ZERO float padding heuristics in the certified upper bound.

    Returns a dictionary whose `p_value` satisfies
    `Decimal.from_float(p_value) >= p_upper_decimal >= sup_{u in interval} P_u(R) + gamma`,
    with `certified_global_supremum=True` strictly when the directed-rounding verifier
    converged over a verified gap-free covering partition.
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

    def _exact_cert_dict(
        ub_dec: Decimal,
        lb_dec: Decimal,
        best_u: float,
        eff_lo_: float,
        eff_hi_: float,
        n_intervals: int,
        n_splits: int,
        n_heap: int,
        converged: bool,
        *,
        partition_ok: bool = True,
        bb_restricted: bool = False,
    ) -> dict[str, Any]:
        ctx_f = Context(prec=int(decimal_prec), rounding=ROUND_FLOOR)
        ctx_c = Context(prec=int(decimal_prec), rounding=ROUND_CEILING)
        g_lo, g_hi = _to_decimal_interval(gamma, ctx_f, ctx_c, widen_float_str=True)
        ub_t = _DEC_ONE if ctx_c.add(ub_dec, g_hi) >= _DEC_ONE else ctx_c.add(ub_dec, g_hi)
        lb_s = ctx_f.add(lb_dec, g_lo)
        lb_t = _DEC_ZERO if lb_s <= _DEC_ZERO else (lb_s if lb_s <= ub_t else ub_t)
        gap_d = ctx_c.subtract(ub_t, lb_t)
        if gap_d < _DEC_ZERO:
            gap_d = _DEC_ZERO
        ub_c = _decimal_to_float_ceil(ub_t)
        lb_c = _decimal_to_float_floor(lb_t)
        if lb_c > ub_c:
            lb_c = ub_c
        gap = float(max(0.0, ub_c - lb_c))
        outward_ok = bool(Decimal.from_float(ub_c) >= ub_t and Decimal.from_float(lb_c) <= lb_t)
        valid_outer = bool(partition_ok and outward_ok)
        cert_meta = {
            "method": CERT_OUTWARD_METHOD,
            "decimal_prec": int(decimal_prec),
            "zero_float_log_exp_used": True,
            "partition_covers_domain": bool(partition_ok),
            "n_certified_intervals": int(n_intervals),
            "p_upper_decimal_str": str(ub_t),
            "p_lower_decimal_str": str(lb_t),
            "outward_float_verified": outward_ok,
            "max_gap_decimal_str": str(gap_d),
            "berger_boos_restricted": bool(bb_restricted),
        }
        return {
            "p_value": ub_c,
            "p_value_lower_bound": lb_c,
            "nuisance_argmax_theta_p01": float(best_u),
            "certified_global_supremum": bool(converged and valid_outer),
            "valid_outer_upper_bound": valid_outer,
            "certification_gap": gap,
            "bound_method": CERTIFIED_BOUND_METHOD,
            "nuisance_interval": [float(eff_lo_), float(eff_hi_)],
            "full_nuisance_interval": [float(lo), float(hi)],
            "n_bnb_intervals": int(n_intervals),
            "n_bnb_splits": int(n_splits),
            "n_active_heap_intervals": int(n_heap),
            "bnb_converged": bool(converged and partition_ok),
            "bnb_tol": tol,
            "outward_rounding_certificate": cert_meta,
        }

    # Degenerate margin endpoints delta0 = +/-1 collapse the trinomial to a point mass.
    if d0 >= 1.0:
        pv = _DEC_ONE if alternative == "greater" else (_DEC_ZERO if n10 < n else _DEC_ONE)
        return _exact_cert_dict(pv, pv, lo, lo, lo, 1, 0, 0, True)
    if d0 <= -1.0:
        pv = _DEC_ONE if alternative == "less" else (_DEC_ZERO if n01 < n else _DEC_ONE)
        return _exact_cert_dict(pv, pv, lo, lo, lo, 1, 0, 0, True)

    # Optional Berger-Boos nuisance restriction (strictly valid via +gamma penalty).
    eff_lo, eff_hi = lo, hi
    bb_restricted = False
    if eff_bounds_override is not None:
        eff_lo = max(lo, float(eff_bounds_override[0]))
        eff_hi = min(hi, float(eff_bounds_override[1]))
        if eff_lo > eff_hi:
            eff_lo, eff_hi = lo, hi
        else:
            bb_restricted = True
    elif gamma > 0.0:
        cp_obs = clopper_pearson_bounds(n01, n, alpha=gamma)
        ci_lo, ci_hi = cp_obs["two_sided_ci"]
        eff_lo = max(lo, float(ci_lo))
        eff_hi = min(hi, float(ci_hi))
        if eff_lo > eff_hi:
            eff_lo, eff_hi = lo, hi
        else:
            bb_restricted = True

    if early_stop_alpha is not None:
        es_raw = float(early_stop_alpha)
        if es_raw < gamma:
            # Even if sup == 0, p_value = gamma > early_stop_alpha.
            return _exact_cert_dict(
                _DEC_ONE, _DEC_ZERO, 0.5 * (eff_lo + eff_hi), eff_lo, eff_hi, 1, 0, 0, True,
                bb_restricted=bb_restricted,
            )
        eff_es: float | None = es_raw - gamma
    else:
        eff_es = None

    b_arr, c_arr, ad_arr, log_mult = _get_trinomial_lattice(n)
    if mask_override is not None:
        if mask_override.shape != b_arr.shape or mask_override.dtype != bool:
            raise ValueError(f"mask_override must be bool array of shape {b_arr.shape}")
        mask = mask_override
    else:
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
        return _exact_cert_dict(
            _DEC_ONE, _DEC_ONE, 0.5 * (eff_lo + eff_hi), eff_lo, eff_hi, 1, 0, 0, True,
            bb_restricted=bb_restricted,
        )
    if not np.any(mask):
        return _exact_cert_dict(
            _DEC_ZERO, _DEC_ZERO, 0.5 * (eff_lo + eff_hi), eff_lo, eff_hi, 1, 0, 0, True,
            bb_restricted=bb_restricted,
        )

    def _run_verifier(
        proposed_edges: Sequence[float] | None,
        hint_u: float | None,
        direct_u2_hints: set[tuple[float, float]] | None = None,
    ) -> dict[str, Any]:
        ver = certify_trinomial_supremum_directed_rounding(
            n,
            d0,
            mask,
            k_obs=(n10, n01),
            eff_lo=eff_lo if bb_restricted else None,
            eff_hi=eff_hi if bb_restricted else None,
            initial_edges=proposed_edges,
            hint_argmax=hint_u,
            hint_direct_u2_intervals=direct_u2_hints,
            tol=tol,
            early_stop_alpha=early_stop_alpha,
            gamma=gamma,
            decimal_prec=decimal_prec,
            max_cert_subdivisions=max_iv,
        )
        return {
            "p_value": float(ver["p_value"]),
            "p_value_lower_bound": float(ver["p_value_lower_bound"]),
            "nuisance_argmax_theta_p01": float(ver["nuisance_argmax_theta_p01"]),
            "certified_global_supremum": bool(ver["certified_global_supremum"]),
            "valid_outer_upper_bound": bool(ver["valid_outer_upper_bound"]),
            "certification_gap": float(ver["certification_gap"]),
            "bound_method": CERTIFIED_BOUND_METHOD,
            "nuisance_interval": [float(eff_lo), float(eff_hi)],
            "full_nuisance_interval": [float(lo), float(hi)],
            "n_bnb_intervals": int(ver["n_bnb_intervals"]),
            "n_bnb_splits": int(ver["n_bnb_splits"]),
            "n_active_heap_intervals": int(ver["n_active_heap_intervals"]),
            "bnb_converged": bool(ver["bnb_converged"]),
            "bnb_tol": tol,
            "outward_rounding_certificate": ver["outward_rounding_certificate"],
        }

    if eff_hi <= eff_lo or n == 1:
        return _run_verifier([eff_lo, eff_hi], eff_lo)

    # --- Stage A: Fast float64 proposer (locates argmax & adaptive initial partition ONLY) ---
    bt = b_arr[mask].astype(np.float64)
    ct = c_arr[mask].astype(np.float64)
    adt = ad_arr[mask].astype(np.float64)
    log_ct = log_mult[mask]

    ep = 1.0 + _FP_REL_SLACK
    em = 1.0 - _FP_REL_SLACK

    b1p, b1n, b2p, b2n = _build_trinomial_derivative_boundaries(n, mask, b_arr, c_arr)
    n1 = float(n)
    n2 = float(n * (n - 1))

    if eff_es is not None:
        n_init = max(16, min(24, int(theta_grid_size) - 1))
    else:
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

    if eff_es is not None and best_p_lb > eff_es:
        return _run_verifier([float(e) for e in edges], best_u)

    def _eval_pt(u: float) -> float:
        p1 = max(0.0, u + d0)
        p2 = max(0.0, u)
        p3 = max(0.0, 1.0 - 2.0 * u - d0)
        return float(min(1.0, max(0.0, _eval_trinomial_factor_sum(p1, p2, p3, bt, ct, adt, log_ct))))

    def _bound_interval(a: float, b_hi: float, pa: float, pb: float, m: float, pm: float) -> tuple[float, bool]:
        """Float64 heuristic bound used solely to propose an initial partition."""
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

        pm_ub = _safe_point_ub(m, pm)
        if m2_hi >= 0.0:
            u2 = pm_ub + hh * max(abs(d1_lo), abs(d1_hi)) + 0.5 * m2_hi * hh * hh
        else:
            ds_lo = max(-hh, min(hh, -d1_lo / m2_hi))
            ds_hi = max(-hh, min(hh, -d1_hi / m2_hi))
            u2 = max(
                pm_ub + d1_lo * ds_lo + 0.5 * m2_hi * ds_lo * ds_lo,
                pm_ub + d1_hi * ds_hi + 0.5 * m2_hi * ds_hi * ds_hi,
            )

        if u2 > 1.0 or pm < 1e-5 or min(pL) < 1e-3:
            u0 = min(1.0, _eval_trinomial_factor_sum(*pU, bt, ct, adt, log_ct) * ep)
            return min(1.0, u0, u2), False
        return min(1.0, u2), False

    proposed_edges: set[float] = {float(e) for e in edges}
    direct_u2_hints: set[tuple[float, float]] = set()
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
        else:
            direct_u2_hints.add((ea, eb))
            if ub_iv > best_p_lb:
                heapq.heappush(heap, (-ub_iv, ea, eb, pa, pb, m, pm))

    # Keep proposer split budget bounded; Stage B subdivides independently if needed.
    max_prop_splits = min(512, max(0, (max_iv - n_init) // 2))
    splits = 0
    while heap and splits < max_prop_splits:
        gub = max(best_p_ub, -heap[0][0])
        if gub - best_p_lb <= tol:
            break
        if eff_es is not None and (best_p_lb > eff_es or gub <= eff_es):
            break
        _, a, b_hi, pa, pb, m, pm = heapq.heappop(heap)
        if b_hi - a <= 1e-14 * max(1.0, abs(a)):
            continue
        direct_u2_hints.discard((a, b_hi))
        proposed_edges.add(m)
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
        else:
            direct_u2_hints.add((a, m))
            if ub1 > best_p_lb:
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
        else:
            direct_u2_hints.add((m, b_hi))
            if ub2 > best_p_lb:
                heapq.heappush(heap, (-ub2, m, b_hi, pm, pb, m2, pm2))

    # --- Stage B: Independent directed-rounding Decimal verifier (ZERO log/exp/float padding) ---
    return _run_verifier(sorted(proposed_edges), best_u, direct_u2_hints=direct_u2_hints)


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
    ci_mode: Literal["full", "one_sided_primary"] = "full",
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

    `ci_mode="one_sided_primary"` computes only the primary bound matching `alternative`
    (e.g. `one_sided_lower` for `alternative="greater"`), avoiding 3 unused CI inversions.
    """
    if ci_mode not in ("full", "one_sided_primary"):
        raise ValueError(f"Unsupported ci_mode={ci_mode!r}; expected 'full' or 'one_sided_primary'")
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
        "ci_mode": ci_mode,
        "berger_boos_gamma": float(berger_boos_gamma),
        "theta_grid_size": int(theta_grid_size),
        "n_roots": n,
        "counts": {"n11": n11, "n10": n10, "n01": n01, "n00": n00, "discordant_m": n10 + n01},
        "delta_hat": float((n10 - n01) / n),
        "p_value": p_val,
        "p_value_lower_bound": float(cert["p_value_lower_bound"]),
        "certified_global_supremum": bool(cert["certified_global_supremum"]),
        "valid_outer_upper_bound": bool(cert["valid_outer_upper_bound"]),
        "certification_gap": float(cert["certification_gap"]),
        "bound_method": str(cert["bound_method"]),
        "outward_rounding_certificate": dict(cert["outward_rounding_certificate"]),
        "nuisance_interval": list(cert["nuisance_interval"]),
        "full_nuisance_interval": list(cert["full_nuisance_interval"]),
        "n_bnb_intervals": int(cert["n_bnb_intervals"]),
        "n_bnb_splits": int(cert["n_bnb_splits"]),
        "n_active_heap_intervals": int(cert["n_active_heap_intervals"]),
        "bnb_converged": bool(cert["bnb_converged"]),
        "bnb_tol": float(cert["bnb_tol"]),
        "nuisance_argmax_theta_p01": float(cert["nuisance_argmax_theta_p01"]),
        "reject_null": bool(p_val < al),
        "reject_point_null": bool(p_val < al),
        "reject_composite_null": None,
        "null_scope": "point_margin_only_compute_ci_false",
        "fixed_margin_point_test": {
            "margin": d0,
            "alpha": al,
            "alternative": alternative,
            "null_hypothesis": f"H0_point: delta == {d0}",
            "p_value": p_val,
            "p_value_lower_bound": float(cert["p_value_lower_bound"]),
            "reject_point_null": bool(p_val < al),
            "certified_global_supremum": bool(cert["certified_global_supremum"]),
        },
        "coverage_safe_hull_ci": None,
        "uncertified_delta_regions": None,
    }

    if compute_ci:
        inv_grid = max(65, min(int(theta_grid_size), 101))
        hint_d_gt = d0 if alternative == "greater" else None
        hint_p_gt = p_val if alternative == "greater" else None
        hint_d_lt = d0 if alternative == "less" else None
        hint_p_lt = p_val if alternative == "less" else None

        c_lb_1s: dict[str, Any] | None = None
        c_ub_1s: dict[str, Any] | None = None
        c_lb_2s: dict[str, Any] | None = None
        c_ub_2s: dict[str, Any] | None = None

        if ci_mode == "full":
            c_lb_1s = _invert_exact_uncond_hull_certified(
                n, n10, n01, al, side="lower", theta_grid_size=inv_grid,
                berger_boos_gamma=berger_boos_gamma, tol=ci_tol, bnb_tol=bnb_tol,
                max_bnb_intervals=max_bnb_intervals, hint_margin=hint_d_gt, hint_p_val=hint_p_gt,
            )
            c_ub_1s = _invert_exact_uncond_hull_certified(
                n, n10, n01, al, side="upper", theta_grid_size=inv_grid,
                berger_boos_gamma=berger_boos_gamma, tol=ci_tol, bnb_tol=bnb_tol,
                max_bnb_intervals=max_bnb_intervals, hint_margin=hint_d_lt, hint_p_val=hint_p_lt,
            )
            c_lb_2s = _invert_exact_uncond_hull_certified(
                n, n10, n01, 0.5 * al, side="lower", theta_grid_size=inv_grid,
                berger_boos_gamma=berger_boos_gamma, tol=ci_tol, bnb_tol=bnb_tol,
                max_bnb_intervals=max_bnb_intervals,
            )
            c_ub_2s = _invert_exact_uncond_hull_certified(
                n, n10, n01, 0.5 * al, side="upper", theta_grid_size=inv_grid,
                berger_boos_gamma=berger_boos_gamma, tol=ci_tol, bnb_tol=bnb_tol,
                max_bnb_intervals=max_bnb_intervals,
            )
            out["one_sided_lower"] = float(c_lb_1s["bound"])
            out["one_sided_upper"] = float(c_ub_1s["bound"])
            out["two_sided_ci"] = [float(c_lb_2s["bound"]), float(c_ub_2s["bound"])]
        elif alternative == "greater":
            c_lb_1s = _invert_exact_uncond_hull_certified(
                n, n10, n01, al, side="lower", theta_grid_size=inv_grid,
                berger_boos_gamma=berger_boos_gamma, tol=ci_tol, bnb_tol=bnb_tol,
                max_bnb_intervals=max_bnb_intervals, hint_margin=hint_d_gt, hint_p_val=hint_p_gt,
            )
            out["one_sided_lower"] = float(c_lb_1s["bound"])
            out["one_sided_upper"] = None
            out["two_sided_ci"] = None
        elif alternative == "less":
            c_ub_1s = _invert_exact_uncond_hull_certified(
                n, n10, n01, al, side="upper", theta_grid_size=inv_grid,
                berger_boos_gamma=berger_boos_gamma, tol=ci_tol, bnb_tol=bnb_tol,
                max_bnb_intervals=max_bnb_intervals, hint_margin=hint_d_lt, hint_p_val=hint_p_lt,
            )
            out["one_sided_lower"] = None
            out["one_sided_upper"] = float(c_ub_1s["bound"])
            out["two_sided_ci"] = None
        else:
            c_lb_2s = _invert_exact_uncond_hull_certified(
                n, n10, n01, 0.5 * al, side="lower", theta_grid_size=inv_grid,
                berger_boos_gamma=berger_boos_gamma, tol=ci_tol, bnb_tol=bnb_tol,
                max_bnb_intervals=max_bnb_intervals,
            )
            c_ub_2s = _invert_exact_uncond_hull_certified(
                n, n10, n01, 0.5 * al, side="upper", theta_grid_size=inv_grid,
                berger_boos_gamma=berger_boos_gamma, tol=ci_tol, bnb_tol=bnb_tol,
                max_bnb_intervals=max_bnb_intervals,
            )
            out["one_sided_lower"] = None
            out["one_sided_upper"] = None
            out["two_sided_ci"] = [float(c_lb_2s["bound"]), float(c_ub_2s["bound"])]

        comp_rej: bool | None = None
        discrepancy = False
        if alternative == "greater" and c_lb_1s is not None:
            comp_rej = bool(float(c_lb_1s["bound"]) > d0)
            discrepancy = bool((p_val < al) != comp_rej)
            out["reject_composite_null"] = comp_rej
            out["reject_null"] = comp_rej
            out["null_scope"] = "composite_margin_interval_certified"
        elif alternative == "less" and c_ub_1s is not None:
            comp_rej = bool(float(c_ub_1s["bound"]) < d0)
            discrepancy = bool((p_val < al) != comp_rej)
            out["reject_composite_null"] = comp_rej
            out["reject_null"] = comp_rej
            out["null_scope"] = "composite_margin_interval_certified"
        else:
            out["null_scope"] = "two_sided_point_margin_and_hull_ci"

        def _strip_unc(rec: dict[str, Any] | None) -> list[list[float]] | None:
            return None if rec is None else [list(iv) for iv in rec["uncertified_regions"]]

        def _summary_rec(rec: dict[str, Any] | None) -> dict[str, Any] | None:
            if rec is None:
                return None
            return {
                "bound": float(rec["bound"]),
                "extreme_accepted_point": rec["extreme_accepted_point"],
                "certified_outer_exclusion_domain": list(rec["certified_outer_exclusion_domain"]),
                "certified_full_outer_exclusion": bool(rec["certified_full_outer_exclusion"]),
                "n_delta_boxes_checked": int(rec["n_delta_boxes_checked"]),
                "n_certified_rejected_intervals": int(rec["n_certified_rejected_intervals"]),
                "total_uncertified_width": float(rec["total_uncertified_width"]),
            }

        unc_all = [
            iv
            for rec in (c_lb_1s, c_ub_1s, c_lb_2s, c_ub_2s)
            if rec is not None
            for iv in rec["uncertified_regions"]
        ]
        out["coverage_safe_hull_ci"] = {
            "method": "interval_certified_delta_outer_hull_bnb",
            "one_sided_lower_hull": out["one_sided_lower"],
            "one_sided_upper_hull": out["one_sided_upper"],
            "two_sided_ci_hull": out["two_sided_ci"],
            "composite_null_rejected_by_hull": comp_rej,
            "point_vs_hull_discrepancy_detected": discrepancy,
            "details": {
                "one_sided_lower": _summary_rec(c_lb_1s),
                "one_sided_upper": _summary_rec(c_ub_1s),
                "two_sided_lower": _summary_rec(c_lb_2s),
                "two_sided_upper": _summary_rec(c_ub_2s),
            },
        }
        out["uncertified_delta_regions"] = {
            "one_sided_lower": _strip_unc(c_lb_1s),
            "one_sided_upper": _strip_unc(c_ub_1s),
            "two_sided_lower": _strip_unc(c_lb_2s),
            "two_sided_upper": _strip_unc(c_ub_2s),
            "total_uncertified_width": float(sum(max(0.0, float(iv[1]) - float(iv[0])) for iv in unc_all)),
        }

    return out


def _tango_score_bound_counts(
    n: int,
    n10: int,
    n01: int,
    target_alpha: float,
    *,
    side: Literal["lower", "upper"],
) -> float:
    """Fast (~0.05 ms) asymptotic Tango score CI endpoint used solely to center exact BnB bracketing."""
    z_crit = float(scipy_norm.isf(target_alpha))
    d_hat = (n10 - n01) / float(n)
    if side == "lower":
        lo, hi = -1.0, min(1.0, d_hat)
        if tango_score_statistic_counts(n, n10, n01, hi) >= z_crit:
            return float(hi)
        if tango_score_statistic_counts(n, n10, n01, lo) < z_crit:
            return float(lo)
        for _ in range(32):
            mid = 0.5 * (lo + hi)
            if tango_score_statistic_counts(n, n10, n01, mid) >= z_crit:
                lo = mid
            else:
                hi = mid
        return float(0.5 * (lo + hi))
    lo, hi = max(-1.0, d_hat), 1.0
    if tango_score_statistic_counts(n, n10, n01, lo) <= -z_crit:
        return float(lo)
    if tango_score_statistic_counts(n, n10, n01, hi) > -z_crit:
        return float(hi)
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        if tango_score_statistic_counts(n, n10, n01, mid) <= -z_crit:
            hi = mid
        else:
            lo = mid
    return float(0.5 * (lo + hi))


def _fast_uncond_sup_proposer(
    n: int,
    n10: int,
    n01: int,
    d0: float,
    *,
    alternative: Literal["greater", "less"],
    berger_boos_gamma: float,
) -> float:
    """Fast (~3 ms) untrusted float64 supremum proposer used ONLY to narrow the initial CI bracket.

    NEVER trusted for the returned bound: every CI bound is independently certified at both bracket
    endpoints `[a, b]` (`b - a <= tol`) by exact directed-rounding `Decimal(prec=50)` BnB.
    """
    if d0 >= 1.0:
        return 1.0 if alternative == "greater" else (0.0 if n10 < n else 1.0)
    if d0 <= -1.0:
        return 1.0 if alternative == "less" else (0.0 if n01 < n else 1.0)
    lo = max(0.0, -d0)
    hi = 0.5 * (1.0 - d0)
    eff_lo, eff_hi = lo, hi
    gamma = float(berger_boos_gamma)
    if gamma > 0.0:
        cp_obs = clopper_pearson_bounds(n01, n, alpha=gamma)
        c_lo, c_hi = cp_obs["two_sided_ci"]
        eff_lo = max(lo, float(c_lo))
        eff_hi = min(hi, float(c_hi))
        if eff_lo > eff_hi:
            eff_lo, eff_hi = lo, hi
    b_arr, c_arr, ad_arr, log_mult = _get_trinomial_lattice(n)
    z_grid = _tango_score_statistic_grid(n, b_arr, c_arr, d0)
    z_obs = tango_score_statistic_counts(n, n10, n01, d0)
    if alternative == "greater":
        if math.isinf(z_obs):
            mask = z_grid == z_obs if z_obs > 0 else np.ones_like(z_grid, dtype=bool)
        else:
            mask = z_grid >= (z_obs - 1e-12 * max(1.0, abs(z_obs)))
    else:
        if math.isinf(z_obs):
            mask = z_grid == z_obs if z_obs < 0 else np.ones_like(z_grid, dtype=bool)
        else:
            mask = z_grid <= (z_obs + 1e-12 * max(1.0, abs(z_obs)))
    if np.all(mask):
        return 1.0
    if not np.any(mask):
        return min(1.0, gamma)
    us = np.linspace(eff_lo, eff_hi, 129, dtype=np.float64)
    ps = _eval_trinomial_factor_batch(
        us, d0, b_arr[mask].astype(np.float64), c_arr[mask].astype(np.float64), ad_arr[mask].astype(np.float64), log_mult[mask]
    )
    return float(min(1.0, float(np.max(ps)) + gamma))


def _propose_exact_ci_root_float64(
    n: int,
    n10: int,
    n01: int,
    target_alpha: float,
    *,
    side: Literal["lower", "upper"],
    lo: float,
    hi: float,
    d_anchor: float,
    berger_boos_gamma: float,
    tol: float,
) -> float:
    """Fast (~30 ms) untrusted float64 proposer locating approximate CI crossing to `tol / 4`."""
    alt: Literal["greater", "less"] = "greater" if side == "lower" else "less"
    d_cur = max(lo, min(hi, d_anchor))

    def _fast_accept(d: float) -> bool:
        return _fast_uncond_sup_proposer(
            n, n10, n01, d, alternative=alt, berger_boos_gamma=berger_boos_gamma
        ) < target_alpha

    if side == "lower":
        if _fast_accept(d_cur):
            a, b = d_cur, hi
            step = max(0.005, 2.0 * tol)
            while a < hi:
                cand = min(hi, a + step)
                if not _fast_accept(cand):
                    b = cand
                    break
                a = cand
                step *= 2.0
            else:
                return float(hi)
        else:
            b, a = d_cur, lo
            step = max(0.005, 2.0 * tol)
            while b > lo:
                cand = max(lo, b - step)
                if _fast_accept(cand):
                    a = cand
                    break
                b = cand
                step *= 2.0
            else:
                return float(lo)
        target_w = max(1e-6, 0.25 * tol)
        for _ in range(24):
            if b - a <= target_w:
                break
            mid = 0.5 * (a + b)
            if _fast_accept(mid):
                a = mid
            else:
                b = mid
        return float(0.5 * (a + b))

    # side == "upper"
    if _fast_accept(d_cur):
        b, a = d_cur, lo
        step = max(0.005, 2.0 * tol)
        while b > lo:
            cand = max(lo, b - step)
            if not _fast_accept(cand):
                a = cand
                break
            b = cand
            step *= 2.0
        else:
            return float(lo)
    else:
        a, b = d_cur, hi
        step = max(0.005, 2.0 * tol)
        while a < hi:
            cand = min(hi, a + step)
            if _fast_accept(cand):
                b = cand
                break
            a = cand
            step *= 2.0
        else:
            return float(hi)
    target_w = max(1e-6, 0.25 * tol)
    for _ in range(24):
        if b - a <= target_w:
            break
        mid = 0.5 * (a + b)
        if _fast_accept(mid):
            b = mid
        else:
            a = mid
    return float(0.5 * (a + b))


def _tango_scaled_interval_nonneg(
    n: int, b: np.ndarray, c: np.ndarray, d_lo: float, d_hi: float
) -> tuple[np.ndarray, np.ndarray]:
    """Outward interval `[Zt_L, Zt_U]` for `sqrt(1 - d) * Z_T(b, c; d)` over `0 <= d_lo <= d_hi <= 1`.

    Factoring out `sqrt(1 - d)` preserves exact pairwise ordering across all `(b, c)` for every
    `d in [0, 1)` while eliminating the `d -> 1` variance singularity.
    """
    dL = max(0.0, float(d_lo))
    dU = min(1.0, float(d_hi))
    nf = float(n)
    bf = b.astype(np.float64)
    cf = c.astype(np.float64)
    ad = nf - bf - cf

    qt_L = np.zeros_like(bf)
    qt_U = np.full_like(bf, 0.5)

    coeff_b = 2.0 * nf - bf + cf
    B_L = coeff_b * dL - (bf + cf) - 1e-11 * nf
    B_U = coeff_b * dU - (bf + cf) + 1e-11 * nf

    if dU < 0.999999:
        A = 2.0 * nf
        g_vals = [dL * (1.0 - dL), dU * (1.0 - dU)]
        if dL <= 0.5 <= dU:
            g_vals.append(0.25)
        g_L = max(0.0, min(g_vals) - 1e-13)
        g_U = max(g_vals) + 1e-13
        C_L = -cf * g_U
        C_U = -cf * g_L
        B2_U = np.maximum(B_L * B_L, B_U * B_U)
        B2_L = np.where((B_L <= 0.0) & (B_U >= 0.0), 0.0, np.minimum(B_L * B_L, B_U * B_U))
        disc_L = np.maximum(0.0, B2_L - 4.0 * A * C_U)
        disc_U = np.maximum(0.0, B2_U - 4.0 * A * C_L)
        r_L = (-B_U + np.sqrt(disc_L)) / (2.0 * A)
        r_U = (-B_L + np.sqrt(disc_U)) / (2.0 * A)
        hi_min = 0.5 * (1.0 - dU)
        hi_max = 0.5 * (1.0 - dL)
        q_L = np.maximum(0.0, np.minimum(hi_min, r_L))
        q_U = np.maximum(0.0, np.minimum(hi_max, r_U))
        qt_L = np.maximum(0.0, np.minimum(0.5, q_L / (1.0 - dL)))
        qt_U = np.maximum(0.0, np.minimum(0.5, q_U / (1.0 - dU)))
    else:
        pos_b = B_L > 1e-9
        if np.any(pos_b):
            cd_L = cf[pos_b] * dL
            cd_U = cf[pos_b] * dU
            den_L = B_L[pos_b] + np.sqrt(B_L[pos_b] ** 2 + 8.0 * nf * (1.0 - dU) * cd_L)
            den_U = B_U[pos_b] + np.sqrt(B_U[pos_b] ** 2 + 8.0 * nf * (1.0 - dL) * cd_U)
            qt_L[pos_b] = np.clip(2.0 * cd_L / np.maximum(1e-30, den_U), 0.0, 0.5)
            qt_U[pos_b] = np.clip(2.0 * cd_U / np.maximum(1e-30, den_L), 0.0, 0.5)

    mask_bc0 = (b == 0) & (c == 0)
    if np.any(mask_bc0):
        qt_L[mask_bc0] = 0.0
        qt_U[mask_bc0] = 0.0
    mask_ad0 = ad <= 0.0
    if np.any(mask_ad0):
        qt_L[mask_ad0] = 0.5
        qt_U[mask_ad0] = 0.5
    mask_c0 = (c == 0) & (~mask_bc0) & (~mask_ad0)
    if np.any(mask_c0) and dU < 0.999999:
        bc0 = bf[mask_c0]
        rc_L = np.maximum(0.0, np.minimum(0.5 * (1.0 - dU), (bc0 - (2.0 * nf - bc0) * dU) / (2.0 * nf)))
        rc_U = np.maximum(0.0, np.minimum(0.5 * (1.0 - dL), (bc0 - (2.0 * nf - bc0) * dL) / (2.0 * nf)))
        qt_L[mask_c0] = np.clip(rc_L / (1.0 - dL), 0.0, 0.5)
        qt_U[mask_c0] = np.clip(rc_U / (1.0 - dU), 0.0, 0.5)

    vt_L = np.maximum(0.0, 2.0 * qt_L + dL - 1e-11)
    vt_U = 2.0 * qt_U + dU + 1e-11
    s_L = np.sqrt(vt_L / nf)
    s_U = np.sqrt(vt_U / nf)

    d_hat = (bf - cf) / nf
    num_L = d_hat - dU - 1e-12
    num_U = d_hat - dL + 1e-12

    z_U = np.empty_like(d_hat)
    z_L = np.empty_like(d_hat)

    pos_u = num_U > 0.0
    z_U[pos_u] = np.where(s_L[pos_u] > 0.0, num_U[pos_u] / np.where(s_L[pos_u] > 0.0, s_L[pos_u], 1.0), np.inf)
    neg_u = ~pos_u
    z_U[neg_u] = np.where(
        s_U[neg_u] > 0.0,
        num_U[neg_u] / np.where(s_U[neg_u] > 0.0, s_U[neg_u], 1.0),
        np.where(np.abs(num_U[neg_u]) <= 1e-10, 0.0, -np.inf),
    )

    neg_l = num_L < 0.0
    z_L[neg_l] = np.where(s_L[neg_l] > 0.0, num_L[neg_l] / np.where(s_L[neg_l] > 0.0, s_L[neg_l], 1.0), -np.inf)
    pos_l = ~neg_l
    z_L[pos_l] = np.where(
        s_U[pos_l] > 0.0,
        num_L[pos_l] / np.where(s_U[pos_l] > 0.0, s_U[pos_l], 1.0),
        np.where(np.abs(num_L[pos_l]) <= 1e-10, 0.0, np.inf),
    )

    fin_u = np.isfinite(z_U)
    z_U[fin_u] = z_U[fin_u] + 1e-10 * np.maximum(1.0, np.abs(z_U[fin_u]))
    fin_l = np.isfinite(z_L)
    z_L[fin_l] = z_L[fin_l] - 1e-10 * np.maximum(1.0, np.abs(z_L[fin_l]))

    # Exact zero-variance corner fix for (b=0, c=0) on d in [dL, dU] subseteq [0, 1]:
    # d_hat = 0, q01 = 0, vt = d => Z_tilde(0, 0; d) = -d / sqrt(d / n) = -sqrt(n * d),
    # analytically cancelling sqrt(d) so d -> 0+ yields exact [-sqrt(n*dU), -sqrt(n*dL)] (never +/-inf!).
    if np.any(mask_bc0):
        z_L[mask_bc0] = -math.sqrt(nf * dU) - 1e-10
        z_U[mask_bc0] = -math.sqrt(nf * dL) + 1e-10
    return z_L, z_U


def _superset_rejection_mask_for_delta_interval(
    n: int,
    n10: int,
    n01: int,
    d_lo: float,
    d_hi: float,
    *,
    side: Literal["lower", "upper"],
) -> np.ndarray:
    """Rigorous superset mask `M_sup([d_lo, d_hi]) >= union_{d in [d_lo, d_hi]} R(d)`."""
    b_arr, c_arr, _, _ = _get_trinomial_lattice(n)
    obs_idx = int(np.flatnonzero((b_arr == n10) & (c_arr == n01))[0])
    if d_lo >= 0.0:
        z_L, z_U = _tango_scaled_interval_nonneg(n, b_arr, c_arr, d_lo, d_hi)
    elif d_hi <= 0.0:
        # Exact symmetry: Z_T(b, c; d) = -Z_T(c, b; -d).
        z_L_sw, z_U_sw = _tango_scaled_interval_nonneg(n, c_arr, b_arr, -d_hi, -d_lo)
        z_L, z_U = -z_U_sw, -z_L_sw
    else:
        return (
            _superset_rejection_mask_for_delta_interval(n, n10, n01, d_lo, 0.0, side=side)
            | _superset_rejection_mask_for_delta_interval(n, n10, n01, 0.0, d_hi, side=side)
        )

    if side == "lower":
        # alternative="greater": Z(b, c; d) >= Z_obs(d) => Z_U >= Z_obs_L
        if d_lo <= -1.0 and n01 == n:
            return np.ones_like(z_U, dtype=bool)
        zo_L = float(z_L[obs_idx])
        if math.isinf(zo_L) and zo_L < 0:
            return np.ones_like(z_U, dtype=bool)
        return z_U >= zo_L

    # side == "upper" (alternative="less"): Z(b, c; d) <= Z_obs(d) => Z_L <= Z_obs_U
    if d_hi >= 1.0 and n10 == n:
        return np.ones_like(z_L, dtype=bool)
    zo_U = float(z_U[obs_idx])
    if math.isinf(zo_U) and zo_U > 0:
        return np.ones_like(z_L, dtype=bool)
    return z_L <= zo_U


def _monotone_closure_mask(n: int, mask: np.ndarray, *, side: Literal["lower", "upper"]) -> np.ndarray:
    """Close rejection mask under `(B up, C down)` for `lower` or `(B down, C up)` for `upper`."""
    b_arr, c_arr, _, _ = _get_trinomial_lattice(n)
    mat = np.zeros((n + 1, n + 1), dtype=bool)
    mat[b_arr[mask], c_arr[mask]] = True
    if side == "lower":
        # (b, c) in M => (b', c') in M for all b' >= b, c' <= c, b' + c' <= n
        mat = np.logical_or.accumulate(mat, axis=0)
        mat = np.logical_or.accumulate(mat[:, ::-1], axis=1)[:, ::-1]
    else:
        # (b, c) in M => (b', c') in M for all b' <= b, c' >= c, b' + c' <= n
        mat = np.logical_or.accumulate(mat[::-1, :], axis=0)[::-1, :]
        mat = np.logical_or.accumulate(mat, axis=1)
    return mat[b_arr, c_arr]


def _certify_delta_interval_all_rejected(
    n: int,
    n10: int,
    n01: int,
    d_lo: float,
    d_hi: float,
    target_alpha: float,
    *,
    side: Literal["lower", "upper"],
    berger_boos_gamma: float,
    bnb_tol: float,
    max_bnb_intervals: int,
    decimal_prec: int = DEFAULT_CERT_DECIMAL_PREC,
) -> tuple[bool, float, bool]:
    """Certify via Strassen coupling + directed-rounding Decimal whether `sup_{d in [d_lo, d_hi]} p(d) < target_alpha`.

    Proof (side == "lower", alternative == "greater"):
      1. `mask_sup >= union_{d in [dL, dU]} R(d)` via outward scaled-Tango interval arithmetic.
      2. `mask_mono` closes `mask_sup` upward in `B` and downward in `C`.
      3. For ANY `(d, u)` with `d in [dL, dU]` and `u in Theta(d)`, setting `u' = min(u, (1 - dU)/2)`
         yields a feasible point `(dU, u')` with `p01' = u' <= u = p01` and `p10' >= p10`, so exact
         inverse-CDF multinomial coupling gives `B' >= B` and `C' <= C` pointwise.
      4. Hence `sup_{d in [dL, dU]} sup_{u in Theta(d)} P_{d,u}(R(d)) <= sup_{u' in Theta(dU)} P_{dU,u'}(mask_mono)`,
         certified at the SINGLE endpoint `dU` with ZERO `(1 + (dU - dL))^n` box inflation!
    Symmetric mirror at `dL` holds for `side == "upper"` under `(B down, C up)` closure.
    """
    dL = max(-1.0, float(d_lo))
    dU = min(1.0, float(d_hi))
    if dL > dU:
        return True, 0.0, True

    # Handle degenerate boundary point masses safely:
    if side == "lower" and dU >= 1.0:
        return False, 1.0, True
    if side == "upper" and dL <= -1.0:
        return False, 1.0, True
    if side == "lower" and dL <= -1.0 and n01 == n:
        return False, 1.0, True
    if side == "upper" and dU >= 1.0 and n10 == n:
        return False, 1.0, True

    gamma = float(berger_boos_gamma)
    if target_alpha <= gamma:
        return False, 1.0, True

    mask_sup = _superset_rejection_mask_for_delta_interval(n, n10, n01, dL, dU, side=side)
    mask_mono = _monotone_closure_mask(n, mask_sup, side=side)
    if np.all(mask_mono):
        return False, 1.0, True
    if not np.any(mask_mono):
        return bool(gamma < target_alpha), gamma, True

    d_eval = dU if side == "lower" else dL
    full_lo = max(0.0, -d_eval)
    full_hi = 0.5 * (1.0 - d_eval)
    # Dot #69 Section 3 mathematical soundness rule:
    # Under the Strassen coupling D' >= D (replacing D by +1 with prob t=(dU-d)/(1-d)),
    # p01' = (1-t)*p01 can move below a Berger-Boos lower edge ci_lo. Therefore, interval
    # certification ALWAYS optimizes over the FULL feasible nuisance domain Theta(d_eval)
    # (adding the conservative +gamma penalty when gamma > 0), guaranteeing 100% soundness!
    dom_lo_f = full_lo
    dom_hi_f = full_hi

    # Fast (~0.5 ms) float64 pre-screen: if ANY point u in [dom_lo_f, dom_hi_f] already achieves
    # P_{d_eval, u}(mask_mono) + gamma >= target_alpha - 1e-5, exact Decimal cannot certify < alpha.
    # Pre-screening can ONLY return False (triggering subdivision), NEVER falsely certify rejection!
    b_arr, c_arr, ad_arr, log_mult = _get_trinomial_lattice(n)
    bt = b_arr[mask_mono].astype(np.float64)
    ct = c_arr[mask_mono].astype(np.float64)
    adt = ad_arr[mask_mono].astype(np.float64)
    log_ct = log_mult[mask_mono]
    u_probe = (
        np.linspace(dom_lo_f, dom_hi_f, 17, dtype=np.float64)
        if dom_hi_f > dom_lo_f
        else np.array([dom_lo_f], dtype=np.float64)
    )
    p_probe = _eval_trinomial_factor_batch(u_probe, d_eval, bt, ct, adt, log_ct)
    best_i = int(np.argmax(p_probe))
    p_est = float(p_probe[best_i]) + gamma
    if p_est >= float(target_alpha) - 1e-5:
        return False, min(1.0, p_est), True

    # Reuse Stage-A adaptive float64 proposer + Stage-B exact directed-rounding Decimal verifier
    # strictly over the FULL feasible nuisance domain Theta(d_eval) (+ gamma penalty if gamma > 0).
    # Using `decimal_prec=28` hits libmpdec's native C fast-path while preserving exact
    # ROUND_FLOOR / ROUND_CEILING outward soundness to 28 decimal digits (~1e-28).
    es_strict = math.nextafter(float(target_alpha), -math.inf)
    ver = exact_unconditional_p_value_certified(
        n,
        n10,
        n01,
        d_eval,
        alternative=("greater" if side == "lower" else "less"),
        theta_grid_size=65,
        berger_boos_gamma=gamma,
        bnb_tol=max(float(bnb_tol), 1e-4),
        max_bnb_intervals=max_bnb_intervals,
        early_stop_alpha=es_strict,
        decimal_prec=min(int(decimal_prec), 28),
        mask_override=mask_mono,
        eff_bounds_override=(full_lo, full_hi),
    )
    p_ub = float(ver["p_value"])
    valid_outer = bool(ver["valid_outer_upper_bound"])
    certified_rej = bool(valid_outer and p_ub < target_alpha)
    return certified_rej, p_ub, valid_outer


def _prescreen_delta_interval_float64(
    n: int,
    n10: int,
    n01: int,
    d_lo: float,
    d_hi: float,
    target_alpha: float,
    *,
    side: Literal["lower", "upper"],
    berger_boos_gamma: float,
    margin_pad: float = 5e-4,
) -> bool:
    """Fast (~0.5 ms) untrusted float64 pre-screen to size maximal certifiable delta boxes.

    NEVER trusted for exclusion: every proposed box is independently certified by exact
    directed-rounding Decimal (`_certify_delta_interval_all_rejected`).
    """
    dL = max(-1.0, float(d_lo))
    dU = min(1.0, float(d_hi))
    if dL >= dU:
        return True
    if side == "lower" and (dU >= 1.0 or (dL <= -1.0 and n01 == n)):
        return False
    if side == "upper" and (dL <= -1.0 or (dU >= 1.0 and n10 == n)):
        return False
    gamma = float(berger_boos_gamma)
    if target_alpha <= gamma + margin_pad:
        return False
    mask_sup = _superset_rejection_mask_for_delta_interval(n, n10, n01, dL, dU, side=side)
    mask_mono = _monotone_closure_mask(n, mask_sup, side=side)
    if np.all(mask_mono):
        return False
    if not np.any(mask_mono):
        return True
    d_eval = dU if side == "lower" else dL
    full_lo = max(0.0, -d_eval)
    full_hi = 0.5 * (1.0 - d_eval)
    b_arr, c_arr, ad_arr, log_mult = _get_trinomial_lattice(n)
    bt = b_arr[mask_mono].astype(np.float64)
    ct = c_arr[mask_mono].astype(np.float64)
    adt = ad_arr[mask_mono].astype(np.float64)
    log_ct = log_mult[mask_mono]
    u_probe = (
        np.linspace(full_lo, full_hi, 17, dtype=np.float64)
        if full_hi > full_lo
        else np.array([full_lo], dtype=np.float64)
    )
    p_probe = _eval_trinomial_factor_batch(u_probe, d_eval, bt, ct, adt, log_ct)
    return bool(float(np.max(p_probe)) + gamma < float(target_alpha) - margin_pad)


def _propose_greedy_delta_partition(
    n: int,
    n10: int,
    n01: int,
    dom_lo: float,
    dom_hi: float,
    target_alpha: float,
    *,
    side: Literal["lower", "upper"],
    berger_boos_gamma: float,
    tol_f: float,
) -> list[tuple[float, float]]:
    """Build a gap-free greedy partition of `[dom_lo, dom_hi]` into maximal float64-certifiable boxes."""
    if dom_hi <= dom_lo:
        return []
    # Never let a proposed box straddle 0.0 (preserves sharp nonneg/nonpos symmetry masks).
    if dom_lo < 0.0 < dom_hi:
        return (
            _propose_greedy_delta_partition(
                n, n10, n01, dom_lo, 0.0, target_alpha, side=side, berger_boos_gamma=berger_boos_gamma, tol_f=tol_f
            )
            + _propose_greedy_delta_partition(
                n, n10, n01, 0.0, dom_hi, target_alpha, side=side, berger_boos_gamma=berger_boos_gamma, tol_f=tol_f
            )
        )
    boxes: list[tuple[float, float]] = []
    if side == "lower":
        cur = float(dom_hi)
        w_hint = max(tol_f, 1e-4)
        steps = 0
        while cur > dom_lo + 1e-15 and steps < 64:
            steps += 1
            rem = cur - dom_lo
            w = min(rem, max(tol_f, w_hint))
            # Grow if pass, shrink if fail, to find maximal certifiable box ending at `cur`.
            if _prescreen_delta_interval_float64(
                n, n10, n01, cur - w, cur, target_alpha, side="lower", berger_boos_gamma=berger_boos_gamma
            ):
                best_w = w
                while best_w < rem and best_w < 0.5:
                    cand_w = min(rem, min(0.5, best_w * 2.0))
                    if cand_w <= best_w + 1e-15:
                        break
                    if _prescreen_delta_interval_float64(
                        n, n10, n01, cur - cand_w, cur, target_alpha, side="lower", berger_boos_gamma=berger_boos_gamma
                    ):
                        best_w = cand_w
                    else:
                        break
                nxt = max(dom_lo, cur - best_w)
                boxes.append((nxt, cur))
                cur = nxt
                w_hint = min(0.5, best_w * 1.5)
            else:
                # Shrink down to tol_f to isolate boundary or island tightly.
                best_w = 0.0
                w_try = 0.5 * w
                while w_try >= tol_f:
                    if _prescreen_delta_interval_float64(
                        n, n10, n01, cur - w_try, cur, target_alpha, side="lower", berger_boos_gamma=berger_boos_gamma
                    ):
                        best_w = w_try
                        break
                    w_try *= 0.5
                if best_w > 0.0:
                    nxt = max(dom_lo, cur - best_w)
                    boxes.append((nxt, cur))
                    cur = nxt
                    w_hint = best_w * 1.5
                else:
                    # Boundary / island interval: emit small slice for exact B&B handling.
                    step_b = min(rem, max(tol_f, 0.002 if steps > 2 else tol_f))
                    nxt = max(dom_lo, cur - step_b)
                    boxes.append((nxt, cur))
                    cur = nxt
                    w_hint = max(tol_f, step_b)
        if cur > dom_lo + 1e-15:
            boxes.append((dom_lo, cur))
        return boxes

    # side == "upper": walk rightward from dom_lo to dom_hi
    cur = float(dom_lo)
    w_hint = max(tol_f, 1e-4)
    steps = 0
    while cur < dom_hi - 1e-15 and steps < 64:
        steps += 1
        rem = dom_hi - cur
        w = min(rem, max(tol_f, w_hint))
        if _prescreen_delta_interval_float64(
            n, n10, n01, cur, cur + w, target_alpha, side="upper", berger_boos_gamma=berger_boos_gamma
        ):
            best_w = w
            while best_w < rem and best_w < 0.5:
                cand_w = min(rem, min(0.5, best_w * 2.0))
                if cand_w <= best_w + 1e-15:
                    break
                if _prescreen_delta_interval_float64(
                    n, n10, n01, cur, cur + cand_w, target_alpha, side="upper", berger_boos_gamma=berger_boos_gamma
                ):
                    best_w = cand_w
                else:
                    break
            nxt = min(dom_hi, cur + best_w)
            boxes.append((cur, nxt))
            cur = nxt
            w_hint = min(0.5, best_w * 1.5)
        else:
            best_w = 0.0
            w_try = 0.5 * w
            while w_try >= tol_f:
                if _prescreen_delta_interval_float64(
                    n, n10, n01, cur, cur + w_try, target_alpha, side="upper", berger_boos_gamma=berger_boos_gamma
                ):
                    best_w = w_try
                    break
                w_try *= 0.5
            if best_w > 0.0:
                nxt = min(dom_hi, cur + best_w)
                boxes.append((cur, nxt))
                cur = nxt
                w_hint = best_w * 1.5
            else:
                step_b = min(rem, max(tol_f, 0.002 if steps > 2 else tol_f))
                nxt = min(dom_hi, cur + step_b)
                boxes.append((cur, nxt))
                cur = nxt
                w_hint = max(tol_f, step_b)
    if cur < dom_hi - 1e-15:
        boxes.append((cur, dom_hi))
    return boxes


def _merge_intervals(ivs: Sequence[tuple[float, float]], eps: float = 1e-12) -> list[tuple[float, float]]:
    if not ivs:
        return []
    ordered = sorted((float(a), float(b)) for a, b in ivs if float(b) > float(a))
    if not ordered:
        return []
    merged: list[list[float]] = [[ordered[0][0], ordered[0][1]]]
    for a, b in ordered[1:]:
        if a <= merged[-1][1] + eps:
            if b > merged[-1][1]:
                merged[-1][1] = b
        else:
            merged.append([a, b])
    return [(x[0], x[1]) for x in merged]


def _invert_exact_uncond_hull_certified(
    n: int,
    n10: int,
    n01: int,
    target_alpha: float,
    *,
    side: Literal["lower", "upper"],
    theta_grid_size: int,
    berger_boos_gamma: float,
    tol: float,
    bnb_tol: float = DEFAULT_BNB_TOL,
    max_bnb_intervals: int = DEFAULT_MAX_BNB_INTERVALS,
    hint_margin: float | None = None,
    hint_p_val: float | None = None,
    max_delta_boxes: int = 192,
) -> dict[str, Any]:
    """Interval-certified coverage-safe outer hull inversion across the entire `delta in [-1, 1]` domain.

    Never truncates the left domain (for `lower`) or right domain (for `upper`) after rejecting
    `hint_margin`. Instead, proves exclusion across the continuous `delta` domain by interval
    certification (`M_sup([a, b])` + directed-rounding Decimal supremum over `[a, b] x Theta`),
    retaining all potentially accepted or uncertified subintervals inside the outer hull so
    `lb_hull <= inf A(alpha)` (and `ub_hull >= sup A(alpha)`) is provably coverage-safe even
    under non-monotone acceptance islands of arbitrarily narrow width.
    """
    alt: Alternative = "greater" if side == "lower" else "less"
    es_strict = math.nextafter(float(target_alpha), -math.inf)
    p_cache: dict[float, bool] = {}
    if hint_margin is not None and hint_p_val is not None:
        p_cache[float(hint_margin)] = bool(float(hint_p_val) < float(target_alpha))

    def p_lt_alpha(d: float) -> bool:
        df = float(d)
        cached = p_cache.get(df)
        if cached is not None:
            return cached
        cert = exact_unconditional_p_value_certified(
            n, n10, n01, df, alternative=alt,
            theta_grid_size=theta_grid_size, berger_boos_gamma=berger_boos_gamma,
            bnb_tol=bnb_tol, max_bnb_intervals=max_bnb_intervals,
            early_stop_alpha=es_strict,
        )
        res = bool(cert["p_value"] < target_alpha)
        p_cache[df] = res
        return res

    d_hat = (n10 - n01) / float(n)
    tol_f = max(1e-6, float(tol))
    cert_rejected: list[tuple[float, float]] = []
    uncertified: list[tuple[float, float]] = []
    boxes_checked = 0

    if side == "lower":
        # 1. Establish a sound upper anchor `best_acc` (a certified point with p(best_acc) >= alpha).
        best_acc = min(1.0, max(-1.0, d_hat))
        if p_lt_alpha(best_acc):
            best_acc = 1.0
        # Only a NON-REJECTED hint_margin (p >= alpha) is a sound upper cap on inf A(alpha)!
        if hint_margin is not None and hint_p_val is not None:
            hm = float(hint_margin)
            if -1.0 <= hm <= best_acc and float(hint_p_val) >= float(target_alpha):
                best_acc = hm

        # Fast float64 proposal + local left-window scan to quickly locate the leftmost
        # accepted cluster (purely a proposal — verified by exact Decimal + Step 2 interval proof!).
        d_tango = _tango_score_bound_counts(n, n10, n01, target_alpha, side="lower")
        d_est = _propose_exact_ci_root_float64(
            n, n10, n01, target_alpha, side="lower", lo=-1.0, hi=best_acc, d_anchor=d_tango,
            berger_boos_gamma=berger_boos_gamma, tol=tol_f,
        )
        cand_f64 = best_acc
        for off in (-0.012, -0.008, -0.005, -0.003, -0.0015, -0.0005, 0.0, 0.0005, 0.002):
            c_try = max(-1.0, min(best_acc, d_est + off))
            if c_try < cand_f64 and _fast_uncond_sup_proposer(
                n, n10, n01, c_try, alternative="greater", berger_boos_gamma=berger_boos_gamma
            ) >= float(target_alpha):
                cand_f64 = c_try
                break
        # Refine left edge of discovered cluster in fast float64 (~15 ms total), then certify ONCE in Decimal!
        step_dn = max(tol_f, 0.0005)
        while cand_f64 > -1.0:
            nxt = max(-1.0, cand_f64 - step_dn)
            if _fast_uncond_sup_proposer(
                n, n10, n01, nxt, alternative="greater", berger_boos_gamma=berger_boos_gamma
            ) >= float(target_alpha):
                cand_f64 = nxt
                step_dn = min(0.02, step_dn * 2.0)
            else:
                lo_l, hi_l = nxt, cand_f64
                while hi_l - lo_l > 0.5 * tol_f:
                    mid_l = 0.5 * (lo_l + hi_l)
                    if _fast_uncond_sup_proposer(
                        n, n10, n01, mid_l, alternative="greater", berger_boos_gamma=berger_boos_gamma
                    ) >= float(target_alpha):
                        hi_l = mid_l
                    else:
                        lo_l = mid_l
                cand_f64 = hi_l
                break
        # Certify candidate in exact directed-rounding Decimal (nudging upward if float64 slightly over-accepted).
        for mult in (0.0, 0.5, 1.5, 4.0):
            c_cert = min(best_acc, cand_f64 + mult * tol_f)
            if not p_lt_alpha(c_cert):
                best_acc = c_cert
                break

        # Degenerate case: -1.0 itself is accepted
        if best_acc <= -1.0 or not p_lt_alpha(-1.0):
            return {
                "bound": -1.0,
                "extreme_accepted_point": -1.0,
                "certified_outer_exclusion_domain": [-1.0, -1.0],
                "certified_full_outer_exclusion": True,
                "uncertified_regions": [],
                "n_delta_boxes_checked": 0,
                "n_certified_rejected_intervals": 0,
                "total_uncertified_width": 0.0,
            }

        # 2. Continuous interval-certified B&B across the ENTIRE left domain [-1.0, best_acc]!
        # Greedy float64 box coalescer proposes a gap-free cover of maximal certifiable boxes,
        # each of which is then independently certified by exact directed-rounding Decimal!
        init_boxes = _propose_greedy_delta_partition(
            n, n10, n01, -1.0, best_acc, target_alpha,
            side="lower", berger_boos_gamma=berger_boos_gamma, tol_f=tol_f,
        )
        heap: list[tuple[float, float]] = []
        for ba, bb in init_boxes:
            heapq.heappush(heap, (ba, bb))

        while heap:
            a, b = heapq.heappop(heap)
            if a >= best_acc:
                continue
            if b > best_acc:
                b = best_acc
            if b <= a:
                continue

            boxes_checked += 1
            is_rej, _, _ = _certify_delta_interval_all_rejected(
                n, n10, n01, a, b, target_alpha,
                side="lower", berger_boos_gamma=berger_boos_gamma,
                bnb_tol=bnb_tol, max_bnb_intervals=max_bnb_intervals,
            )
            if is_rej:
                cert_rejected.append((a, b))
                continue

            if (b - a) <= tol_f or boxes_checked >= int(max_delta_boxes):
                uncertified.append((a, b))
                continue

            mid = 0.5 * (a + b)
            # Only invoke exact Decimal point check at `mid` when float64 sees a plausible island;
            # otherwise splitting (a, mid) & (mid, b) directly is 100% sound and 10x faster!
            mid_might_acc = _fast_uncond_sup_proposer(
                n, n10, n01, mid, alternative="greater", berger_boos_gamma=berger_boos_gamma
            ) >= (float(target_alpha) - 0.005)
            if mid_might_acc and (not p_lt_alpha(mid)):
                # Found an earlier acceptance island! Tighten `best_acc` and drop `[mid, b]`.
                best_acc = min(best_acc, mid)
                if mid > a:
                    heapq.heappush(heap, (a, mid))
            else:
                heapq.heappush(heap, (a, mid))
                heapq.heappush(heap, (mid, b))

        # Retain only uncertified intervals strictly left of `best_acc`, merged cleanly.
        unc_clipped = [(a, min(b, best_acc)) for a, b in uncertified if a < best_acc]
        unc_merged = _merge_intervals(unc_clipped)
        lb_hull = min([best_acc] + [iv[0] for iv in unc_merged])
        rej_clipped = [(a, min(b, lb_hull)) for a, b in cert_rejected if a < lb_hull]
        rej_merged = _merge_intervals(rej_clipped)
        full_excl = bool(
            (lb_hull <= -1.0)
            or (len(rej_merged) == 1 and rej_merged[0][0] <= -1.0 + 1e-12 and rej_merged[0][1] >= lb_hull - 1e-12)
        )
        return {
            "bound": float(lb_hull),
            "extreme_accepted_point": float(best_acc),
            "certified_outer_exclusion_domain": [-1.0, float(lb_hull)],
            "certified_full_outer_exclusion": full_excl,
            "uncertified_regions": [[float(a), float(b)] for a, b in unc_merged],
            "n_delta_boxes_checked": int(boxes_checked),
            "n_certified_rejected_intervals": int(len(rej_merged)),
            "total_uncertified_width": float(sum(max(0.0, b - a) for a, b in unc_merged)),
        }

    # side == "upper" (exact mirror over [best_acc, 1.0])
    best_acc = max(-1.0, min(1.0, d_hat))
    if p_lt_alpha(best_acc):
        best_acc = -1.0
    if hint_margin is not None and hint_p_val is not None:
        hm = float(hint_margin)
        if best_acc <= hm <= 1.0 and float(hint_p_val) >= float(target_alpha):
            best_acc = hm

    d_tango = _tango_score_bound_counts(n, n10, n01, target_alpha, side="upper")
    d_est = _propose_exact_ci_root_float64(
        n, n10, n01, target_alpha, side="upper", lo=best_acc, hi=1.0, d_anchor=d_tango,
        berger_boos_gamma=berger_boos_gamma, tol=tol_f,
    )
    cand_f64 = best_acc
    for off in (0.012, 0.008, 0.005, 0.003, 0.0015, 0.0005, 0.0, -0.0005, -0.002):
        c_try = max(best_acc, min(1.0, d_est + off))
        if c_try > cand_f64 and _fast_uncond_sup_proposer(
            n, n10, n01, c_try, alternative="less", berger_boos_gamma=berger_boos_gamma
        ) >= float(target_alpha):
            cand_f64 = c_try
            break
    step_up = max(tol_f, 0.0005)
    while cand_f64 < 1.0:
        nxt = min(1.0, cand_f64 + step_up)
        if _fast_uncond_sup_proposer(
            n, n10, n01, nxt, alternative="less", berger_boos_gamma=berger_boos_gamma
        ) >= float(target_alpha):
            cand_f64 = nxt
            step_up = min(0.02, step_up * 2.0)
        else:
            lo_r, hi_r = cand_f64, nxt
            while hi_r - lo_r > 0.5 * tol_f:
                mid_r = 0.5 * (lo_r + hi_r)
                if _fast_uncond_sup_proposer(
                    n, n10, n01, mid_r, alternative="less", berger_boos_gamma=berger_boos_gamma
                ) >= float(target_alpha):
                    lo_r = mid_r
                else:
                    hi_r = mid_r
            cand_f64 = lo_r
            break
    for mult in (0.0, 0.5, 1.5, 4.0):
        c_cert = max(best_acc, cand_f64 - mult * tol_f)
        if not p_lt_alpha(c_cert):
            best_acc = c_cert
            break

    if best_acc >= 1.0 or not p_lt_alpha(1.0):
        return {
            "bound": 1.0,
            "extreme_accepted_point": 1.0,
            "certified_outer_exclusion_domain": [1.0, 1.0],
            "certified_full_outer_exclusion": True,
            "uncertified_regions": [],
            "n_delta_boxes_checked": 0,
            "n_certified_rejected_intervals": 0,
            "total_uncertified_width": 0.0,
        }

    init_boxes = _propose_greedy_delta_partition(
        n, n10, n01, best_acc, 1.0, target_alpha,
        side="upper", berger_boos_gamma=berger_boos_gamma, tol_f=tol_f,
    )
    max_heap: list[tuple[float, float, float]] = []
    for ba, bb in init_boxes:
        heapq.heappush(max_heap, (-bb, ba, bb))

    while max_heap:
        _, a, b = heapq.heappop(max_heap)
        if b <= best_acc:
            continue
        if a < best_acc:
            a = best_acc
        if b <= a:
            continue

        boxes_checked += 1
        is_rej, _, _ = _certify_delta_interval_all_rejected(
            n, n10, n01, a, b, target_alpha,
            side="upper", berger_boos_gamma=berger_boos_gamma,
            bnb_tol=bnb_tol, max_bnb_intervals=max_bnb_intervals,
        )
        if is_rej:
            cert_rejected.append((a, b))
            continue

        if (b - a) <= tol_f or boxes_checked >= int(max_delta_boxes):
            uncertified.append((a, b))
            continue

        mid = 0.5 * (a + b)
        mid_might_acc = _fast_uncond_sup_proposer(
            n, n10, n01, mid, alternative="less", berger_boos_gamma=berger_boos_gamma
        ) >= (float(target_alpha) - 0.005)
        if mid_might_acc and (not p_lt_alpha(mid)):
            best_acc = max(best_acc, mid)
            if b > mid:
                heapq.heappush(max_heap, (-b, mid, b))
        else:
            heapq.heappush(max_heap, (-b, mid, b))
            heapq.heappush(max_heap, (-mid, a, mid))

    unc_clipped = [(max(a, best_acc), b) for a, b in uncertified if b > best_acc]
    unc_merged = _merge_intervals(unc_clipped)
    ub_hull = max([best_acc] + [iv[1] for iv in unc_merged])
    rej_clipped = [(max(a, ub_hull), b) for a, b in cert_rejected if b > ub_hull]
    rej_merged = _merge_intervals(rej_clipped)
    full_excl = bool(
        (ub_hull >= 1.0)
        or (len(rej_merged) == 1 and rej_merged[0][0] <= ub_hull + 1e-12 and rej_merged[0][1] >= 1.0 - 1e-12)
    )
    return {
        "bound": float(ub_hull),
        "extreme_accepted_point": float(best_acc),
        "certified_outer_exclusion_domain": [float(ub_hull), 1.0],
        "certified_full_outer_exclusion": full_excl,
        "uncertified_regions": [[float(a), float(b)] for a, b in unc_merged],
        "n_delta_boxes_checked": int(boxes_checked),
        "n_certified_rejected_intervals": int(len(rej_merged)),
        "total_uncertified_width": float(sum(max(0.0, b - a) for a, b in unc_merged)),
    }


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
    hint_margin: float | None = None,
    hint_p_val: float | None = None,
) -> float:
    res = _invert_exact_uncond_hull_certified(
        n, n10, n01, target_alpha,
        side="lower",
        theta_grid_size=theta_grid_size,
        berger_boos_gamma=berger_boos_gamma,
        tol=tol,
        bnb_tol=bnb_tol,
        max_bnb_intervals=max_bnb_intervals,
        hint_margin=hint_margin,
        hint_p_val=hint_p_val,
    )
    return float(res["bound"])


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
    hint_margin: float | None = None,
    hint_p_val: float | None = None,
) -> float:
    res = _invert_exact_uncond_hull_certified(
        n, n10, n01, target_alpha,
        side="upper",
        theta_grid_size=theta_grid_size,
        berger_boos_gamma=berger_boos_gamma,
        tol=tol,
        bnb_tol=bnb_tol,
        max_bnb_intervals=max_bnb_intervals,
        hint_margin=hint_margin,
        hint_p_val=hint_p_val,
    )
    return float(res["bound"])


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
    composite_rejections: Mapping[str, bool] | None = None,
    full_outer_exclusions: Mapping[str, bool] | None = None,
    require_composite_exclusion: bool = False,
) -> dict[str, Any]:
    """Intersection-Union Test (Berger 1982) for SIMULTANEOUS conjunction only.

    Tests `H0: union_j H0_j` vs `H1: intersection_j H1_j` at level `alpha` with
    `p_IUT = max_j p_j`. Passing IUT licenses claiming ALL hypotheses hold
    simultaneously, NOT cherry-picking an individual component as a standalone
    discovery without multiplicity adjustment.

    Dot #70 Q12 composite-null lock: whenever `require_composite_exclusion=True`
    (or `composite_rejections` / `full_outer_exclusions` are supplied), production
    `all_components_pass` requires EVERY component to certify `reject_composite_null=True`,
    `certified_full_outer_exclusion=True`, and `one_sided_lower > margin` (fail-closed on
    missing/uncertified exclusion!). Point `p < alpha` is reported separately as
    `point_all_components_pass` (diagnostic-only).
    """
    al = _validate_alpha(alpha)
    if not p_values:
        raise ValueError("p_values must be non-empty")
    clean_p = {k: float(v) for k, v in p_values.items()}
    for k, v in clean_p.items():
        if not math.isfinite(v) or v < 0.0 or v > 1.0:
            raise ValueError(f"Invalid p-value for {k}: {v!r}")
    p_iut = max(clean_p.values())
    point_passed = bool(all(v < al for v in clean_p.values()))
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

    enforce_composite = bool(
        require_composite_exclusion
        or composite_rejections is not None
        or full_outer_exclusions is not None
    )
    comp_checks: dict[str, dict[str, bool]] | None = None
    composite_exclusion_verified = False
    composite_passed: bool | None = None
    if enforce_composite:
        comp_checks = {}
        all_excl_ok = True
        all_comp_ok = True
        for k in clean_p:
            has_comp = composite_rejections is not None and k in composite_rejections
            has_excl = full_outer_exclusions is not None and k in full_outer_exclusions
            has_ci = ci_check is not None and k in ci_check
            c_rej = bool(has_comp and composite_rejections[k] is True)  # type: ignore[index]
            c_excl = bool(has_excl and full_outer_exclusions[k] is True)  # type: ignore[index]
            c_lb_gt = bool(has_ci and ci_check[k]["strictly_exceeds_margin"])  # type: ignore[index]
            c_ok = bool(c_rej and c_excl and c_lb_gt)
            comp_checks[k] = {
                "reject_composite_null": c_rej,
                "certified_full_outer_exclusion": c_excl,
                "lb_hull_strictly_exceeds_margin": c_lb_gt,
                "component_composite_pass": c_ok,
            }
            if not c_excl:
                all_excl_ok = False
            if not c_ok:
                all_comp_ok = False
        composite_exclusion_verified = all_excl_ok
        composite_passed = bool(all_comp_ok and all_excl_ok)
        passed = bool(composite_passed)
    else:
        passed = point_passed

    return {
        "framework": "IUT_INTERSECTION_UNION",
        "claim_scope": "SIMULTANEOUS_CONJUNCTION_ONLY",
        "allows_individual_discovery_claims": False,
        "per_component_alpha": al,
        "p_values": clean_p,
        "p_iut_max": float(p_iut),
        "point_all_components_pass": point_passed,
        "point_test_diagnostic_only": enforce_composite,
        "composite_exclusion_enforced": enforce_composite,
        "composite_exclusion_verified": composite_exclusion_verified,
        "composite_all_components_pass": composite_passed,
        "component_composite_checks": comp_checks,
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
    exact_ci_mode: Literal["full", "one_sided_primary"] = "one_sided_primary",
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
                a_vec, b_vec, margin=margin, alpha=alpha_fwer, alternative="greater",
                compute_ci=True, ci_mode=exact_ci_mode,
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

    def _extract_full_outer_excl(primary_obj: Mapping[str, Any]) -> bool:
        hull = primary_obj.get("coverage_safe_hull_ci")
        det = hull.get("details", {}).get("one_sided_lower") if isinstance(hull, Mapping) else None
        return bool(isinstance(det, Mapping) and det.get("certified_full_outer_exclusion") is True)

    if chosen_key == "exact_unconditional":
        comp_rej_map: dict[str, bool] | None = {
            degraded_label: bool(deg_primary.get("reject_composite_null") is True),
            clean_label: bool(cln_primary.get("reject_composite_null") is True),
        }
        full_excl_map: dict[str, bool] | None = {
            degraded_label: _extract_full_outer_excl(deg_primary),
            clean_label: _extract_full_outer_excl(cln_primary),
        }
        req_comp = True
    else:
        comp_rej_map = None
        full_excl_map = None
        req_comp = False

    holm_res = evaluate_holm_stepdown(p_map, alpha_fwer=alpha_fwer)
    bonf_res = evaluate_bonferroni(p_map, alpha_fwer=alpha_fwer)
    if req_comp:
        holm_res["point_margin_diagnostic_only"] = True
        bonf_res["point_margin_diagnostic_only"] = True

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
                p_map,
                alpha=alpha_fwer,
                one_sided_lowers=lb_map,
                margins=margin_map,
                composite_rejections=comp_rej_map,
                full_outer_exclusions=full_excl_map,
                require_composite_exclusion=req_comp,
            ),
            "holm_stepdown_k2": holm_res,
            "bonferroni_k2": bonf_res,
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
