"""Exact CFO Safe Half-Width, Q4 +-pi Non-Silent Rejection & Separated CRT Provenance.

Implements Dot2API #58 Amendment #4 & Amendment #6 CFO hard-blocking contracts:
1. Two-half complex phase observes `exp(i * Delta_t * nu)` with exact complex period
   `2 * pi / |Delta_t|`. For `W = 512`, `H = 256`, centered centroids `-128` and `+128`
   give `Delta_t = 256` samples, exact period `pi / 128 = 0.02454369 rad/sample`, and
   strict zero-centered alias-free safe half-width `|nu| < pi / 256 = 0.01227185 rad/sample`
   (proving legacy `+-0.05 rad/sample` is NOT alias-free: `2.0372` periods / `4.0744x` wide).
2. Explicit time units (`discrete_baseband_samples`), principal branch `[-pi, pi)` with
   IEEE-754 boundary enforcement, expected true range, error margin, and fail-closed
   rejection rules (strict `<`, rejecting exact `+-pi/256` antipodal collision).
3. Non-silent Q4 `+-pi` (and `+-pi/2`) congruence-class rejection: never silently maps
   `+-pi` to `0.0`; flags Q4 alone as diagnostic-only and unable to certify absence of
   `+-pi` aliasing, plus flags block-128 aligned starts (`4 | start`).
4. Strictly separate provenance certificates for:
   - Algebraic noiseless `CRT(256, 255)` existence (`gcd(256, 255) = 1`, exact Bezout
     identity `1*256 + (-1)*255 = 1`, `certifies_noisy_coverage = False`);
   - Empirical noisy `CRT(256, 255)` coverage (`>= 30 dB` required for high-reliability
     zero-cycle-slip recovery; explicitly NOT implied by exact algebra), evaluated under
     both the independent-lag phase model and the overlapping-lag waveform cross-correlation
     model, alongside the full-`W` MF CRB variance advantage (`4/3 * (1 - 1/W^2)`).
"""
from __future__ import annotations

import hashlib
import math
from typing import Any, Literal, Mapping, Sequence

import numpy as np

from . import (
    DEFAULT_HALF_LEN,
    DEFAULT_WINDOW_LEN,
    LEGACY_ABS_CFO_ADMISSION_RAD,
    PACKAGE_DOMAIN_PREFIX,
)

TIME_UNIT: str = "discrete_baseband_samples"
PRINCIPAL_BRANCH_LABEL: str = "[-pi, pi)"
TWO_PI: float = 2.0 * math.pi


def _derive_rng(stream: str, seed_idx: int = 0) -> np.random.Generator:
    tag = f"{PACKAGE_DOMAIN_PREFIX}|cfo_safe_halfwidth|{stream}|r{int(seed_idx):06d}"
    seed = int.from_bytes(hashlib.sha256(tag.encode("utf-8")).digest()[:16], "big")
    return np.random.Generator(np.random.PCG64(seed))


def clopper_pearson_one_sided_lower(k_ok: int, n_total: int, alpha: float = 0.05) -> float:
    """Exact one-sided Clopper-Pearson lower confidence bound via Beta(k, n-k+1) quantile."""
    if n_total <= 0:
        return 0.0
    if k_ok <= 0:
        return 0.0
    if k_ok >= n_total:
        return float(alpha ** (1.0 / float(n_total)))
    # Use bisection on regularized incomplete beta via exact binomial CDF identity:
    # Pr(Bin(n, p) >= k) = alpha.
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if _binom_tail_ge(n_total, k_ok, mid) < alpha:
            lo = mid
        else:
            hi = mid
    return float(lo)


def _binom_tail_ge(n: int, k: int, p: float) -> float:
    if k <= 0:
        return 1.0
    if k > n or p <= 0.0:
        return 0.0
    if p >= 1.0:
        return 1.0
    log_p = math.log(p)
    log_q = math.log1p(-p)
    terms: list[float] = []
    for j in range(k, n + 1):
        log_pmf = (
            math.lgamma(n + 1)
            - math.lgamma(j + 1)
            - math.lgamma(n - j + 1)
            + j * log_p
            + (n - j) * log_q
        )
        terms.append(log_pmf)
    m = max(terms)
    return float(min(1.0, math.exp(m) * sum(math.exp(t - m) for t in terms)))


# =============================================================================
# 1. Principal Branch [-pi, pi) & Exact Two-Half Complex Period / Safe Half-Width
# =============================================================================


def wrap_principal_neg_pi_to_pi(theta: float) -> float:
    """Wrap a finite real angle strictly into the half-open principal branch [-pi, pi).

    Guards against the IEEE-754 remainder rounding edge case where `(-eps) % (2*pi) - pi`
    can evaluate to `+pi`. Raises ValueError on non-finite inputs (fail-closed).
    """
    x = float(theta)
    if not math.isfinite(x):
        raise ValueError(f"Non-finite angle passed to wrap_principal_neg_pi_to_pi: {theta!r}")
    out = ((x + math.pi) % TWO_PI) - math.pi
    if out >= math.pi:
        out -= TWO_PI
    if out < -math.pi:
        out += TWO_PI
    if out == 0.0:
        out = 0.0  # canonicalize -0.0 -> +0.0
    if not (-math.pi <= out < math.pi):
        raise ArithmeticError(f"Principal-branch invariant violated for {theta!r}: got {out!r}")
    return float(out)


def wrap_principal_neg_pi_to_pi_array(arr: np.ndarray) -> np.ndarray:
    """Vectorized strict [-pi, pi) principal-branch wrapping with fail-closed finiteness check."""
    x = np.asarray(arr, dtype=np.float64)
    if not np.all(np.isfinite(x)):
        raise ValueError("Non-finite value in wrap_principal_neg_pi_to_pi_array")
    out = ((x + math.pi) % TWO_PI) - math.pi
    out = np.where(out >= math.pi, out - TWO_PI, out)
    out = np.where(out < -math.pi, out + TWO_PI, out)
    out = np.where(out == 0.0, 0.0, out)
    return out


def two_half_complex_period(delta_t_samples: float) -> float:
    """Exact complex period P(Delta_t) = 2*pi / |Delta_t| of exp(i * Delta_t * nu)."""
    dt = float(delta_t_samples)
    if not math.isfinite(dt) or dt <= 0.0:
        raise ValueError(f"delta_t_samples must be finite and > 0, got {delta_t_samples!r}")
    return float(TWO_PI / dt)


def two_half_safe_halfwidth(delta_t_samples: float) -> float:
    """Exact strict zero-centered safe half-width P(Delta_t)/2 = pi / |Delta_t|.

    Uniqueness on the principal branch [-pi, pi) holds strictly on the open interval
    `(-pi / Delta_t, +pi / Delta_t)`, NOT at the antipodal endpoints `+-pi / Delta_t`.
    """
    return float(0.5 * two_half_complex_period(delta_t_samples))


def build_two_half_geometry_contract(
    window_len: int = DEFAULT_WINDOW_LEN,
    *,
    error_margin_rad: float = 0.0,
) -> dict[str, Any]:
    """Build exact geometry & unit specification for centered two-half phase differencing."""
    w = int(window_len)
    if w < 4 or w % 2 != 0:
        raise ValueError(f"window_len must be an even integer >= 4, got {window_len!r}")
    h = w // 2
    tau = np.arange(w, dtype=np.float64) - 0.5 * float(w - 1)
    tau_minus = float(np.mean(tau[:h]))
    tau_plus = float(np.mean(tau[h:]))
    delta_t = float(tau_plus - tau_minus)
    if abs(delta_t - float(h)) > 1e-12:
        raise AssertionError(f"Unexpected centered centroid separation: {delta_t} vs {h}")
    if not math.isfinite(error_margin_rad) or error_margin_rad < 0.0:
        raise ValueError(f"error_margin_rad must be finite and >= 0, got {error_margin_rad!r}")

    period = two_half_complex_period(delta_t)
    halfwidth = two_half_safe_halfwidth(delta_t)
    effective_hw = max(0.0, halfwidth - float(error_margin_rad))

    # Antipodal boundary collision check at +halfwidth vs -halfwidth
    ph_pos = wrap_principal_neg_pi_to_pi(delta_t * (+halfwidth))
    ph_neg = wrap_principal_neg_pi_to_pi(delta_t * (-halfwidth))
    exp_diff = float(abs(np.exp(1j * delta_t * (+halfwidth)) - np.exp(1j * delta_t * (-halfwidth))))

    # Full-burst linear-regression vs two-half CRB variance ratio: (4/3) * (1 - 1/W^2)
    crb_ratio_2half_over_full = float((4.0 / 3.0) * (1.0 - 1.0 / float(w * w)))

    return {
        "time_unit": TIME_UNIT,
        "angular_frequency_unit": "rad_per_sample",
        "principal_branch": PRINCIPAL_BRANCH_LABEL,
        "window_len_W": w,
        "half_len_H": h,
        "tau_minus_centroid_samples": tau_minus,
        "tau_plus_centroid_samples": tau_plus,
        "delta_t_samples": delta_t,
        "complex_observable": "exp(i * Delta_t * nu)",
        "exact_complex_period_rad_per_sample": period,
        "exact_period_formula": "2*pi / Delta_t",
        "exact_period_symbolic": f"pi/{h // 2}" if h % 2 == 0 else f"2*pi/{h}",
        "safe_halfwidth_open_rad_per_sample": halfwidth,
        "safe_halfwidth_symbolic": f"pi/{h}",
        "safe_halfwidth_inequality": f"|nu| < pi/{h} (strict open interval)",
        "total_burst_phase_span_safe_limit_rad": float(w * halfwidth),
        "notation_disambiguation": (
            "In per-sample frequency units nu = omega_j - omega_i (rad/sample), alias-free two-half "
            "requires |nu| < pi/256 = 0.012272 (period pi/128 = 0.024544). In Stage 20C total-burst "
            "span units g_span = nu * W (W=512), this corresponds to |g_span| < 2*pi rad."
        ),
        "error_margin_rad_per_sample": float(error_margin_rad),
        "effective_admissible_halfwidth_rad_per_sample": effective_hw,
        "legacy_abs_cfo_admission_rad": float(LEGACY_ABS_CFO_ADMISSION_RAD),
        "legacy_0p05_periods_spanned": float(LEGACY_ABS_CFO_ADMISSION_RAD / period),
        "legacy_0p05_ratio_to_safe_halfwidth": float(LEGACY_ABS_CFO_ADMISSION_RAD / halfwidth),
        "is_legacy_0p05_alias_free": bool(LEGACY_ABS_CFO_ADMISSION_RAD < halfwidth),
        "antipodal_boundary_check": {
            "nu_pos": halfwidth,
            "nu_neg": -halfwidth,
            "wrapped_phase_pos": ph_pos,
            "wrapped_phase_neg": ph_neg,
            "complex_exp_abs_diff": exp_diff,
            "collides_on_circle": bool(exp_diff < 1e-12),
        },
        "two_half_vs_full_mf_crb_variance_ratio": crb_ratio_2half_over_full,
    }


def admit_two_half_cfo(
    nu_hat_rad_per_sample: float,
    *,
    delta_t_samples: float = float(DEFAULT_HALF_LEN),
    time_unit: str = TIME_UNIT,
    error_margin_rad: float = 0.0,
    expected_true_max_abs_nu: float | None = None,
) -> dict[str, Any]:
    """Fail-closed admission check for a two-half complex CFO estimate.

    Strict open inequality: `|nu_hat| < pi / delta_t_samples - error_margin_rad`.
    Exact boundary `+-pi/256` is rejected (antipodal collision on `[-pi, pi)`).
    """
    if time_unit != TIME_UNIT:
        return {
            "admitted": False,
            "reason": "REJECT_TIME_UNIT_MISMATCH",
            "expected_time_unit": TIME_UNIT,
            "got_time_unit": str(time_unit),
            "status": "UNCERTIFIED",
        }
    try:
        dt = float(delta_t_samples)
        nu = float(nu_hat_rad_per_sample)
        margin = float(error_margin_rad)
    except (TypeError, ValueError):
        return {
            "admitted": False,
            "reason": "REJECT_NONNUMERIC_INPUT",
            "status": "UNCERTIFIED",
        }
    if not (math.isfinite(dt) and dt > 0.0 and math.isfinite(nu) and math.isfinite(margin) and margin >= 0.0):
        return {
            "admitted": False,
            "reason": "REJECT_NONFINITE_OR_INVALID_PARAM",
            "status": "UNCERTIFIED",
        }

    period = two_half_complex_period(dt)
    halfwidth = two_half_safe_halfwidth(dt)
    effective_hw = halfwidth - margin
    if effective_hw <= 0.0:
        return {
            "admitted": False,
            "reason": "REJECT_MARGIN_EXCEEDS_HALFWIDTH",
            "period_rad_per_sample": period,
            "safe_halfwidth_rad_per_sample": halfwidth,
            "error_margin_rad_per_sample": margin,
            "effective_halfwidth_rad_per_sample": effective_hw,
            "status": "UNCERTIFIED",
        }

    if expected_true_max_abs_nu is not None:
        exp_max = float(expected_true_max_abs_nu)
        if not math.isfinite(exp_max) or exp_max < 0.0:
            return {
                "admitted": False,
                "reason": "REJECT_INVALID_EXPECTED_RANGE",
                "status": "UNCERTIFIED",
            }
        if exp_max >= effective_hw:
            return {
                "admitted": False,
                "reason": "REJECT_TRUE_RANGE_EXCEEDS_SAFE_HALFWIDTH",
                "expected_true_max_abs_nu": exp_max,
                "period_rad_per_sample": period,
                "safe_halfwidth_rad_per_sample": halfwidth,
                "error_margin_rad_per_sample": margin,
                "effective_halfwidth_rad_per_sample": effective_hw,
                "status": "UNCERTIFIED",
            }

    # Exact principal-branch phase check on the observable exp(i * dt * nu)
    obs_phase = wrap_principal_neg_pi_to_pi(dt * nu)
    if abs(nu) >= effective_hw:
        return {
            "admitted": False,
            "reason": "REJECT_EXCEEDS_SAFE_HALFWIDTH",
            "nu_hat_rad_per_sample": nu,
            "observable_wrapped_phase_rad": obs_phase,
            "period_rad_per_sample": period,
            "safe_halfwidth_rad_per_sample": halfwidth,
            "error_margin_rad_per_sample": margin,
            "effective_halfwidth_rad_per_sample": effective_hw,
            "alias_period_index": int(round(nu / period)),
            "status": "REJECTED_ALIASED_OR_BOUNDARY",
        }

    return {
        "admitted": True,
        "reason": "ADMIT_WITHIN_SAFE_HALFWIDTH",
        "nu_hat_rad_per_sample": nu,
        "observable_wrapped_phase_rad": obs_phase,
        "period_rad_per_sample": period,
        "safe_halfwidth_rad_per_sample": halfwidth,
        "error_margin_rad_per_sample": margin,
        "effective_halfwidth_rad_per_sample": effective_hw,
        "remaining_margin_rad_per_sample": float(effective_hw - abs(nu)),
        "status": "CERTIFIED_SAFE_HALFWIDTH",
    }


# =============================================================================
# 2. Non-Silent Q4 +-pi (and +-pi/2) Congruence-Class Rejection
# =============================================================================


def q4_alias_class(omega_rad: float) -> tuple[float, float, float, float]:
    """Return the exact 4-element Q4 congruence class {omega + k*pi/2} wrapped into [-pi, pi)."""
    base = wrap_principal_neg_pi_to_pi(omega_rad)
    return tuple(
        sorted(wrap_principal_neg_pi_to_pi(base + 0.5 * math.pi * k) for k in range(4))
    )  # type: ignore[return-value]


def q4_naive_fold_estimate(omega_rad: float) -> float:
    """Reproduce the legacy F^4 Q4 estimator mapping: wrap_{[-pi, pi)}(4*omega) / 4.

    EXPLICIT WARNING: maps +-pi and +-pi/2 silently onto 0.0! Used solely to detect
    and reject silent aliasing in `reject_q4_silent_alias`.
    """
    return float(0.25 * wrap_principal_neg_pi_to_pi(4.0 * float(omega_rad)))


def reject_q4_silent_alias(
    omega_candidate_rad: float | None,
    *,
    q4_omega_hat_rad: float | None = None,
    cross_check_omega_rad: float | None = None,
    start_samples: Sequence[int] | None = None,
    error_margin_rad: float = 0.0,
    boundary_tol_rad: float = 1e-6,
    cross_check_tol_rad: float = 1e-2,
) -> dict[str, Any]:
    """Non-silent fail-closed Q4 validator forbidding silent +-pi / +-pi/2 -> 0 mapping.

    Because Q4 computes `wrap_{[-pi, pi)}(4*omega) / 4`, the entire congruence class
    `{0, +pi/2, -pi, -pi/2}` (note `+pi` and `-pi` are identical mod `2*pi`) maps to `0.0`.
    This function:
    - Never coerces `+-pi` to `0.0` (returns `admitted=False`, `silent_zero_remap_forbidden=True`).
    - Rejects `+-pi` and `+-pi/2` equivalence classes explicitly.
    - Rejects any `|omega| >= pi/4 - error_margin_rad` outside Q4's unique branch `(-pi/4, pi/4)`.
    - Cross-checks against an independent unambiguous estimator (e.g., pilot/MF) when supplied.
    - Flags block-128 aligned starts (`all(s % 4 == s0 % 4)`) where `exp(i * k*pi/2 * st)` is invariant.
    - Fail-closed: if neither `omega_candidate_rad` nor `cross_check_omega_rad` is supplied,
      refuses to certify `q4_omega_hat_rad` alone against `+-pi` aliasing.
    """
    if not math.isfinite(error_margin_rad) or error_margin_rad < 0.0:
        return {
            "admitted": False,
            "reason": "REJECT_Q4_INVALID_MARGIN",
            "silent_zero_remap_forbidden": True,
            "status": "UNCERTIFIED",
        }

    aligned_blind = False
    if start_samples is not None and len(start_samples) >= 2:
        mods = {int(s) % 4 for s in start_samples}
        aligned_blind = len(mods) == 1

    q4_hat: float | None = None
    if q4_omega_hat_rad is not None:
        if not math.isfinite(float(q4_omega_hat_rad)):
            return {
                "admitted": False,
                "reason": "REJECT_Q4_NONFINITE",
                "silent_zero_remap_forbidden": True,
                "aligned_start_mod4_blind": aligned_blind,
                "status": "REJECTED_Q4_INVALID",
            }
        q4_hat = float(q4_omega_hat_rad)

    if omega_candidate_rad is not None:
        val = float(omega_candidate_rad)
        if not math.isfinite(val):
            return {
                "admitted": False,
                "reason": "REJECT_Q4_NONFINITE",
                "silent_zero_remap_forbidden": True,
                "aligned_start_mod4_blind": aligned_blind,
                "status": "REJECTED_Q4_INVALID",
            }
        # Preserve raw value before wrapping so +pi and -pi both report cleanly without becoming 0.0
        wrapped = wrap_principal_neg_pi_to_pi(val)
        naive_folded = q4_naive_fold_estimate(val)
        alias_cls = list(q4_alias_class(val))

        # Check exact +-pi congruence class (note wrap(+pi) == wrap(-pi) == -pi)
        dist_to_pi_class = abs(wrap_principal_neg_pi_to_pi(val - math.pi))
        if dist_to_pi_class <= float(boundary_tol_rad):
            return {
                "admitted": False,
                "reason": "REJECT_Q4_PI_EQUIVALENCE_CLASS",
                "omega_input_rad": val,
                "omega_wrapped_principal_rad": wrapped,
                "legacy_naive_q4_folded_rad": naive_folded,
                "dist_to_pi_class_rad": dist_to_pi_class,
                "congruence_class_mod_pi_over_2": alias_cls,
                "silent_zero_remap_forbidden": True,
                "aligned_start_mod4_blind": aligned_blind,
                "status": "REJECTED_Q4_PI_ALIAS",
            }

        # Check exact +-pi/2 congruence class (also silently folded to 0.0 by F^4!)
        dist_to_half_pi = min(
            abs(wrap_principal_neg_pi_to_pi(val - 0.5 * math.pi)),
            abs(wrap_principal_neg_pi_to_pi(val + 0.5 * math.pi)),
        )
        if dist_to_half_pi <= float(boundary_tol_rad):
            return {
                "admitted": False,
                "reason": "REJECT_Q4_HALF_PI_ALIAS_CLASS",
                "omega_input_rad": val,
                "omega_wrapped_principal_rad": wrapped,
                "legacy_naive_q4_folded_rad": naive_folded,
                "dist_to_half_pi_class_rad": dist_to_half_pi,
                "congruence_class_mod_pi_over_2": alias_cls,
                "silent_zero_remap_forbidden": True,
                "aligned_start_mod4_blind": aligned_blind,
                "status": "REJECTED_Q4_HALF_PI_ALIAS",
            }

        # Check Q4 principal branch (-pi/4, pi/4) with error margin (strict open interval)
        eff_q4_hw = 0.25 * math.pi - float(error_margin_rad)
        if abs(val) >= eff_q4_hw or abs(wrapped) >= eff_q4_hw:
            return {
                "admitted": False,
                "reason": "REJECT_Q4_OUT_OF_PRINCIPAL_BRANCH",
                "omega_input_rad": val,
                "omega_wrapped_principal_rad": wrapped,
                "legacy_naive_q4_folded_rad": naive_folded,
                "effective_q4_halfwidth_rad": eff_q4_hw,
                "congruence_class_mod_pi_over_2": alias_cls,
                "silent_zero_remap_forbidden": True,
                "aligned_start_mod4_blind": aligned_blind,
                "status": "REJECTED_Q4_ALIASED",
            }

        if q4_hat is None:
            q4_hat = naive_folded

    if q4_hat is None:
        return {
            "admitted": False,
            "reason": "REJECT_Q4_MISSING_ESTIMATE",
            "silent_zero_remap_forbidden": True,
            "aligned_start_mod4_blind": aligned_blind,
            "status": "UNCERTIFIED",
        }

    # Check if Q4 estimate disagrees with an independent unambiguous reference by k*pi/2
    if cross_check_omega_rad is not None:
        xref = float(cross_check_omega_rad)
        if not math.isfinite(xref):
            return {
                "admitted": False,
                "reason": "REJECT_Q4_NONFINITE_CROSS_CHECK",
                "silent_zero_remap_forbidden": True,
                "aligned_start_mod4_blind": aligned_blind,
                "status": "UNCERTIFIED",
            }
        diff = wrap_principal_neg_pi_to_pi(xref - q4_hat)
        k_alias = int(round(diff / (0.5 * math.pi))) % 4
        if abs(diff) > float(cross_check_tol_rad):
            return {
                "admitted": False,
                "reason": "REJECT_Q4_ALIAS_COLLISION_WITH_CROSS_CHECK",
                "q4_omega_hat_rad": q4_hat,
                "cross_check_omega_rad": xref,
                "wrapped_diff_rad": diff,
                "detected_k_mod4_alias": k_alias,
                "congruence_class_mod_pi_over_2": list(q4_alias_class(q4_hat)),
                "silent_zero_remap_forbidden": True,
                "aligned_start_mod4_blind": aligned_blind,
                "status": "REJECTED_Q4_ALIAS_MISMATCH",
            }

    # If neither omega_candidate_rad nor cross_check_omega_rad was provided, Q4 alone is UNCERTIFIED!
    if omega_candidate_rad is None and cross_check_omega_rad is None:
        return {
            "admitted": False,
            "reason": "REJECT_Q4_ALONE_CANNOT_CERTIFY_NO_PI_ALIAS",
            "q4_omega_hat_rad": q4_hat,
            "congruence_class_mod_pi_over_2": list(q4_alias_class(q4_hat)),
            "silent_zero_remap_forbidden": True,
            "aligned_start_mod4_blind": aligned_blind,
            "status": "DIAGNOSTIC_ONLY_UNCERTIFIED",
        }

    # Even when in-branch, aligned block-128 starts leave Q4 blind to global k*pi/2 shifts
    if aligned_blind:
        return {
            "admitted": False,
            "reason": "REJECT_Q4_ALIGNED_START_MOD4_BLIND",
            "q4_omega_hat_rad": q4_hat,
            "congruence_class_mod_pi_over_2": list(q4_alias_class(q4_hat)),
            "silent_zero_remap_forbidden": True,
            "aligned_start_mod4_blind": True,
            "status": "DIAGNOSTIC_ONLY_UNCERTIFIED",
        }

    return {
        "admitted": True,
        "reason": "ADMIT_Q4_VERIFIED_IN_PRINCIPAL_BRANCH",
        "q4_omega_hat_rad": q4_hat,
        "effective_q4_halfwidth_rad": float(0.25 * math.pi - float(error_margin_rad)),
        "congruence_class_mod_pi_over_2": list(q4_alias_class(q4_hat)),
        "silent_zero_remap_forbidden": True,
        "aligned_start_mod4_blind": False,
        "status": "ADMITTED_DIAGNOSTIC_Q4",
    }


# =============================================================================
# 3. Separated CRT(256, 255) Certificates: Algebraic Existence vs Noisy >=30 dB
# =============================================================================


def _extended_gcd(a: int, b: int) -> tuple[int, int, int]:
    """Exact extended Euclidean algorithm returning (g, u, v) with u*a + v*b = g."""
    old_r, r = int(a), int(b)
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def build_crt_algebraic_certificate(
    lag1: int = 256,
    lag2: int = 255,
) -> dict[str, Any]:
    """Provenance Certificate A: Exact noiseless algebraic existence of CRT(lag1, lag2).

    STRICTLY SEPARATE from noisy reliability: sets `certifies_noisy_coverage = False`
    and `min_snr_db_certified = None`. Does NOT invoke any AWGN assumption or claim
    high-SNR coverage.
    """
    m1, m2 = int(lag1), int(lag2)
    if m1 <= 0 or m2 <= 0:
        raise ValueError(f"Lags must be positive integers, got ({lag1}, {lag2})")
    g, u, v = _extended_gcd(m1, m2)
    bezout_lhs = u * m1 + v * m2
    if g != 1 or bezout_lhs != 1:
        raise ValueError(f"CRT requires coprime lags gcd=1; got gcd({m1}, {m2})={g}")

    # Verify exact noiseless uniqueness and reconstruction across dense & boundary angles
    test_nus = [
        0.0,
        1e-6,
        -1e-6,
        math.pi / 256.0,
        -math.pi / 256.0,
        math.pi / 128.0,
        -math.pi / 128.0,
        0.05,
        -0.05,
        0.25 * math.pi,
        -0.5 * math.pi,
        0.85 * math.pi,
        -0.99 * math.pi,
        -math.pi,
    ]
    max_recon_err = 0.0
    max_circle_err = 0.0
    for nu in test_nus:
        phi1 = wrap_principal_neg_pi_to_pi(float(m1) * nu)
        phi2 = wrap_principal_neg_pi_to_pi(float(m2) * nu)
        # Exact Bezout reconstruction on [-pi, pi)
        nu_rec = wrap_principal_neg_pi_to_pi(float(u) * phi1 + float(v) * phi2)
        err = abs(wrap_principal_neg_pi_to_pi(nu_rec - nu))
        c_err = float(abs(np.exp(1j * nu_rec) - np.exp(1j * nu)))
        max_recon_err = max(max_recon_err, err)
        max_circle_err = max(max_circle_err, c_err)

    cert_payload = f"ALG_CRT|{m1}|{m2}|{u}|{v}|{PRINCIPAL_BRANCH_LABEL}"
    return {
        "certificate_id": f"CRT_{m1}_{m2}_ALGEBRAIC_EXISTENCE",
        "certificate_type": "ALGEBRAIC_NOISELESS_EXISTENCE_ONLY",
        "provenance_sha256": hashlib.sha256(cert_payload.encode("utf-8")).hexdigest(),
        "lag1_samples": m1,
        "lag2_samples": m2,
        "time_unit": TIME_UNIT,
        "principal_branch": PRINCIPAL_BRANCH_LABEL,
        "gcd": g,
        "bezout_u": u,
        "bezout_v": v,
        "bezout_identity": f"({u})*{m1} + ({v})*{m2} = {bezout_lhs}",
        "uniqueness_domain": f"nu in {PRINCIPAL_BRANCH_LABEL} (exact circle S^1, noiseless)",
        "noiseless_test_count": len(test_nus),
        "max_noiseless_reconstruction_err_rad": max_recon_err,
        "max_noiseless_circle_err": max_circle_err,
        "algebraic_existence_verified": bool(max_recon_err < 1e-12 and max_circle_err < 1e-12),
        # Hard provenance boundary separating algebra from noisy physics:
        "certifies_noisy_coverage": False,
        "noise_model": "NONE_EXACT_ALGEBRAIC_ONLY",
        "min_snr_db_certified": None,
        "depends_on_noisy_certificate": False,
        "warning": (
            "Exact algebraic CRT uniqueness holds ONLY under zero phase noise; "
            "it does NOT certify noisy or high-SNR (>=30 dB) reliability."
        ),
    }


def _reconstruct_crt_refined_cycle(
    phi1: np.ndarray,
    phi2: np.ndarray,
    m1: int,
    m2: int,
    u: int,
    v: int,
) -> tuple[np.ndarray, np.ndarray]:
    """Coarse Bezout estimate + cycle-integer unwrap on lag `m1`."""
    nu_coarse = wrap_principal_neg_pi_to_pi_array(float(u) * phi1 + float(v) * phi2)
    k_hat = np.rint((float(m1) * nu_coarse - phi1) / TWO_PI)
    nu_refined = (phi1 + TWO_PI * k_hat) / float(m1)
    return k_hat, wrap_principal_neg_pi_to_pi_array(nu_refined)


def build_crt_noisy_coverage_certificate(
    lag1: int = 256,
    lag2: int = 255,
    *,
    snr_grid_db: Sequence[float] = (0.0, 5.0, 10.0, 20.0, 25.0, 30.0, 35.0, 40.0),
    n_trials: int = 4096,
    min_reliability_cp95_lb: float = 0.99,
    min_z_margin_sigma: float = 5.0,
    seed_idx: int = 0,
    true_nu_rad: float = 0.015,
) -> dict[str, Any]:
    """Provenance Certificate B: Empirical noisy coverage of CRT(lag1, lag2) under AWGN.

    STRICTLY SEPARATE from the algebraic existence certificate:
    - Evaluates exact cycle-slip threshold `|m2*eps1 - m1*eps2| < pi` (`~ |eps1 - eps2| < pi/256`).
    - Model 1 (`independent_lag_pilot`): single-slot known-pilot half-window phase variance
      `sigma_eps^2 = sigma^2 / (2 * lag1)`, giving `sigma_{eps1 - eps2} = sigma / sqrt(lag1)`
      (reproducing `0.196s @ 0dB, 0.621s @ 10dB, 1.963s @ 20dB, 6.209s @ 30dB` for `lag1=256`).
    - Model 2 (`overlapping_waveform_pair`): actual length-`W = 2*lag1` complex AWGN pair
      `c[t] = conj(F_u[t]) * F_v[t]` with shared unit-modulus pilot (`|p|=1`) and two-lag
      correlations at `m1 = lag1` and `m2 = lag2` (capturing both `2*sigma^2 + sigma^4`
      product noise AND sample overlap between `m1` and `m2`!).
    - Declares `>= 30 dB` (or lowest grid point passing BOTH empirical CP95 LB >= 0.99
      AND analytical `z_margin >= 5.0`) as `HIGH_SNR_ONLY`; lower SNRs are explicitly
      tagged `UNCERTIFIED_CYCLE_SLIP_RISK`.
    """
    m1, m2 = int(lag1), int(lag2)
    g, u, v = _extended_gcd(m1, m2)
    if g != 1:
        raise ValueError(f"CRT requires coprime lags, got gcd({m1}, {m2})={g}")
    n = int(n_trials)
    if n < 64:
        raise ValueError(f"n_trials must be >= 64, got {n}")
    if m1 < 4 or m2 < 3 or m2 >= m1:
        raise ValueError(f"Expected 3 <= lag2 < lag1, got ({m1}, {m2})")

    rng_ind = _derive_rng("crt_noisy_ind", seed_idx)
    rng_wav = _derive_rng("crt_noisy_wav", seed_idx)

    # Exact noiseless reference cycle integer for true_nu_rad
    phi1_true = wrap_principal_neg_pi_to_pi(float(m1) * float(true_nu_rad))
    k_true = int(round((float(m1) * float(true_nu_rad) - phi1_true) / TWO_PI))
    nu_true_wrapped = wrap_principal_neg_pi_to_pi(float(true_nu_rad))

    # Fixed unit-modulus pilot of length W = 2*m1
    w = 2 * m1
    rng_pil = _derive_rng("crt_noisy_pilot", seed_idx)
    pil_k = rng_pil.integers(0, 4, size=w)
    pilot = np.exp(1j * 0.5 * math.pi * pil_k.astype(np.float64))
    tau = np.arange(w, dtype=np.float64) - 0.5 * float(w - 1)
    sig_u = pilot.astype(np.complex128)
    sig_v = (pilot * np.exp(1j * float(true_nu_rad) * tau)).astype(np.complex128)

    # Exact analytical slip threshold (on single-lag difference |eps1 - eps2|)
    slip_halfwidth_rad = float(math.pi / float(m1))
    rows: list[dict[str, Any]] = []
    certified_snrs: list[float] = []

    for snr_db in snr_grid_db:
        snr = float(snr_db)
        sigma2 = float(10.0 ** (-snr / 10.0))
        sigma = math.sqrt(sigma2)
        sigma_iq = math.sqrt(0.5 * sigma2)

        # --- Model 1: Independent-lag known-pilot phase model ---
        # Each lag averages m1 samples with complex noise var sigma^2 -> phase var = sigma^2 / (2*m1)
        sigma_eps = math.sqrt(sigma2 / (2.0 * float(m1)))
        sigma_diff_ind = math.sqrt(2.0) * sigma_eps  # = sigma / sqrt(m1)
        z_margin_ind = float(slip_halfwidth_rad / sigma_diff_ind)
        analytical_success_ind = float(math.erf(z_margin_ind / math.sqrt(2.0)))

        eps1 = rng_ind.normal(0.0, sigma_eps, size=n)
        eps2 = rng_ind.normal(0.0, sigma_eps, size=n)
        phi1_noisy = wrap_principal_neg_pi_to_pi_array(float(m1) * float(true_nu_rad) + eps1)
        phi2_noisy = wrap_principal_neg_pi_to_pi_array(float(m2) * float(true_nu_rad) + eps2)
        k_hat_ind, nu_ref_ind = _reconstruct_crt_refined_cycle(phi1_noisy, phi2_noisy, m1, m2, u, v)
        # Check exact cycle match (modulo m1 wrap consistency)
        err_ind = np.abs(wrap_principal_neg_pi_to_pi_array(nu_ref_ind - nu_true_wrapped))
        ok_ind = int(np.sum((k_hat_ind == k_true) & (err_ind < slip_halfwidth_rad)))
        slip_rate_ind = float(1.0 - ok_ind / float(n))
        cp95_lb_ind = clopper_pearson_one_sided_lower(ok_ind, n, alpha=0.05)

        # --- Model 2: Actual overlapping-lag complex AWGN waveform pair (chunked) ---
        ok_wav = 0
        nu_errs_wav: list[float] = []
        chunk = 256
        n_overlap_1 = w - m1
        n_overlap_2 = w - m2
        for start in range(0, n, chunk):
            bs = min(chunk, n - start)
            nu_noise = rng_wav.normal(0.0, sigma_iq, size=(bs, w)) + 1j * rng_wav.normal(0.0, sigma_iq, size=(bs, w))
            nv_noise = rng_wav.normal(0.0, sigma_iq, size=(bs, w)) + 1j * rng_wav.normal(0.0, sigma_iq, size=(bs, w))
            fu = sig_u[None, :] + nu_noise
            fv = sig_v[None, :] + nv_noise
            c_seq = np.conj(fu) * fv
            r1 = np.sum(np.conj(c_seq[:, :n_overlap_1]) * c_seq[:, m1:], axis=-1)
            r2 = np.sum(np.conj(c_seq[:, :n_overlap_2]) * c_seq[:, m2:], axis=-1)
            p1_w = np.angle(r1)
            p2_w = np.angle(r2)
            # Wrap into [-pi, pi) canonically
            p1_w = wrap_principal_neg_pi_to_pi_array(p1_w)
            p2_w = wrap_principal_neg_pi_to_pi_array(p2_w)
            k_hat_w, nu_ref_w = _reconstruct_crt_refined_cycle(p1_w, p2_w, m1, m2, u, v)
            err_w = np.abs(wrap_principal_neg_pi_to_pi_array(nu_ref_w - nu_true_wrapped))
            ok_wav += int(np.sum((k_hat_w == k_true) & (err_w < slip_halfwidth_rad)))
            nu_errs_wav.append(float(np.mean(err_w)))
        slip_rate_wav = float(1.0 - ok_wav / float(n))
        cp95_lb_wav = clopper_pearson_one_sided_lower(ok_wav, n, alpha=0.05)

        # Conservative joint certification criterion: BOTH models pass CP95 LB and analytical z_margin
        passed_snr = bool(
            cp95_lb_ind >= float(min_reliability_cp95_lb)
            and cp95_lb_wav >= float(min_reliability_cp95_lb)
            and z_margin_ind >= float(min_z_margin_sigma)
        )
        if passed_snr:
            certified_snrs.append(snr)

        rows.append(
            {
                "snr_db": snr,
                "sigma2_complex_total": sigma2,
                "slip_halfwidth_rad": slip_halfwidth_rad,
                "independent_lag_model": {
                    "sigma_diff_rad": sigma_diff_ind,
                    "z_margin_sigma": z_margin_ind,
                    "analytical_no_slip_prob": analytical_success_ind,
                    "empirical_no_slip_count": ok_ind,
                    "n_trials": n,
                    "empirical_cycle_slip_rate": slip_rate_ind,
                    "no_slip_cp95_lower_bound": cp95_lb_ind,
                },
                "overlapping_waveform_model": {
                    "window_len_W": w,
                    "overlap_samples_lag1": n_overlap_1,
                    "overlap_samples_lag2": n_overlap_2,
                    "empirical_no_slip_count": ok_wav,
                    "n_trials": n,
                    "empirical_cycle_slip_rate": slip_rate_wav,
                    "no_slip_cp95_lower_bound": cp95_lb_wav,
                    "mean_abs_nu_err_rad": float(np.mean(nu_errs_wav)),
                },
                "coverage_status": "CERTIFIED_HIGH_SNR_ONLY" if passed_snr else "UNCERTIFIED_CYCLE_SLIP_RISK",
            }
        )

    min_cert_snr = float(min(certified_snrs)) if certified_snrs else None
    cert_payload = f"NOISY_CRT|{m1}|{m2}|{n}|{list(snr_grid_db)}|{seed_idx}|{true_nu_rad}"
    return {
        "certificate_id": f"CRT_{m1}_{m2}_NOISY_COVERAGE_EMPIRICAL",
        "certificate_type": "EMPIRICAL_NOISY_COVERAGE_SEPARATE_FROM_ALGEBRA",
        "provenance_sha256": hashlib.sha256(cert_payload.encode("utf-8")).hexdigest(),
        "lag1_samples": m1,
        "lag2_samples": m2,
        "time_unit": TIME_UNIT,
        "principal_branch": PRINCIPAL_BRANCH_LABEL,
        "complex_variance_convention": "CN(0, sigma^2), Re/Im ~ N(0, sigma^2/2), E[|p|^2]=1",
        "true_nu_rad_per_sample": float(true_nu_rad),
        "n_trials_per_snr": n,
        "min_reliability_cp95_lb_gate": float(min_reliability_cp95_lb),
        "min_z_margin_sigma_gate": float(min_z_margin_sigma),
        "derived_from_algebraic_crt": False,
        "certifies_algebraic_uniqueness": False,
        "minimum_certified_snr_db": min_cert_snr,
        "high_snr_label": (
            f"HIGH_SNR_ONLY (>={min_cert_snr:.0f} dB)"
            if min_cert_snr is not None
            else "UNCERTIFIED_ALL_TESTED_SNRS"
        ),
        "certifies_below_30db": bool(min_cert_snr is not None and min_cert_snr < 30.0),
        "snr_coverage_table": rows,
        "note": (
            "Provenance is strictly decoupled from algebraic CRT existence: exact Bezout "
            "invertibility does NOT imply noisy coverage. Below 30 dB, cycle slips violate "
            "high-reliability coverage; prefer full-W MF (4/3 * (1 - 1/W^2) lower CRB variance)."
        ),
    }


def build_cfo_provenance_bundle(
    *,
    window_len: int = DEFAULT_WINDOW_LEN,
    crt_n_trials: int = 4096,
    error_margin_rad: float = 0.0,
) -> dict[str, Any]:
    """Assemble the complete CFO safe half-width contract and separated CRT certificates."""
    geom = build_two_half_geometry_contract(window_len, error_margin_rad=error_margin_rad)
    half = int(geom["half_len_H"])
    alg_cert = build_crt_algebraic_certificate(lag1=half, lag2=half - 1)
    noisy_cert = build_crt_noisy_coverage_certificate(
        lag1=half,
        lag2=half - 1,
        n_trials=crt_n_trials,
    )
    q4_pos_pi = reject_q4_silent_alias(+math.pi)
    q4_neg_pi = reject_q4_silent_alias(-math.pi)
    q4_half_pi = reject_q4_silent_alias(0.5 * math.pi)
    q4_aligned = reject_q4_silent_alias(0.02, start_samples=(512, 2048, 3584, 5632))
    q4_alone = reject_q4_silent_alias(None, q4_omega_hat_rad=0.0)
    return {
        "schema_version": "stage22_cfo_safe_halfwidth_v1",
        "domain_prefix": PACKAGE_DOMAIN_PREFIX,
        "two_half_geometry_contract": geom,
        "legacy_0p05_admission_verdict": admit_two_half_cfo(
            LEGACY_ABS_CFO_ADMISSION_RAD, delta_t_samples=float(half)
        ),
        "boundary_pi_over_256_verdict": admit_two_half_cfo(
            math.pi / float(half), delta_t_samples=float(half)
        ),
        "q4_non_silent_rejection_examples": {
            "plus_pi": q4_pos_pi,
            "minus_pi": q4_neg_pi,
            "plus_half_pi": q4_half_pi,
            "aligned_block128_starts": q4_aligned,
            "q4_alone_zero_estimate": q4_alone,
        },
        "crt_certificates_strictly_separated": {
            "algebraic_existence_certificate": alg_cert,
            "noisy_coverage_certificate": noisy_cert,
            "provenance_disjoint": bool(
                alg_cert["certificate_id"] != noisy_cert["certificate_id"]
                and alg_cert["provenance_sha256"] != noisy_cert["provenance_sha256"]
                and alg_cert["certifies_noisy_coverage"] is False
                and noisy_cert["derived_from_algebraic_crt"] is False
            ),
        },
    }


# =============================================================================
# 6. GLRT v2.1-W Parameterized Safe Half-Width & P2-E Branch-Aware Dyadic Ladder
# =============================================================================


def cfo_safe_halfwidth(lag_samples: int) -> float:
    """Exact alias-free CFO half-width `pi / lag_samples` (rad/sample) for a given lag.

    Canonical values:
    - `lag_samples = 256` (Stage 22 1B-T two-half `W=512`): `pi / 256 ~= 0.0122718 rad/sample`
    - `lag_samples = 64`  (802.11a Moose L-LTF): `pi / 64 ~= 0.0490874 rad/sample`
    - `lag_samples = 16`  (802.11a Schmidl-Cox L-STF): `pi / 16 ~= 0.1963495 rad/sample`
    """
    lag = int(lag_samples)
    if lag < 1:
        raise ValueError(f"lag_samples must be >= 1, got {lag_samples!r}")
    return float(math.pi / float(lag))


def _dyadic_lags_for_window(window_len: int) -> tuple[int, ...]:
    w = int(window_len)
    if w < 4:
        raise ValueError(f"window_len must be >= 4, got {window_len!r}")
    max_lag = w // 2
    lags: list[int] = []
    lag = 1
    while lag <= max_lag:
        lags.append(lag)
        lag *= 2
    return tuple(lags)


def _dyadic_unwrap_single_branch(
    c_branch: np.ndarray,
    lags: tuple[int, ...],
    tau: np.ndarray,
    *,
    refine_newton_steps: int = 4,
    eps: float = 1e-12,
) -> tuple[float, float, list[dict[str, float]]]:
    """Coarse-to-fine dyadic autocorrelation phase unwrapper on a single branch `q in {+1, -1}`."""
    w = int(c_branch.size)
    trace: list[dict[str, float]] = []
    nu_hat = 0.0
    for idx, lag in enumerate(lags):
        r_lag = complex(np.vdot(c_branch[: w - lag], c_branch[lag:]))
        psi_lag = float(math.atan2(r_lag.imag, r_lag.real)) if abs(r_lag) > eps else 0.0
        if idx == 0:
            nu_hat = float(wrap_principal_neg_pi_to_pi(psi_lag / float(lag)))
        else:
            pred = float(lag) * nu_hat
            delta_psi = float(wrap_principal_neg_pi_to_pi(psi_lag - pred))
            nu_hat = float(wrap_principal_neg_pi_to_pi(nu_hat + delta_psi / float(lag)))
        trace.append(
            {
                "lag": float(lag),
                "abs_r_lag": float(abs(r_lag)),
                "psi_lag_rad": psi_lag,
                "nu_hat_rad": nu_hat,
            }
        )

    # Safeguarded local Newton polish strictly inside the dyadic basin (|step| <= pi / W)
    max_step = math.pi / float(max(w, 1))
    tau2 = tau * tau

    def _eval_j(nu_val: float) -> tuple[np.ndarray, complex, float]:
        ph = -nu_val * tau
        se = c_branch * (np.cos(ph) + 1j * np.sin(ph))
        s0 = complex(np.sum(se))
        return se, s0, float(s0.real * s0.real + s0.imag * s0.imag)

    se, s0, j_cur = _eval_j(nu_hat)
    for _ in range(max(0, int(refine_newton_steps))):
        s1 = complex(np.sum((-1j * tau) * se))
        s2 = complex(np.sum((-tau2) * se))
        j1 = 2.0 * (s0.real * s1.real + s0.imag * s1.imag)
        j2 = 2.0 * ((s1.real * s1.real + s1.imag * s1.imag) + (s0.real * s2.real + s0.imag * s2.imag))
        if j2 >= -eps:
            break
        step = max(-max_step, min(max_step, j1 / j2))
        nu_cand = float(wrap_principal_neg_pi_to_pi(nu_hat - step))
        se_c, s0_c, j_c = _eval_j(nu_cand)
        if j_c >= j_cur:
            nu_hat, se, s0, j_cur = nu_cand, se_c, s0_c, j_c
        else:
            break

    return float(nu_hat), float(j_cur), trace


def unwrap_branch_aware_dyadic_ladder(
    c_seq: np.ndarray,
    *,
    window_len: int | None = None,
    lags: Sequence[int] | None = None,
    refine_newton_steps: int = 4,
    eps: float = 1e-12,
) -> tuple[float, int, dict[str, Any]]:
    """P2-E branch-aware dyadic ladder (`lags = 2**k <= W // 2`) over `q in {+1, -1}`.

    Avoids the `>= 30 dB` CRT(256, 255) cycle-slip cliff by recursively unwrapping from
    `lag = 1` up to `2**k <= W // 2` on both two-half jump branches `q = +1` (no sign flip)
    and `q = -1` (half-window `pi` jump), selecting `(nu_hat, q_hat)` by coherent MF energy
    `J(nu, q) = |sum_t c^(q)[t] exp(-i nu tau[t])|^2`.
    """
    arr = np.asarray(c_seq, dtype=np.complex128).reshape(-1)
    w = int(arr.size) if window_len is None else int(window_len)
    if w < 4:
        raise ValueError(f"window_len must be >= 4, got {w}")
    if arr.size != w:
        raise ValueError(f"c_seq length {arr.size} != window_len {w}")
    if not np.all(np.isfinite(arr.real)) or not np.all(np.isfinite(arr.imag)):
        raise ValueError("c_seq contains non-finite values")

    if lags is None:
        lag_tuple = _dyadic_lags_for_window(w)
    else:
        lag_tuple = tuple(sorted({int(l) for l in lags}))
        if not lag_tuple or lag_tuple[0] < 1 or lag_tuple[-1] > (w // 2):
            raise ValueError(f"All lags must satisfy 1 <= lag <= W // 2 ({w // 2}), got {lag_tuple}")

    half = w // 2
    tau = np.arange(w, dtype=np.float64) - 0.5 * float(w - 1)
    c_pos = arr
    c_neg = arr.copy()
    c_neg[half:] = -c_neg[half:]

    nu_pos, j_pos, trace_pos = _dyadic_unwrap_single_branch(
        c_pos, lag_tuple, tau, refine_newton_steps=refine_newton_steps, eps=eps
    )
    nu_neg, j_neg, trace_neg = _dyadic_unwrap_single_branch(
        c_neg, lag_tuple, tau, refine_newton_steps=refine_newton_steps, eps=eps
    )

    if j_neg > j_pos:
        q_hat = -1
        nu_hat = nu_neg
        trace_win = trace_neg
    else:
        q_hat = +1
        nu_hat = nu_pos
        trace_win = trace_pos

    mf_contrast = float(abs(j_pos - j_neg) / max(j_pos + j_neg, eps))
    diag: dict[str, Any] = {
        "window_len": int(w),
        "lags": list(lag_tuple),
        "branch_selected": int(q_hat),
        "nu_hat_rad": float(nu_hat),
        "nu_by_branch": {"+1": float(nu_pos), "-1": float(nu_neg)},
        "j_by_branch": {"+1": float(j_pos), "-1": float(j_neg)},
        "mf_branch_contrast": mf_contrast,
        "dyadic_trace_win": trace_win,
    }
    return float(nu_hat), int(q_hat), diag


def build_dyadic_noisy_coverage_certificate(
    *,
    window_len: int = DEFAULT_WINDOW_LEN,
    snr_grid_db: Sequence[float] = (0.0, 5.0, 10.0, 20.0),
    n_trials: int = 512,
    true_nu_rad: float = 0.025,
    true_q: int = -1,
    slip_tol_rad: float | None = None,
    min_reliability_cp95_lb: float = 0.99,
    seed_idx: int = 0,
) -> dict[str, Any]:
    """Empirical noisy-coverage certificate for `unwrap_branch_aware_dyadic_ladder` (`>= 0 dB`)."""
    w = int(window_len)
    n = int(n_trials)
    if true_q not in (-1, +1):
        raise ValueError(f"true_q must be +1 or -1, got {true_q!r}")
    half = w // 2
    tau = np.arange(w, dtype=np.float64) - 0.5 * float(w - 1)
    tol = float(math.pi / float(w)) if slip_tol_rad is None else float(slip_tol_rad)
    lags = _dyadic_lags_for_window(w)

    rows: list[dict[str, Any]] = []
    certified_snrs: list[float] = []
    for snr_db in snr_grid_db:
        snr = float(snr_db)
        sigma2 = float(10.0 ** (-snr / 10.0))
        sigma_iq = math.sqrt(0.5 * sigma2)
        tag = f"{PACKAGE_DOMAIN_PREFIX}|DYADIC_NOISY|W{w}|q{true_q}|snr{snr:.1f}|n{n}|s{int(seed_idx)}"
        seed = int.from_bytes(hashlib.sha256(tag.encode("utf-8")).digest()[:16], "big")
        rng = np.random.Generator(np.random.PCG64(seed))

        ok_cnt = 0
        nu_errs: list[float] = []
        for _ in range(n):
            phi0 = float(rng.uniform(-math.pi, math.pi))
            p_bits = rng.integers(0, 4, size=w)
            pilot = np.exp(1j * (0.25 * math.pi + 0.5 * math.pi * p_bits))
            nu_u = rng.normal(0.0, sigma_iq, size=w) + 1j * rng.normal(0.0, sigma_iq, size=w)
            nu_v = rng.normal(0.0, sigma_iq, size=w) + 1j * rng.normal(0.0, sigma_iq, size=w)
            f_u = pilot + nu_u
            sig_v = pilot * np.exp(1j * (phi0 + float(true_nu_rad) * tau))
            if true_q < 0:
                sig_v[half:] = -sig_v[half:]
            f_v = sig_v + nu_v
            c_seq = np.conj(f_u) * f_v
            nu_hat, q_hat, _ = unwrap_branch_aware_dyadic_ladder(c_seq, window_len=w, lags=lags)
            err = abs(float(wrap_principal_neg_pi_to_pi(nu_hat - float(true_nu_rad))))
            nu_errs.append(err)
            if q_hat == true_q and err <= tol:
                ok_cnt += 1

        cp95_lb = clopper_pearson_one_sided_lower(ok_cnt, n, alpha=0.05)
        passed_snr = bool(cp95_lb >= float(min_reliability_cp95_lb))
        if passed_snr:
            certified_snrs.append(snr)
        rows.append(
            {
                "snr_db": snr,
                "sigma2_complex_total": sigma2,
                "n_trials": n,
                "ok_count": int(ok_cnt),
                "empirical_slip_or_branch_err_rate": float(1.0 - ok_cnt / float(max(1, n))),
                "no_slip_cp95_lower_bound": float(cp95_lb),
                "mean_abs_nu_err_rad": float(np.mean(nu_errs)) if nu_errs else 0.0,
                "max_abs_nu_err_rad": float(np.max(nu_errs)) if nu_errs else 0.0,
                "coverage_status": "CERTIFIED_DYADIC_NOISY" if passed_snr else "UNCERTIFIED_LOW_SNR",
            }
        )

    min_cert_snr = float(min(certified_snrs)) if certified_snrs else None
    cert_payload = f"DYADIC_NOISY|{w}|{list(lags)}|{n}|{list(snr_grid_db)}|{seed_idx}|{true_nu_rad}|{true_q}"
    return {
        "certificate_id": f"DYADIC_LADDER_W{w}_NOISY_COVERAGE_EMPIRICAL",
        "certificate_type": "EMPIRICAL_NOISY_COVERAGE_SEPARATE_FROM_ALGEBRA",
        "provenance_sha256": hashlib.sha256(cert_payload.encode("utf-8")).hexdigest(),
        "window_len_W": w,
        "lags": list(lags),
        "true_nu_rad_per_sample": float(true_nu_rad),
        "true_q": int(true_q),
        "slip_tol_rad": float(tol),
        "n_trials_per_snr": n,
        "min_reliability_cp95_lb_gate": float(min_reliability_cp95_lb),
        "derived_from_algebraic_crt": False,
        "certifies_algebraic_uniqueness": False,
        "minimum_certified_snr_db": min_cert_snr,
        "snr_coverage_table": rows,
    }


__all__ = [
    "PRINCIPAL_BRANCH_LABEL",
    "TIME_UNIT",
    "admit_two_half_cfo",
    "build_cfo_provenance_bundle",
    "build_crt_algebraic_certificate",
    "build_crt_noisy_coverage_certificate",
    "build_dyadic_noisy_coverage_certificate",
    "build_two_half_geometry_contract",
    "cfo_safe_halfwidth",
    "clopper_pearson_one_sided_lower",
    "q4_alias_class",
    "q4_naive_fold_estimate",
    "reject_q4_silent_alias",
    "two_half_complex_period",
    "two_half_safe_halfwidth",
    "unwrap_branch_aware_dyadic_ladder",
    "wrap_principal_neg_pi_to_pi",
    "wrap_principal_neg_pi_to_pi_array",
]
