"""Empirical GLRT Calibration Suite for Stage 22 Dot2API #58 Amendment #4.

Explicitly fixes:
- Time units: `discrete_baseband_samples`, centered grid `tau[t] = t - (W-1)/2`.
- Complex variance convention: proper circularly symmetric AWGN `CN(0, sigma^2)` with
  `Re, Im ~ iid N(0, sigma^2 / 2)`, `E[|n|^2] = sigma^2`, `E[n^2] = 0`, unit-modulus
  pilot `E[|p|^2] = 1.0`, `sigma^2 = 10^(-SNR_dB / 10)` (NOT real-component `sigma^2 / 2`).
- Normalization: `S(nu, q) = (1/W) * sum_{t=0}^{W-1} c^(q)[t] * exp(-i * nu * tau[t])`,
  where `c[t] = conj(F_u[t]) * F_v[t]` and `c^(q)[t] = c[t] * q^(1_{t >= W/2})`, `q in {+1, -1}`.

Simulates the candidate heuristic threshold:
    tau_cand(sigma2_hat, W) = max(0.25, 3.0 * sqrt((2*sigma2_hat + sigma2_hat^2) * ln(16*W) / W))
across `{0, 5, 10, 20} dB` x `{valid_single_peak, null_noise, dual_peak, colored_noise,
aliased_pi_128, witness_H, witness_C}` using independent calibration and evaluation splits
(deterministic SHA-256 -> PCG64 seeding), explicitly measuring:
1. Sub-exponential product noise tails (Laplace `b = sigma^2 / 2`, excess kurtosis, and
   matched-variance complex Gaussian control vs. true product noise);
2. Post-peak-1 conditional peak-2 distribution vs. unconditional residual/max distribution
   (plus `8W`-FFT bin correlation and effective independent trial count);
3. Same-root plug-in `sigma2_hat` estimation bias and interferer-absorption variance masking
   vs. oracle-known `sigma^2`;
4. Empirical false-admission (GLRT-only AND joint 4-part gate), missed-detection, coverage,
   calibrated quantile thresholds (q95/q99/q995 + finite-sample order-statistic bound),
   Bernstein sub-exponential comparison threshold, and fail-closed `UNCERTIFIED` tagging.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any, Sequence

import numpy as np

from . import (
    DEFAULT_FFT_MULT,
    DEFAULT_WINDOW_LEN,
    LEGACY_ABS_CFO_ADMISSION_RAD,
    PACKAGE_DOMAIN_PREFIX,
)
from .cfo_safe_halfwidth import (
    PRINCIPAL_BRANCH_LABEL,
    TIME_UNIT,
    admit_two_half_cfo,
    build_cfo_provenance_bundle,
    clopper_pearson_one_sided_lower,
    wrap_principal_neg_pi_to_pi_array,
)

SNR_GRID_DB: tuple[float, ...] = (0.0, 5.0, 10.0, 20.0)
REGIME_NAMES: tuple[str, ...] = (
    "valid_single_peak",
    "null_noise",
    "dual_peak",
    "colored_noise",
    "aliased_pi_128",
    "witness_H",
    "witness_C",
)

# Locked admission gate parameters (matching Round-3 H1 / A3 D3 contract)
CANDIDATE_FLOOR: float = 0.25
CANDIDATE_Z_MULT: float = 3.0
MIN_PRIMARY_AMP: float = 0.35
MIN_MF_B_CONTRAST: float = 0.10
MIN_PILOT_FLATNESS_TMPL: float = 0.80
COLORED_NOISE_AR1_RHO: float = 0.75
WITNESS_C_AMP: float = 0.485
WITNESS_C_OFFSET_RAD: float = 0.25
DUAL_PEAK_OFFSET_RAD: float = 0.31
ALIASED_PI_128_NU_RAD: float = math.pi / 128.0
WITNESS_H_PERIOD: int = 128
WITNESS_H_TRUE_NU_RAD: float = 0.024 - (2.0 * math.pi / float(WITNESS_H_PERIOD))
MAX_ALLOWED_ERROR_RATE: float = 0.05

# Explicit machine-readable convention & caveat block
GLRT_CONVENTIONS: dict[str, Any] = {
    "time_unit": TIME_UNIT,
    "angular_frequency_unit": "rad_per_sample",
    "principal_branch": PRINCIPAL_BRANCH_LABEL,
    "window_len_W": DEFAULT_WINDOW_LEN,
    "half_len_H": DEFAULT_WINDOW_LEN // 2,
    "centered_tau_definition": "tau[t] = t - (W - 1) / 2 for t in {0, ..., W - 1}",
    "fft_oversampling_mult": DEFAULT_FFT_MULT,
    "fft_bins_per_branch": DEFAULT_FFT_MULT * DEFAULT_WINDOW_LEN,
    "total_search_bins_2_branches": 2 * DEFAULT_FFT_MULT * DEFAULT_WINDOW_LEN,
    "mainlobe_exclusion_formula": "4 * pi / W (2 full DFT bins = 16 zero-padded 8W-FFT bins)",
    "mainlobe_exclusion_halfwidth_rad": float(4.0 * math.pi / float(DEFAULT_WINDOW_LEN)),
    "pilot_power_normalization": "mean_t |p[t]|^2 = 1.0 (E_s = 1.0)",
    "complex_variance_convention": (
        "Proper circularly symmetric complex AWGN: n[t] ~ CN(0, sigma^2), meaning "
        "Re(n[t]), Im(n[t]) ~ iid N(0, sigma^2 / 2), E[|n[t]|^2] = sigma^2, E[n[t]^2] = 0. "
        "SNR_dB = 10 * log10(E_s / sigma^2) => sigma^2 = 10^(-SNR_dB / 10). "
        "WARNING: per-quadrature real variance is sigma^2 / 2, NOT sigma^2."
    ),
    "cross_correlation_normalization": (
        "c[t] = conj(F_u[t]) * F_v[t]; c^(q)[t] = c[t] * q^(1_{t >= W/2}), q in {+1, -1}; "
        "S(nu, q) = (1/W) * sum_{t=0}^{W-1} c^(q)[t] * exp(-i * nu * tau[t])."
    ),
    "signal_plus_noise_product_moments": {
        "linear_gaussian_term_var": "2 * sigma^2",
        "bilinear_product_term_var": "sigma^4",
        "total_noise_var_per_sample": "2 * sigma^2 + sigma^4",
        "total_expected_power_E_abs_c2": "(1 + sigma^2)^2",
        "pure_null_noise_var_per_sample": "sigma^4 (NOT 2*sigma^2 + sigma^4)",
        "product_real_part_marginal": "Exact Laplace(0, b = sigma^2 / 2), var = sigma^4 / 2, excess kurtosis = 3.0",
    },
    "candidate_threshold_formula": (
        "max(0.25, 3.0 * sqrt((2 * sigma2_hat + sigma2_hat^2) * ln(16 * W) / W))"
    ),
    "nominal_alpha_claim": (
        "NONE: the candidate formula is an uncalibrated statistic lacking a nominal level alpha "
        "because (i) product noise has sub-exponential Laplace tails omitted by the sqrt term, "
        "(ii) 8W-FFT bins overlap and post-peak-1 conditioning shifts peak-2, "
        "(iii) same-root plug-in sigma2_hat is random and absorbs interferer power, and "
        "(iv) max(0.25, ...) together with high 0 dB sqrt(~0.689) admits strong dual peaks/Witness C."
    ),
    "plugin_sigma2_estimator": (
        "P_res_adj = (W / (W - 2)) * mean_t |c^(q1)[t] - a1_hat * exp(i * nu1_hat * tau[t])|^2; "
        "sigma2_hat = max(0, sqrt(1 + max(0, P_res_adj)) - 1)."
    ),
    "bernstein_subexp_reference_formula": (
        "max(0.25, sqrt(2*(2*s2 + s2^2)*ln(16*W)/W) + (s2*ln(16*W)/W))"
    ),
}


def _derive_rng(split: str, regime: str, snr_db: float, stream: str, seed_idx: int = 0) -> np.random.Generator:
    tag = f"{PACKAGE_DOMAIN_PREFIX}|{split}|{regime}|snr{snr_db:.1f}|{stream}|r{int(seed_idx):06d}"
    seed = int.from_bytes(hashlib.sha256(tag.encode("utf-8")).digest()[:16], "big")
    return np.random.Generator(np.random.PCG64(seed))


def clopper_pearson_one_sided_upper(k_bad: int, n_total: int, alpha: float = 0.05) -> float:
    """Exact one-sided Clopper-Pearson upper bound = 1 - lower(n - k, n, alpha)."""
    if n_total <= 0:
        return 1.0
    if k_bad >= n_total:
        return 1.0
    if k_bad <= 0:
        return float(1.0 - (alpha ** (1.0 / float(n_total))))
    return float(1.0 - clopper_pearson_one_sided_lower(n_total - k_bad, n_total, alpha=alpha))


def candidate_threshold(
    sigma2: np.ndarray | float,
    window_len: int = DEFAULT_WINDOW_LEN,
    *,
    floor: float = CANDIDATE_FLOOR,
    z_mult: float = CANDIDATE_Z_MULT,
    fft_mult: int = DEFAULT_FFT_MULT,
) -> np.ndarray | float:
    """Evaluate `max(floor, z_mult * sqrt((2*s2 + s2^2) * ln(2*fft_mult*W) / W))`."""
    w = float(window_len)
    log_term = math.log(float(2 * int(fft_mult) * int(window_len))) / w
    if np.ndim(sigma2) == 0:
        s2 = max(0.0, float(sigma2))
        val = float(z_mult) * math.sqrt((2.0 * s2 + s2 * s2) * log_term)
        return float(max(float(floor), val))
    s2_arr = np.maximum(0.0, np.asarray(sigma2, dtype=np.float64))
    val_arr = float(z_mult) * np.sqrt((2.0 * s2_arr + s2_arr * s2_arr) * log_term)
    return np.maximum(float(floor), val_arr)


def bernstein_subexp_threshold(
    sigma2: np.ndarray | float,
    window_len: int = DEFAULT_WINDOW_LEN,
    *,
    floor: float = CANDIDATE_FLOOR,
    fft_mult: int = DEFAULT_FFT_MULT,
) -> np.ndarray | float:
    """Comparison Bernstein threshold adding a linear sub-exponential tail term `s2 * ln(16W)/W`."""
    w = float(window_len)
    log_term = math.log(float(2 * int(fft_mult) * int(window_len))) / w
    if np.ndim(sigma2) == 0:
        s2 = max(0.0, float(sigma2))
        raw = math.sqrt(2.0 * (2.0 * s2 + s2 * s2) * log_term) + s2 * log_term
        return float(max(float(floor), raw))
    s2_arr = np.maximum(0.0, np.asarray(sigma2, dtype=np.float64))
    raw_arr = np.sqrt(2.0 * (2.0 * s2_arr + s2_arr * s2_arr) * log_term) + s2_arr * log_term
    return np.maximum(float(floor), raw_arr)


def plugin_sigma2_from_residual_power(p_res: np.ndarray, window_len: int = DEFAULT_WINDOW_LEN) -> np.ndarray:
    """Solve `2*s2 + s2^2 = (W / (W - 2)) * P_res` for `s2 >= 0` (exact quadratic inverse)."""
    w = float(window_len)
    df_scale = w / max(1.0, w - 2.0)
    p_adj = np.maximum(0.0, np.asarray(p_res, dtype=np.float64) * df_scale)
    return np.maximum(0.0, np.sqrt(1.0 + p_adj) - 1.0)


def pilot_flatness_metric(p_tmpl: np.ndarray) -> float:
    """Known-template pilot flatness: `min_t |p_tmpl[t]|^2 / mean_t |p_tmpl[t]|^2`."""
    pwr = np.abs(np.asarray(p_tmpl, dtype=np.complex128)) ** 2
    mean_p = float(np.mean(pwr))
    if not math.isfinite(mean_p) or mean_p <= 0.0:
        return 0.0
    return float(np.min(pwr) / mean_p)


# =============================================================================
# 1. Vectorized 8W-FFT + 4 Safeguarded Newton Steps (Matching operators_s20c.py)
# =============================================================================


def _centered_tau(window_len: int) -> np.ndarray:
    return np.arange(int(window_len), dtype=np.float64) - 0.5 * float(int(window_len) - 1)


def _fft_freqs(n_fft: int) -> np.ndarray:
    return wrap_principal_neg_pi_to_pi_array(2.0 * math.pi * np.fft.fftfreq(int(n_fft)))


def _fft_newton_peak_np(
    seqs: np.ndarray,
    tau: np.ndarray,
    freqs: np.ndarray,
    *,
    n_fft_mult: int = DEFAULT_FFT_MULT,
    newton_steps: int = 4,
    eps: float = 1e-12,
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Vectorized 8W-FFT + 4 safeguarded Newton steps maximizing |sum seq[t] exp(-i nu tau[t])|^2.

    Returns `(nu_hat, s0_norm, j_unnorm, pow_spec_norm)` where `s0_norm = S(nu_hat)` has
    `1/W` normalization and `pow_spec_norm` is `|S(nu_k)|` across all `n_fft` bins.
    """
    n_batch, w = seqs.shape
    n_fft = int(n_fft_mult) * w
    max_step = math.pi / float(n_fft)
    tau2 = tau * tau

    # Phase correction note: numpy fft computes sum_t seq[t] exp(-i * 2*pi*k*t / n_fft),
    # which has the EXACT SAME magnitude spectrum as centered tau = t - (W-1)/2!
    spec = np.fft.fft(seqs, n=n_fft, axis=-1)
    mag_spec = np.abs(spec) / float(w)
    k_max = np.argmax(mag_spec, axis=-1)
    nu = freqs[k_max].copy()

    def _eval(nu_vec: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        ph = -nu_vec[:, None] * tau[None, :]
        se = seqs * (np.cos(ph) + 1j * np.sin(ph))
        s0 = np.sum(se, axis=-1)
        return se, s0, (s0.real * s0.real + s0.imag * s0.imag)

    se, s0, j_cur = _eval(nu)
    for _ in range(int(newton_steps)):
        s1 = np.sum((-1j * tau[None, :]) * se, axis=-1)
        s2 = np.sum((-tau2[None, :]) * se, axis=-1)
        j1 = 2.0 * (s0.real * s1.real + s0.imag * s1.imag)
        j2 = 2.0 * ((s1.real * s1.real + s1.imag * s1.imag) + (s0.real * s2.real + s0.imag * s2.imag))
        good_curv = j2 < -eps
        safe_j2 = np.where(good_curv, j2, -1.0)
        step = np.where(good_curv, np.clip(j1 / safe_j2, -max_step, max_step), 0.0)
        nu_cand = wrap_principal_neg_pi_to_pi_array(nu - step)
        se_cand, s0_cand, j_cand = _eval(nu_cand)
        accept = good_curv & (j_cand >= j_cur)
        nu = np.where(accept, nu_cand, nu)
        j_cur = np.where(accept, j_cand, j_cur)
        s0 = np.where(accept, s0_cand, s0)
        se = np.where(accept[:, None], se_cand, se)

    # Note: zero-batch guard not needed for positive batches; ensure finite
    s0_norm = s0 / float(w)
    return nu, s0_norm, j_cur, mag_spec


def _generate_ar1_complex_noise(
    rng: np.random.Generator,
    bs: int,
    w: int,
    sigma2: float,
    rho: float,
) -> np.ndarray:
    """Stationary proper complex AR(1) Gaussian noise with marginal E[|n[t]|^2] = sigma^2."""
    sigma_iq = math.sqrt(0.5 * sigma2)
    innov_scale = math.sqrt(1.0 - rho * rho)
    out = np.empty((bs, w), dtype=np.complex128)
    out[:, 0] = rng.normal(0.0, sigma_iq, size=bs) + 1j * rng.normal(0.0, sigma_iq, size=bs)
    re_w = rng.normal(0.0, sigma_iq * innov_scale, size=(bs, w - 1))
    im_w = rng.normal(0.0, sigma_iq * innov_scale, size=(bs, w - 1))
    w_arr = re_w + 1j * im_w
    for t in range(1, w):
        out[:, t] = rho * out[:, t - 1] + w_arr[:, t - 1]
    return out


def _generate_regime_batch(
    regime: str,
    snr_db: float,
    bs: int,
    w: int,
    tau: np.ndarray,
    rng: np.random.Generator,
) -> tuple[np.ndarray, float, np.ndarray, np.ndarray]:
    """Generate a batch of `(c_seq, pilot_flatness_tmpl, nu_true_primary, eta_real_samples)`.

    Returns:
    - `c_seq`: `[bs, w]` complex128 `conj(F_u) * F_v`.
    - `pilot_flatness_tmpl`: scalar known-template pilot flatness in `[0, 1]`.
    - `nu_true_primary`: `[bs]` true primary differential CFO in rad/sample (0.0 for null).
    - `eta_real_samples`: `[bs, w]` real part of centered additive noise `Re(exp(-i*theta)*eta)`
      for direct product-noise kurtosis & sub-exponential tail measurement.
    """
    sigma2 = float(10.0 ** (-float(snr_db) / 10.0))
    sigma_iq = math.sqrt(0.5 * sigma2)
    half = w // 2

    def _awgn(shape: tuple[int, ...]) -> np.ndarray:
        return rng.normal(0.0, sigma_iq, size=shape) + 1j * rng.normal(0.0, sigma_iq, size=shape)

    # Random base phase difference and random QPSK pilot pattern per realization
    phi_u = rng.uniform(-math.pi, math.pi, size=(bs, 1))
    phi_v = rng.uniform(-math.pi, math.pi, size=(bs, 1))
    dphi = phi_v - phi_u
    pil_k = rng.integers(0, 4, size=(bs, w))
    pilot = np.exp(1j * 0.5 * math.pi * pil_k.astype(np.float64))

    if regime == "valid_single_peak":
        nu_true = rng.uniform(-0.010, +0.010, size=bs)
        q_sign = rng.choice(np.array([1.0, -1.0]), size=(bs, 1))
        sig_u = pilot * np.exp(1j * phi_u)
        sig_v = pilot * np.exp(1j * (phi_v + nu_true[:, None] * tau[None, :]))
        sig_v[:, half:] *= q_sign
        fu = sig_u + _awgn((bs, w))
        fv = sig_v + _awgn((bs, w))
        c_seq = np.conj(fu) * fv
        c_clean = np.conj(sig_u) * sig_v
        eta_rot = (c_seq - c_clean) * np.exp(-1j * (dphi + nu_true[:, None] * tau[None, :]))
        eta_rot[:, half:] *= q_sign
        return c_seq, 1.0, nu_true, eta_rot.real

    if regime == "null_noise":
        fu = _awgn((bs, w))
        fv = _awgn((bs, w))
        c_seq = np.conj(fu) * fv
        return c_seq, 1.0, np.zeros(bs, dtype=np.float64), c_seq.real

    if regime == "dual_peak":
        # Unit-energy split: two equal coherent tones (each amplitude 1/sqrt(2)) on F_v
        nu_true = rng.uniform(-0.008, +0.008, size=bs)
        psi = rng.uniform(-math.pi, math.pi, size=(bs, 1))
        inv_sqrt2 = 1.0 / math.sqrt(2.0)
        sig_u = pilot * np.exp(1j * phi_u)
        sig_v = pilot * inv_sqrt2 * (
            np.exp(1j * (phi_v + nu_true[:, None] * tau[None, :]))
            + np.exp(1j * (psi + (nu_true[:, None] + DUAL_PEAK_OFFSET_RAD) * tau[None, :]))
        )
        fu = sig_u + _awgn((bs, w))
        fv = sig_v + _awgn((bs, w))
        c_seq = np.conj(fu) * fv
        c_clean = np.conj(sig_u) * sig_v
        return c_seq, 1.0, nu_true, (c_seq - c_clean).real

    if regime == "colored_noise":
        nu_true = rng.uniform(-0.010, +0.010, size=bs)
        sig_u = pilot * np.exp(1j * phi_u)
        sig_v = pilot * np.exp(1j * (phi_v + nu_true[:, None] * tau[None, :]))
        nu_c = _generate_ar1_complex_noise(rng, bs, w, sigma2, COLORED_NOISE_AR1_RHO)
        nv_c = _generate_ar1_complex_noise(rng, bs, w, sigma2, COLORED_NOISE_AR1_RHO)
        fu = sig_u + nu_c
        fv = sig_v + nv_c
        c_seq = np.conj(fu) * fv
        c_clean = np.conj(sig_u) * sig_v
        eta_rot = (c_seq - c_clean) * np.exp(-1j * (dphi + nu_true[:, None] * tau[None, :]))
        return c_seq, 1.0, nu_true, eta_rot.real

    if regime == "aliased_pi_128":
        # Exact 1-period two-half alias: Delta_t * nu = 256 * (pi/128) = 2*pi -> exp(i*2*pi) = 1
        nu_true = np.full(bs, ALIASED_PI_128_NU_RAD, dtype=np.float64)
        sig_u = pilot * np.exp(1j * phi_u)
        sig_v = pilot * np.exp(1j * (phi_v + nu_true[:, None] * tau[None, :]))
        fu = sig_u + _awgn((bs, w))
        fv = sig_v + _awgn((bs, w))
        c_seq = np.conj(fu) * fv
        c_clean = np.conj(sig_u) * sig_v
        eta_rot = (c_seq - c_clean) * np.exp(-1j * (dphi + nu_true[:, None] * tau[None, :]))
        return c_seq, 1.0, nu_true, eta_rot.real

    if regime == "witness_H":
        # Period-128 comb pilot with mean|p|^2 = 1.0 and min/mean = 0.0 < 0.80.
        # Produces exact unit-height alias replicas at nu_true + k * (2*pi/128), landing at +0.024.
        p_tmpl = np.zeros(w, dtype=np.complex128)
        idx = np.arange(0, w, WITNESS_H_PERIOD)
        p_tmpl[idx] = math.sqrt(float(WITNESS_H_PERIOD))
        flatness = pilot_flatness_metric(p_tmpl)
        nu_true = np.full(bs, WITNESS_H_TRUE_NU_RAD, dtype=np.float64)
        sig_u = p_tmpl[None, :] * np.exp(1j * phi_u)
        sig_v = p_tmpl[None, :] * np.exp(1j * (phi_v + nu_true[:, None] * tau[None, :]))
        fu = sig_u + _awgn((bs, w))
        fv = sig_v + _awgn((bs, w))
        c_seq = np.conj(fu) * fv
        c_clean = np.conj(sig_u) * sig_v
        return c_seq, flatness, nu_true, (c_seq - c_clean).real

    if regime == "witness_C":
        # Flat unit pilot (flatness = 1.0) + unmodeled coherent interferer (amp = 0.485, offset = 0.25)
        nu_true = np.full(bs, 0.005, dtype=np.float64)
        psi = rng.uniform(-math.pi, math.pi, size=(bs, 1))
        sig_u = pilot * np.exp(1j * phi_u)
        sig_v = pilot * (
            np.exp(1j * (phi_v + nu_true[:, None] * tau[None, :]))
            + WITNESS_C_AMP * np.exp(1j * (psi + (nu_true[:, None] + WITNESS_C_OFFSET_RAD) * tau[None, :]))
        )
        fu = sig_u + _awgn((bs, w))
        fv = sig_v + _awgn((bs, w))
        c_seq = np.conj(fu) * fv
        c_clean = np.conj(sig_u) * sig_v
        return c_seq, 1.0, nu_true, (c_seq - c_clean).real

    raise ValueError(f"Unknown regime={regime!r}; expected one of {REGIME_NAMES}")


def _simulate_regime_arrays(
    regime: str,
    snr_db: float,
    n_samples: int,
    *,
    window_len: int = DEFAULT_WINDOW_LEN,
    fft_mult: int = DEFAULT_FFT_MULT,
    split: str = "eval",
    chunk_size: int = 256,
    seed_idx: int = 0,
) -> dict[str, Any]:
    """Run vectorized GLRT peak-1 -> residual -> post-peak-1 peak-2 extraction."""
    w = int(window_len)
    half = w // 2
    n_fft = int(fft_mult) * w
    tau = _centered_tau(w)
    freqs = _fft_freqs(n_fft)
    mainlobe_hw = 4.0 * math.pi / float(w)
    rng = _derive_rng(split, regime, snr_db, "samples", seed_idx=seed_idx)

    sec_peak_list: list[np.ndarray] = []
    sec_peak_uncond_list: list[np.ndarray] = []
    primary_amp_list: list[np.ndarray] = []
    nu_hat_list: list[np.ndarray] = []
    mf_b_list: list[np.ndarray] = []
    p_res_list: list[np.ndarray] = []
    sigma2_hat_list: list[np.ndarray] = []
    cross_branch_sec_list: list[np.ndarray] = []
    naive_zero_sec_list: list[np.ndarray] = []
    # Exact noise moment accumulators (for sub-exponential product tail audit)
    eta_sum2 = 0.0
    eta_sum4 = 0.0
    eta_count = 0
    flatness_val = 1.0

    for st in range(0, int(n_samples), int(chunk_size)):
        bs = min(int(chunk_size), int(n_samples) - st)
        c_seq, flatness_val, nu_true, eta_real = _generate_regime_batch(regime, snr_db, bs, w, tau, rng)
        eta_sum2 += float(np.sum(eta_real * eta_real))
        eta_sum4 += float(np.sum(eta_real ** 4))
        eta_count += int(eta_real.size)

        c_neg = c_seq.copy()
        c_neg[:, half:] = -c_neg[:, half:]

        # Run peak-1 search over BOTH q in {+1, -1} branches (total 2 * 8W = 16W bins)
        both = np.concatenate([c_seq, c_neg], axis=0)
        nu_all, s0_all, j_all, _ = _fft_newton_peak_np(both, tau, freqs, n_fft_mult=fft_mult, newton_steps=4)
        nu_pos, nu_neg = nu_all[:bs], nu_all[bs:]
        s0_pos, s0_neg = s0_all[:bs], s0_all[bs:]
        j_pos, j_neg = j_all[:bs], j_all[bs:]

        use_neg = j_neg > j_pos
        nu1 = np.where(use_neg, nu_neg, nu_pos)
        a1 = np.where(use_neg, s0_neg, s0_pos)
        mf_b = np.abs(j_pos - j_neg) / (j_pos + j_neg + 1e-12)
        c_win = np.where(use_neg[:, None], c_neg, c_seq)
        c_lose = np.where(use_neg[:, None], c_seq, c_neg)

        # Residual after subtracting peak-1 tone on the winning branch
        tone1 = a1[:, None] * np.exp(1j * nu1[:, None] * tau[None, :])
        c_res = c_win - tone1
        p_res = np.mean(c_res.real * c_res.real + c_res.imag * c_res.imag, axis=-1)
        s2_hat = plugin_sigma2_from_residual_power(p_res, window_len=w)

        # Post-peak-1 conditional secondary peak outside mainlobe |wrap(nu - nu1)| > 4*pi/W
        res_spec = np.abs(np.fft.fft(c_res, n=n_fft, axis=-1)) / float(w)
        dist = np.abs(wrap_principal_neg_pi_to_pi_array(freqs[None, :] - nu1[:, None]))
        outside_ml = dist > mainlobe_hw
        masked_spec = np.where(outside_ml, res_spec, -1.0)
        sec_peak = np.max(masked_spec, axis=-1)

        # Cross-branch residual secondary peak (diagnostic)
        c_lose_res = c_lose - np.where(use_neg[:, None], tone1, -tone1)
        c_lose_res_spec = np.abs(np.fft.fft(c_lose_res, n=n_fft, axis=-1)) / float(w)
        cross_sec = np.max(c_lose_res_spec, axis=-1)

        # Unconditional peak benchmark (to quantify exact post-peak-1 conditioning shift):
        # - For `null_noise`: unconditional peak-1 max M_(1) across both branches (no removal/conditioning).
        # - For signal regimes: remove the TRUE tone on the unconditioned branch (no peak-1 selection).
        if regime == "null_noise":
            sec_uncond = np.abs(a1)
        else:
            # Project onto true primary frequency without searching over nu
            ph0 = -nu_true[:, None] * tau[None, :]
            a0_true = np.mean(c_win * (np.cos(ph0) + 1j * np.sin(ph0)), axis=-1)
            c_res0 = c_win - a0_true[:, None] * np.exp(1j * nu_true[:, None] * tau[None, :])
            spec0 = np.abs(np.fft.fft(c_res0, n=n_fft, axis=-1)) / float(w)
            dist0 = np.abs(wrap_principal_neg_pi_to_pi_array(freqs[None, :] - nu_true[:, None]))
            sec_uncond = np.max(np.where(dist0 > mainlobe_hw, spec0, -1.0), axis=-1)

        # Diagnostic for `aliased_pi_128`: residual if a two-half estimator wrongly used nu_hat = 0
        if regime == "aliased_pi_128":
            a_zero = np.mean(c_seq, axis=-1)
            res_zero = c_seq - a_zero[:, None]
            naive_zero_sec_list.append(np.max(np.abs(np.fft.fft(res_zero, n=n_fft, axis=-1)) / float(w), axis=-1))

        sec_peak_list.append(sec_peak)
        sec_peak_uncond_list.append(sec_uncond)
        primary_amp_list.append(np.abs(a1))
        nu_hat_list.append(nu1)
        mf_b_list.append(mf_b)
        p_res_list.append(p_res)
        sigma2_hat_list.append(s2_hat)
        cross_branch_sec_list.append(cross_sec)

    m2 = eta_sum2 / max(1, eta_count)
    m4 = eta_sum4 / max(1, eta_count)
    excess_kurt = float(m4 / (m2 * m2) - 3.0) if m2 > 0.0 else 0.0

    out = {
        "sec_peak": np.concatenate(sec_peak_list),
        "sec_peak_uncond": np.concatenate(sec_peak_uncond_list),
        "primary_amp": np.concatenate(primary_amp_list),
        "nu_hat": np.concatenate(nu_hat_list),
        "mf_b": np.concatenate(mf_b_list),
        "p_res": np.concatenate(p_res_list),
        "sigma2_hat": np.concatenate(sigma2_hat_list),
        "cross_branch_sec": np.concatenate(cross_branch_sec_list),
        "pilot_flatness_tmpl": float(flatness_val),
        "eta_real_var": float(m2),
        "eta_real_excess_kurtosis": excess_kurt,
    }
    if naive_zero_sec_list:
        out["naive_two_half_zero_sec_peak"] = np.concatenate(naive_zero_sec_list)
    return out


def _simulate_gaussian_matched_control(
    snr_db: float,
    n_samples: int,
    *,
    window_len: int = DEFAULT_WINDOW_LEN,
    fft_mult: int = DEFAULT_FFT_MULT,
    seed_idx: int = 0,
) -> dict[str, Any]:
    """Matched-variance pure-Gaussian noise control (var = 2*sigma^2 + sigma^4, NO product term).

    Isolates the exact tail excess caused by sub-exponential bilinear product noise `conj(n_u)*n_v`
    in `valid_single_peak`!
    """
    w = int(window_len)
    n_fft = int(fft_mult) * w
    tau = _centered_tau(w)
    freqs = _fft_freqs(n_fft)
    mainlobe_hw = 4.0 * math.pi / float(w)
    sigma2 = float(10.0 ** (-float(snr_db) / 10.0))
    total_noise_var = 2.0 * sigma2 + sigma2 * sigma2
    g_iq_std = math.sqrt(0.5 * total_noise_var)
    rng = _derive_rng("gauss_ctrl", "valid_single_peak", snr_db, "matched_var", seed_idx=seed_idx)

    sec_list: list[np.ndarray] = []
    eta_sum2 = 0.0
    eta_sum4 = 0.0
    eta_cnt = 0
    chunk = 256
    for st in range(0, int(n_samples), chunk):
        bs = min(chunk, int(n_samples) - st)
        nu_true = rng.uniform(-0.010, +0.010, size=bs)
        dphi = rng.uniform(-math.pi, math.pi, size=(bs, 1))
        g_noise = rng.normal(0.0, g_iq_std, size=(bs, w)) + 1j * rng.normal(0.0, g_iq_std, size=(bs, w))
        eta_r = g_noise.real
        eta_sum2 += float(np.sum(eta_r * eta_r))
        eta_sum4 += float(np.sum(eta_r ** 4))
        eta_cnt += int(eta_r.size)
        c_seq = np.exp(1j * (dphi + nu_true[:, None] * tau[None, :])) + g_noise
        nu1, a1, _, _ = _fft_newton_peak_np(c_seq, tau, freqs, n_fft_mult=fft_mult, newton_steps=4)
        c_res = c_seq - a1[:, None] * np.exp(1j * nu1[:, None] * tau[None, :])
        res_spec = np.abs(np.fft.fft(c_res, n=n_fft, axis=-1)) / float(w)
        dist = np.abs(wrap_principal_neg_pi_to_pi_array(freqs[None, :] - nu1[:, None]))
        sec_list.append(np.max(np.where(dist > mainlobe_hw, res_spec, -1.0), axis=-1))

    sec = np.concatenate(sec_list)
    m2 = eta_sum2 / max(1, eta_cnt)
    m4 = eta_sum4 / max(1, eta_cnt)
    q95 = float(np.quantile(sec, 0.95))
    q99 = float(np.quantile(sec, 0.99))
    q999 = float(np.quantile(sec, 0.999))
    return {
        "matched_total_noise_var": float(total_noise_var),
        "eta_real_excess_kurtosis": float(m4 / (m2 * m2) - 3.0),
        "sec_peak_mean": float(np.mean(sec)),
        "sec_peak_q95": q95,
        "sec_peak_q99": q99,
        "sec_peak_q999": q999,
        "tail_ratio_q999_over_q95": float(q999 / q95) if q95 > 0.0 else 0.0,
    }


def _finite_sample_conformal_quantile(values: np.ndarray, alpha: float) -> float:
    """Distribution-free order-statistic quantile at rank `ceil((n + 1) * (1 - alpha))`."""
    arr = np.sort(np.asarray(values, dtype=np.float64))
    n = int(arr.size)
    if n == 0:
        raise ValueError("Cannot compute conformal quantile of empty array")
    rank = int(math.ceil((n + 1) * (1.0 - float(alpha))))
    rank = min(max(rank, 1), n)
    return float(arr[rank - 1])


def _summary_stats(arr: np.ndarray) -> dict[str, float]:
    a = np.asarray(arr, dtype=np.float64)
    return {
        "mean": float(np.mean(a)),
        "std": float(np.std(a, ddof=1)) if a.size > 1 else 0.0,
        "min": float(np.min(a)),
        "q05": float(np.quantile(a, 0.05)),
        "q50": float(np.quantile(a, 0.50)),
        "q95": float(np.quantile(a, 0.95)),
        "q99": float(np.quantile(a, 0.99)),
        "q995": float(np.quantile(a, 0.995)),
        "max": float(np.max(a)),
    }


def _theoretical_product_noise_excess_kurtosis(sigma2: float) -> float:
    """Exact excess kurtosis of Re(p*n_v + p*conj(n_u) + conj(n_u)*n_v) under CN(0, sigma^2).

    Let G = Re(p*n_v + p*conj(n_u)) ~ N(0, sigma^2) and P = Re(conj(n_u)*n_v) ~ Laplace(0, sigma^2/2).
    Let v = sigma^2/2 so n_u = x1 + i*x2, n_v = y1 + i*y2 with xk, yk ~ iid N(0, v).
    By exact expansion (assuming WLOG p = 1):
      G = (x1 + y1),  P = (x1*y1 + x2*y2),  eta_r = G + P.
      Var(eta_r) = 2*v + 2*v^2 = sigma^2 + sigma^4/2.
      E[eta_r^4] = E[G^4] + 6 E[G^2 P^2] + E[P^4]
        - E[G^4] = 3*(2v)^2 = 12 v^2
        - E[G^2 P^2] = E[(x1^2+y1^2+2*x1*y1)(x1^2*y1^2 + x2^2*y2^2 + 2*x1*y1*x2*y2)]
                     = E[x1^4 y1^2 + x1^2 y1^4 + (x1^2+y1^2) x2^2 y2^2]
                     = 3 v^3 + 3 v^3 + 2 v^3 = 8 v^3
        - E[P^4] = 24 v^4 (exact Laplace(0, v))
      So E[eta_r^4] = 12 v^2 + 48 v^3 + 24 v^4, and
         excess_kurt = (12 v^2 + 48 v^3 + 24 v^4) / (2v + 2v^2)^2 - 3
                     = (3 + 12 v + 6 v^2) / (1 + v)^2 - 3
                     = (6 v + 3 v^2) / (1 + v)^2.
    At 0 dB (sigma^2=1, v=0.5): (3 + 0.75)/2.25 = 5/3 = 1.6667!
    As sigma^2 -> inf: excess_kurt -> 3.0 (pure Laplace product noise)!
    """
    v = 0.5 * float(sigma2)
    return float((6.0 * v + 3.0 * v * v) / ((1.0 + v) ** 2))


def _fit_effective_independent_bins(null_max_vals: np.ndarray, sigma2: float, window_len: int) -> dict[str, float]:
    """Estimate effective independent bin count `N_eff` from `null_noise` max |S(nu)|.

    Under pure null noise `c = conj(n_u)*n_v`, `S(nu)` has per-bin variance `sigma^4 / W`.
    Under a Rayleigh approximation `Pr(max_{k=1..N_eff} |S_k| <= t) = (1 - exp(-t^2 * W / sigma^4))^N_eff`,
    the median satisfies `N_eff * exp(-med^2 * W / sigma^4) ~ ln(2)`.
    Compares `N_eff` against the nominal `16 * W` correlated `8W`-FFT search bins.
    """
    med = float(np.median(null_max_vals))
    per_bin_var = (float(sigma2) ** 2) / float(window_len)
    if per_bin_var <= 0.0:
        return {"nominal_bins_16W": float(16 * window_len), "effective_indep_bins_rayleigh_est": 0.0, "ratio_to_16W": 0.0}
    exponent = (med * med) / per_bin_var
    n_eff = float(math.log(2.0) * math.exp(min(exponent, 50.0)))
    nominal = float(16 * window_len)
    return {
        "nominal_bins_16W": nominal,
        "null_max_median": med,
        "rayleigh_scale_sq_sigma4_over_W": float(per_bin_var),
        "effective_indep_bins_rayleigh_est": n_eff,
        "ratio_to_16W": float(n_eff / nominal),
        "note": "Ratio > 1 or drifting across SNR indicates sub-exponential product tail deviation from Rayleigh.",
    }


def run_glrt_calibration(
    *,
    snr_grid_db: Sequence[float] = SNR_GRID_DB,
    n_cal: int = 512,
    n_eval: int = 1024,
    window_len: int = DEFAULT_WINDOW_LEN,
    fft_mult: int = DEFAULT_FFT_MULT,
    seed_idx: int = 0,
    include_cfo_bundle: bool = True,
    crt_n_trials: int = 4096,
) -> dict[str, Any]:
    """Run full independent-split empirical GLRT calibration across all SNRs and 7 regimes."""
    if n_cal < 64 or n_eval < 64:
        raise ValueError(f"n_cal and n_eval must be >= 64, got n_cal={n_cal}, n_eval={n_eval}")
    w = int(window_len)
    half = w // 2
    two_half_safe_hw = math.pi / float(half)

    calibration_by_snr: dict[str, Any] = {}
    regime_matrix: dict[str, dict[str, Any]] = {}
    uncertified_cells: list[str] = []

    for snr_db in snr_grid_db:
        snr = float(snr_db)
        snr_key = f"{snr:.0f}dB"
        sigma2_true = float(10.0 ** (-snr / 10.0))
        thresh_oracle = float(candidate_threshold(sigma2_true, window_len=w, fft_mult=fft_mult))
        thresh_bernstein_oracle = float(bernstein_subexp_threshold(sigma2_true, window_len=w, fft_mult=fft_mult))

        # 1. Independent calibration split on valid_single_peak (NEVER reused for eval!)
        cal = _simulate_regime_arrays(
            "valid_single_peak",
            snr,
            int(n_cal),
            window_len=w,
            fft_mult=fft_mult,
            split="calib",
            seed_idx=seed_idx,
        )
        cal_sec = cal["sec_peak"]
        calib_q95 = float(np.quantile(cal_sec, 0.95))
        calib_q99 = float(np.quantile(cal_sec, 0.99))
        calib_q995 = float(np.quantile(cal_sec, 0.995))
        calib_conf_95 = _finite_sample_conformal_quantile(cal_sec, 0.05)
        calib_conf_99 = _finite_sample_conformal_quantile(cal_sec, 0.01)

        # Matched-variance Gaussian-only control (sub-exponential tail isolation)
        gauss_ctrl = _simulate_gaussian_matched_control(
            snr,
            int(n_eval),
            window_len=w,
            fft_mult=fft_mult,
            seed_idx=seed_idx,
        )

        # Theoretical exact excess kurtosis of Re(eta)
        theo_kurt = _theoretical_product_noise_excess_kurtosis(sigma2_true)

        calibration_by_snr[snr_key] = {
            "snr_db": snr,
            "sigma2_complex_total": sigma2_true,
            "sigma2_per_quadrature_real": 0.5 * sigma2_true,
            "expected_single_tone_R2": float(1.0 / ((1.0 + sigma2_true) ** 2)),
            "candidate_threshold_oracle_sigma2": thresh_oracle,
            "candidate_threshold_floor_active": bool(thresh_oracle == CANDIDATE_FLOOR),
            "bernstein_subexp_threshold_oracle_sigma2": thresh_bernstein_oracle,
            "n_cal": int(n_cal),
            "calibrated_quantile_q95": calib_q95,
            "calibrated_quantile_q99": calib_q99,
            "calibrated_quantile_q995": calib_q995,
            "calibrated_conformal_95": calib_conf_95,
            "calibrated_conformal_99": calib_conf_99,
            "theoretical_product_eta_real_excess_kurtosis": theo_kurt,
            "gaussian_matched_var_control": gauss_ctrl,
        }

        # 2. Evaluate all 7 regimes on independent eval split
        snr_cells: dict[str, Any] = {}
        for regime in REGIME_NAMES:
            ev = _simulate_regime_arrays(
                regime,
                snr,
                int(n_eval),
                window_len=w,
                fft_mult=fft_mult,
                split="eval",
                seed_idx=seed_idx,
            )
            sec = ev["sec_peak"]
            sec_u = ev["sec_peak_uncond"]
            s2_hat = ev["sigma2_hat"]
            a1_amp = ev["primary_amp"]
            nu_hat = ev["nu_hat"]
            mf_b = ev["mf_b"]
            flatness = float(ev["pilot_flatness_tmpl"])

            t_plug = candidate_threshold(s2_hat, window_len=w, fft_mult=fft_mult)
            t_bern_plug = bernstein_subexp_threshold(s2_hat, window_len=w, fft_mult=fft_mult)

            # GLRT-only pass decision: sec_peak <= threshold
            glrt_pass_plug = sec <= t_plug
            glrt_pass_oracle = sec <= thresh_oracle
            glrt_pass_cal95 = sec <= calib_q95
            glrt_pass_cal99 = sec <= calib_q99
            glrt_pass_bern = sec <= t_bern_plug

            # Joint 4-part admission gate (H1 / A3 D3 + safe CFO half-width check):
            #   (1) |nu_hat| <= 0.05 (full-W MF) [and we ALSO report strict < pi/256 two-half!]
            #   (2) |mf_b| >= 0.10 AND primary peak amplitude >= MIN_PRIMARY_AMP
            #   (3) known-template pilot flatness >= 0.80
            #   (4) GLRT sec_peak <= candidate_threshold(sigma2_hat)
            gate_nu_legacy = np.abs(nu_hat) <= LEGACY_ABS_CFO_ADMISSION_RAD
            gate_nu_safe2h = np.abs(nu_hat) < two_half_safe_hw
            gate_amp_b = (a1_amp >= MIN_PRIMARY_AMP) & (mf_b >= MIN_MF_B_CONTRAST)
            gate_flat = flatness >= MIN_PILOT_FLATNESS_TMPL
            joint_pass_legacy_nu = glrt_pass_plug & gate_nu_legacy & gate_amp_b & gate_flat
            joint_pass_safe2h = glrt_pass_plug & gate_nu_safe2h & gate_amp_b & gate_flat

            # Rates & exact Clopper-Pearson bounds
            n_ev = int(n_eval)
            if regime == "valid_single_peak":
                # Missed detection = wrongly rejecting valid single-peak burst
                md_plug = float(1.0 - np.mean(glrt_pass_plug))
                md_oracle = float(1.0 - np.mean(glrt_pass_oracle))
                md_cal95 = float(1.0 - np.mean(glrt_pass_cal95))
                md_cal99 = float(1.0 - np.mean(glrt_pass_cal99))
                md_bern = float(1.0 - np.mean(glrt_pass_bern))
                md_joint_safe2h = float(1.0 - np.mean(joint_pass_safe2h))
                k_md_plug = int(np.sum(~glrt_pass_plug))
                fa_plug: float | None = None
                fa_oracle: float | None = None
                fa_joint_legacy: float | None = None
                fa_joint_safe2h: float | None = None
                fa_cp95_ub: float | None = None
                md_cp95_ub: float | None = clopper_pearson_one_sided_upper(k_md_plug, n_ev, alpha=0.05)
                coverage = float(np.mean(glrt_pass_plug))
                joint_coverage = float(np.mean(joint_pass_safe2h))
                in_model_envelope = True
                glrt_ok = md_plug <= MAX_ALLOWED_ERROR_RATE
                cert_status = "CERTIFIED_IN_ENVELOPE" if (in_model_envelope and glrt_ok) else "UNCERTIFIED"
                cert_reason = (
                    "valid_single_peak_awgn_within_error_budget"
                    if cert_status == "CERTIFIED_IN_ENVELOPE"
                    else f"missed_detection_exceeds_{MAX_ALLOWED_ERROR_RATE:.2f}"
                )
            else:
                # False admission = wrongly admitting non-valid / corrupted / aliased burst
                k_fa_plug = int(np.sum(glrt_pass_plug))
                fa_plug = float(np.mean(glrt_pass_plug))
                fa_oracle = float(np.mean(glrt_pass_oracle))
                fa_joint_legacy = float(np.mean(joint_pass_legacy_nu))
                fa_joint_safe2h = float(np.mean(joint_pass_safe2h))
                fa_cp95_ub = clopper_pearson_one_sided_upper(k_fa_plug, n_ev, alpha=0.05)
                md_plug = 0.0
                md_oracle = 0.0
                md_cal95 = float(np.mean(glrt_pass_cal95))  # false-admission under cal95
                md_cal99 = float(np.mean(glrt_pass_cal99))  # false-admission under cal99
                md_bern = float(np.mean(glrt_pass_bern))    # false-admission under Bernstein
                md_joint_safe2h = 0.0
                md_cp95_ub = None
                coverage = float(1.0 - fa_plug)
                joint_coverage = float(1.0 - fa_joint_safe2h)

                if regime == "colored_noise":
                    in_model_envelope = False
                    cert_status = "UNCERTIFIED"
                    cert_reason = "out_of_envelope_colored_ar1_noise_violates_white_awgn_assumption"
                elif regime == "aliased_pi_128":
                    in_model_envelope = False
                    cert_status = "UNCERTIFIED"
                    cert_reason = "out_of_envelope_cfo_at_two_half_alias_pi_over_128_requires_cfo_gate"
                elif regime == "null_noise":
                    # GLRT-only admits null_noise because residual peak is small!
                    in_model_envelope = True
                    cert_status = "CERTIFIED_IN_ENVELOPE" if fa_plug <= MAX_ALLOWED_ERROR_RATE else "UNCERTIFIED"
                    cert_reason = (
                        "glrt_only_rejects_null"
                        if cert_status == "CERTIFIED_IN_ENVELOPE"
                        else "glrt_only_falsely_admits_null_noise_requires_primary_amp_and_mf_b_gate"
                    )
                else:
                    # dual_peak, witness_H, witness_C
                    in_model_envelope = True
                    cert_status = "CERTIFIED_IN_ENVELOPE" if fa_plug <= MAX_ALLOWED_ERROR_RATE else "UNCERTIFIED"
                    cert_reason = (
                        "glrt_only_rejects_within_error_budget"
                        if cert_status == "CERTIFIED_IN_ENVELOPE"
                        else f"glrt_only_false_admission_{fa_plug:.4f}_exceeds_{MAX_ALLOWED_ERROR_RATE:.2f}"
                    )

            if cert_status != "CERTIFIED_IN_ENVELOPE":
                uncertified_cells.append(f"{snr_key}:{regime}")

            q95_sec = float(np.quantile(sec, 0.95))
            q999_sec = float(np.quantile(sec, 0.999))
            cell: dict[str, Any] = {
                "snr_db": snr,
                "regime": regime,
                "n_eval": n_ev,
                "pilot_flatness_tmpl": flatness,
                "in_white_awgn_non_aliased_envelope": in_model_envelope,
                "certification_status": cert_status,
                "certification_reason": cert_reason,
                "primary_amp_stats": _summary_stats(a1_amp),
                "mf_b_stats": _summary_stats(mf_b),
                "sec_peak_post_peak1_stats": _summary_stats(sec),
                "sec_peak_uncond_stats": _summary_stats(sec_u),
                "conditioning_shift_post_minus_uncond_mean": float(np.mean(sec) - np.mean(sec_u)),
                "cross_branch_sec_peak_mean": float(np.mean(ev["cross_branch_sec"])),
                "plugin_sigma2_hat_stats": _summary_stats(s2_hat),
                "plugin_sigma2_bias_mean": float(np.mean(s2_hat) - sigma2_true),
                "plugin_sigma2_inflation_ratio": float(np.mean(s2_hat) / sigma2_true) if sigma2_true > 0 else 0.0,
                "candidate_threshold_plugin_stats": _summary_stats(t_plug),
                "candidate_threshold_oracle": thresh_oracle,
                "eta_real_var_empirical": float(ev["eta_real_var"]),
                "eta_real_excess_kurtosis_empirical": float(ev["eta_real_excess_kurtosis"]),
                "sec_peak_tail_ratio_q999_over_q95": float(q999_sec / q95_sec) if q95_sec > 0.0 else 0.0,
                "glrt_only_coverage_rate_plugin": coverage,
                "joint_4part_safe2h_coverage_rate": joint_coverage,
                "glrt_only_false_admission_rate_plugin": fa_plug,
                "glrt_only_false_admission_rate_oracle": fa_oracle,
                "glrt_only_false_admission_cp95_ub": fa_cp95_ub,
                "joint_4part_legacy_nu005_false_admission_rate": fa_joint_legacy,
                "joint_4part_safe2h_false_admission_rate": fa_joint_safe2h,
                "missed_detection_rate_plugin": md_plug if regime == "valid_single_peak" else None,
                "missed_detection_rate_oracle": md_oracle if regime == "valid_single_peak" else None,
                "missed_detection_cp95_ub": md_cp95_ub,
                "calibrated_q95_eval_rate": md_cal95,
                "calibrated_q99_eval_rate": md_cal99,
                "bernstein_subexp_eval_rate": md_bern,
                "joint_4part_safe2h_admit_rate": float(np.mean(joint_pass_safe2h)),
                "joint_4part_legacy_nu005_admit_rate": float(np.mean(joint_pass_legacy_nu)),
            }
            if regime == "valid_single_peak":
                cell["subexp_tail_ratio_vs_gauss_ctrl"] = float(
                    cell["sec_peak_tail_ratio_q999_over_q95"] / gauss_ctrl["tail_ratio_q999_over_q95"]
                ) if gauss_ctrl["tail_ratio_q999_over_q95"] > 0.0 else 1.0
                cell["calibrated_q95_threshold"] = calib_q95
                cell["calibrated_q99_threshold"] = calib_q99
                cell["calibrated_q995_threshold"] = calib_q995
            if regime == "null_noise":
                cell["effective_independent_bins_audit"] = _fit_effective_independent_bins(
                    sec_u, sigma2_true, w
                )
            if regime == "aliased_pi_128":
                two_half_verdicts = [
                    admit_two_half_cfo(float(v), delta_t_samples=float(half))["admitted"]
                    for v in nu_hat
                ]
                cell["two_half_safe_halfwidth_admit_rate"] = float(np.mean(two_half_verdicts))
                if "naive_two_half_zero_sec_peak" in ev:
                    cell["naive_two_half_zero_sec_peak_mean"] = float(np.mean(ev["naive_two_half_zero_sec_peak"]))
            snr_cells[regime] = cell
        regime_matrix[snr_key] = snr_cells

    # Compact cross-regime headline findings
    summary_findings = {
        "total_cells": len(snr_grid_db) * len(REGIME_NAMES),
        "uncertified_cell_count": len(uncertified_cells),
        "uncertified_cells": uncertified_cells,
        "valid_0db_candidate_threshold_oracle": calibration_by_snr["0dB"]["candidate_threshold_oracle_sigma2"]
        if "0dB" in calibration_by_snr else None,
        "valid_20db_candidate_threshold_oracle": calibration_by_snr["20dB"]["candidate_threshold_oracle_sigma2"]
        if "20dB" in calibration_by_snr else None,
        "key_dot58_mechanisms_verified": {
            "high_noise_0db_threshold_permits_dual_and_witness_c": bool(
                "0dB" in regime_matrix
                and regime_matrix["0dB"]["dual_peak"]["glrt_only_false_admission_rate_plugin"] > 0.50
                and regime_matrix["0dB"]["witness_C"]["glrt_only_false_admission_rate_plugin"] > 0.50
            ),
            "plugin_sigma2_inflated_by_dual_peak_at_0db": bool(
                "0dB" in regime_matrix
                and regime_matrix["0dB"]["dual_peak"]["plugin_sigma2_inflation_ratio"] > 1.05
            ),
            "glrt_only_admits_null_noise_requiring_joint_gate": bool(
                "20dB" in regime_matrix
                and regime_matrix["20dB"]["null_noise"]["glrt_only_false_admission_rate_plugin"] > 0.90
                and regime_matrix["20dB"]["null_noise"]["joint_4part_safe2h_false_admission_rate"] < 0.01
            ),
            "pilot_flatness_blocks_witness_h_completely": bool(
                "20dB" in regime_matrix
                and regime_matrix["20dB"]["witness_H"]["joint_4part_safe2h_false_admission_rate"] == 0.0
            ),
            "aliased_pi_128_requires_cfo_safe_halfwidth_gate": bool(
                "20dB" in regime_matrix
                and regime_matrix["20dB"]["aliased_pi_128"]["glrt_only_false_admission_rate_plugin"] > 0.90
                and regime_matrix["20dB"]["aliased_pi_128"]["two_half_safe_halfwidth_admit_rate"] == 0.0
            ),
            "witness_c_rejected_at_20db_joint_gate": bool(
                "20dB" in regime_matrix
                and regime_matrix["20dB"]["witness_C"]["joint_4part_safe2h_false_admission_rate"] == 0.0
            ),
            "product_noise_excess_kurtosis_positive_at_0db": bool(
                "0dB" in regime_matrix
                and regime_matrix["0dB"]["valid_single_peak"]["eta_real_excess_kurtosis_empirical"] > 1.0
            ),
        },
    }

    result: dict[str, Any] = {
        "schema_version": "stage22_glrt_calibration_table_v1",
        "domain_prefix": PACKAGE_DOMAIN_PREFIX,
        "conventions": GLRT_CONVENTIONS,
        "gate_thresholds": {
            "candidate_floor": CANDIDATE_FLOOR,
            "candidate_z_mult": CANDIDATE_Z_MULT,
            "min_primary_amp": MIN_PRIMARY_AMP,
            "min_mf_b_contrast": MIN_MF_B_CONTRAST,
            "min_pilot_flatness_tmpl": MIN_PILOT_FLATNESS_TMPL,
            "legacy_abs_cfo_admission_rad": LEGACY_ABS_CFO_ADMISSION_RAD,
            "two_half_safe_halfwidth_rad": two_half_safe_hw,
            "max_allowed_error_rate": MAX_ALLOWED_ERROR_RATE,
        },
        "simulation_config": {
            "snr_grid_db": [float(s) for s in snr_grid_db],
            "regimes": list(REGIME_NAMES),
            "n_cal_per_snr": int(n_cal),
            "n_eval_per_cell": int(n_eval),
            "window_len_W": w,
            "fft_mult": int(fft_mult),
            "seed_idx": int(seed_idx),
            "colored_noise_ar1_rho": COLORED_NOISE_AR1_RHO,
            "witness_c_amp": WITNESS_C_AMP,
            "witness_c_offset_rad": WITNESS_C_OFFSET_RAD,
            "witness_h_period": WITNESS_H_PERIOD,
            "dual_peak_offset_rad": DUAL_PEAK_OFFSET_RAD,
        },
        "calibration_by_snr": calibration_by_snr,
        "regime_matrix": regime_matrix,
        "summary_findings": summary_findings,
    }
    if include_cfo_bundle:
        result["cfo_safe_halfwidth_bundle"] = build_cfo_provenance_bundle(
            window_len=w,
            crt_n_trials=crt_n_trials,
        )
    return result


def classify_regime_certification(
    *,
    snr_db: float,
    regime: str,
    pilot_flatness_tmpl: float,
    nu_rad_per_sample: float,
    table: dict[str, Any] | None = None,
    use_two_half_gate: bool = True,
    window_len: int = DEFAULT_WINDOW_LEN,
) -> dict[str, Any]:
    """Fail-closed envelope classifier returning `CERTIFIED_IN_ENVELOPE` or `UNCERTIFIED`.

    Tags any out-of-envelope query (SNR outside `{0, 5, 10, 20}` dB, non-flat pilot,
    non-finite input, out-of-halfwidth CFO, unknown/colored/aliased regime, or a table
    cell empirically marked `UNCERTIFIED`) as `UNCERTIFIED`.
    """
    if not (
        math.isfinite(float(snr_db))
        and math.isfinite(float(pilot_flatness_tmpl))
        and math.isfinite(float(nu_rad_per_sample))
    ):
        return {"certification_status": "UNCERTIFIED", "reason": "NONFINITE_INPUT"}
    if float(snr_db) not in SNR_GRID_DB:
        return {"certification_status": "UNCERTIFIED", "reason": "SNR_OUT_OF_CALIBRATED_ENVELOPE"}
    if regime not in REGIME_NAMES:
        return {"certification_status": "UNCERTIFIED", "reason": "UNKNOWN_REGIME"}
    if float(pilot_flatness_tmpl) < MIN_PILOT_FLATNESS_TMPL:
        return {"certification_status": "UNCERTIFIED", "reason": "NON_FLAT_PILOT_TEMPLATE"}
    if use_two_half_gate:
        cfo_v = admit_two_half_cfo(float(nu_rad_per_sample), delta_t_samples=float(window_len // 2))
        if not cfo_v["admitted"]:
            return {"certification_status": "UNCERTIFIED", "reason": cfo_v["reason"]}
    else:
        if abs(float(nu_rad_per_sample)) > LEGACY_ABS_CFO_ADMISSION_RAD:
            return {"certification_status": "UNCERTIFIED", "reason": "EXCEEDS_LEGACY_0P05_ADMISSION"}
    if table is not None:
        snr_key = f"{float(snr_db):.0f}dB"
        cell = table.get("regime_matrix", {}).get(snr_key, {}).get(regime)
        if cell is None:
            return {"certification_status": "UNCERTIFIED", "reason": "MISSING_TABLE_CELL"}
        return {
            "certification_status": str(cell["certification_status"]),
            "reason": str(cell["certification_reason"]),
        }
    if regime in ("colored_noise", "aliased_pi_128"):
        return {"certification_status": "UNCERTIFIED", "reason": f"OUT_OF_MODEL_ENVELOPE_{regime.upper()}"}
    return {"certification_status": "CERTIFIED_IN_ENVELOPE", "reason": "WITHIN_NOMINAL_ENVELOPE_NO_TABLE"}


def _assert_finite_json(obj: Any, path: str = "$") -> None:
    if isinstance(obj, bool) or obj is None or isinstance(obj, (str, int)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {path}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite_json(v, f"{path}.{k}")
        return
    if isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_finite_json(item, f"{path}[{idx}]")
        return
    raise TypeError(f"Unsupported JSON type at {path}: {type(obj).__name__}")


def write_calibration_table(
    output_path: Path | None = None,
    *,
    n_cal: int = 512,
    n_eval: int = 1024,
    crt_n_trials: int = 4096,
) -> Path:
    """Generate and write pure-LF finite `glrt_calibration_table.json`."""
    if output_path is None:
        output_path = Path(__file__).resolve().parent / "glrt_calibration_table.json"
    table = run_glrt_calibration(n_cal=n_cal, n_eval=n_eval, crt_n_trials=crt_n_trials)
    _assert_finite_json(table)
    text = json.dumps(table, indent=2, sort_keys=True, allow_nan=False) + "\n"
    output_path.write_bytes(text.encode("utf-8"))
    return output_path


# =============================================================================
# 4. Unified GLRT v2.1-W: Scale-Invariant Sigma2, PA Clip Gate & Multi-W Table
# =============================================================================

W_CALIBRATION_GRID: tuple[int, ...] = (52, 256, 512, 1024)
SNR_GRID_DB_W: tuple[float, ...] = (-10.0, -5.0, 0.0, 5.0, 10.0, 15.0, 20.0, 25.0, 30.0)
GLRT_CALIB_VERSION_W: str = "glrt_v2_1_w_conformal99_s2eff"
_TABLE_W_CACHE: dict[str, dict[str, Any]] = {}


def estimate_effective_sigma2(
    quiet_vals: np.ndarray | None,
    p_res: float,
    sig_scale: float,
    window_len: int,
    *,
    lltf_pair: tuple[np.ndarray, np.ndarray] | None = None,
    eps: float = 1e-12,
) -> tuple[float, str]:
    """Scale-invariant effective noise variance `sigma2_eff = sigma^2 / P_sig` (`1 / SNR`).

    Priority order:
    1. `lltf_pair = (L1, L2)`: paired 802.11a L-LTF noise variance `||L1 - L2||_2^2 / (2 * N_sc)`,
       scale-normalized by `max(sig_scale, eps)` (or inferred signal power if `sig_scale <= 0`).
    2. Non-empty `quiet_vals`: off-burst noise power normalized by `sig_scale` (`mean(|quiet|^2) / sig_scale`),
       eliminating the `P_sig` power-scale drift across `P_sig in {0.05, 1.0, 10.0}`.
    3. Empty `quiet_vals` (contiguous frames): exact scale-normalized residual-power plug-in
       `plugin_sigma2_from_residual_power(p_res / max(sig_scale**2, eps), window_len)`.
    """
    w = int(window_len)
    if w < 3:
        raise ValueError(f"window_len must be >= 3, got {window_len!r}")
    eps_f = float(eps)
    sig_f = float(sig_scale) if sig_scale is not None else 0.0
    if not math.isfinite(sig_f):
        raise ValueError(f"sig_scale must be finite, got {sig_scale!r}")

    if lltf_pair is not None:
        if len(lltf_pair) != 2:
            raise ValueError("lltf_pair must be a 2-tuple (L1, L2)")
        l1 = np.asarray(lltf_pair[0], dtype=np.complex128).reshape(-1)
        l2 = np.asarray(lltf_pair[1], dtype=np.complex128).reshape(-1)
        if l1.size == 0 or l1.size != l2.size:
            raise ValueError(f"lltf_pair shapes mismatch or empty: {l1.size} vs {l2.size}")
        if not (np.all(np.isfinite(l1.real)) and np.all(np.isfinite(l1.imag)) and np.all(np.isfinite(l2.real)) and np.all(np.isfinite(l2.imag))):
            raise ValueError("lltf_pair contains non-finite values")
        diff = l1 - l2
        s2_raw = float(np.sum(diff.real * diff.real + diff.imag * diff.imag) / (2.0 * float(l1.size)))
        if sig_f > eps_f:
            s2_eff = s2_raw / sig_f
        else:
            tot_pwr = 0.5 * float(np.mean(l1.real * l1.real + l1.imag * l1.imag) + np.mean(l2.real * l2.real + l2.imag * l2.imag))
            inferred_sig = max(tot_pwr - s2_raw, eps_f)
            s2_eff = s2_raw / inferred_sig
        return float(max(0.0, s2_eff)), "paired_lltf"

    if quiet_vals is not None:
        q_arr = np.asarray(quiet_vals, dtype=np.complex128).reshape(-1)
        if q_arr.size > 0:
            if not (np.all(np.isfinite(q_arr.real)) and np.all(np.isfinite(q_arr.imag))):
                raise ValueError("quiet_vals contains non-finite values")
            s2_raw = float(np.mean(q_arr.real * q_arr.real + q_arr.imag * q_arr.imag))
            s2_eff = s2_raw / max(sig_f, eps_f)
            return float(max(0.0, s2_eff)), "off_burst_quiet_scaled"

    p_res_f = float(p_res)
    if not math.isfinite(p_res_f) or p_res_f < 0.0:
        raise ValueError(f"p_res must be finite and >= 0, got {p_res!r}")
    p_res_norm = p_res_f / max(sig_f * sig_f, eps_f)
    s2_plugin = float(np.asarray(plugin_sigma2_from_residual_power(np.asarray(p_res_norm, dtype=np.float64), window_len=w)).item())
    return float(max(0.0, s2_plugin)), "residual_power_plugin_scaled"


def pre_glrt_pa_clip_and_flatness_gate(
    iq: np.ndarray,
    *,
    max_clip_frac: float = 0.02,
    min_q10_ratio: float = 0.50,
    max_papr_db: float = 1.5,
) -> tuple[bool, list[str]]:
    """Pre-GLRT PA clipping & constant-modulus envelope flatness gate.

    Detects:
    - `CLIPPED_PA_NONLINEAR_OOD`: hard polar magnitude ceiling pile-up OR Cartesian I/Q rail
      saturation exceeding `max_clip_frac` on non-constant-modulus waveforms (strictly guarding
      constant-modulus QPSK via variation check `cv > 1e-3`).
    - `HIGH_PAPR_NON_CM`: non-constant-modulus envelope where `q10(|iq|^2)/mean(|iq|^2) < min_q10_ratio`
      or `PAPR_dB = 10*log10(max(|iq|^2)/mean(|iq|^2)) > max_papr_db`.
    """
    arr = np.asarray(iq, dtype=np.complex128).reshape(-1)
    if arr.size == 0 or not (np.all(np.isfinite(arr.real)) and np.all(np.isfinite(arr.imag))):
        return False, ["INVALID_OR_NONFINITE_IQ"]

    mag = np.abs(arr)
    pwr = mag * mag
    mean_pwr = float(np.mean(pwr))
    max_mag = float(np.max(mag))
    if not math.isfinite(mean_pwr) or mean_pwr <= 1e-15 or max_mag <= 1e-15:
        return False, ["ZERO_POWER_IQ"]

    reasons: list[str] = []
    mean_mag = float(np.mean(mag))
    mag_cv = float(np.std(mag) / max(mean_mag, 1e-15))
    polar_clip_frac = float(np.mean(mag >= (0.999 * max_mag)))

    abs_re = np.abs(arr.real)
    abs_im = np.abs(arr.imag)
    max_re = float(np.max(abs_re))
    max_im = float(np.max(abs_im))
    re_cv = float(np.std(abs_re) / max(float(np.mean(abs_re)), 1e-15)) if max_re > 1e-15 else 0.0
    im_cv = float(np.std(abs_im) / max(float(np.mean(abs_im)), 1e-15)) if max_im > 1e-15 else 0.0
    re_clip_frac = float(np.mean(abs_re >= (0.999 * max_re))) if max_re > 1e-15 else 0.0
    im_clip_frac = float(np.mean(abs_im >= (0.999 * max_im))) if max_im > 1e-15 else 0.0

    polar_clipped = bool(mag_cv > 1e-3 and polar_clip_frac > float(max_clip_frac))
    iq_rail_clipped = bool(
        (re_cv > 1e-3 and re_clip_frac > float(max_clip_frac))
        or (im_cv > 1e-3 and im_clip_frac > float(max_clip_frac))
    )
    if polar_clipped or iq_rail_clipped:
        reasons.append("CLIPPED_PA_NONLINEAR_OOD")

    q10_ratio = float(np.quantile(pwr, 0.10) / mean_pwr)
    papr_db = float(10.0 * math.log10(max(float(np.max(pwr)) / mean_pwr, 1e-15)))
    if q10_ratio < float(min_q10_ratio) or papr_db > float(max_papr_db):
        reasons.append("HIGH_PAPR_NON_CM")

    return (len(reasons) == 0), reasons


def _simulate_two_branch_valid_sec_peaks(
    snr_db: float,
    n_samples: int,
    *,
    window_len: int = DEFAULT_WINDOW_LEN,
    fft_mult: int = DEFAULT_FFT_MULT,
    split: str = "calib_w",
    chunk_size: int = 256,
    seed_idx: int = 0,
) -> np.ndarray:
    """Exact 2-branch post-peak-1 residual max statistic matching `evaluate_pair_glrt_admission`.

    Computes `max(max_{|d_nu| > 4*pi/W} |FFT(c_res)|/W, max_{all nu} |FFT(flip(c_res))|/W)`
    under `valid_single_peak` AWGN so the conformal quantiles calibrate the exact 2-branch runtime test.
    """
    w = int(window_len)
    half = w // 2
    n_fft = int(fft_mult) * w
    tau = _centered_tau(w)
    freqs = _fft_freqs(n_fft)
    mainlobe_hw = 4.0 * math.pi / float(w)
    rng = _derive_rng(split, "valid_single_peak", snr_db, "samples_2br", seed_idx=seed_idx)

    sec_list: list[np.ndarray] = []
    for st in range(0, int(n_samples), int(chunk_size)):
        bs = min(int(chunk_size), int(n_samples) - st)
        c_seq, _, _, _ = _generate_regime_batch("valid_single_peak", snr_db, bs, w, tau, rng)
        c_neg = c_seq.copy()
        c_neg[:, half:] = -c_neg[:, half:]

        both = np.concatenate([c_seq, c_neg], axis=0)
        nu_all, s0_all, j_all, _ = _fft_newton_peak_np(both, tau, freqs, n_fft_mult=fft_mult, newton_steps=4)
        use_neg = j_all[bs:] > j_all[:bs]
        nu1 = np.where(use_neg, nu_all[bs:], nu_all[:bs])
        a1 = np.where(use_neg, s0_all[bs:], s0_all[:bs])
        c_win = np.where(use_neg[:, None], c_neg, c_seq)

        tone1 = a1[:, None] * np.exp(1j * nu1[:, None] * tau[None, :])
        c_res = c_win - tone1
        c_res_flip = c_res.copy()
        c_res_flip[:, half:] = -c_res_flip[:, half:]

        r_pos = np.abs(np.fft.fft(c_res, n=n_fft, axis=-1)) / float(w)
        r_neg = np.abs(np.fft.fft(c_res_flip, n=n_fft, axis=-1)) / float(w)
        dist = np.abs(wrap_principal_neg_pi_to_pi_array(freqs[None, :] - nu1[:, None]))
        s_same = np.max(np.where(dist > mainlobe_hw, r_pos, -1.0), axis=-1)
        s_cross = np.max(r_neg, axis=-1)
        sec_list.append(np.maximum(s_same, s_cross))

    return np.concatenate(sec_list)


def build_glrt_calibration_table_w(
    *,
    w_grid: Sequence[int] = W_CALIBRATION_GRID,
    snr_grid_db: Sequence[float] = SNR_GRID_DB_W,
    n_cal: int = 2048,
    fft_mult: int = DEFAULT_FFT_MULT,
    seed_idx: int = 0,
) -> dict[str, Any]:
    """Tabulate finite-sample 2-branch conformal GLRT quantiles across `W in {52, 256, 512, 1024}` x `[-10, +30] dB`."""
    by_window: dict[str, Any] = {}
    for w_raw in w_grid:
        w = int(w_raw)
        rows_by_snr: dict[str, Any] = {}
        for snr_raw in snr_grid_db:
            snr = float(snr_raw)
            s2 = float(10.0 ** (-snr / 10.0))
            sec = _simulate_two_branch_valid_sec_peaks(
                snr,
                int(n_cal),
                window_len=w,
                fft_mult=int(fft_mult),
                split=f"calib_w{w}",
                seed_idx=int(seed_idx),
            )
            q95 = _finite_sample_conformal_quantile(sec, alpha=0.05)
            q99 = _finite_sample_conformal_quantile(sec, alpha=0.01)
            q995 = _finite_sample_conformal_quantile(sec, alpha=0.005)
            q999 = _finite_sample_conformal_quantile(sec, alpha=0.001)
            bern_no_floor = float(bernstein_subexp_threshold(s2, window_len=w, floor=0.0, fft_mult=int(fft_mult)))
            snr_key = f"{snr:+.0f}dB" if snr < 0.0 else f"{snr:.0f}dB"
            rows_by_snr[snr_key] = {
                "snr_db": snr,
                "sigma2_eff": s2,
                "n_cal": int(n_cal),
                "conformal_95": float(q95),
                "conformal_99": float(q99),
                "conformal_995": float(q995),
                "conformal_999": float(q999),
                "empirical_q95": float(np.quantile(sec, 0.95)),
                "empirical_q99": float(np.quantile(sec, 0.99)),
                "empirical_q995": float(np.quantile(sec, 0.995)),
                "empirical_q999": float(np.quantile(sec, 0.999)),
                "max_sec_peak": float(np.max(sec)),
                "bernstein_no_floor_ref": bern_no_floor,
            }
        by_window[str(w)] = {
            "window_len_W": w,
            "mainlobe_exclusion_rad": float(4.0 * math.pi / float(w)),
            "by_snr": rows_by_snr,
        }

    return {
        "schema_version": "stage22_glrt_calibration_table_w_v2_1",
        "glrt_calib_version": GLRT_CALIB_VERSION_W,
        "domain_prefix": PACKAGE_DOMAIN_PREFIX,
        "statistic_definition": "two_branch_post_peak1_residual_max_outside_4pi_over_W",
        "w_grid": [int(w) for w in w_grid],
        "snr_grid_db": [float(s) for s in snr_grid_db],
        "sigma2_eff_min": float(10.0 ** (-max(snr_grid_db) / 10.0)),
        "sigma2_eff_max": float(10.0 ** (-min(snr_grid_db) / 10.0)),
        "n_cal_per_cell": int(n_cal),
        "fft_mult": int(fft_mult),
        "mainlobe_exclusion_formula": "4 * pi / W",
        "min_primary_amp": float(MIN_PRIMARY_AMP),
        "seed_idx": int(seed_idx),
        "by_window": by_window,
    }


def write_calibration_table_w(
    output_path: Path | None = None,
    *,
    n_cal: int = 2048,
    fft_mult: int = DEFAULT_FFT_MULT,
    seed_idx: int = 0,
) -> Path:
    """Generate and write pure-LF finite `glrt_calibration_table_w.json` alongside legacy table."""
    if output_path is None:
        output_path = Path(__file__).resolve().parent / "glrt_calibration_table_w.json"
    table_w = build_glrt_calibration_table_w(n_cal=n_cal, fft_mult=fft_mult, seed_idx=seed_idx)
    _assert_finite_json(table_w)
    text = json.dumps(table_w, indent=2, sort_keys=True, allow_nan=False) + "\n"
    output_path.write_bytes(text.encode("utf-8"))
    _TABLE_W_CACHE[str(output_path.resolve())] = table_w
    return output_path


def load_glrt_calibration_table_w(path: Path | None = None) -> dict[str, Any]:
    """Load and cache `glrt_calibration_table_w.json` (strictly finite JSON)."""
    target = (Path(__file__).resolve().parent / "glrt_calibration_table_w.json") if path is None else Path(path)
    key = str(target.resolve())
    cached = _TABLE_W_CACHE.get(key)
    if cached is not None:
        return cached
    if not target.exists():
        raise FileNotFoundError(
            f"Missing multi-W GLRT calibration table at {target.name}; run write_calibration_table_w()."
        )
    data = json.loads(target.read_text(encoding="utf-8"))
    _assert_finite_json(data, "glrt_calibration_table_w")
    _TABLE_W_CACHE[key] = data
    return data


def _interp_window_entry(win_entry: dict[str, Any], s2_eff: float, level: str) -> float:
    by_snr = win_entry["by_snr"]
    knots = sorted(
        ((float(row["sigma2_eff"]), float(row[level])) for row in by_snr.values()),
        key=lambda kv: kv[0],
    )
    if s2_eff <= knots[0][0]:
        return float(knots[0][1])
    if s2_eff >= knots[-1][0]:
        return float(knots[-1][1])
    log_s2 = math.log10(s2_eff)
    for (s_lo, v_lo), (s_hi, v_hi) in zip(knots[:-1], knots[1:]):
        if s_lo <= s2_eff <= s_hi:
            log_lo = math.log10(s_lo)
            log_hi = math.log10(s_hi)
            t = (log_s2 - log_lo) / max(log_hi - log_lo, 1e-15)
            return float(v_lo + t * (v_hi - v_lo))
    return float(knots[-1][1])


def calibrated_glrt_threshold(
    s2_eff: float,
    *,
    window_len: int = DEFAULT_WINDOW_LEN,
    level: str = "conformal_99",
    colored_real_rf: bool = False,
    table_w: dict[str, Any] | None = None,
) -> tuple[float, str]:
    """Return `(threshold, status_tag)` for `GLRT v2.1-W` across `W in {52, 256, 512, 1024}` x `[-10, +30] dB`.

    - Within `[-10, +30] dB` (`1e-3 <= s2_eff <= 10.0`) on a tabulated `W`: log-linearly
      interpolated finite-sample conformal quantile (`CALIBRATED_CONFORMAL_TABLE_W`, or
      `UNCERTIFIED_COLORED_REAL_RF` when `colored_real_rf=True`).
    - Within `[-10, +30] dB` on a non-grid `W`: nearest-grid conformal value scaled by
      `sqrt((W0 * ln(16*W)) / (W * ln(16*W0)))` (`UNCERTIFIED_WINDOW_SCALED`).
    - Outside `[-10, +30] dB` (e.g. `SNR > 30 dB` or `SNR < -10 dB`): analytical sub-exponential
      Bernstein bound (`BERNSTEIN_EXTRAPOLATED`, floor-free for high-SNR continuity).
    """
    s2 = float(s2_eff)
    w = int(window_len)
    if not math.isfinite(s2) or s2 < 0.0:
        raise ValueError(f"s2_eff must be finite and >= 0, got {s2_eff!r}")
    if w < 4:
        raise ValueError(f"window_len must be >= 4, got {window_len!r}")
    if level not in ("conformal_95", "conformal_99", "conformal_995", "conformal_999"):
        raise ValueError(
            f"Unsupported level={level!r}; expected conformal_95|conformal_99|conformal_995|conformal_999"
        )

    tbl = load_glrt_calibration_table_w() if table_w is None else table_w
    s2_min = float(tbl["sigma2_eff_min"])
    s2_max = float(tbl["sigma2_eff_max"])

    if s2 < s2_min or s2 > s2_max:
        thresh = float(bernstein_subexp_threshold(s2, window_len=w, floor=0.0))
        tag = "BERNSTEIN_EXTRAPOLATED_COLORED_REAL_RF" if colored_real_rf else "BERNSTEIN_EXTRAPOLATED"
        return thresh, tag

    by_win = tbl["by_window"]
    w_key = str(w)
    if w_key in by_win:
        thresh = _interp_window_entry(by_win[w_key], s2, level)
        tag = "UNCERTIFIED_COLORED_REAL_RF" if colored_real_rf else "CALIBRATED_CONFORMAL_TABLE_W"
        return float(thresh), tag

    avail_ws = sorted(int(k) for k in by_win.keys())
    w0 = min(avail_ws, key=lambda cand: abs(math.log(float(cand)) - math.log(float(w))))
    t0 = _interp_window_entry(by_win[str(w0)], s2, level)
    scale = math.sqrt((float(w0) * math.log(16.0 * float(w))) / (float(w) * math.log(16.0 * float(w0))))
    tag = "UNCERTIFIED_WINDOW_SCALED_COLORED_REAL_RF" if colored_real_rf else "UNCERTIFIED_WINDOW_SCALED"
    return float(t0 * scale), tag


if __name__ == "__main__":
    out_file = write_calibration_table()
    print(f"Wrote {out_file.name} ({out_file.stat().st_size} bytes)")


__all__ = [
    "CANDIDATE_FLOOR",
    "CANDIDATE_Z_MULT",
    "GLRT_CALIB_VERSION_W",
    "GLRT_CONVENTIONS",
    "MIN_MF_B_CONTRAST",
    "MIN_PILOT_FLATNESS_TMPL",
    "MIN_PRIMARY_AMP",
    "REGIME_NAMES",
    "SNR_GRID_DB",
    "SNR_GRID_DB_W",
    "W_CALIBRATION_GRID",
    "bernstein_subexp_threshold",
    "build_glrt_calibration_table_w",
    "calibrated_glrt_threshold",
    "candidate_threshold",
    "classify_regime_certification",
    "clopper_pearson_one_sided_upper",
    "estimate_effective_sigma2",
    "load_glrt_calibration_table_w",
    "pilot_flatness_metric",
    "plugin_sigma2_from_residual_power",
    "pre_glrt_pa_clip_and_flatness_gate",
    "run_glrt_calibration",
    "write_calibration_table",
    "write_calibration_table_w",
]
