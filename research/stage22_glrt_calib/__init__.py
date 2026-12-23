"""Stage 22 Dot2API #58 Amendment #4: GLRT Empirical Calibration & CFO Safe Half-Width.

Standalone, fail-closed calibration and certificate package covering:
- `glrt_calibrator`: explicit complex variance/normalization/time conventions, Monte Carlo
  calibration of `max(0.25, 3*sqrt((2*sigma2_hat + sigma2_hat^2)*ln(16*W)/W))` across
  `{0, 5, 10, 20} dB` x `{valid_single_peak, null_noise, dual_peak, colored_noise,
  aliased_pi_128, witness_H, witness_C}`, accounting for sub-exponential product noise tails,
  post-peak-1 conditional peak-2 order statistics, overlapping FFT bin correlation, and
  same-root plug-in `sigma2_hat`.
- `cfo_safe_halfwidth`: exact `2*pi/Delta_t` complex period, zero-centered safe half-width
  `< pi/256` when `Delta_t = 256` (period `pi/128`), explicit `[-pi, pi)` principal branch,
  non-silent Q4 `+-pi` / `+-pi/2` rejection, and strictly separated provenance certificates
  for algebraic `CRT(256, 255)` existence vs. empirical noisy `>= 30 dB` coverage.
"""
from __future__ import annotations

PACKAGE_DOMAIN_PREFIX: str = "EMFF_STAGE22_GLRT_CALIB_V1"
DEFAULT_WINDOW_LEN: int = 512
DEFAULT_HALF_LEN: int = 256
DEFAULT_FFT_MULT: int = 8
LEGACY_ABS_CFO_ADMISSION_RAD: float = 0.05

from .cfo_safe_halfwidth import (  # noqa: E402
    build_dyadic_noisy_coverage_certificate,
    cfo_safe_halfwidth,
    unwrap_branch_aware_dyadic_ladder,
)
from .glrt_calibrator import (  # noqa: E402
    GLRT_CALIB_VERSION_W,
    MIN_PRIMARY_AMP,
    SNR_GRID_DB_W,
    W_CALIBRATION_GRID,
    build_glrt_calibration_table_w,
    calibrated_glrt_threshold,
    estimate_effective_sigma2,
    load_glrt_calibration_table_w,
    pre_glrt_pa_clip_and_flatness_gate,
    write_calibration_table_w,
)

__all__ = [
    "DEFAULT_FFT_MULT",
    "DEFAULT_HALF_LEN",
    "DEFAULT_WINDOW_LEN",
    "GLRT_CALIB_VERSION_W",
    "LEGACY_ABS_CFO_ADMISSION_RAD",
    "MIN_PRIMARY_AMP",
    "PACKAGE_DOMAIN_PREFIX",
    "SNR_GRID_DB_W",
    "W_CALIBRATION_GRID",
    "build_dyadic_noisy_coverage_certificate",
    "build_glrt_calibration_table_w",
    "calibrated_glrt_threshold",
    "cfo_safe_halfwidth",
    "estimate_effective_sigma2",
    "load_glrt_calibration_table_w",
    "pre_glrt_pa_clip_and_flatness_gate",
    "unwrap_branch_aware_dyadic_ladder",
    "write_calibration_table_w",
]
