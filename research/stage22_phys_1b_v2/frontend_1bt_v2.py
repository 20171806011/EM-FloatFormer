"""Stage 22B v2: Hardened Prompt-Blind 1B-T Physical Frontend & 4-Part GLRT Admission Gate.

Fixes all 4 verified Stage 22 Phase-1 physical frontend defects while reusing canonical
signal physics from `research/stage20_pairformer_cpu`, `research/stage20_rcg_rnd`, and
frozen `research/stage22_phys_1b`:
1. Wires the 4-part SNR-normalized GLRT `MF` admission gate (Round-3 Ruling H1):
     (a) `|nu_hat| <= 0.05` (ABS_CFO_ADMISSION_RAD_V2)
     (b) `|mf_b| >= 0.10` (with `low_contrast_lt_0p15` warning telemetry)
     (c) `pilot_flatness_tmpl >= 0.80` (rejects sparse/periodic pilots like Witness H)
     (d) `glrt_sec_peak <= max(0.25, 3.0 * sqrt((2*sigma2_hat + sigma2_hat**2) * ln(16*W) / W))`
         (accepts valid 0/5 dB bursts where raw R^2 is 0.250/0.577 while rejecting Witness C!)
   Plus logs pre-residual same-branch alias peak to catch Witness H even without a template.
2. Deprecates `Q4` (`omega = pi -> 0`) to explicit diagnostic-only opt-in.
3. Freezes `EM2 alpha = 0.65` and evaluates `detect_loop_defect` on RAW `G0`, logging BOTH
   `raw_g0_max_defect` and `post_em2_g2_max_defect` (fixing the false
   `em2_preserves_non_closed_holonomy: true` bug caused by `lambda_EM2 = 0.157528`
   contracting `1.4142 -> 0.3513`).
4. Exposes all co-primary frontends: `T_ORACLE`, `T_EM2`, `T_EDGE`, `T_SINGER`, `T_RAW_F`,
   `T_B0_PHYS`, diagnostic `T_B0_PHYS_CAL`, and Row 0 `solve_sealed_table_rule_host`.
5. Strictly decouples pre-render `canonical_table_sha256` from codec `rendered_prompt_sha256`.
"""
from __future__ import annotations

import os

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

from dataclasses import dataclass, field
import hashlib
import math
import time
from typing import Any, Callable, Literal, Mapping, Sequence

import numpy as np
import torch

from research.stage20_pairformer_cpu.data_s20c import (
    BURST_LEN,
    HALF_BURST_LEN,
    HOP_LEN,
    MAX_SLOTS,
    PAGE_BLOCKS,
    PAGE_LEN,
    PAIR_INDICES_4,
    canonical_power_f64,
    make_power0_page,
)
from research.stage20_pairformer_cpu.operators_s20c import (
    EPS,
    DerotationResult,
    _build_derotation_from_nu,
    _compute_pair_cross_and_dens,
    _get_fftfreqs,
    _get_tau,
    detect_loop_defect,
    enforce_upper_hermitian,
    localize_full_page,
    run_derotator,
    run_em2_single_branch,
    run_graph_arm,
    run_loop_only_single_branch,
    run_oracle_exact_timing_cfo,
    slice_known_windows,
    wrap_neg_pi_to_pi_np,
)
from research.stage20_rcg_rnd.data_s20 import (
    DEFAULT_ENERGY_THRESHOLD,
    PAIR_INDICES,
    QuantizedOperatorState,
    S20QuerySpec,
    _hash_state_rows,
    _local_extract_b0,
    _quant_power,
    _quant_unit,
    canonicalize_state_and_aliases,
    extract_s20_operator_state,
    oracle_o2_state_solve,
    render_s20_struct_table,
    verify_lossless_24_to_307,
)
from research.stage22_phys_1b.frontend_1bt import (
    FORBIDDEN_QUERY_KEYS,
    NonDeployableOracleError,
    OracleDiagnosticMetadata,
    PromptBlindIsolationError,
    _assemble_canonical_state,
    _normalize_iq_input,
    _null_operator_state,
    _pair_rows_from_graph_arm,
    _slot_rows_from_loc_and_power,
    extract_discrete_physical_state,
    solve_sealed_table_rule_host as _base_solve_sealed_table_rule_host,
)

from . import (
    ABS_CFO_ADMISSION_RAD_V2,
    ALL_FRONTENDS_V2,
    DEPLOYABLE_FRONTENDS_V2,
    EM2_ALPHA_FROZEN_V2,
    GLRT_FFT_MULT_V2,
    GLRT_PEAK_FLOOR_V2,
    GLRT_SIGMA_MULT_V2,
    MF_CONTRAST_FAILCLOSED_V2,
    MF_CONTRAST_WARN_V2,
    PILOT_FLATNESS_MIN_V2,
    PRIMARY_FRONTEND_V2,
    RAW_HOLONOMY_DEFECT_THRESHOLD_V2,
)

FrontendNameV2 = Literal[
    "T_EM2",
    "T_EDGE",
    "T_SINGER",
    "T_RAW_F",
    "T_B0_PHYS",
    "T_B0_PHYS_CAL",
    "T_ORACLE",
]
ControlModeV2 = Literal["full", "power_68", "null_68", "text_struct"]
CodecRendererFn = Callable[[QuantizedOperatorState], str]

PERMITTED_METADATA_KEYS_V2: frozenset[str] = frozenset(
    {
        "frontend_name",
        "mode",
        "window_len",
        "hop_len",
        "energy_threshold",
        "max_slots",
        "allow_diagnostic_oracle",
        "oracle_diagnostics",
        "pilot_template",
        "noise_var_sigma2_override",
        "enforce_glrt_gate",
        "codec_name",
        "em2_alpha",
    }
)


class DeprecatedDerotatorError(RuntimeError):
    """Raised when deprecated `Q4` derotator is called outside diagnostic-only opt-in."""


class AdmissionGateError(RuntimeError):
    """Raised on malformed GLRT admission inputs."""


@dataclass(frozen=True)
class PermittedPhysicalMetadataV2:
    """Whitelisted capture-side metadata accepted by PromptBlindPhysicalFrontend1BTV2."""

    frontend_name: FrontendNameV2 = PRIMARY_FRONTEND_V2  # type: ignore[assignment]
    mode: ControlModeV2 = "full"
    window_len: int = BURST_LEN
    hop_len: int = HOP_LEN
    energy_threshold: float = DEFAULT_ENERGY_THRESHOLD
    max_slots: int = MAX_SLOTS
    allow_diagnostic_oracle: bool = False
    oracle_diagnostics: OracleDiagnosticMetadata | None = None
    pilot_template: np.ndarray | None = None
    noise_var_sigma2_override: float | None = None
    enforce_glrt_gate: bool = True
    codec_name: str = "legacy_352"
    em2_alpha: float = EM2_ALPHA_FROZEN_V2

    def __post_init__(self) -> None:
        if self.frontend_name not in ALL_FRONTENDS_V2:
            raise ValueError(
                f"Unknown frontend_name={self.frontend_name!r}; expected one of {ALL_FRONTENDS_V2}"
            )
        if self.mode not in ("full", "power_68", "null_68", "text_struct"):
            raise ValueError(f"Unknown mode={self.mode!r}")
        if abs(float(self.em2_alpha) - EM2_ALPHA_FROZEN_V2) > 1e-12:
            raise ValueError(
                f"EM2 alpha is frozen at {EM2_ALPHA_FROZEN_V2} per Ruling D4 (got {self.em2_alpha}); "
                "run detect_loop_defect on raw G0 instead of retuning alpha."
            )
        if self.noise_var_sigma2_override is not None:
            sv = float(self.noise_var_sigma2_override)
            if not math.isfinite(sv) or sv < 0.0:
                raise ValueError(f"noise_var_sigma2_override must be finite and >= 0, got {sv}")
        if self.frontend_name == "T_ORACLE":
            if not self.allow_diagnostic_oracle:
                raise NonDeployableOracleError(
                    "T_ORACLE is strictly diagnostic-only and NEVER deployable; "
                    "set allow_diagnostic_oracle=True explicitly."
                )
            if self.mode != "null_68" and self.oracle_diagnostics is None:
                raise NonDeployableOracleError(
                    "T_ORACLE requires OracleDiagnosticMetadata(starts, omegas) for non-null modes."
                )
        else:
            if self.oracle_diagnostics is not None:
                raise PromptBlindIsolationError(
                    f"Deployable/non-oracle frontend {self.frontend_name!r} MUST NOT receive oracle_diagnostics!"
                )

    @classmethod
    def from_mapping(cls, raw: Mapping[str, Any]) -> PermittedPhysicalMetadataV2:
        """Fail-closed constructor rejecting any forbidden query/truth or unwhitelisted key."""
        if not isinstance(raw, Mapping):
            raise PromptBlindIsolationError(f"Expected Mapping, got {type(raw).__name__}")
        keys = {str(k) for k in raw.keys()}
        bad_forbidden = sorted(keys & FORBIDDEN_QUERY_KEYS)
        if bad_forbidden:
            raise PromptBlindIsolationError(
                f"Forbidden query/truth keys passed to prompt-blind v2 frontend: {bad_forbidden}"
            )
        unknown = sorted(keys - PERMITTED_METADATA_KEYS_V2)
        if unknown:
            raise PromptBlindIsolationError(
                f"Unwhitelisted metadata keys rejected by prompt-blind v2 frontend: {unknown}"
            )
        return cls(**dict(raw))


@dataclass(frozen=True)
class EdgeGLRTDecision:
    """Per-edge 4-part SNR-normalized GLRT MF admission record (Ruling H1)."""

    i: int
    j: int
    admitted: bool
    nu_hat_rad: float
    mf_b: float
    q_branch: int
    sigma2_hat: float
    pilot_flatness_tmpl: float | None
    pilot_flatness_pass: bool
    glrt_sec_peak: float
    glrt_threshold: float
    pre_res_same_branch_alias_peak: float
    raw_r2_diag: float
    expected_single_tone_r2_diag: float
    low_contrast_lt_0p15: bool
    reject_reasons: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "i": int(self.i),
            "j": int(self.j),
            "admitted": bool(self.admitted),
            "nu_hat_rad": float(self.nu_hat_rad),
            "mf_b": float(self.mf_b),
            "q_branch": int(self.q_branch),
            "sigma2_hat": float(self.sigma2_hat),
            "pilot_flatness_tmpl": (
                None if self.pilot_flatness_tmpl is None else float(self.pilot_flatness_tmpl)
            ),
            "pilot_flatness_pass": bool(self.pilot_flatness_pass),
            "glrt_sec_peak": float(self.glrt_sec_peak),
            "glrt_threshold": float(self.glrt_threshold),
            "pre_res_same_branch_alias_peak": float(self.pre_res_same_branch_alias_peak),
            "raw_r2_diag": float(self.raw_r2_diag),
            "expected_single_tone_r2_diag": float(self.expected_single_tone_r2_diag),
            "low_contrast_lt_0p15": bool(self.low_contrast_lt_0p15),
            "reject_reasons": list(self.reject_reasons),
        }


@dataclass(frozen=True)
class SealedFrontendTable1BTV2:
    """Sealed physical table with decoupled pre-render canonical SHA-256 and codec rendered SHA-256."""

    frontend_name: FrontendNameV2
    mode: ControlModeV2
    is_deployable: bool
    state: QuantizedOperatorState
    canonical_table_text: str
    canonical_table_sha256: str
    rendered_prompt_text: str
    rendered_prompt_sha256: str
    codec_name: str
    token_ids_sha256: str | None
    state_sha256: str
    input_iq_sha256: str
    sealed_before_query: bool = True
    seal_sequence_id: int = 0
    diagnostics: dict[str, Any] = field(default_factory=dict)

    # Backwards-compatible aliases referencing the canonical pre-render table
    @property
    def table_text(self) -> str:
        return self.canonical_table_text

    @property
    def table_sha256(self) -> str:
        return self.canonical_table_sha256

    def verify_seal(self) -> bool:
        canon_exp = hashlib.sha256(self.canonical_table_text.encode("utf-8")).hexdigest()
        rend_exp = hashlib.sha256(self.rendered_prompt_text.encode("utf-8")).hexdigest()
        return (
            canon_exp == self.canonical_table_sha256
            and rend_exp == self.rendered_prompt_sha256
            and self.state.state_sha256 == self.state_sha256
        )


@dataclass(frozen=True)
class SealedQueryEnvelope1BTV2:
    """Late-query envelope attached strictly AFTER verifying the sealed v2 physical table."""

    sealed_table: SealedFrontendTable1BTV2
    late_query_suffix: str
    envelope_sha256: str


# =============================================================================
# 1. Deprecated Q4 Guard & Noise-Adaptive Diagnostic B0 Calibration
# =============================================================================


def run_derotator_v2(
    name: Literal["RAW", "LAG1", "Q4", "MF"],
    pooled: torch.Tensor,
    slot_valid: np.ndarray,
    *,
    allow_deprecated_q4_diagnostic: bool = False,
    eps: float = EPS,
) -> DerotationResult:
    """Wrapper deprecating `Q4` (`omega = pi -> 0` blind spot) to explicit diagnostic-only opt-in."""
    if name == "Q4" and not allow_deprecated_q4_diagnostic:
        raise DeprecatedDerotatorError(
            "Derotator 'Q4' is deprecated to diagnostic-only in Stage 22 v2 "
            "(omega = 1.0*pi aliases to 0.000 <= 0.05 on aligned starts). "
            "Set allow_deprecated_q4_diagnostic=True explicitly for diagnostic audits only."
        )
    return run_derotator(name, pooled, slot_valid, eps=eps)


def compute_calibrated_b0_threshold(
    page_c64: np.ndarray,
    *,
    floor_threshold: float = DEFAULT_ENERGY_THRESHOLD,
) -> tuple[float, float]:
    """Estimate noise-adaptive diagnostic `T_B0_PHYS_CAL` block-energy threshold.

    Since at most 4*4=16 of 64 blocks contain bursts, the median block mean power tracks
    off-burst AWGN variance `sigma^2` robustly. Setting `max(floor, median + floor)` restores
    0 dB burst localization without touching CFO derotation.
    """
    pwr = canonical_power_f64(page_c64)
    block_mean = np.mean(pwr.reshape(PAGE_BLOCKS, HOP_LEN), axis=1, dtype=np.float64)
    noise_med = float(np.median(block_mean))
    cal_thresh = max(float(floor_threshold), noise_med + float(floor_threshold))
    return cal_thresh, noise_med


def extract_b0_phys_cal_state(
    page_c64: np.ndarray,
    *,
    mode: ControlModeV2 = "full",
    floor_threshold: float = DEFAULT_ENERGY_THRESHOLD,
) -> tuple[QuantizedOperatorState, dict[str, Any]]:
    """Diagnostic noise-adaptive `T_B0_PHYS_CAL` extractor (still un-derotated RAW coherence)."""
    if mode == "null_68":
        return _null_operator_state(), {"cal_energy_threshold": float(floor_threshold), "noise_median_block_pwr": 0.0}
    cal_thresh, noise_med = compute_calibrated_b0_threshold(page_c64, floor_threshold=floor_threshold)
    if mode == "text_struct":
        base_pow = _local_extract_b0(page_c64, mode="power_68", energy_threshold=cal_thresh)
        slots_t = tuple((v, sb, 0, 0) for (v, sb, _p0, _p1) in base_pow.slot_rows)
        pairs_t = tuple((v, 0, 0, 0, 0) for (v, _r0, _m0, _r1, _m1) in base_pow.pair_rows)
        st = QuantizedOperatorState(
            mode="text_struct",  # type: ignore[arg-type]
            detection_status=base_pow.detection_status,
            num_detected=base_pow.num_detected,
            slot_rows=slots_t,
            pair_rows=pairs_t,
            state_sha256=_hash_state_rows(slots_t, pairs_t),
        )
    else:
        st = _local_extract_b0(page_c64, mode=mode, energy_threshold=cal_thresh)
    return st, {
        "cal_energy_threshold": float(cal_thresh),
        "noise_median_block_pwr": float(noise_med),
    }


# =============================================================================
# 2. 4-Part SNR-Normalized GLRT MF Admission Gate (Round-3 Ruling H1)
# =============================================================================


def estimate_off_burst_noise_variance(
    page_c128: np.ndarray,
    slot_sample_starts: Sequence[int],
    *,
    window_len: int = BURST_LEN,
    hop_len: int = HOP_LEN,
) -> float:
    """Estimate complex AWGN variance `sigma^2 = E[|n|^2]` from off-burst page samples.

    Uses only blocks strictly disjoint from every detected burst window `[off, off + W)`.
    Falls back to `0.0` when the entire page is covered (fail-closed toward stricter GLRT).
    """
    arr = np.asarray(page_c128, dtype=np.complex128).ravel()
    total = arr.size
    mask = np.ones(total, dtype=bool)
    for st in slot_sample_starts:
        off = int(st)
        if off >= 0:
            lo = max(0, off)
            hi = min(total, off + int(window_len))
            mask[lo:hi] = False
    # Also guard 1 block margin around detected bursts so soft pooling tails never leak signal
    if np.any(~mask):
        busy = ~mask
        guard = int(hop_len)
        for st in slot_sample_starts:
            off = int(st)
            if off >= 0:
                lo = max(0, off - guard)
                hi = min(total, off + int(window_len) + guard)
                busy[lo:hi] = True
        quiet_vals = arr[~busy]
        if quiet_vals.size < hop_len:
            quiet_vals = arr[mask]
    else:
        quiet_vals = arr[mask]
    if quiet_vals.size == 0:
        return 0.0
    pwr = quiet_vals.real * quiet_vals.real + quiet_vals.imag * quiet_vals.imag
    # Robust check: if quiet energy is essentially 0 (noiseless), return 0.0
    return float(max(0.0, np.mean(pwr, dtype=np.float64)))


def compute_pilot_flatness_ratio(pilot: np.ndarray | Sequence[complex]) -> float:
    """Compute `min_t |p[t]|^2 / mean_t |p[t]|^2` in `[0, 1]` (0.0 on degenerate/zero pilots)."""
    p = np.asarray(pilot, dtype=np.complex128).ravel()
    if p.size == 0:
        return 0.0
    if not (np.all(np.isfinite(p.real)) and np.all(np.isfinite(p.imag))):
        return 0.0
    pwr = p.real * p.real + p.imag * p.imag
    mean_p = float(np.mean(pwr, dtype=np.float64))
    if mean_p <= EPS:
        return 0.0
    min_p = float(np.min(pwr))
    return float(min_p / mean_p)


def glrt_secondary_peak_threshold(sigma2_hat: float, window_len: int = BURST_LEN) -> float:
    """Exact Ruling H1 threshold: `max(0.25, 3.0 * sqrt((2*s^2 + s^4) * ln(16*W) / W))`."""
    s2 = max(0.0, float(sigma2_hat))
    w = max(2, int(window_len))
    dyn = GLRT_SIGMA_MULT_V2 * math.sqrt(
        (2.0 * s2 + s2 * s2) * math.log(float(GLRT_FFT_MULT_V2 * w)) / float(w)
    )
    return float(max(GLRT_PEAK_FLOOR_V2, dyn))


def expected_single_tone_r2(sigma2_hat: float) -> float:
    """Exact analytical expected raw R^2 = (1 + sigma^2)^(-2) for unit-pilot AWGN cross-product."""
    s2 = max(0.0, float(sigma2_hat))
    return float(1.0 / ((1.0 + s2) ** 2))


def evaluate_pair_glrt_admission(
    c_seq: np.ndarray | torch.Tensor,
    *,
    nu_hat: float,
    mf_b: float,
    q_branch: int,
    sigma2_hat: float,
    i: int = 0,
    j: int = 1,
    slot_i_mean_power: float | None = None,
    slot_j_mean_power: float | None = None,
    pilot_template: np.ndarray | None = None,
    cfo_max_rad: float = ABS_CFO_ADMISSION_RAD_V2,
    mf_b_min: float = MF_CONTRAST_FAILCLOSED_V2,
    mf_b_warn: float = MF_CONTRAST_WARN_V2,
    flatness_min: float = PILOT_FLATNESS_MIN_V2,
    eps: float = EPS,
) -> EdgeGLRTDecision:
    """Evaluate Ruling H1 4-part SNR-normalized GLRT admission gate for one pair cross-sequence `c[t]`."""
    c_t = (
        c_seq.detach().to(device="cpu", dtype=torch.complex128).ravel()
        if isinstance(c_seq, torch.Tensor)
        else torch.from_numpy(np.asarray(c_seq, dtype=np.complex128).ravel())
    )
    W = int(c_t.numel())
    if W < 4 or W % 2 != 0:
        raise AdmissionGateError(f"Expected even burst length W >= 4, got {W}")
    half = W // 2
    nu_f = float(nu_hat)
    b_f = float(mf_b)
    q_i = 1 if int(q_branch) >= 0 else -1
    s2_f = max(0.0, float(sigma2_hat))

    if not (math.isfinite(nu_f) and math.isfinite(b_f) and math.isfinite(s2_f)):
        raise AdmissionGateError("Non-finite admission inputs")

    tau, _ = _get_tau(W)
    n_fft = 8 * W
    freqs = _get_fftfreqs(n_fft)

    # Known-template flatness check (Part 3: catches Witness H without killing noisy 0 dB RX)
    if pilot_template is not None:
        flat_tmpl: float | None = compute_pilot_flatness_ratio(pilot_template)
        flat_ok = flat_tmpl >= float(flatness_min)
    else:
        flat_tmpl = None
        flat_ok = True

    # Fit winning single-tone complex amplitude alpha_hat on branch q_i at frequency nu_f
    q_vec = torch.ones(W, dtype=torch.float64)
    q_vec[half:] = float(q_i)
    ph = -nu_f * tau
    demod = torch.complex(torch.cos(ph), torch.sin(ph))
    alpha_hat = (c_t * q_vec * demod).sum() / float(W)
    tone = alpha_hat * q_vec * torch.conj(demod)
    c_res = c_t - tone

    # Compute raw R^2 strictly as diagnostic telemetry (shows 0.250 @ 0 dB, 0.577 @ 5 dB!)
    e_c = float((c_t.real.square() + c_t.imag.square()).sum().item())
    e_res = float((c_res.real.square() + c_res.imag.square()).sum().item())
    raw_r2 = float(max(0.0, 1.0 - (e_res / e_c))) if e_c > eps else 0.0

    # Normalization scale:
    # - When slot powers are available: sqrt(max(P_i - s2, eps) * max(P_j - s2, eps))
    #   gives ~1.0 for unit-pilot AWGN (0/5/10/20 dB) and ~2.059 for Witness C (1.0 + 1.8*tone),
    #   producing exact peak ~0.4856 > 0.25!
    # - When slot powers are absent (raw c_seq unit tests): sqrt(max(mean|c|^2 - (2s2+s2^2), |alpha_hat|^2, eps))
    alpha_abs = float(alpha_hat.abs().item())
    if slot_i_mean_power is not None and slot_j_mean_power is not None:
        pi_sig = max(float(slot_i_mean_power) - s2_f, 1e-6)
        pj_sig = max(float(slot_j_mean_power) - s2_f, 1e-6)
        sig_scale = math.sqrt(pi_sig * pj_sig)
    else:
        mean_c2 = e_c / float(W)
        noise_c2 = 2.0 * s2_f + s2_f * s2_f
        sig_scale = math.sqrt(max(mean_c2 - noise_c2, alpha_abs * alpha_abs, eps))
    sig_scale = max(sig_scale, eps)

    # Residual GLRT secondary peak across BOTH branches (q=+1, q=-1):
    # mask ONLY |nu - nu_hat| <= 2*pi/W on the winning branch q_i so cross-branch interferers
    # like Witness C (q=+1 vs winning q=-1) are never masked out.
    res_pos = c_res
    res_neg = c_res.clone()
    res_neg[half:] = -res_neg[half:]
    spec_res = torch.fft.fft(torch.stack([res_pos, res_neg], dim=0), n=n_fft, dim=-1)
    mag_res = spec_res.abs() / (float(W) * sig_scale)
    d_nu = torch.remainder(freqs - nu_f + math.pi, 2.0 * math.pi) - math.pi
    mainlobe_mask = d_nu.abs() <= (2.0 * math.pi / float(W))
    win_row = 0 if q_i == 1 else 1
    mag_res[win_row, mainlobe_mask] = 0.0
    glrt_sec_peak = float(mag_res.max().item())

    # Pre-residual same-branch outside-mainlobe alias peak (catches Witness H period-128 alias
    # even when pilot_template is absent; clean Dirichlet sidelobes beyond 4*pi/W are <= 0.13)
    c_win = c_t * q_vec
    spec_pre = torch.fft.fft(c_win, n=n_fft, dim=-1)
    mag_pre = spec_pre.abs() / (float(W) * sig_scale)
    wide_mainlobe = d_nu.abs() <= (4.0 * math.pi / float(W))
    mag_pre[wide_mainlobe] = 0.0
    pre_res_alias_peak = float(mag_pre.max().item())

    glrt_thresh = glrt_secondary_peak_threshold(s2_f, window_len=W)

    reasons: list[str] = []
    if abs(nu_f) > float(cfo_max_rad):
        reasons.append("CFO_EXCEEDS_0P05")
    if abs(b_f) < float(mf_b_min):
        reasons.append("MF_CONTRAST_LT_0P10")
    if not flat_ok:
        reasons.append("PILOT_FLATNESS_LT_0P80")
    if glrt_sec_peak > glrt_thresh:
        reasons.append("GLRT_SEC_PEAK_EXCEEDS_THRESHOLD")
    if pilot_template is None and pre_res_alias_peak > glrt_thresh:
        reasons.append("PRE_RES_ALIAS_PEAK_EXCEEDS_THRESHOLD")
    if alpha_abs <= eps:
        reasons.append("ZERO_FITTED_TONE")

    return EdgeGLRTDecision(
        i=int(i),
        j=int(j),
        admitted=(len(reasons) == 0),
        nu_hat_rad=nu_f,
        mf_b=b_f,
        q_branch=q_i,
        sigma2_hat=s2_f,
        pilot_flatness_tmpl=flat_tmpl,
        pilot_flatness_pass=bool(flat_ok),
        glrt_sec_peak=glrt_sec_peak,
        glrt_threshold=glrt_thresh,
        pre_res_same_branch_alias_peak=pre_res_alias_peak,
        raw_r2_diag=raw_r2,
        expected_single_tone_r2_diag=expected_single_tone_r2(s2_f),
        low_contrast_lt_0p15=bool(abs(b_f) < float(mf_b_warn)),
        reject_reasons=tuple(reasons),
    )


def apply_glrt_admission_gate_to_derot(
    derot_mf: DerotationResult,
    pooled: torch.Tensor,
    *,
    sigma2_hat: float,
    pilot_template: np.ndarray | None = None,
    enforce_gate: bool = True,
) -> tuple[DerotationResult, dict[str, Any]]:
    """Run Ruling H1 4-part GLRT gate on every active pair of `derot_mf`, zeroing rejected edges."""
    assert derot_mf.mf_b is not None and derot_mf.mf_q_branch is not None
    c_pairs, _, _, _ = _compute_pair_cross_and_dens(pooled)
    W = int(pooled.shape[-1])
    slot_p = (pooled.real.square() + pooled.imag.square()).mean(dim=-1)  # [B, 4]

    new_support = derot_mf.support_M.clone()
    new_g0 = derot_mf.g_h0.clone()
    new_g1 = derot_mf.g_h1.clone()
    new_gf = derot_mf.g_full.clone()
    new_valid = derot_mf.pair_derot_valid.clone()

    decisions: list[dict[str, Any]] = []
    n_checked = 0
    n_rejected = 0
    n_low_contrast_warn = 0
    min_mf_b = 1.0
    max_glrt_peak = 0.0
    min_raw_r2 = 1.0

    for p_idx, (i, j) in enumerate(PAIR_INDICES_4):
        if not bool(derot_mf.support_M[0, i, j].item()):
            continue
        n_checked += 1
        nu_ij = float(derot_mf.nu[0, i, j].item())
        b_ij = float(derot_mf.mf_b[0, i, j].item())
        q_ij = int(derot_mf.mf_q_branch[0, i, j].item())
        dec = evaluate_pair_glrt_admission(
            c_pairs[0, p_idx],
            nu_hat=nu_ij,
            mf_b=b_ij,
            q_branch=q_ij,
            sigma2_hat=sigma2_hat,
            i=i,
            j=j,
            slot_i_mean_power=float(slot_p[0, i].item()),
            slot_j_mean_power=float(slot_p[0, j].item()),
            pilot_template=pilot_template,
        )
        decisions.append(dec.to_dict())
        min_mf_b = min(min_mf_b, abs(dec.mf_b))
        max_glrt_peak = max(max_glrt_peak, dec.glrt_sec_peak)
        min_raw_r2 = min(min_raw_r2, dec.raw_r2_diag)
        if dec.low_contrast_lt_0p15:
            n_low_contrast_warn += 1
        if not dec.admitted:
            n_rejected += 1
            if enforce_gate:
                new_support[0, i, j] = False
                new_support[0, j, i] = False
                new_valid[0, i, j] = False
                new_valid[0, j, i] = False
                new_g0[0, i, j] = 0.0 + 0.0j
                new_g0[0, j, i] = 0.0 + 0.0j
                new_g1[0, i, j] = 0.0 + 0.0j
                new_g1[0, j, i] = 0.0 + 0.0j
                new_gf[0, i, j] = 0.0 + 0.0j
                new_gf[0, j, i] = 0.0 + 0.0j

    gated_derot = DerotationResult(
        name=derot_mf.name,
        nu=derot_mf.nu,
        g_full=enforce_upper_hermitian(new_gf, zero_diag=True),
        g_h0=enforce_upper_hermitian(new_g0, zero_diag=True),
        g_h1=enforce_upper_hermitian(new_g1, zero_diag=True),
        den_full=derot_mf.den_full,
        den_h0=derot_mf.den_h0,
        den_h1=derot_mf.den_h1,
        pair_derot_valid=new_valid,
        support_M=new_support,
        mf_b=derot_mf.mf_b,
        mf_q_branch=derot_mf.mf_q_branch,
        kappa=derot_mf.kappa,
        slot_omega=derot_mf.slot_omega,
        slot_omega_valid=derot_mf.slot_omega_valid,
    )
    telemetry = {
        "gate_enforced": bool(enforce_gate),
        "sigma2_hat": float(sigma2_hat),
        "glrt_threshold": float(glrt_secondary_peak_threshold(sigma2_hat, window_len=W)),
        "expected_single_tone_r2_diag": float(expected_single_tone_r2(sigma2_hat)),
        "edges_checked": int(n_checked),
        "cfo_rejected_edges": int(n_rejected),
        "edges_admitted": int(n_checked - n_rejected),
        "low_contrast_lt_0p15_count": int(n_low_contrast_warn),
        "min_mf_b": (float(min_mf_b) if n_checked > 0 else 0.0),
        "max_glrt_sec_peak": float(max_glrt_peak),
        "min_raw_r2_diag": (float(min_raw_r2) if n_checked > 0 else 0.0),
        "pilot_flatness_tmpl": (
            None if pilot_template is None else float(compute_pilot_flatness_ratio(pilot_template))
        ),
        "edge_decisions": decisions,
    }
    return gated_derot, telemetry


# =============================================================================
# 3. Raw-G0 vs Post-EM2 G2 Holonomy Defect Readout (Ruling D4)
# =============================================================================


def theoretical_em2_contraction_factor(
    *,
    alpha: float = EM2_ALPHA_FROZEN_V2,
    window_len: int = BURST_LEN,
    degree: float = 3.0,
) -> float:
    """Exact linearized 2-layer K4 EM2 contraction eigenvalue `((1 - 2*mu)/(1 + 2*mu))^2`."""
    tau_deg = 0.25 / math.sqrt(float(window_len))
    mu = float(alpha) / (tau_deg + float(degree))
    return float(((1.0 - 2.0 * mu) / (1.0 + 2.0 * mu)) ** 2)


def audit_holonomy_defect_raw_vs_em2(
    g_raw: torch.Tensor,
    support_mask: torch.Tensor,
    *,
    window_len: int = BURST_LEN,
    threshold: float = RAW_HOLONOMY_DEFECT_THRESHOLD_V2,
) -> dict[str, Any]:
    """Run `detect_loop_defect` on RAW `G0` AND log post-EM2 (`alpha=0.65`) `G2` shrinkage honestly."""
    m_f = support_mask.to(dtype=torch.float64)
    g0 = enforce_upper_hermitian(g_raw * m_f, zero_diag=True)
    em2_g2, _, _ = run_em2_single_branch(
        g0,
        support_mask,
        window_len=window_len,
        alphas=(EM2_ALPHA_FROZEN_V2, EM2_ALPHA_FROZEN_V2),
    )
    lo_raw = run_loop_only_single_branch(g0, support_mask)
    lo_em2 = run_loop_only_single_branch(em2_g2, support_mask)

    raw_status = detect_loop_defect(lo_raw, b=0, threshold=threshold)
    post_status = detect_loop_defect(lo_em2, b=0, threshold=threshold)

    if bool(lo_raw.no_cycle[0]):
        raw_max_def = 0.0
    else:
        mask_r = lo_raw.triangle_valid[0]
        raw_max_def = float(np.max(np.abs(1.0 - lo_raw.W_vals[0, mask_r])))

    if bool(lo_em2.no_cycle[0]):
        post_max_def = 0.0
    else:
        mask_e = lo_em2.triangle_valid[0]
        post_max_def = float(np.max(np.abs(1.0 - lo_em2.W_vals[0, mask_e])))

    ratio = (post_max_def / raw_max_def) if raw_max_def > EPS else 0.0
    lam = theoretical_em2_contraction_factor(alpha=EM2_ALPHA_FROZEN_V2, window_len=window_len, degree=3.0)

    return {
        "em2_alpha_frozen": float(EM2_ALPHA_FROZEN_V2),
        "defect_threshold": float(threshold),
        "raw_g0_max_defect": raw_max_def,
        "raw_g0_status": raw_status,
        "post_em2_g2_max_defect": post_max_def,
        "post_em2_g2_status": post_status,
        "contraction_ratio_g2_over_g0": float(ratio),
        "theoretical_linearized_lambda_em2": lam,
        "raw_g0_passes_threshold": bool(raw_status == "DEFECT"),
        "post_em2_g2_passes_0p5": bool(post_max_def > threshold),
        "em2_preserves_non_closed_holonomy_above_0p5": bool(post_max_def > threshold),
    }


def _compute_raw_and_em2_defect_pair(
    derot: DerotationResult,
    em2_arm_h0: torch.Tensor | None,
    em2_arm_h1: torch.Tensor | None,
    *,
    threshold: float = RAW_HOLONOMY_DEFECT_THRESHOLD_V2,
) -> dict[str, Any]:
    """Summarize raw-G0 and post-EM2-G2 max loop defects across h0 and h1 branches."""
    m = derot.support_M
    lo_r0 = run_loop_only_single_branch(derot.g_h0, m)
    lo_r1 = run_loop_only_single_branch(derot.g_h1, m)
    raw_defs: list[float] = []
    for lo in (lo_r0, lo_r1):
        if not bool(lo.no_cycle[0]):
            raw_defs.append(float(np.max(np.abs(1.0 - lo.W_vals[0, lo.triangle_valid[0]]))))
    raw_max = max(raw_defs) if raw_defs else 0.0
    if not raw_defs:
        raw_status = "NO_CYCLE"
    elif raw_max > threshold:
        raw_status = "DEFECT"
    else:
        raw_status = "CLEAN"

    post_max: float | None = None
    post_status: str | None = None
    if em2_arm_h0 is not None and em2_arm_h1 is not None:
        lo_e0 = run_loop_only_single_branch(em2_arm_h0, m)
        lo_e1 = run_loop_only_single_branch(em2_arm_h1, m)
        p_defs: list[float] = []
        for lo in (lo_e0, lo_e1):
            if not bool(lo.no_cycle[0]):
                p_defs.append(float(np.max(np.abs(1.0 - lo.W_vals[0, lo.triangle_valid[0]]))))
        post_max = max(p_defs) if p_defs else 0.0
        post_status = "NO_CYCLE" if not p_defs else ("DEFECT" if post_max > threshold else "CLEAN")

    return {
        "raw_g0_max_defect": float(raw_max),
        "raw_g0_status": raw_status,
        "post_em2_g2_max_defect": (None if post_max is None else float(post_max)),
        "post_em2_g2_status": post_status,
        "defect_threshold": float(threshold),
        "raw_g0_passes_0p5": bool(raw_max > threshold),
        "post_em2_g2_passes_0p5": (None if post_max is None else bool(post_max > threshold)),
    }


# =============================================================================
# 4. Decoupled Pre-Render Seal & Runtime-Isolated Prompt-Blind v2 Frontend
# =============================================================================


def _seal_table_v2(
    *,
    frontend_name: FrontendNameV2,
    mode: ControlModeV2,
    state: QuantizedOperatorState,
    input_iq_sha256: str,
    seal_sequence_id: int,
    diagnostics: dict[str, Any],
    codec_name: str = "legacy_352",
    codec_renderer: CodecRendererFn | None = None,
    tokenizer: Any | None = None,
) -> SealedFrontendTable1BTV2:
    """Seal canonical pre-render SHA-256 strictly decoupled from codec rendered prompt SHA-256."""
    canon_text = render_s20_struct_table(state)
    canon_sha = hashlib.sha256(canon_text.encode("utf-8")).hexdigest()
    if codec_renderer is None:
        rend_text = canon_text
    else:
        rend_text = str(codec_renderer(state))
    rend_sha = hashlib.sha256(rend_text.encode("utf-8")).hexdigest()

    tok_sha: str | None = None
    if tokenizer is not None:
        ids = [int(x) for x in tokenizer.encode(rend_text, add_special_tokens=False)]
        tok_sha = hashlib.sha256(",".join(str(t) for t in ids).encode("ascii")).hexdigest()

    return SealedFrontendTable1BTV2(
        frontend_name=frontend_name,
        mode=mode,
        is_deployable=(frontend_name in DEPLOYABLE_FRONTENDS_V2),
        state=state,
        canonical_table_text=canon_text,
        canonical_table_sha256=canon_sha,
        rendered_prompt_text=rend_text,
        rendered_prompt_sha256=rend_sha,
        codec_name=str(codec_name),
        token_ids_sha256=tok_sha,
        state_sha256=state.state_sha256,
        input_iq_sha256=input_iq_sha256,
        sealed_before_query=True,
        seal_sequence_id=int(seal_sequence_id),
        diagnostics=diagnostics,
    )


class PromptBlindPhysicalFrontend1BTV2:
    """Hardened runtime-isolated physical frontend supporting all 7 co-primary/diagnostic arms."""

    def __init__(self) -> None:
        self._seal_counter: int = 0

    def extract_and_seal(
        self,
        measured_iq: np.ndarray | torch.Tensor,
        permitted_metadata: PermittedPhysicalMetadataV2 | Mapping[str, Any],
        *,
        codec_renderer: CodecRendererFn | None = None,
        tokenizer: Any | None = None,
    ) -> SealedFrontendTable1BTV2:
        if isinstance(permitted_metadata, Mapping):
            meta = PermittedPhysicalMetadataV2.from_mapping(permitted_metadata)
        elif isinstance(permitted_metadata, PermittedPhysicalMetadataV2):
            meta = permitted_metadata
        else:
            raise PromptBlindIsolationError(
                f"Expected PermittedPhysicalMetadataV2 or Mapping, got {type(permitted_metadata).__name__}"
            )

        c64, c128, maybe_i16 = _normalize_iq_input(measured_iq)
        iq_sha = hashlib.sha256(c64.tobytes()).hexdigest()
        fname = meta.frontend_name
        mode = meta.mode

        diag: dict[str, Any] = {
            "frontend_name": fname,
            "mode": mode,
            "is_deployable": bool(fname in DEPLOYABLE_FRONTENDS_V2),
            "preserves_independent_h0_h1": True,
            "forces_rank1_graph_closure": bool(fname == "T_SINGER"),
            "em2_alpha_frozen": float(EM2_ALPHA_FROZEN_V2),
            "q4_deprecated": True,
        }

        if mode == "null_68":
            state = _null_operator_state()
            diag["derotator"] = "NONE_NULL"
            diag["graph_arm"] = "NONE_NULL"
        elif fname == "T_B0_PHYS":
            state = extract_s20_operator_state(c64, mode=mode, energy_threshold=meta.energy_threshold)
            state, _, _ = canonicalize_state_and_aliases(state)
            verify_lossless_24_to_307(state)
            diag["derotator"] = "RAW_B0_HARD_ENERGY"
            diag["graph_arm"] = "EDGE_B0"
            diag["detection_status"] = state.detection_status
            diag["energy_threshold"] = float(meta.energy_threshold)
        elif fname == "T_B0_PHYS_CAL":
            state, cal_info = extract_b0_phys_cal_state(
                c64, mode=mode, floor_threshold=meta.energy_threshold
            )
            state, _, _ = canonicalize_state_and_aliases(state)
            verify_lossless_24_to_307(state)
            diag["derotator"] = "RAW_B0_ADAPTIVE_ENERGY_DIAGNOSTIC"
            diag["graph_arm"] = "EDGE_B0_CAL"
            diag["detection_status"] = state.detection_status
            diag.update(cal_info)
        elif fname == "T_RAW_F":
            if mode in ("power_68", "text_struct"):
                p0_wave = make_power0_page(c64)
                loc = localize_full_page(p0_wave, window_len=meta.window_len, hop_len=meta.hop_len, eps=EPS)
                slot_rows, n_det = _slot_rows_from_loc_and_power(loc, c64, zero_powers=(mode == "text_struct"))
                pair_rows = tuple(
                    (1 if (slot_rows[i][0] == 1 and slot_rows[j][0] == 1) else 0, 0, 0, 0, 0)
                    for i, j in PAIR_INDICES_4
                )
                state = _assemble_canonical_state(
                    mode=mode,
                    detection_status=("OK" if n_det > 0 else "MISSING_OR_OVERFLOW"),
                    slot_rows=slot_rows,
                    pair_rows=pair_rows,
                )
                diag["derotator"] = "POWER0_ONLY"
                diag["graph_arm"] = "RAW_F_ZEROED"
            else:
                loc = localize_full_page(c128, window_len=meta.window_len, hop_len=meta.hop_len, eps=EPS)
                derot_raw = run_derotator_v2("RAW", loc.pooled, loc.slot_valid, eps=EPS)
                arm_res = run_graph_arm("EDGE", derot_raw, window_len=meta.window_len, eps=EPS, compute_full_and_C=False)
                slot_rows, n_det = _slot_rows_from_loc_and_power(loc, c64, zero_powers=False)
                pair_rows = _pair_rows_from_graph_arm(arm_res, slot_rows)
                state = _assemble_canonical_state(
                    mode="full",
                    detection_status=("OK" if n_det > 0 else "MISSING_OR_OVERFLOW"),
                    slot_rows=slot_rows,
                    pair_rows=pair_rows,
                )
                diag["derotator"] = "RAW"
                diag["graph_arm"] = "EDGE"
                diag["support_valid_edges"] = int(derot_raw.support_M.sum().item()) // 2
                diag["detected_starts"] = [int(r[1]) for r in state.slot_rows if r[0] == 1]
                diag["holonomy_defect"] = _compute_raw_and_em2_defect_pair(derot_raw, None, None)
        elif fname in ("T_EM2", "T_SINGER", "T_EDGE"):
            arm_name: Literal["EM2", "SINGER", "EDGE"] = (
                "EM2" if fname == "T_EM2" else ("SINGER" if fname == "T_SINGER" else "EDGE")
            )
            if mode in ("power_68", "text_struct"):
                p0_wave = make_power0_page(c64)
                loc = localize_full_page(p0_wave, window_len=meta.window_len, hop_len=meta.hop_len, eps=EPS)
                slot_rows, n_det = _slot_rows_from_loc_and_power(loc, c64, zero_powers=(mode == "text_struct"))
                pair_rows = tuple(
                    (1 if (slot_rows[i][0] == 1 and slot_rows[j][0] == 1) else 0, 0, 0, 0, 0)
                    for i, j in PAIR_INDICES_4
                )
                state = _assemble_canonical_state(
                    mode=mode,
                    detection_status=("OK" if n_det > 0 else "MISSING_OR_OVERFLOW"),
                    slot_rows=slot_rows,
                    pair_rows=pair_rows,
                )
                diag["derotator"] = "POWER0_ONLY"
                diag["graph_arm"] = f"{arm_name}_ZEROED"
            else:
                loc = localize_full_page(c128, window_len=meta.window_len, hop_len=meta.hop_len, eps=EPS)
                derot_mf = run_derotator_v2("MF", loc.pooled, loc.slot_valid, eps=EPS)
                s2_hat = (
                    float(meta.noise_var_sigma2_override)
                    if meta.noise_var_sigma2_override is not None
                    else estimate_off_burst_noise_variance(
                        c128,
                        [int(x) for x in loc.slot_sample_starts[0]],
                        window_len=meta.window_len,
                        hop_len=meta.hop_len,
                    )
                )
                derot_gated, glrt_tel = apply_glrt_admission_gate_to_derot(
                    derot_mf,
                    loc.pooled,
                    sigma2_hat=s2_hat,
                    pilot_template=meta.pilot_template,
                    enforce_gate=meta.enforce_glrt_gate,
                )
                arm_res = run_graph_arm(
                    arm_name,
                    derot_gated,
                    window_len=meta.window_len,
                    eps=EPS,
                    compute_full_and_C=False,
                )
                slot_rows, n_det = _slot_rows_from_loc_and_power(loc, c64, zero_powers=False)
                pair_rows = _pair_rows_from_graph_arm(arm_res, slot_rows)
                status = "OK" if n_det > 0 else "MISSING_OR_OVERFLOW"
                if glrt_tel["cfo_rejected_edges"] > 0 and glrt_tel["edges_admitted"] == 0:
                    status = "REJECTED_ADMISSION"
                state = _assemble_canonical_state(
                    mode="full",
                    detection_status=status,
                    slot_rows=slot_rows,
                    pair_rows=pair_rows,
                )
                em2_h0, em2_h1 = (arm_res.G_h0, arm_res.G_h1) if arm_name == "EM2" else (None, None)
                diag["derotator"] = "MF_GLRT_V2"
                diag["graph_arm"] = arm_name
                diag["glrt_admission"] = glrt_tel
                diag["support_valid_edges"] = int(derot_gated.support_M.sum().item()) // 2
                diag["detected_starts"] = [int(r[1]) for r in state.slot_rows if r[0] == 1]
                diag["holonomy_defect"] = _compute_raw_and_em2_defect_pair(derot_gated, em2_h0, em2_h1)
        elif fname == "T_ORACLE":
            assert meta.oracle_diagnostics is not None
            starts = meta.oracle_diagnostics.starts
            omegas = meta.oracle_diagnostics.omegas
            pwr = canonical_power_f64(c64)
            s_rows_l: list[tuple[int, int, int, int]] = []
            for s_idx in range(MAX_SLOTS):
                if s_idx < len(starts):
                    sb = int(starts[s_idx])
                    off = sb * HOP_LEN
                    if mode == "text_struct":
                        s_rows_l.append((1, sb, 0, 0))
                    else:
                        p0 = float(np.mean(pwr[off : off + HALF_BURST_LEN], dtype=np.float64))
                        p1 = float(np.mean(pwr[off + HALF_BURST_LEN : off + BURST_LEN], dtype=np.float64))
                        s_rows_l.append((1, sb, _quant_power(p0), _quant_power(p1)))
                else:
                    s_rows_l.append((0, -1, 0, 0))
            slot_rows = tuple(s_rows_l)
            if mode in ("power_68", "text_struct"):
                pair_rows = tuple(
                    (1 if (slot_rows[i][0] == 1 and slot_rows[j][0] == 1) else 0, 0, 0, 0, 0)
                    for i, j in PAIR_INDICES_4
                )
            else:
                if maybe_i16 is not None:
                    or_arm = run_oracle_exact_timing_cfo(maybe_i16, starts, omegas, eps=EPS)
                else:
                    loc_k = slice_known_windows(c128, starts, window_len=meta.window_len, hop_len=meta.hop_len)
                    c_pairs, d0, d1, df = _compute_pair_cross_and_dens(loc_k.pooled)
                    nu_p = torch.zeros((1, 6), dtype=torch.float64)
                    ok_p = torch.zeros((1, 6), dtype=torch.bool)
                    for p_idx, (i, j) in enumerate(PAIR_INDICES_4):
                        if i < len(starts) and j < len(starts):
                            ok_p[0, p_idx] = True
                            nu_p[0, p_idx] = float(wrap_neg_pi_to_pi_np(float(omegas[j]) - float(omegas[i])))
                    dr_o = _build_derotation_from_nu(
                        "RAW", c_pairs, nu_p, ok_p, d0, d1, df, loc_k.slot_valid, eps=EPS, apply_derot=True
                    )
                    or_arm = run_graph_arm("EDGE", dr_o, window_len=meta.window_len, eps=EPS, compute_full_and_C=False)
                pair_rows = _pair_rows_from_graph_arm(or_arm, slot_rows)
            state = _assemble_canonical_state(
                mode=mode,
                detection_status="KNOWN_WINDOW_CEILING",
                slot_rows=slot_rows,
                pair_rows=pair_rows,
            )
            diag["derotator"] = "ORACLE_EXACT_TIMING_CFO_DIAGNOSTIC_ONLY"
            diag["graph_arm"] = "ORACLE_EDGE"
        else:
            raise ValueError(f"Unsupported frontend_name={fname!r}")

        self._seal_counter += 1
        return _seal_table_v2(
            frontend_name=fname,
            mode=mode,
            state=state,
            input_iq_sha256=iq_sha,
            seal_sequence_id=self._seal_counter,
            diagnostics=diag,
            codec_name=meta.codec_name,
            codec_renderer=codec_renderer,
            tokenizer=tokenizer,
        )


def attach_late_query_v2(
    sealed_table: SealedFrontendTable1BTV2,
    late_query_suffix: str,
) -> SealedQueryEnvelope1BTV2:
    """Attach a late query ONLY AFTER verifying both canonical and rendered SHA-256 seals."""
    if not sealed_table.sealed_before_query or not sealed_table.verify_seal():
        raise PromptBlindIsolationError("Refusing to attach late query to unsealed or tampered v2 table")
    env_hash = hashlib.sha256(
        (
            sealed_table.canonical_table_sha256
            + "|"
            + sealed_table.rendered_prompt_sha256
            + "|"
            + late_query_suffix
        ).encode("utf-8")
    ).hexdigest()
    return SealedQueryEnvelope1BTV2(
        sealed_table=sealed_table,
        late_query_suffix=str(late_query_suffix),
        envelope_sha256=env_hash,
    )


def extract_all_frontends_shared_pass_v2(
    measured_iq: np.ndarray | torch.Tensor,
    *,
    oracle_starts: Sequence[int],
    oracle_omegas: Sequence[float],
    mode: ControlModeV2 = "full",
    pilot_template: np.ndarray | None = None,
    noise_var_sigma2_override: float | None = None,
    codec_name: str = "legacy_352",
    codec_renderer: CodecRendererFn | None = None,
    tokenizer: Any | None = None,
    frontends: Sequence[FrontendNameV2] = ALL_FRONTENDS_V2,  # type: ignore[assignment]
) -> dict[FrontendNameV2, SealedFrontendTable1BTV2]:
    """Compute requested v2 frontends sharing the single F+MF+GLRT pass across EM2/EDGE/SINGER."""
    fe = PromptBlindPhysicalFrontend1BTV2()
    want = tuple(frontends)
    if mode != "full":
        out: dict[FrontendNameV2, SealedFrontendTable1BTV2] = {}
        for fn in want:
            meta = PermittedPhysicalMetadataV2(
                frontend_name=fn,
                mode=mode,
                allow_diagnostic_oracle=(fn == "T_ORACLE"),
                oracle_diagnostics=(
                    OracleDiagnosticMetadata(
                        starts=tuple(int(s) for s in oracle_starts),
                        omegas=tuple(float(w) for w in oracle_omegas),
                    )
                    if (fn == "T_ORACLE" and mode != "null_68")
                    else None
                ),
                codec_name=codec_name,
            )
            out[fn] = fe.extract_and_seal(
                measured_iq, meta, codec_renderer=codec_renderer, tokenizer=tokenizer
            )
        return out

    c64, c128, _ = _normalize_iq_input(measured_iq)
    iq_sha = hashlib.sha256(c64.tobytes()).hexdigest()
    out_map: dict[FrontendNameV2, SealedFrontendTable1BTV2] = {}

    need_mf = any(fn in ("T_EM2", "T_EDGE", "T_SINGER") for fn in want)
    need_raw = "T_RAW_F" in want
    loc = localize_full_page(c128, window_len=BURST_LEN, hop_len=HOP_LEN, eps=EPS) if (need_mf or need_raw) else None

    if need_mf and loc is not None:
        derot_mf = run_derotator_v2("MF", loc.pooled, loc.slot_valid, eps=EPS)
        s2_hat = (
            float(noise_var_sigma2_override)
            if noise_var_sigma2_override is not None
            else estimate_off_burst_noise_variance(
                c128,
                [int(x) for x in loc.slot_sample_starts[0]],
                window_len=BURST_LEN,
                hop_len=HOP_LEN,
            )
        )
        derot_gated, glrt_tel = apply_glrt_admission_gate_to_derot(
            derot_mf,
            loc.pooled,
            sigma2_hat=s2_hat,
            pilot_template=pilot_template,
            enforce_gate=True,
        )
        slot_rows_f, n_det_f = _slot_rows_from_loc_and_power(loc, c64, zero_powers=False)
        status_f = "OK" if n_det_f > 0 else "MISSING_OR_OVERFLOW"
        if glrt_tel["cfo_rejected_edges"] > 0 and glrt_tel["edges_admitted"] == 0:
            status_f = "REJECTED_ADMISSION"
        supp_edges = int(derot_gated.support_M.sum().item()) // 2
        for fn, arm_name in (("T_EM2", "EM2"), ("T_EDGE", "EDGE"), ("T_SINGER", "SINGER")):
            if fn not in want:
                continue
            arm_res = run_graph_arm(
                arm_name,  # type: ignore[arg-type]
                derot_gated,
                window_len=BURST_LEN,
                eps=EPS,
                compute_full_and_C=False,
            )
            pair_rows = _pair_rows_from_graph_arm(arm_res, slot_rows_f)
            state = _assemble_canonical_state(
                mode="full",
                detection_status=status_f,
                slot_rows=slot_rows_f,
                pair_rows=pair_rows,
            )
            em2_h0, em2_h1 = (arm_res.G_h0, arm_res.G_h1) if arm_name == "EM2" else (None, None)
            out_map[fn] = _seal_table_v2(  # type: ignore[index]
                frontend_name=fn,  # type: ignore[arg-type]
                mode="full",
                state=state,
                input_iq_sha256=iq_sha,
                seal_sequence_id=0,
                diagnostics={
                    "frontend_name": fn,
                    "mode": "full",
                    "is_deployable": True,
                    "preserves_independent_h0_h1": True,
                    "forces_rank1_graph_closure": bool(fn == "T_SINGER"),
                    "em2_alpha_frozen": float(EM2_ALPHA_FROZEN_V2),
                    "q4_deprecated": True,
                    "derotator": "MF_GLRT_V2",
                    "graph_arm": arm_name,
                    "glrt_admission": glrt_tel,
                    "support_valid_edges": supp_edges,
                    "detected_starts": [int(r[1]) for r in state.slot_rows if r[0] == 1],
                    "holonomy_defect": _compute_raw_and_em2_defect_pair(derot_gated, em2_h0, em2_h1),
                },
                codec_name=codec_name,
                codec_renderer=codec_renderer,
                tokenizer=tokenizer,
            )

    if need_raw and loc is not None:
        derot_raw = run_derotator_v2("RAW", loc.pooled, loc.slot_valid, eps=EPS)
        arm_raw = run_graph_arm("EDGE", derot_raw, window_len=BURST_LEN, eps=EPS, compute_full_and_C=False)
        slot_rows_r, n_det_r = _slot_rows_from_loc_and_power(loc, c64, zero_powers=False)
        pair_rows_r = _pair_rows_from_graph_arm(arm_raw, slot_rows_r)
        state_r = _assemble_canonical_state(
            mode="full",
            detection_status=("OK" if n_det_r > 0 else "MISSING_OR_OVERFLOW"),
            slot_rows=slot_rows_r,
            pair_rows=pair_rows_r,
        )
        out_map["T_RAW_F"] = _seal_table_v2(
            frontend_name="T_RAW_F",
            mode="full",
            state=state_r,
            input_iq_sha256=iq_sha,
            seal_sequence_id=0,
            diagnostics={
                "frontend_name": "T_RAW_F",
                "mode": "full",
                "is_deployable": True,
                "preserves_independent_h0_h1": True,
                "forces_rank1_graph_closure": False,
                "derotator": "RAW",
                "graph_arm": "EDGE",
                "support_valid_edges": int(derot_raw.support_M.sum().item()) // 2,
                "detected_starts": [int(r[1]) for r in state_r.slot_rows if r[0] == 1],
                "holonomy_defect": _compute_raw_and_em2_defect_pair(derot_raw, None, None),
            },
            codec_name=codec_name,
            codec_renderer=codec_renderer,
            tokenizer=tokenizer,
        )

    for fn in ("T_B0_PHYS", "T_B0_PHYS_CAL", "T_ORACLE"):
        if fn not in want:
            continue
        meta = PermittedPhysicalMetadataV2(
            frontend_name=fn,  # type: ignore[arg-type]
            mode="full",
            allow_diagnostic_oracle=(fn == "T_ORACLE"),
            oracle_diagnostics=(
                OracleDiagnosticMetadata(
                    starts=tuple(int(s) for s in oracle_starts),
                    omegas=tuple(float(w) for w in oracle_omegas),
                )
                if fn == "T_ORACLE"
                else None
            ),
            codec_name=codec_name,
        )
        out_map[fn] = fe.extract_and_seal(  # type: ignore[index]
            measured_iq, meta, codec_renderer=codec_renderer, tokenizer=tokenizer
        )

    return out_map


def solve_sealed_table_rule_host(
    state: QuantizedOperatorState,
    query: S20QuerySpec,
    aliases_by_slot: Sequence[str],
) -> tuple[str | None, bool, float]:
    """Row 0 closed-DSL ceiling comparator (`0` params, `<0.1 ms` typical; returns `(pred, ok, ms)`)."""
    t0 = time.perf_counter()
    pred, ok = _base_solve_sealed_table_rule_host(state, query, aliases_by_slot)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return pred, bool(ok), float(elapsed_ms)


def compare_semantic_states(
    state_a: QuantizedOperatorState,
    state_b: QuantizedOperatorState,
) -> bool:
    """Return True iff the discrete physical semantic states differ (excluding continuous LSB noise)."""
    da = extract_discrete_physical_state(state_a)
    db = extract_discrete_physical_state(state_b)
    return bool(da != db)


def assert_prompt_blind_invariance_v2(
    frontend: PromptBlindPhysicalFrontend1BTV2,
    measured_iq: np.ndarray | torch.Tensor,
    permitted_metadata: PermittedPhysicalMetadataV2,
    *,
    query_suffix_1: str,
    query_suffix_2: str,
    codec_renderer: CodecRendererFn | None = None,
) -> dict[str, Any]:
    """Certify canonical/rendered SHA-256 invariance across distinct late queries and forbidden-key rejection."""
    assert query_suffix_1 != query_suffix_2
    s0 = frontend.extract_and_seal(measured_iq, permitted_metadata, codec_renderer=codec_renderer)
    s1 = frontend.extract_and_seal(measured_iq, permitted_metadata, codec_renderer=codec_renderer)
    env1 = attach_late_query_v2(s1, query_suffix_1)
    s2 = frontend.extract_and_seal(measured_iq, permitted_metadata, codec_renderer=codec_renderer)
    env2 = attach_late_query_v2(s2, query_suffix_2)
    if not (s0.canonical_table_sha256 == s1.canonical_table_sha256 == s2.canonical_table_sha256):
        raise PromptBlindIsolationError("canonical_table_sha256 invariance violated")
    if not (s0.rendered_prompt_sha256 == s1.rendered_prompt_sha256 == s2.rendered_prompt_sha256):
        raise PromptBlindIsolationError("rendered_prompt_sha256 invariance violated")
    if env1.envelope_sha256 == env2.envelope_sha256:
        raise PromptBlindIsolationError("Distinct late queries collapsed to identical envelope SHA-256")
    rejected = False
    try:
        frontend.extract_and_seal(
            measured_iq,
            {
                "frontend_name": permitted_metadata.frontend_name,
                "mode": permitted_metadata.mode,
                "question": query_suffix_1,
            },
        )
    except PromptBlindIsolationError:
        rejected = True
    if not rejected:
        raise PromptBlindIsolationError("Failed to reject forbidden 'question' metadata key")
    return {
        "frontend_name": permitted_metadata.frontend_name,
        "canonical_table_sha256": s0.canonical_table_sha256,
        "rendered_prompt_sha256": s0.rendered_prompt_sha256,
        "hash_invariant": True,
        "forbidden_key_rejected": rejected,
        "passed": True,
    }


__all__ = [
    "AdmissionGateError",
    "CodecRendererFn",
    "ControlModeV2",
    "DeprecatedDerotatorError",
    "EdgeGLRTDecision",
    "FrontendNameV2",
    "OracleDiagnosticMetadata",
    "PERMITTED_METADATA_KEYS_V2",
    "PermittedPhysicalMetadataV2",
    "PromptBlindIsolationError",
    "PromptBlindPhysicalFrontend1BTV2",
    "SealedFrontendTable1BTV2",
    "SealedQueryEnvelope1BTV2",
    "apply_glrt_admission_gate_to_derot",
    "assert_prompt_blind_invariance_v2",
    "attach_late_query_v2",
    "audit_holonomy_defect_raw_vs_em2",
    "compare_semantic_states",
    "compute_calibrated_b0_threshold",
    "compute_pilot_flatness_ratio",
    "estimate_off_burst_noise_variance",
    "expected_single_tone_r2",
    "extract_all_frontends_shared_pass_v2",
    "extract_b0_phys_cal_state",
    "extract_discrete_physical_state",
    "glrt_secondary_peak_threshold",
    "run_derotator_v2",
    "solve_sealed_table_rule_host",
    "theoretical_em2_contraction_factor",
]
