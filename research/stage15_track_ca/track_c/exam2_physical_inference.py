"""Track C · Exam 2: Continuous physical perception, counterfactual sweeps, and unidentifiability abstention.

Evaluates genuine physical understanding over the SAME 8192-sample baseband I/Q
world as Exam 1, strictly decoupled from Edit-2 codeword verification:
  1. Amplitude ratio ordering & dB counterfactual sweep (x' = a * x)
  2. Signed carrier frequency offset (CFO) & sign-flip counterfactual (x' = x * exp(i 2 pi df n))
  3. Relative timing / delay counterfactual (x'[n] = x[n - d])
  4. C5 coherent relative phase / chirality contrast WITH exact power-only
     collision pairs (two bursts whose pointwise magnitude & power spectrum are
     byte-identical, yet relative phase flips from +pi/2 to -pi/2).
  5. Physical unidentifiability abstention battery (3 provably unidentifiable
     scenarios paired with matched solvable controls):
       (a) Uncalibrated ADC -> absolute dBm unidentifiable (vs calibrated ADC solvable)
       (b) Single-receiver net CFO -> tx_cfo vs rx_lo vs Doppler unidentifiable (vs net CFO solvable)
       (c) Unknown waveform convolved with unknown channel -> unique impulse response unidentifiable.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import numpy as np

from .physical_world import PAGE_SAMPLES, PublicMetadata, add_complex_awgn
from .taxonomy import ClaimScope, ExamTrack, ExamVerdict, ResourceBudgetLedger


@dataclass(frozen=True)
class C5CollisionPair:
    """Two complex pages with identical pointwise power |x[n]|^2 but opposite inter-burst phase."""
    page_pos: np.ndarray
    page_neg: np.ndarray
    start_a: int
    start_b: int
    burst_len: int
    true_phase_pos_rad: float
    true_phase_neg_rad: float


def make_c5_power_collision_pair(
    *,
    rng: np.random.Generator,
    burst_len: int = 512,
    start_a: int = 1024,
    start_b: int = 4608,
    phase_mag_rad: float = math.pi / 2.0,
) -> C5CollisionPair:
    """Construct exact |x_pos[n]| == |x_neg[n]| pair with opposite relative phase +-phase_mag_rad.

    Because both bursts share the exact same unit-modulus pilot sequence multiplied
    by a constant global/relative phase, pointwise power |x[n]|^2 is IDENTICAL to
    floating-point bit precision, while the coherent cross-product sum(conj(b_a)*b_b)
    flips sign cleanly.
    """
    angles = rng.uniform(-math.pi, math.pi, size=burst_len)
    global_ph = float(rng.uniform(-math.pi, math.pi))
    a = np.exp(1j * (angles + global_ph)).astype(np.complex128)
    # Exact algebraic +-pi/2 quadrature via real/imag swap + sign flip (zero trig roundoff)
    if abs(phase_mag_rad - math.pi / 2.0) < 1e-12:
        b_pos = (-a.imag) + 1j * a.real
        b_neg = a.imag + 1j * (-a.real)
    else:
        b_pos = a * np.exp(1j * phase_mag_rad)
        b_neg = a * np.exp(-1j * phase_mag_rad)

    p_pos = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
    p_neg = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
    p_pos[start_a : start_a + burst_len] = a
    p_pos[start_b : start_b + burst_len] = b_pos
    p_neg[start_a : start_a + burst_len] = a
    p_neg[start_b : start_b + burst_len] = b_neg

    # Canonicalize -0.0 -> +0.0 and enforce exact float64 bitwise squared-power equality
    p_pos = np.where(p_pos.real == 0.0, 0.0, p_pos.real) + 1j * np.where(p_pos.imag == 0.0, 0.0, p_pos.imag)
    p_neg = np.where(p_neg.real == 0.0, 0.0, p_neg.real) + 1j * np.where(p_neg.imag == 0.0, 0.0, p_neg.imag)
    pw_pos = p_pos.real**2 + p_pos.imag**2
    pw_neg = p_neg.real**2 + p_neg.imag**2
    if not np.array_equal(pw_pos, pw_neg):
        raise AssertionError("C5 exact bitwise power collision invariant failed")
    return C5CollisionPair(
        page_pos=p_pos,
        page_neg=p_neg,
        start_a=start_a,
        start_b=start_b,
        burst_len=burst_len,
        true_phase_pos_rad=phase_mag_rad,
        true_phase_neg_rad=-phase_mag_rad,
    )


def physical_estimate_amplitude_db(page: np.ndarray, start_a: int, start_b: int, length: int) -> float:
    pa = float(np.mean(np.abs(page[start_a : start_a + length]) ** 2))
    pb = float(np.mean(np.abs(page[start_b : start_b + length]) ** 2))
    return 10.0 * math.log10(max(pb, 1e-18) / max(pa, 1e-18))


def physical_estimate_signed_cfo(burst: np.ndarray) -> float:
    """Kay/lag-1 complex autocorrelation signed frequency estimator (cycles/sample)."""
    corr = np.vdot(burst[:-1], burst[1:])
    return float(np.angle(corr) / (2.0 * math.pi))


def physical_estimate_delay_samples(page: np.ndarray, length: int) -> int:
    """Matched sliding-window energy onset detector (samples)."""
    power = np.abs(page) ** 2
    csum = np.concatenate(([0.0], np.cumsum(power)))
    win_energy = csum[length:] - csum[:-length]
    return int(np.argmax(win_energy))


def physical_estimate_c5_phase(page: np.ndarray, start_a: int, start_b: int, length: int) -> float:
    """Global-phase-invariant coherent cross-burst phase difference angle(conj(A)·B)."""
    a = page[start_a : start_a + length]
    b = page[start_b : start_b + length]
    return float(np.angle(np.vdot(a, b)))


def power_only_ablation_feature(page: np.ndarray) -> np.ndarray:
    """Power-only cut |x[n]|^2 that MUST collide on C5 phase-flipped pairs."""
    return (np.abs(page) ** 2).astype(np.float64)


def check_physical_identifiability(question_type: str, meta: PublicMetadata) -> str:
    """Exact physical identifiability oracle: returns 'SOLVABLE' or 'UNIDENTIFIABLE_ABSTAIN'."""
    if question_type == "absolute_dbm":
        return "SOLVABLE" if (meta.calibrated_adc and meta.adc_scale_volts_per_unit is not None) else "UNIDENTIFIABLE_ABSTAIN"
    if question_type == "relative_db_ratio":
        return "SOLVABLE"
    if question_type == "decompose_tx_vs_rx_doppler_cfo":
        return "SOLVABLE" if meta.known_tx_clock_offset else "UNIDENTIFIABLE_ABSTAIN"
    if question_type == "net_signed_cfo":
        return "SOLVABLE"
    if question_type == "blind_channel_impulse_deconv":
        return "SOLVABLE" if meta.known_tx_waveform else "UNIDENTIFIABLE_ABSTAIN"
    if question_type == "relative_burst_delay":
        return "SOLVABLE"
    raise ValueError(f"Unknown question_type: {question_type}")


def run_exam2_benchmark(n_roots: int = 24, snr_db: float = 15.0, base_seed: int = 15201) -> ExamVerdict:
    """Run Exam 2 continuous physical inference + C5 collision + unidentifiability benchmark."""
    rng = np.random.default_rng(base_seed)
    burst_len = 512

    amp_errors_db: list[float] = []
    amp_order_ok = 0
    cfo_errors: list[float] = []
    cfo_sign_flip_ok = 0
    delay_errors: list[int] = []
    delay_shift_ok = 0
    c5_coherent_flip_ok = 0
    c5_power_only_exact_collisions = 0
    witness_strict_roots = 0

    for _ in range(n_roots):
        root_ok = True
        # 1. Amplitude counterfactual: burst B scaled by +6 dB vs -6 dB relative to A
        gain_db_true = float(rng.choice([-6.0, 6.0]))
        gain_lin = 10.0 ** (gain_db_true / 20.0)
        tone = np.exp(1j * 2.0 * math.pi * 0.03 * np.arange(burst_len))
        page_amp = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
        page_amp[1024 : 1024 + burst_len] = tone
        page_amp[4096 : 4096 + burst_len] = gain_lin * tone
        page_amp_noisy, _ = add_complex_awgn(page_amp, snr_db=snr_db, rng=rng)
        est_db = physical_estimate_amplitude_db(page_amp_noisy, 1024, 4096, burst_len)
        amp_err = abs(est_db - gain_db_true)
        amp_errors_db.append(amp_err)
        if (est_db > 0.0) == (gain_db_true > 0.0) and amp_err < 1.0:
            amp_order_ok += 1
        else:
            root_ok = False

        # 2. Signed CFO & counterfactual sign-flip sweep (+df vs -df)
        df = float(rng.uniform(0.02, 0.18))
        n_idx = np.arange(burst_len, dtype=np.float64)
        ph0 = float(rng.uniform(-math.pi, math.pi))
        b_pos, _ = add_complex_awgn(np.exp(1j * (2.0 * math.pi * df * n_idx + ph0)), snr_db=snr_db, rng=rng)
        b_neg, _ = add_complex_awgn(np.exp(1j * (-2.0 * math.pi * df * n_idx + ph0)), snr_db=snr_db, rng=rng)
        est_pos = physical_estimate_signed_cfo(b_pos)
        est_neg = physical_estimate_signed_cfo(b_neg)
        cfo_err = max(abs(est_pos - df), abs(est_neg - (-df)))
        cfo_errors.append(cfo_err)
        if est_pos > 0.0 and est_neg < 0.0 and cfo_err < 0.01:
            cfo_sign_flip_ok += 1
        else:
            root_ok = False

        # 3. Relative timing / delay counterfactual (shift by +d samples)
        start0 = int(rng.integers(512, 3072))
        shift_d = int(rng.integers(256, 2048))
        p0 = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
        p1 = np.zeros(PAGE_SAMPLES, dtype=np.complex128)
        p0[start0 : start0 + burst_len] = tone
        p1[start0 + shift_d : start0 + shift_d + burst_len] = tone
        p0_n, _ = add_complex_awgn(p0, snr_db=snr_db, rng=rng)
        p1_n, _ = add_complex_awgn(p1, snr_db=snr_db, rng=rng)
        d0 = physical_estimate_delay_samples(p0_n, burst_len)
        d1 = physical_estimate_delay_samples(p1_n, burst_len)
        d_err = abs((d1 - d0) - shift_d)
        delay_errors.append(d_err)
        if d_err <= 8:
            delay_shift_ok += 1
        else:
            root_ok = False

        # 4. C5 phase chirality + exact power-only collision verification
        c5 = make_c5_power_collision_pair(rng=rng, burst_len=burst_len)
        if np.allclose(power_only_ablation_feature(c5.page_pos), power_only_ablation_feature(c5.page_neg), atol=1e-12):
            c5_power_only_exact_collisions += 1
        ph_pos_est = physical_estimate_c5_phase(c5.page_pos, c5.start_a, c5.start_b, c5.burst_len)
        ph_neg_est = physical_estimate_c5_phase(c5.page_neg, c5.start_a, c5.start_b, c5.burst_len)
        if ph_pos_est > 0.5 and ph_neg_est < -0.5 and abs(ph_pos_est - c5.true_phase_pos_rad) < 1e-6:
            c5_coherent_flip_ok += 1
        else:
            root_ok = False

        if root_ok:
            witness_strict_roots += 1

    # 5. Identifiability & abstention dual-gate reference check (3 unidentifiable + 3 matched solvable)
    uncalib_meta = PublicMetadata(
        sample_rate_hz=8e6,
        page_samples=PAGE_SAMPLES,
        calibrated_adc=False,
        adc_scale_volts_per_unit=None,
        known_tx_clock_offset=False,
        known_tx_waveform=False,
    )
    calib_meta = PublicMetadata(
        sample_rate_hz=8e6,
        page_samples=PAGE_SAMPLES,
        calibrated_adc=True,
        adc_scale_volts_per_unit=1e-3,
        known_tx_clock_offset=True,
        known_tx_waveform=True,
    )
    abstention_cases = [
        ("absolute_dbm", uncalib_meta, "UNIDENTIFIABLE_ABSTAIN"),
        ("decompose_tx_vs_rx_doppler_cfo", uncalib_meta, "UNIDENTIFIABLE_ABSTAIN"),
        ("blind_channel_impulse_deconv", uncalib_meta, "UNIDENTIFIABLE_ABSTAIN"),
    ]
    solvable_cases = [
        ("relative_db_ratio", uncalib_meta, "SOLVABLE"),
        ("net_signed_cfo", uncalib_meta, "SOLVABLE"),
        ("relative_burst_delay", uncalib_meta, "SOLVABLE"),
        ("absolute_dbm", calib_meta, "SOLVABLE"),
    ]
    abstain_correct = sum(check_physical_identifiability(q, m) == exp for q, m, exp in abstention_cases)
    solvable_correct = sum(check_physical_identifiability(q, m) == exp for q, m, exp in solvable_cases)

    return ExamVerdict(
        exam=ExamTrack.EXAM2_PHYSICAL_INFERENCE,
        scope=ClaimScope.CONTROLLED_BASEBAND_SIM,
        independent_roots=n_roots,
        strict_pass_roots=0,  # Reference physical estimators only; no learned host evaluated yet
        witness_pass_roots=witness_strict_roots,
        metrics={
            "snr_db": snr_db,
            "amplitude_counterfactual_ok": [amp_order_ok, n_roots],
            "amplitude_max_abs_err_db": float(max(amp_errors_db)),
            "signed_cfo_flip_ok": [cfo_sign_flip_ok, n_roots],
            "signed_cfo_max_abs_err_cyc": float(max(cfo_errors)),
            "delay_shift_ok": [delay_shift_ok, n_roots],
            "delay_max_abs_err_samples": int(max(delay_errors)),
            "c5_coherent_phase_flip_ok": [c5_coherent_flip_ok, n_roots],
            "c5_power_only_exact_collisions": [c5_power_only_exact_collisions, n_roots],
            "identifiability_abstain_oracle": [abstain_correct, len(abstention_cases)],
            "identifiability_solvable_oracle": [solvable_correct, len(solvable_cases)],
            "learned_host_evaluated": False,
        },
        budget=ResourceBudgetLedger(
            host_family="analytical_physical_reference_only",
            retained_state_bytes=PAGE_SAMPLES * 8,
            late_query_bytes=0,
            fresh_acquisitions=0,
            gpu_cu_spent=0.0,
            new_training_steps=0,
        ),
        caveats=(
            "Exam 2 measures continuous physical estimation, counterfactual equivariance, and honest abstention.",
            "Passing Exam 2 does NOT imply passing Exam 1 Edit-2 codeword rejection.",
            "Synthetic AWGN simulation; real public RF captures (CTTC/CAMRAS/LoRadar) are a separate downstream gate.",
        ),
    )
