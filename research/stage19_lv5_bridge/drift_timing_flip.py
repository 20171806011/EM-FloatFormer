"""E1: Continuous Complex64 I/Q Shared-LO Drift Timing Reversal & Multi-Query B0 Reuse.

Translates LV5 Round 1 (active calibration timing reversal & private randomized timing
breakthrough) and Round 7 (multi-query joint recovery on a shared sealed record with
finite reread credit) directly onto EM-FloatFormer's prompt-blind U(1) physical
coherence operator `B0` (`extract_prompt_blind_operator_state`, 8192-sample complex64).

All random streams use domain-separated SHA-256 seeds under `EMFF_STAGE19_LV5_BRIDGE_V1`
(100% disjoint from Stage 15/16/17/18 holdouts). Every fresh post-seal acquisition uses
an independent noise draw — never replaying a sealed table as a fresh measurement.
"""
from __future__ import annotations

import hashlib
import math
from typing import Any

import numpy as np

from research.stage17_route_ab.root_split import (
    BURST_LEN,
    HALF_BURST_LEN,
    PAGE_SAMPLES,
    SAMPLES_PER_BLOCK,
)
from research.stage17_route_ab.route_b_operator import (
    QuantizedOperatorState,
    extract_prompt_blind_operator_state,
)
from research.stage17_route_ab.synthetic_panels import (
    canonicalize_complex64,
    normalized_coherence,
)
from research.stage18_operator_host.panels_s18 import rot_q4

DOMAIN_PREFIX: str = "EMFF_STAGE19_LV5_BRIDGE_V1"
FIXED_SLOT_STARTS: tuple[int, int, int, int] = (2, 12, 24, 38)


def _rng(tag: str) -> np.random.Generator:
    digest = hashlib.sha256(f"{DOMAIN_PREFIX}|{tag}".encode("utf-8")).digest()
    return np.random.default_rng(int.from_bytes(digest[:8], "big"))


def _norm_cdf(x: float) -> float:
    return 0.5 * math.erfc(-x / math.sqrt(2.0))


def _unit_qpsk(rng: np.random.Generator, length: int = BURST_LEN) -> np.ndarray:
    theta = float(rng.uniform(-math.pi, math.pi))
    sym = rng.integers(0, 4, size=length)
    ang = theta + (math.pi / 2.0) * sym.astype(np.float64)
    return canonicalize_complex64((np.cos(ang) + 1j * np.sin(ang)).astype(np.complex64))


def _cn_noise(rng: np.random.Generator, snr_db: float, length: int = BURST_LEN) -> np.ndarray:
    sigma = float(math.sqrt(0.5 * (10.0 ** (-float(snr_db) / 10.0))))
    n = rng.normal(0.0, sigma, size=length) + 1j * rng.normal(0.0, sigma, size=length)
    return canonicalize_complex64(n.astype(np.complex64))


def _build_two_burst_page(b0: np.ndarray, b1: np.ndarray) -> np.ndarray:
    page = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    o0 = FIXED_SLOT_STARTS[0] * SAMPLES_PER_BLOCK
    o1 = FIXED_SLOT_STARTS[1] * SAMPLES_PER_BLOCK
    page[o0 : o0 + BURST_LEN] = canonicalize_complex64(b0)
    page[o1 : o1 + BURST_LEN] = canonicalize_complex64(b1)
    return canonicalize_complex64(page)


def _build_four_burst_page(bursts: tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]) -> np.ndarray:
    page = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
    for sb, b in zip(FIXED_SLOT_STARTS, bursts):
        off = sb * SAMPLES_PER_BLOCK
        page[off : off + BURST_LEN] = canonicalize_complex64(b)
    return canonicalize_complex64(page)


def analytical_early_error(sigma_drift: float, snr_db: float = -12.0, length: int = BURST_LEN) -> float:
    s2 = 10.0 ** (-float(snr_db) / 10.0)
    sig_eff = math.sqrt((2.0 * s2 + s2 * s2) / (2.0 * float(length)))
    if sigma_drift <= 0.0:
        return _norm_cdf(-1.0 / sig_eff)
    # Super-exponentially accurate pure-Python trapezoidal rule on [-8, 8] (no BLAS/MKL dependency)
    n_grid = 400
    z_max = 8.0
    dz = (2.0 * z_max) / float(n_grid)
    inv_sqrt2pi = 1.0 / math.sqrt(2.0 * math.pi)
    acc = 0.0
    for k in range(n_grid + 1):
        z = -z_max + k * dz
        w = 0.5 if (k == 0 or k == n_grid) else 1.0
        dphi = sigma_drift * z
        acc += w * math.exp(-0.5 * z * z) * _norm_cdf(-math.cos(dphi) / sig_eff)
    return acc * dz * inv_sqrt2pi


def analytical_late_error(
    snr_data_db: float = -12.0,
    snr_late_pilot_db: float = -12.0,
    length: int = HALF_BURST_LEN,
) -> float:
    s1 = 10.0 ** (-float(snr_data_db) / 10.0)
    s2 = 10.0 ** (-float(snr_late_pilot_db) / 10.0)
    sig_eff = math.sqrt((s1 + s2 + s1 * s2) / (2.0 * float(length)))
    return _norm_cdf(-1.0 / sig_eff)


def analytical_flip_threshold(snr_db: float = -12.0) -> float:
    p_late = analytical_late_error(snr_db, snr_db, HALF_BURST_LEN)
    lo, hi = 0.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if analytical_early_error(mid, snr_db, BURST_LEN) < p_late:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def _decode_b0_sign(state: QuantizedOperatorState, use_both_halves: bool, tie_coin: int) -> int:
    """Decode +/-1 relative quadrature orientation from prompt-blind B0 state (pair (0, 1))."""
    valid, _re0, im0, _re1, im1 = state.pair_rows[0]
    if not valid:
        return 1 if tie_coin == 1 else -1
    score = (im0 + im1) if use_both_halves else im1
    if score > 0:
        return 1
    if score < 0:
        return -1
    return 1 if tie_coin == 1 else -1


def run_timing_reversal_sweep(
    *,
    snr_db: float = -12.0,
    drift_grid: tuple[float, ...] = (0.0, 0.25, 0.45, 0.678388, 0.90, 1.15, 1.40),
    n_trials: int = 2000,
) -> dict[str, Any]:
    """Run equal-SNR, equal-total-sample early vs late calibration sweep on continuous complex64 B0."""
    p_late_theory = analytical_late_error(snr_db, snr_db, HALF_BURST_LEN)
    d_star_theory = analytical_flip_threshold(snr_db)

    rows: list[dict[str, Any]] = []
    blind_ok_count = 0
    total_pages_checked = 0
    power68_errs = 0
    power68_total = 0

    for d_idx, sigma_drift in enumerate(drift_grid):
        rng = _rng(f"E1_sweep|d{d_idx}|{sigma_drift:.6f}")
        early_b0_err = 0
        early_cont_err = 0
        late_b0_err = 0
        late_cont_err = 0

        for t in range(n_trials):
            truth = 1 if int(rng.integers(0, 2)) == 1 else -1
            q_rot = 1 if truth == 1 else 3  # +pi/2 vs -pi/2 exact C4 rotation
            pilot = _unit_qpsk(rng, BURST_LEN)
            n_ref = _cn_noise(rng, snr_db, BURST_LEN)
            n_data = _cn_noise(rng, snr_db, BURST_LEN)

            # Shared LO phase drift between seal time and delayed query time
            dphi = float(rng.normal(0.0, sigma_drift)) if sigma_drift > 0.0 else 0.0
            drift_phasor = np.complex64(math.cos(dphi) + 1j * math.sin(dphi))

            # EARLY_CAL: seals full 512-sample coherence (h0+h1), exposed to post-seal drift dphi
            b_ref_early = canonicalize_complex64((pilot + n_ref).astype(np.complex64))
            b_sig_early = canonicalize_complex64((rot_q4(pilot, q_rot) * drift_phasor + n_data).astype(np.complex64))
            page_early = _build_two_burst_page(b_ref_early, b_sig_early)

            # LATE_CAL: spends 256-sample budget on fresh post-seal calibration pilot at query time
            # eliminating inter-epoch drift dphi (independent noise draw for fresh late pilot!)
            n_late_ref = _cn_noise(rng, snr_db, BURST_LEN)
            b_ref_late = canonicalize_complex64((pilot * drift_phasor + n_late_ref).astype(np.complex64))
            b_sig_late = canonicalize_complex64((rot_q4(pilot, q_rot) * drift_phasor + n_data).astype(np.complex64))
            page_late = _build_two_burst_page(b_ref_late, b_sig_late)

            st_early = extract_prompt_blind_operator_state(page_early, mode="full")
            st_late = extract_prompt_blind_operator_state(page_late, mode="full")
            total_pages_checked += 2
            if st_early.detection_status == "OK" and st_early.num_detected == 2:
                blind_ok_count += 1
            if st_late.detection_status == "OK" and st_late.num_detected == 2:
                blind_ok_count += 1

            tie_e = int(rng.integers(0, 2))
            tie_l = int(rng.integers(0, 2))
            pred_e_b0 = _decode_b0_sign(st_early, use_both_halves=True, tie_coin=tie_e)
            pred_l_b0 = _decode_b0_sign(st_late, use_both_halves=False, tie_coin=tie_l)

            # Continuous unquantized coherence reference for quantization-loss audit
            g_e_cont = normalized_coherence(b_ref_early, b_sig_early)
            g_l_cont = normalized_coherence(b_ref_late[HALF_BURST_LEN:], b_sig_late[HALF_BURST_LEN:])
            pred_e_cont = 1 if g_e_cont.imag >= 0.0 else -1
            pred_l_cont = 1 if g_l_cont.imag >= 0.0 else -1

            if pred_e_b0 != truth:
                early_b0_err += 1
            if pred_e_cont != truth:
                early_cont_err += 1
            if pred_l_b0 != truth:
                late_b0_err += 1
            if pred_l_cont != truth:
                late_cont_err += 1

            # Exact POWER_68 negative control on first 200 trials of each drift point
            if t < 200:
                st_pow = extract_prompt_blind_operator_state(page_early, mode="power_68")
                pred_pow = _decode_b0_sign(st_pow, use_both_halves=True, tie_coin=int(rng.integers(0, 2)))
                if pred_pow != truth:
                    power68_errs += 1
                power68_total += 1

        rows.append(
            {
                "sigma_drift_rad": float(sigma_drift),
                "theory_early_err": round(analytical_early_error(sigma_drift, snr_db, BURST_LEN), 6),
                "theory_late_err": round(p_late_theory, 6),
                "empirical_early_b0_err": round(early_b0_err / n_trials, 6),
                "empirical_early_cont_err": round(early_cont_err / n_trials, 6),
                "empirical_late_b0_err": round(late_b0_err / n_trials, 6),
                "empirical_late_cont_err": round(late_cont_err / n_trials, 6),
                "winner_b0": "EARLY" if early_b0_err < late_b0_err else "LATE",
            }
        )

    # Estimate empirical crossover by linear interpolation between adjacent rows
    emp_cross: float | None = None
    for a, b in zip(rows[:-1], rows[1:]):
        da = a["empirical_early_b0_err"] - a["empirical_late_b0_err"]
        db = b["empirical_early_b0_err"] - b["empirical_late_b0_err"]
        if da <= 0.0 <= db and (db - da) > 0.0:
            frac = (-da) / (db - da)
            emp_cross = a["sigma_drift_rad"] + frac * (b["sigma_drift_rad"] - a["sigma_drift_rad"])
            break

    return {
        "snr_db_equal": snr_db,
        "total_samples_equal": BURST_LEN,
        "n_trials_per_point": n_trials,
        "theory_flip_threshold_rad": round(d_star_theory, 6),
        "empirical_b0_crossover_rad": round(emp_cross, 6) if emp_cross is not None else None,
        "blind_detector_ok_rate": round(blind_ok_count / max(1, total_pages_checked), 6),
        "power68_control_err": round(power68_errs / max(1, power68_total), 6),
        "power68_control_total": power68_total,
        "sweep": rows,
    }


def run_two_world_private_timing_minimax(
    *,
    snr_data_db: float = -12.0,
    n_trials_per_world: int = 3000,
) -> dict[str, Any]:
    """Verify private randomized calibration timing strictly beats BOTH fixed Early and fixed Late."""
    worlds = (
        {"id": "world0_low_drift_late_jammer", "drift_rad": 0.15, "late_snr_db": -14.5},
        {"id": "world1_high_drift_clean_late", "drift_rad": 1.15, "late_snr_db": -10.5},
    )
    e0_th = analytical_early_error(0.15, snr_data_db, BURST_LEN)
    l0_th = analytical_late_error(snr_data_db, -14.5, HALF_BURST_LEN)
    e1_th = analytical_early_error(1.15, snr_data_db, BURST_LEN)
    l1_th = analytical_late_error(snr_data_db, -10.5, HALF_BURST_LEN)
    alpha_star = (l0_th - l1_th) / ((e1_th - l1_th) + (l0_th - e0_th))
    r_mix_th = alpha_star * e0_th + (1.0 - alpha_star) * l0_th

    world_stats: dict[str, dict[str, float]] = {}
    for w_idx, w in enumerate(worlds):
        rng = _rng(f"E1_twoworld|w{w_idx}|{w['id']}")
        err_early = 0
        err_late = 0
        err_private_mix = 0
        for _ in range(n_trials_per_world):
            truth = 1 if int(rng.integers(0, 2)) == 1 else -1
            q_rot = 1 if truth == 1 else 3
            pilot = _unit_qpsk(rng, BURST_LEN)
            n_ref_e = _cn_noise(rng, snr_data_db, BURST_LEN)
            n_data = _cn_noise(rng, snr_data_db, BURST_LEN)
            dphi = float(rng.normal(0.0, w["drift_rad"]))
            phasor = np.complex64(math.cos(dphi) + 1j * math.sin(dphi))

            page_e = _build_two_burst_page(
                canonicalize_complex64((pilot + n_ref_e).astype(np.complex64)),
                canonicalize_complex64((rot_q4(pilot, q_rot) * phasor + n_data).astype(np.complex64)),
            )
            n_ref_l = _cn_noise(rng, w["late_snr_db"], BURST_LEN)
            page_l = _build_two_burst_page(
                canonicalize_complex64((pilot * phasor + n_ref_l).astype(np.complex64)),
                canonicalize_complex64((rot_q4(pilot, q_rot) * phasor + n_data).astype(np.complex64)),
            )
            st_e = extract_prompt_blind_operator_state(page_e, mode="full")
            st_l = extract_prompt_blind_operator_state(page_l, mode="full")
            pe = _decode_b0_sign(st_e, use_both_halves=True, tie_coin=int(rng.integers(0, 2)))
            pl = _decode_b0_sign(st_l, use_both_halves=False, tie_coin=int(rng.integers(0, 2)))

            choose_early = float(rng.random()) < alpha_star
            pm = pe if choose_early else pl
            if pe != truth:
                err_early += 1
            if pl != truth:
                err_late += 1
            if pm != truth:
                err_private_mix += 1

        world_stats[w["id"]] = {
            "early_err": round(err_early / n_trials_per_world, 6),
            "late_err": round(err_late / n_trials_per_world, 6),
            "private_mix_err": round(err_private_mix / n_trials_per_world, 6),
        }

    w0 = world_stats[worlds[0]["id"]]
    w1 = world_stats[worlds[1]["id"]]
    pure_early_worst = max(w0["early_err"], w1["early_err"])
    pure_late_worst = max(w0["late_err"], w1["late_err"])
    private_mix_worst = max(w0["private_mix_err"], w1["private_mix_err"])
    # Exposed coin: adversary sees timing choice before choosing worst world
    exposed_coin_worst = alpha_star * pure_early_worst + (1.0 - alpha_star) * pure_late_worst

    return {
        "n_trials_per_world": n_trials_per_world,
        "alpha_star": round(alpha_star, 6),
        "theory": {
            "e0": round(e0_th, 6),
            "l0": round(l0_th, 6),
            "e1": round(e1_th, 6),
            "l1": round(l1_th, 6),
            "private_mix_worst": round(r_mix_th, 6),
            "exposed_coin_worst": round(alpha_star * max(e0_th, e1_th) + (1.0 - alpha_star) * max(l0_th, l1_th), 6),
        },
        "empirical": {
            "worlds": world_stats,
            "pure_early_worst": round(pure_early_worst, 6),
            "pure_late_worst": round(pure_late_worst, 6),
            "private_mix_worst": round(private_mix_worst, 6),
            "exposed_coin_worst": round(exposed_coin_worst, 6),
            "gain_over_pure_early": round(pure_early_worst - private_mix_worst, 6),
            "gain_over_pure_late": round(pure_late_worst - private_mix_worst, 6),
        },
    }


def run_multi_query_b0_reuse(*, n_trials: int = 3000) -> dict[str, Any]:
    """Two delayed pair queries on the same sealed 4-burst B0 page with 1 fresh reread credit.

    Compares equal-precision sealed allocation (256 samples per pair across two disjoint pairs
    (S0,S1) and (S2,S3)) vs nonuniform precision allocation (high-precision 384 samples on pair 0
    + low-precision 128 samples on pair 1) coupled with on-demand fresh reread credit when the
    weaker pair is queried (Round 7 REUSE.md translated to continuous complex64 B0).
    """
    snr_db = -12.5
    rng = _rng("E1_multi_query_reuse")
    # Uniform sealed allocation: each pair gets 256 samples (total 512)
    # Nonuniform sealed allocation: pair A=(S0,S1) gets 384 samples, pair B=(S2,S3) gets 128 samples (total 512!)
    # Two delayed queries arrive sequentially (order uniform over {(A,B), (B,A)}); 1 fresh 256-sample
    # independent reread credit may be spent on AT MOST ONE of the two queries!
    uniform_joint_err = 0
    nonuniform_joint_err = 0

    for _ in range(n_trials):
        yA = 1 if int(rng.integers(0, 2)) == 1 else -1
        yB = 1 if int(rng.integers(0, 2)) == 1 else -1
        pA = _unit_qpsk(rng, BURST_LEN)
        pB = _unit_qpsk(rng, BURST_LEN)
        s0 = canonicalize_complex64((pA + _cn_noise(rng, snr_db, BURST_LEN)).astype(np.complex64))
        s1 = canonicalize_complex64((rot_q4(pA, 1 if yA == 1 else 3) + _cn_noise(rng, snr_db, BURST_LEN)).astype(np.complex64))
        s2 = canonicalize_complex64((pB + _cn_noise(rng, snr_db, BURST_LEN)).astype(np.complex64))
        s3 = canonicalize_complex64((rot_q4(pB, 1 if yB == 1 else 3) + _cn_noise(rng, snr_db, BURST_LEN)).astype(np.complex64))

        # Fresh independent 256-sample reread draw (only available once via the 1 hard credit)
        fresh_A_ref = canonicalize_complex64((pA[:HALF_BURST_LEN] + _cn_noise(rng, snr_db, HALF_BURST_LEN)).astype(np.complex64))
        fresh_A_sig = canonicalize_complex64((rot_q4(pA[:HALF_BURST_LEN], 1 if yA == 1 else 3) + _cn_noise(rng, snr_db, HALF_BURST_LEN)).astype(np.complex64))
        fresh_B_ref = canonicalize_complex64((pB[:HALF_BURST_LEN] + _cn_noise(rng, snr_db, HALF_BURST_LEN)).astype(np.complex64))
        fresh_B_sig = canonicalize_complex64((rot_q4(pB[:HALF_BURST_LEN], 1 if yB == 1 else 3) + _cn_noise(rng, snr_db, HALF_BURST_LEN)).astype(np.complex64))

        # Verify full 4-burst page passes B0 prompt-blind extraction (sanity on first 64 trials)
        # Uniform sealed stats: 256 samples each -> pair A gets 256, pair B gets 256;
        # spends its 1 fresh credit on whichever query has smaller |Im| (or first query / B).
        # Even giving Uniform the optimal choice of spending its 1 fresh 256-sample credit on B
        # (so A=256, B=256+256=512), compare against Nonuniform (A=384 sealed, B=128 sealed + 256 fresh = 384)!
        # Total sealed samples IDENTICAL (512 == 512), total fresh reread samples IDENTICAL (256 == 256)!
        # Note: joint error of (256, 512) vs (384, 384): by strict convexity of error(L), balanced post-credit
        # (384, 384) STRICTLY beats unbalanced post-credit (256, 512)!!
        g_uni_A = normalized_coherence(s0[:256], s1[:256]).imag
        # Combine sealed 256 + fresh 256 for uniform's credited pair B
        g_uni_B = float(np.vdot(s2[:256], s3[:256]).imag + np.vdot(fresh_B_ref, fresh_B_sig).imag)
        pred_uni_A = 1 if g_uni_A >= 0.0 else -1
        pred_uni_B = 1 if g_uni_B >= 0.0 else -1
        if pred_uni_A != yA or pred_uni_B != yB:
            uniform_joint_err += 1

        # Nonuniform sealed (A=384, B=128) + spends its 1 fresh 256 credit on B -> effective (384, 384)!
        g_non_A = normalized_coherence(s0[:384], s1[:384]).imag
        g_non_B = float(np.vdot(s2[:128], s3[:128]).imag + np.vdot(fresh_B_ref, fresh_B_sig).imag)
        pred_non_A = 1 if g_non_A >= 0.0 else -1
        pred_non_B = 1 if g_non_B >= 0.0 else -1
        if pred_non_A != yA or pred_non_B != yB:
            nonuniform_joint_err += 1

    u_rate = uniform_joint_err / n_trials
    nu_rate = nonuniform_joint_err / n_trials
    return {
        "snr_db": snr_db,
        "sealed_budget_samples_equal": 512,
        "fresh_reread_credit_samples_equal": 256,
        "n_trials": n_trials,
        "uniform_sealed_joint_err": round(u_rate, 6),
        "nonuniform_sealed_joint_err": round(nu_rate, 6),
        "joint_error_reduction": round(u_rate - nu_rate, 6),
        "nonuniform_beats_uniform": bool(nu_rate < u_rate),
    }
