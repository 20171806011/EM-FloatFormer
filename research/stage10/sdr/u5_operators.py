"""Strict causal U5 detectors, relative-to-fallback safe shrinkage, and SDR emitters.

Every emitter in this module accepts ONLY clean ``visible_views`` dataclasses and
explicitly asserts that zero truth/payoff attributes are present. All thresholds,
noise margins, and U5 bounds are frozen strictly on early ``train`` / ``cal`` prefixes
before any ``test`` record is scored.
"""
from __future__ import annotations

import math
from typing import Any, Mapping, Sequence

import numpy as np
from scipy.special import logsumexp

from .visible_views import (
    CTTC_PAYLOAD_OFFS,
    OFDM_BURST_SPAN,
    OFDM_CAL_SPAN,
    OFDM_PILOT_SCS,
    OFDM_TEST_SPAN,
    OFDM_TRAIN_SPAN,
    OFDM_USED_SCS,
    PLUTO_HEADER_21,
    CttcPacketView,
    OfdmTtiView,
    PlutoFramePairView,
    assert_view_clean,
)

EPS = 1e-18
LLR_CLIP = 30.0

# Verified non-Gray natural-binary 16-QAM constellation (matching Stage 9A/9B)
_PAM4_LEVELS = np.array([-3.0, -1.0, 1.0, 3.0], dtype=np.float64) / math.sqrt(10.0)
CONST16 = np.array([a + 1j * b for a in _PAM4_LEVELS for b in _PAM4_LEVELS], dtype=np.complex128)
BITS16 = np.array([[(i >> s) & 1 for s in (3, 2, 1, 0)] for i in range(16)], dtype=np.int8)
_BITS16_B0_ONE = BITS16[:, 0] == 1
_BITS16_B0_ZERO = BITS16[:, 0] == 0


# ---------------------------------------------------------------------------
# Exact calibrated bit probability & U5 mathematical primitives
# ---------------------------------------------------------------------------


def sigmoid_clip(llr: np.ndarray | float) -> np.ndarray:
    """Stable sigmoid(clip(llr, -30, 30)) returning probabilities strictly in (0, 1)."""
    x = np.clip(np.asarray(llr, dtype=np.float64), -LLR_CLIP, LLR_CLIP)
    return 1.0 / (1.0 + np.exp(-x))


def qpsk_bit0_probs(y: np.ndarray, h_est: np.ndarray, noise_var: float) -> np.ndarray:
    """Exact QPSK LLR -> P(Re(s) > 0) for s in {(+-1 +- j)/sqrt(2)}."""
    nv = max(float(noise_var), 1e-12)
    y_arr = np.asarray(y, dtype=np.complex128)
    h_arr = np.broadcast_to(np.asarray(h_est, dtype=np.complex128), y_arr.shape)
    llr = (2.0 * math.sqrt(2.0) / nv) * np.real(y_arr * np.conj(h_arr))
    return sigmoid_clip(llr)


def ofdm_16qam_bit0_probs(y: np.ndarray, h_est: np.ndarray, noise_var: float) -> np.ndarray:
    """Exact 16-QAM non-Gray bit-0 posterior probability P(b0 = 1 | y, h, noise_var)."""
    nv = max(float(noise_var), 1e-12)
    y_arr = np.asarray(y, dtype=np.complex128)
    h_arr = np.broadcast_to(np.asarray(h_est, dtype=np.complex128), y_arr.shape)
    dist2 = np.abs(y_arr[:, None] - h_arr[:, None] * CONST16[None, :]) ** 2
    logits = -dist2 / nv
    llr0 = logsumexp(logits[:, _BITS16_B0_ONE], axis=1) - logsumexp(logits[:, _BITS16_B0_ZERO], axis=1)
    return sigmoid_clip(llr0)


def u5_scalar_safe_shrink(
    x_old_pilots: np.ndarray,
    y_new_pilots: np.ndarray,
    w_old_target: np.ndarray,
    b_fallback_target: np.ndarray,
    *,
    b_a: float,
    b_e: float,
    r_cone: float,
    lam_ridge: float,
    mu_prior: complex = 1.0 + 0.0j,
    eps_s: float = 1e-12,
) -> dict[str, Any]:
    """Exact Astra Stage 10 U5 Theorem 3 relative-to-fallback safe shrinkage.

    Computes:
    - s = ||x||_2, c_0 = x* y / s^2, Q = ||y - c_0 x||_2^2
    - Safety cone check: s > b_a / r_cone and s > eps_s
    - Explicit complex gain innovation: |c_0 - mu_prior|, |arg(c_0 / mu_prior)|
    - Ridge estimate: c_lam = (x* y + lam * mu_prior) / (s^2 + lam)
    - Relative-to-fallback shrinkage:
        p = c_lam * w_old_target, d = ||p - b||_2,
        D = b_e + ||w_old_target||_2 * (|c_lam - c_0| + sqrt(max(0, b_a^2 - Q)) / s),
        alpha_safe = max(0, 1 - D / d) if (cone_pass and Q <= b_a^2 and d > 0) else 0,
        c_hat = b + alpha_safe * (p - b).
    """
    x = np.asarray(x_old_pilots, dtype=np.complex128)
    y = np.asarray(y_new_pilots, dtype=np.complex128)
    w_e = np.asarray(w_old_target, dtype=np.complex128)
    b_e_vec = np.asarray(b_fallback_target, dtype=np.complex128)

    s = float(np.linalg.norm(x))
    y_norm2 = float(np.vdot(y, y).real)
    cone_thresh = float(b_a) / max(float(r_cone), EPS)
    cone_margin = s - cone_thresh
    cone_pass = bool(s > max(eps_s, cone_thresh))

    if s <= eps_s:
        return {
            "s": s,
            "cone_thresh": cone_thresh,
            "cone_margin": cone_margin,
            "cone_pass": False,
            "c0": 0.0 + 0.0j,
            "c_lam": complex(mu_prior),
            "Q": y_norm2,
            "Q_norm": 1.0,
            "residual_pass": False,
            "gain_innov_mag": float(abs(0.0 - mu_prior)),
            "gain_innov_ang": math.pi,
            "d": 0.0,
            "D": float("inf"),
            "alpha_safe": 0.0,
            "c_hat": b_e_vec.copy(),
            "p_cand": b_e_vec.copy(),
        }

    xty = complex(np.vdot(x, y))
    s2 = s * s
    c0 = xty / s2
    resid = y - c0 * x
    q_val = float(np.vdot(resid, resid).real)
    q_norm = q_val / max(y_norm2, EPS)
    c_lam = (xty + float(lam_ridge) * complex(mu_prior)) / (s2 + float(lam_ridge))

    gain_innov_mag = float(abs(c0 - complex(mu_prior)))
    gain_innov_ang = float(abs(np.angle(c0 / complex(mu_prior)))) if abs(c0) > EPS else math.pi
    residual_pass = bool(q_val <= float(b_a) ** 2)

    p_cand = c_lam * w_e
    diff = p_cand - b_e_vec
    d_val = float(np.linalg.norm(diff))
    w_norm = float(np.linalg.norm(w_e))

    if cone_pass and residual_pass:
        slack = math.sqrt(max(0.0, float(b_a) ** 2 - q_val)) / s
        d_rad = float(b_e) + w_norm * (abs(c_lam - c0) + slack)
        alpha_safe = max(0.0, 1.0 - d_rad / d_val) if d_val > 1e-15 else 0.0
    else:
        d_rad = float(b_e) + w_norm * abs(c_lam - c0)
        alpha_safe = 0.0

    c_hat = b_e_vec + alpha_safe * diff
    return {
        "s": s,
        "cone_thresh": cone_thresh,
        "cone_margin": cone_margin,
        "cone_pass": cone_pass,
        "c0": c0,
        "c_lam": c_lam,
        "Q": q_val,
        "Q_norm": q_norm,
        "residual_pass": residual_pass,
        "gain_innov_mag": gain_innov_mag,
        "gain_innov_ang": gain_innov_ang,
        "d": d_val,
        "D": d_rad,
        "alpha_safe": float(alpha_safe),
        "c_hat": c_hat,
        "p_cand": p_cand,
    }


def _round_probs(probs: np.ndarray, digits: int = 6) -> list[float]:
    return [round(float(x), digits) for x in probs]


# ---------------------------------------------------------------------------
# 1. 435 MHz OFDM Strict Per-TTI Causal Replay Emitter
# ---------------------------------------------------------------------------


def _ofdm_even_odd_score(h_pilots: np.ndarray, pilot_scs: np.ndarray) -> tuple[float, float]:
    """Intra-TTI even-odd pilot cross-prediction residual (normalized and MSE)."""
    a = np.interp(pilot_scs[1::2], pilot_scs[::2], h_pilots[::2])
    b = np.interp(pilot_scs[::2], pilot_scs[1::2], h_pilots[1::2])
    err_sq = float(np.sum(np.abs(a - h_pilots[1::2]) ** 2) + np.sum(np.abs(b - h_pilots[::2]) ** 2))
    en = float(np.sum(np.abs(h_pilots) ** 2))
    mse = err_sq / float(len(h_pilots))
    return err_sq / max(en, EPS), mse


def _ofdm_interp_full(h_pilots: np.ndarray, pilot_scs: np.ndarray, used_scs: np.ndarray) -> np.ndarray:
    """Linear complex interpolation of 14 symbol-2 pilots across the 101 active subcarriers."""
    re = np.interp(used_scs, pilot_scs, h_pilots.real)
    im = np.interp(used_scs, pilot_scs, h_pilots.imag)
    return re + 1j * im


def calibrate_ofdm_prefix(views: Sequence[OfdmTtiView]) -> dict[str, Any]:
    """Freeze ALL OFDM thresholds, noise margins, and U5 bounds strictly on train+cal [0, 502).

    Zero test TTIs (>= 502) and zero labels are accessed.
    """
    train_views = [v for v in views if OFDM_TRAIN_SPAN[0] <= v.tti < OFDM_TRAIN_SPAN[1]]
    cal_views = [v for v in views if OFDM_CAL_SPAN[0] <= v.tti < OFDM_CAL_SPAN[1]]
    assert len(train_views) == OFDM_TRAIN_SPAN[1] - OFDM_TRAIN_SPAN[0]
    assert len(cal_views) == OFDM_CAL_SPAN[1] - OFDM_CAL_SPAN[0]

    train_eo = []
    for v in train_views:
        assert_view_clean(v)
        h_p = v.rx_pilots / v.pilot_tx
        eo, _ = _ofdm_even_odd_score(h_p, v.pilot_scs)
        train_eo.append(eo)
    tau_eo = float(np.quantile(train_eo, 0.95))

    # Calibrate step-to-step shape Q, complex gain innovation, U5 bounds & pilot-CV noise strictly on cal [340, 502)
    cal_q_norm: list[float] = []
    cal_sqrt_q: list[float] = []
    cal_c_mag: list[float] = []
    cal_c_ang: list[float] = []
    cal_c_z: list[float] = []
    cal_cv_mse: list[float] = []
    cal_s_vals: list[float] = []

    prev_clean_h: np.ndarray | None = None
    for v in cal_views:
        assert_view_clean(v)
        h_p = v.rx_pilots / v.pilot_tx
        eo, mse = _ofdm_even_odd_score(h_p, v.pilot_scs)
        if eo <= tau_eo:
            cal_cv_mse.append(mse)
            cal_s_vals.append(float(np.linalg.norm(h_p)))
            if prev_clean_h is not None:
                s2 = float(np.vdot(prev_clean_h, prev_clean_h).real)
                c0 = complex(np.vdot(prev_clean_h, h_p)) / max(s2, EPS)
                q_val = float(np.vdot(h_p - c0 * prev_clean_h, h_p - c0 * prev_clean_h).real)
                q_n = q_val / max(float(np.vdot(h_p, h_p).real), EPS)
                cal_q_norm.append(q_n)
                cal_sqrt_q.append(math.sqrt(max(q_val, 0.0)))
                cal_c_mag.append(float(abs(c0 - 1.0)))
                cal_c_ang.append(float(abs(np.angle(c0))))
                se_c = math.sqrt(max(v.causal_guard_sym02_var + 0.5 * mse, 1e-9) / max(s2, EPS))
                cal_c_z.append(float(abs(c0 - 1.0)) / max(se_c, EPS))
            prev_clean_h = h_p.copy()

    sigma2_cv_cal = float(np.median(cal_cv_mse)) * 0.5  # half of even-odd diff variance = interpolation noise variance
    tau_q_norm = max(float(np.quantile(cal_q_norm, 0.99)), 0.45)
    tau_gain_mag = max(float(np.quantile(cal_c_mag, 0.995)), 1.0)
    tau_gain_ang = max(float(np.quantile(cal_c_ang, 0.995)), 1.25)
    tau_gain_z = max(float(np.quantile(cal_c_z, 0.995)), 12.0)

    b_a = float(np.quantile(cal_sqrt_q, 0.95))
    r_cone = max(float(np.quantile(cal_c_mag, 0.99)), 1.0)
    # Payload extrapolation bound scaled from 14 pilots to 101 subcarriers
    b_e = b_a * math.sqrt(float(len(OFDM_USED_SCS)) / float(len(OFDM_PILOT_SCS)))
    lam_ridge = float(len(OFDM_PILOT_SCS)) * sigma2_cv_cal / max(r_cone**2, 1e-6)
    s_min_cone = b_a / r_cone

    return {
        "train_span": list(OFDM_TRAIN_SPAN),
        "cal_span": list(OFDM_CAL_SPAN),
        "tau_eo": tau_eo,
        "tau_q_norm": tau_q_norm,
        "tau_gain_mag": tau_gain_mag,
        "tau_gain_ang": tau_gain_ang,
        "tau_gain_z": tau_gain_z,
        "sigma2_cv_cal": sigma2_cv_cal,
        "u5_b_a": b_a,
        "u5_b_e": b_e,
        "u5_r_cone": r_cone,
        "u5_lam_ridge": lam_ridge,
        "u5_s_min_cone": s_min_cone,
        "cal_clean_ttis": len(cal_cv_mse),
        "cal_clean_pairs": len(cal_q_norm),
        "relock_consecutive_independent_batches": 2,
    }


def _ofdm_detect_against_operator(
    h_pilots: np.ndarray,
    pilot_scs: np.ndarray,
    w_op_pilots: np.ndarray,
    w_op_used: np.ndarray,
    b_fallback_used: np.ndarray,
    causal_noise_var: float,
    cal: Mapping[str, Any],
) -> dict[str, Any]:
    """Run the 3 required causal monitors: Q residual, U5 safety cone/shrinkage, and complex gain innovation."""
    eo_score, eo_mse = _ofdm_even_odd_score(h_pilots, pilot_scs)
    u5 = u5_scalar_safe_shrink(
        x_old_pilots=w_op_pilots,
        y_new_pilots=h_pilots,
        w_old_target=w_op_used,
        b_fallback_target=b_fallback_used,
        b_a=float(cal["u5_b_a"]),
        b_e=float(cal["u5_b_e"]),
        r_cone=float(cal["u5_r_cone"]),
        lam_ridge=float(cal["u5_lam_ridge"]),
        mu_prior=1.0 + 0.0j,
    )
    se_c = math.sqrt(max(causal_noise_var, 1e-10) / max(u5["s"] ** 2, EPS))
    gain_innov_z = float(u5["gain_innov_mag"] / max(se_c, EPS))
    h_norm = float(np.linalg.norm(h_pilots))
    h_cone_ok = bool(h_norm > float(cal["u5_s_min_cone"]))

    trig_eo = bool(eo_score > float(cal["tau_eo"]))
    trig_q = bool(u5["Q_norm"] > float(cal["tau_q_norm"]))
    trig_cone = bool((not u5["cone_pass"]) or (not h_cone_ok))
    trig_gain = bool(
        (u5["gain_innov_mag"] > float(cal["tau_gain_mag"]))
        or (u5["gain_innov_ang"] > float(cal["tau_gain_ang"]))
        or (gain_innov_z > float(cal["tau_gain_z"]))
    )
    conflict = bool(trig_eo or trig_q or trig_cone or trig_gain)
    return {
        "eo_score": float(eo_score),
        "eo_mse": float(eo_mse),
        "s": float(u5["s"]),
        "h_norm": h_norm,
        "cone_margin": float(u5["cone_margin"]),
        "cone_pass": bool(not trig_cone),
        "Q": float(u5["Q"]),
        "Q_norm": float(u5["Q_norm"]),
        "residual_pass": bool(u5["residual_pass"]),
        "c0_re": float(u5["c0"].real),
        "c0_im": float(u5["c0"].imag),
        "c_lam_re": float(u5["c_lam"].real),
        "c_lam_im": float(u5["c_lam"].imag),
        "gain_innov_mag": float(u5["gain_innov_mag"]),
        "gain_innov_ang": float(u5["gain_innov_ang"]),
        "gain_innov_z": gain_innov_z,
        "alpha_safe": float(u5["alpha_safe"]),
        "trig_eo": trig_eo,
        "trig_q": trig_q,
        "trig_cone": trig_cone,
        "trig_gain": trig_gain,
        "conflict": conflict,
        "h_shape_used": u5["p_cand"],
        "h_fused_used": u5["c_hat"],
    }


def run_ofdm_causal_emitter(
    views: Sequence[OfdmTtiView],
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Run true per-TTI causal replay across t = 0..741 and emit test TTI records (502..741)."""
    cal = calibrate_ofdm_prefix(views)
    pilot_used_pos = np.searchsorted(OFDM_USED_SCS, OFDM_PILOT_SCS)
    assert np.all(OFDM_USED_SCS[pilot_used_pos] == OFDM_PILOT_SCS)

    # Initialize causal state strictly from the first qualified TTI in train
    w_active_used: np.ndarray | None = None
    w_active_pilots: np.ndarray | None = None
    w_frozen_pretest_used: np.ndarray | None = None
    w_frozen_pretest_pilots: np.ndarray | None = None
    w_frozen_preburst_used: np.ndarray | None = None
    w_frozen_preburst_pilots: np.ndarray | None = None

    op_version_num = 0
    state = "INIT"  # "LOCKED" or "ABSTAINING"
    cand_fit_tti: int | None = None
    cand_used: np.ndarray | None = None
    cand_pilots: np.ndarray | None = None
    consec_indep_qual = 0
    qual_ttis: list[int] = []
    relock_events: list[dict[str, Any]] = []

    emit_rows: list[dict[str, Any]] = []
    full_events_test: list[dict[str, Any]] = []

    for v in views:
        assert_view_clean(v)
        t = v.tti
        h_p = v.rx_pilots / v.pilot_tx
        b_new_used = _ofdm_interp_full(h_p, v.pilot_scs, v.used_scs)
        eo_cur, _ = _ofdm_even_odd_score(h_p, v.pilot_scs)
        h_norm_cur = float(np.linalg.norm(h_p))
        # Strictly causal noise variance: current TTI sym 0..2 guard bins & prior TTI floor + cal pilot-CV variance
        causal_guard_var = max(v.causal_guard_sym02_var, 0.5 * v.causal_guard_prior_tti_var, 1e-8)
        causal_demod_var = causal_guard_var + float(cal["sigma2_cv_cal"])

        if w_active_used is None:
            if eo_cur <= float(cal["tau_eo"]) and h_norm_cur > float(cal["u5_s_min_cone"]):
                w_active_used = b_new_used.copy()
                w_active_pilots = h_p.copy()
                op_version_num = 1
                state = "LOCKED"
            continue

        # Snapshot pre-test frozen operator right before test starts (t == 501)
        if t == OFDM_TEST_SPAN[0] - 1 and w_frozen_pretest_used is None:
            w_frozen_pretest_used = w_active_used.copy()
            w_frozen_pretest_pilots = w_active_pilots.copy()

        # Run causal detectors against currently active operator
        det_active = _ofdm_detect_against_operator(
            h_pilots=h_p,
            pilot_scs=v.pilot_scs,
            w_op_pilots=w_active_pilots,
            w_op_used=w_active_used,
            b_fallback_used=b_new_used,
            causal_noise_var=causal_demod_var,
            cal=cal,
        )

        relocked_here = False
        reacq_action = "none"

        if state == "LOCKED":
            if det_active["conflict"]:
                state = "ABSTAINING"
                cand_fit_tti = None
                cand_used = None
                cand_pilots = None
                consec_indep_qual = 0
                qual_ttis = []
                reacq_action = "enter_abstain"
            else:
                # Stay locked; track steady pre-burst snapshot before known burst TTI 655
                if t < OFDM_BURST_SPAN[0]:
                    w_frozen_preburst_used = w_active_used.copy()
                    w_frozen_preburst_pilots = w_active_pilots.copy()
        else:
            # State == "ABSTAINING": pre-registered 2 consecutive independent qualified batches rule
            if cand_used is None:
                if eo_cur <= float(cal["tau_eo"]) and h_norm_cur > float(cal["u5_s_min_cone"]):
                    cand_fit_tti = int(t)
                    cand_used = b_new_used.copy()
                    cand_pilots = h_p.copy()
                    consec_indep_qual = 0
                    qual_ttis = []
                    reacq_action = "fit_candidate"
            else:
                # Independent qualification test of TTI t (> cand_fit_tti) against cand_used
                assert cand_fit_tti is not None and t > cand_fit_tti
                det_cand = _ofdm_detect_against_operator(
                    h_pilots=h_p,
                    pilot_scs=v.pilot_scs,
                    w_op_pilots=cand_pilots,
                    w_op_used=cand_used,
                    b_fallback_used=b_new_used,
                    causal_noise_var=causal_demod_var,
                    cal=cal,
                )
                if not det_cand["conflict"]:
                    consec_indep_qual += 1
                    qual_ttis.append(int(t))
                    if consec_indep_qual >= 2:
                        # Relock onto new steady-state candidate operator!
                        w_active_used = cand_used.copy()
                        w_active_pilots = cand_pilots.copy()
                        op_version_num += 1
                        state = "LOCKED"
                        relocked_here = True
                        reacq_action = "relock"
                        relock_events.append(
                            {
                                "relock_tti": int(t),
                                "fit_tti": int(cand_fit_tti),
                                "independent_qual_ttis": list(qual_ttis),
                                "new_operator_version": f"ofdm_op_v{op_version_num}",
                            }
                        )
                        # Recompute active detector on relocked operator for emission
                        det_active = det_cand
                        cand_fit_tti = None
                        cand_used = None
                        cand_pilots = None
                        consec_indep_qual = 0
                        qual_ttis = []
                    else:
                        reacq_action = f"qualify_{consec_indep_qual}_of_2"
                else:
                    # Candidate failed independent qualification -> discard; if current TTI itself is clean, refit!
                    if eo_cur <= float(cal["tau_eo"]) and h_norm_cur > float(cal["u5_s_min_cone"]):
                        cand_fit_tti = int(t)
                        cand_used = b_new_used.copy()
                        cand_pilots = h_p.copy()
                        consec_indep_qual = 0
                        qual_ttis = []
                        reacq_action = "reset_and_refit_candidate"
                    else:
                        cand_fit_tti = None
                        cand_used = None
                        cand_pilots = None
                        consec_indep_qual = 0
                        qual_ttis = []
                        reacq_action = "discard_candidate"

        if w_frozen_pretest_used is None and t >= OFDM_TEST_SPAN[0]:
            w_frozen_pretest_used = w_active_used.copy()
            w_frozen_pretest_pilots = w_active_pilots.copy()
        if w_frozen_preburst_used is None and t >= OFDM_TEST_SPAN[0]:
            w_frozen_preburst_used = w_frozen_pretest_used.copy()
            w_frozen_preburst_pilots = w_frozen_pretest_pilots.copy()

        # Only emit test split (t = 502..741)
        if not (OFDM_TEST_SPAN[0] <= t < OFDM_TEST_SPAN[1]):
            continue

        y8 = v.rx_payload_sym8_used
        # 1. Online U5 relock emitters (abstain p=0.5 when state == ABSTAINING)
        abstain_now = state != "LOCKED"
        if abstain_now:
            p_online_fused = np.full(len(y8), 0.5, dtype=np.float64)
            p_online_shape = np.full(len(y8), 0.5, dtype=np.float64)
        else:
            p_online_fused = ofdm_16qam_bit0_probs(y8, det_active["h_fused_used"], causal_demod_var)
            p_online_shape = ofdm_16qam_bit0_probs(y8, det_active["h_shape_used"], causal_demod_var)

        # 2. Frozen old operator (pre-test frozen at t<=501, common complex gain c_0 only, never relocked)
        assert w_frozen_pretest_pilots is not None and w_frozen_pretest_used is not None
        c0_pretest = complex(np.vdot(w_frozen_pretest_pilots, h_p)) / max(
            float(np.vdot(w_frozen_pretest_pilots, w_frozen_pretest_pilots).real), EPS
        )
        p_frozen_pretest = ofdm_16qam_bit0_probs(y8, c0_pretest * w_frozen_pretest_used, causal_demod_var)

        # 3. Frozen pre-burst operator (frozen at last accepted TTI before burst 655, never relocked)
        assert w_frozen_preburst_pilots is not None and w_frozen_preburst_used is not None
        c0_preburst = complex(np.vdot(w_frozen_preburst_pilots, h_p)) / max(
            float(np.vdot(w_frozen_preburst_pilots, w_frozen_preburst_pilots).real), EPS
        )
        p_frozen_preburst = ofdm_16qam_bit0_probs(y8, c0_preburst * w_frozen_preburst_used, causal_demod_var)

        # 4. Same-budget new-pilot-only (current TTI 14 pilots linearly interpolated, zero history)
        p_new_pilot_only = ofdm_16qam_bit0_probs(y8, b_new_used, causal_demod_var)

        # 5. Constant abstain (p = 0.5 -> exact ln 2 nat/bit)
        p_abstain = np.full(len(y8), 0.5, dtype=np.float64)

        row = {
            "capture_id": v.capture_id,
            "tti": int(t),
            "operator_version": f"ofdm_op_v{op_version_num}",
            "decision_cutoff": dict(v.decision_cutoff),
            "state": state,
            "abstained": bool(abstain_now),
            "relocked_here": bool(relocked_here),
            "reacq_action": reacq_action,
            "consec_indep_qual": int(consec_indep_qual),
            "causal_guard_var": round(float(causal_guard_var), 8),
            "causal_demod_var": round(float(causal_demod_var), 8),
            "eo_score": round(float(det_active["eo_score"]), 6),
            "Q": round(float(det_active["Q"]), 6),
            "Q_norm": round(float(det_active["Q_norm"]), 6),
            "cone_margin": round(float(det_active["cone_margin"]), 6),
            "cone_pass": bool(det_active["cone_pass"]),
            "alpha_safe": round(float(det_active["alpha_safe"]), 6),
            "gain_innov_mag": round(float(det_active["gain_innov_mag"]), 6),
            "gain_innov_ang": round(float(det_active["gain_innov_ang"]), 6),
            "gain_innov_z": round(float(det_active["gain_innov_z"]), 6),
            "triggers": {
                "eo": bool(det_active["trig_eo"]),
                "Q": bool(det_active["trig_q"]),
                "cone": bool(det_active["trig_cone"]),
                "gain": bool(det_active["trig_gain"]),
            },
            "probs": {
                "online_u5_relock_fused": _round_probs(p_online_fused),
                "online_u5_relock_shape": _round_probs(p_online_shape),
                "frozen_old_pretest": _round_probs(p_frozen_pretest),
                "frozen_old_preburst": _round_probs(p_frozen_preburst),
                "same_budget_new_pilot_only": _round_probs(p_new_pilot_only),
                "constant_abstain": _round_probs(p_abstain),
            },
        }
        emit_rows.append(row)
        full_events_test.append(
            {
                "tti": int(t),
                "state": state,
                "abstained": bool(abstain_now),
                "relocked_here": bool(relocked_here),
                "reacq_action": reacq_action,
                "eo_score": row["eo_score"],
                "Q_norm": row["Q_norm"],
                "gain_innov_mag": row["gain_innov_mag"],
                "gain_innov_ang": row["gain_innov_ang"],
                "cone_pass": row["cone_pass"],
                "alpha_safe": row["alpha_safe"],
                "operator_version": row["operator_version"],
            }
        )

    meta = {
        "calibration": cal,
        "relock_events": [e for e in relock_events if e["relock_tti"] >= OFDM_TEST_SPAN[0]],
        "all_relock_events_count": len(relock_events),
        "test_tti_count": len(emit_rows),
        "ofdm_state_trace_650_676": [e for e in full_events_test if 650 <= e["tti"] <= 676],
    }
    return emit_rows, meta


# ---------------------------------------------------------------------------
# 2. Pluto 850 MHz Causal Emitter
# ---------------------------------------------------------------------------


def calibrate_pluto_train(train_views: Sequence[PlutoFramePairView]) -> dict[str, Any]:
    """Freeze Pluto U5 bounds and causal noise calibration strictly on train views [0, 3360)."""
    x_hdr = np.column_stack([PLUTO_HEADER_21, np.ones(21, dtype=np.complex128)])
    pinv_hdr = np.linalg.pinv(x_hdr)

    sqrt_q_list: list[float] = []
    c_mag_list: list[float] = []
    pilot_diff_var_list: list[float] = []
    hdr_rv_list: list[float] = []

    for v in train_views:
        assert_view_clean(v)
        if not (v.lock_ok_old and v.lock_ok_new):
            continue
        w_old = pinv_hdr @ v.rx_old_hdr_21
        h_old, dc_old = complex(w_old[0]), complex(w_old[1])
        x_p = h_old * v.new_pilot_tx
        y_p = v.rx_new_pilots - dc_old
        s2 = float(np.vdot(x_p, x_p).real)
        if s2 <= EPS:
            continue
        c0 = complex(np.vdot(x_p, y_p)) / s2
        q_val = float(np.vdot(y_p - c0 * x_p, y_p - c0 * x_p).real)
        sqrt_q_list.append(math.sqrt(max(q_val, 0.0)))
        c_mag_list.append(float(abs(c0 - 1.0)))
        h_p_each = v.rx_new_pilots / v.new_pilot_tx
        pilot_diff_var_list.append(0.5 * float(abs(h_p_each[0] - h_p_each[1]) ** 2))
        hdr_rv_list.append(float(v.causal_old_hdr_resid_var))

    b_a = float(np.quantile(sqrt_q_list, 0.95))
    r_cone = max(float(np.quantile(c_mag_list, 0.99)), 0.5)
    # 4 payload targets vs 2 pilots
    b_e = b_a * math.sqrt(4.0 / 2.0)
    sigma2_floor = max(float(np.median(pilot_diff_var_list)), float(np.median(hdr_rv_list)), 1e-8)
    lam_ridge = 2.0 * sigma2_floor / max(r_cone**2, 1e-6)
    return {
        "train_pairs_used": len(sqrt_q_list),
        "u5_b_a": b_a,
        "u5_b_e": b_e,
        "u5_r_cone": r_cone,
        "u5_lam_ridge": lam_ridge,
        "sigma2_train_floor": sigma2_floor,
        "median_hdr_rv": float(np.median(hdr_rv_list)),
    }


def _emit_pluto_view(
    v: PlutoFramePairView,
    cal: Mapping[str, Any],
    pos_prior_p1: Sequence[float],
    pinv_hdr: np.ndarray,
) -> dict[str, Any]:
    assert_view_clean(v)
    enforce_causal_lock = v.sync_mode == "causal_lock" or v.sync_mode.startswith("controlled_")
    usable = bool(v.lock_ok_old and v.lock_ok_new and (v.causal_lock_ok if enforce_causal_lock else True))

    if not usable:
        half = [0.5] * len(v.payload_indices)
        return {
            "capture_id": v.capture_id,
            "pair_id": v.pair_id,
            "sync_mode": v.sync_mode,
            "operator_version": v.operator_version,
            "decision_cutoff": dict(v.decision_cutoff),
            "lock_sample_index_new": int(v.lock_sample_index_new),
            "first_payload_sample_index_new": int(v.first_payload_sample_index_new),
            "causal_lock_ok": bool(v.causal_lock_ok),
            "causal_margin_samples": int(v.causal_margin_samples),
            "abstained": True,
            "Q": 0.0,
            "Q_norm": 0.0,
            "cone_pass": False,
            "alpha_safe": 0.0,
            "alpha_phase_trk": 0.0,
            "gain_innov_mag": 0.0,
            "gain_innov_ang": 0.0,
            "probs": {
                "frozen_old": half,
                "new_pilot_only": half,
                "u5_safe_gated": half,
                "u5_phase_tracked": half,
                "position_prior_control": [round(float(p), 6) for p in pos_prior_p1],
                "constant_abstain": half,
            },
        }

    w_old = pinv_hdr @ v.rx_old_hdr_21
    h_old, dc_old = complex(w_old[0]), complex(w_old[1])
    h_p_each = v.rx_new_pilots / v.new_pilot_tx  # symbols 6 and 19
    h_new = 0.5 * (h_p_each[0] + h_p_each[1])

    # Causal noise estimate from old header residual + train floor
    noise_var = max(float(v.causal_old_hdr_resid_var), float(cal["sigma2_train_floor"]))
    n_pay = len(v.payload_indices)

    # U5 relative-to-fallback safe shrinkage fusing (h_old, dc_old) with new pilots (6, 19)
    u5 = u5_scalar_safe_shrink(
        x_old_pilots=h_old * v.new_pilot_tx,
        y_new_pilots=v.rx_new_pilots - dc_old,
        w_old_target=np.full(n_pay, h_old, dtype=np.complex128),
        b_fallback_target=np.full(n_pay, h_new, dtype=np.complex128),
        b_a=float(cal["u5_b_a"]),
        b_e=float(cal["u5_b_e"]),
        r_cone=float(cal["u5_r_cone"]),
        lam_ridge=float(cal["u5_lam_ridge"]),
        mu_prior=1.0 + 0.0j,
    )
    h_u5 = u5["c_hat"]
    dc_u5 = float(u5["alpha_safe"]) * dc_old

    # Intra-frame phase-rate tracked variant from the 13-symbol (6 -> 19) pilot pair with U5 safe shrinkage
    dt_pil = float(v.new_pilot_indices[1] - v.new_pilot_indices[0])  # 13.0
    mid_pil = 0.5 * float(v.new_pilot_indices[0] + v.new_pilot_indices[1])  # 12.5
    omega_13 = float(np.angle(h_p_each[1] * np.conj(h_p_each[0]))) / dt_pil
    dt_pay = v.payload_indices.astype(np.float64) - mid_pil
    p_trk = h_new * np.exp(1j * omega_13 * dt_pay)
    b_trk = np.full(n_pay, h_new, dtype=np.complex128)
    # Causal SE of omega_13 from 2 single-symbol pilot measurements
    se_omega_13 = (1.0 / dt_pil) * math.sqrt(
        noise_var / max(2.0 * abs(h_p_each[0]) ** 2, EPS)
        + noise_var / max(2.0 * abs(h_p_each[1]) ** 2, EPS)
    )
    d_trk = float(np.linalg.norm(p_trk - b_trk))
    d_rad_trk = 2.0 * (abs(h_new) * float(np.linalg.norm(dt_pay)) * se_omega_13 + math.sqrt(2.0 * noise_var))
    alpha_trk = max(0.0, 1.0 - d_rad_trk / d_trk) if d_trk > 1e-15 else 0.0
    h_trk_safe = b_trk + alpha_trk * (p_trk - b_trk)

    p_old = qpsk_bit0_probs(v.rx_new_payload - dc_old, np.full(n_pay, h_old, dtype=np.complex128), noise_var)
    p_new = qpsk_bit0_probs(v.rx_new_payload, b_trk, noise_var)
    p_u5 = qpsk_bit0_probs(v.rx_new_payload - dc_u5, h_u5, noise_var)
    p_u5_trk = qpsk_bit0_probs(v.rx_new_payload, h_trk_safe, noise_var)

    return {
        "capture_id": v.capture_id,
        "pair_id": v.pair_id,
        "sync_mode": v.sync_mode,
        "operator_version": v.operator_version,
        "decision_cutoff": dict(v.decision_cutoff),
        "lock_sample_index_new": int(v.lock_sample_index_new),
        "first_payload_sample_index_new": int(v.first_payload_sample_index_new),
        "causal_lock_ok": bool(v.causal_lock_ok),
        "causal_margin_samples": int(v.causal_margin_samples),
        "abstained": False,
        "Q": round(float(u5["Q"]), 8),
        "Q_norm": round(float(u5["Q_norm"]), 6),
        "cone_pass": bool(u5["cone_pass"]),
        "alpha_safe": round(float(u5["alpha_safe"]), 6),
        "alpha_phase_trk": round(float(alpha_trk), 6),
        "gain_innov_mag": round(float(u5["gain_innov_mag"]), 6),
        "gain_innov_ang": round(float(u5["gain_innov_ang"]), 6),
        "probs": {
            "frozen_old": _round_probs(p_old),
            "new_pilot_only": _round_probs(p_new),
            "u5_safe_gated": _round_probs(p_u5),
            "u5_phase_tracked": _round_probs(p_u5_trk),
            "position_prior_control": [round(float(p), 6) for p in pos_prior_p1],
            "constant_abstain": [0.5] * n_pay,
        },
    }


def run_pluto_emitter(
    views_by_mode: Mapping[str, Mapping[str, Sequence[PlutoFramePairView]]],
    pos_prior_p1: Sequence[float],
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Run Pluto causal emitter on both causal_lock (primary) and offline_upper_bound."""
    x_hdr = np.column_stack([PLUTO_HEADER_21, np.ones(21, dtype=np.complex128)])
    pinv_hdr = np.linalg.pinv(x_hdr)

    cal_by_mode: dict[str, Any] = {}
    emit_rows: list[dict[str, Any]] = []
    for mode_name in ("causal_lock", "offline_upper_bound"):
        cal = calibrate_pluto_train(views_by_mode[mode_name]["train"])
        cal_by_mode[mode_name] = cal
        for v in views_by_mode[mode_name]["test"]:
            emit_rows.append(_emit_pluto_view(v, cal, pos_prior_p1, pinv_hdr))

    return emit_rows, {"calibration_by_mode": cal_by_mode, "test_rows": len(emit_rows)}


# ---------------------------------------------------------------------------
# 3. CTTC X310 Causal Emitter
# ---------------------------------------------------------------------------


def calibrate_cttc_capture_train(train_views: Sequence[CttcPacketView]) -> dict[str, Any]:
    """Calibrate per-capture CTTC noise floor & U5 bounds strictly on train loops 0..3."""
    sil_vars = [float(v.causal_silent_noise_var) for v in train_views]
    sil_var = float(np.median(sil_vars))
    pilot_pair_vars: list[float] = []
    h_mags: list[float] = []
    for v in train_views:
        assert_view_clean(v)
        hp = v.rx_new_pilots / v.tx_new_pilots
        pilot_pair_vars.append(0.5 * float(abs(hp[0] - hp[1]) ** 2))
        h_mags.append(float(abs(0.5 * (hp[0] + hp[1]))))
    # Pilot-only effective noise variance (handles silent floor + intra-packet spur/RRC residual)
    sigma2_eff = max(sil_var, float(np.median(pilot_pair_vars)), 1e-12)
    b_a = 3.0 * math.sqrt(sigma2_eff)  # 3-sigma 1-DoF complex residual bound on [126, 127]
    r_cone = 2.0
    return {
        "train_packets": len(train_views),
        "silent_prefix_var": sil_var,
        "train_pilot_pair_var_median": float(np.median(pilot_pair_vars)),
        "sigma2_eff": sigma2_eff,
        "train_h_mag_median": float(np.median(h_mags)),
        "u5_b_a": b_a,
        "u5_r_cone": r_cone,
        "u5_kappa_conf": 2.0,
    }


def _cttc_u5_phase_fuse(
    h0: complex,
    rx_new_pilots: np.ndarray,
    tx_new_pilots: np.ndarray,
    payload_offsets: np.ndarray,
    cal: Mapping[str, Any],
) -> dict[str, Any]:
    """U5 cone + residual Q + relative-to-fallback safe shrinkage fusing offset 0 with [126, 127]."""
    sigma2 = float(cal["sigma2_eff"])
    b_a = float(cal["u5_b_a"])
    r_cone = float(cal["u5_r_cone"])
    kappa = float(cal["u5_kappa_conf"])

    hp = rx_new_pilots / tx_new_pilots
    h_new = 0.5 * (hp[0] + hp[1])
    x_old = h0 * tx_new_pilots
    y_new = rx_new_pilots
    s = float(np.linalg.norm(x_old))
    cone_thresh = b_a / max(r_cone, EPS)
    cone_pass = bool(s > cone_thresh and abs(h_new) > math.sqrt(sigma2))

    if s > EPS:
        c0 = complex(np.vdot(x_old, y_new)) / (s * s)
        resid = y_new - c0 * x_old
        q_val = float(np.vdot(resid, resid).real)
    else:
        c0 = 0.0 + 0.0j
        q_val = float(np.vdot(y_new, y_new).real)

    residual_pass = bool(q_val <= b_a * b_a)
    gain_innov_mag = float(abs(c0 - 1.0))
    gain_innov_ang = float(abs(np.angle(c0))) if abs(c0) > EPS else math.pi
    # Nyquist / branch-cut unaliasing guard: phase-rate extraction from arg(c0) is
    # discontinuous at +-pi, so step jumps or aliased increments (|arg(c0)| > 0.8*pi)
    # must fall back cleanly to new_pilot_only rather than extrapolating across the branch cut.
    branch_cut_ok = bool(gain_innov_ang <= 0.8 * math.pi)

    dt = payload_offsets.astype(np.float64) - 126.5
    b_vec = np.full(len(dt), h_new, dtype=np.complex128)
    omega = float(np.angle(h_new * np.conj(h0))) / 126.5 if (abs(h0) > EPS and abs(h_new) > EPS) else 0.0
    p_vec = h_new * np.exp(1j * omega * dt)
    d_val = float(np.linalg.norm(p_vec - b_vec))

    if cone_pass and residual_pass and branch_cut_ok and d_val > 1e-15:
        se_omega = (1.0 / 126.5) * math.sqrt(
            sigma2 / max(2.0 * abs(h0) ** 2, EPS) + sigma2 / max(4.0 * abs(h_new) ** 2, EPS)
        )
        d_rad = kappa * (abs(h_new) * float(np.linalg.norm(dt)) * se_omega + math.sqrt(2.0 * sigma2 + q_val))
        alpha_safe = max(0.0, 1.0 - d_rad / d_val)
    else:
        d_rad = float("inf")
        alpha_safe = 0.0

    c_hat = b_vec + alpha_safe * (p_vec - b_vec)
    return {
        "h_new": h_new,
        "c_hat": c_hat,
        "p_ungated": p_vec,
        "b_fallback": b_vec,
        "s": s,
        "Q": q_val,
        "cone_pass": cone_pass,
        "residual_pass": residual_pass,
        "branch_cut_ok": branch_cut_ok,
        "alpha_safe": float(alpha_safe),
        "omega_hat": float(omega),
        "gain_innov_mag": gain_innov_mag,
        "gain_innov_ang": gain_innov_ang,
    }


def _emit_cttc_view(v: CttcPacketView, cal: Mapping[str, Any]) -> dict[str, Any]:
    assert_view_clean(v)
    sigma2 = float(cal["sigma2_eff"])
    h0 = complex(v.rx_old_0 / v.tx_old_0)
    n_pay = len(v.payload_offsets)

    u5 = _cttc_u5_phase_fuse(h0, v.rx_new_pilots, v.tx_new_pilots, v.payload_offsets, cal)
    u5_swap = _cttc_u5_phase_fuse(v.swapped_old_h0, v.rx_new_pilots, v.tx_new_pilots, v.payload_offsets, cal)

    p_old = qpsk_bit0_probs(v.rx_payload, np.full(n_pay, h0, dtype=np.complex128), sigma2)
    p_new = qpsk_bit0_probs(v.rx_payload, u5["b_fallback"], sigma2)
    p_u5 = qpsk_bit0_probs(v.rx_payload, u5["c_hat"], sigma2)
    p_ungated = qpsk_bit0_probs(v.rx_payload, u5["p_ungated"], sigma2)
    p_swap = qpsk_bit0_probs(v.rx_payload, u5_swap["c_hat"], sigma2)

    return {
        "capture_id": v.capture_id,
        "packet_id": v.packet_id,
        "sync_mode": v.sync_mode,
        "loop_id": int(v.loop_id),
        "operator_version": v.operator_version,
        "decision_cutoff": dict(v.decision_cutoff),
        "Q": round(float(u5["Q"]), 8),
        "cone_pass": bool(u5["cone_pass"]),
        "residual_pass": bool(u5["residual_pass"]),
        "branch_cut_ok": bool(u5["branch_cut_ok"]),
        "alpha_safe": round(float(u5["alpha_safe"]), 6),
        "omega_hat": round(float(u5["omega_hat"]), 6),
        "gain_innov_mag": round(float(u5["gain_innov_mag"]), 6),
        "gain_innov_ang": round(float(u5["gain_innov_ang"]), 6),
        "probs": {
            "frozen_old": _round_probs(p_old),
            "new_pilot_only": _round_probs(p_new),
            "u5_safe_gated": _round_probs(p_u5),
            "ungated_phase_track": _round_probs(p_ungated),
            "swapped_old_control": _round_probs(p_swap),
            "constant_abstain": [0.5] * n_pay,
        },
    }


def run_cttc_emitter(
    views_by_mode: Mapping[str, Mapping[str, Mapping[str, Sequence[CttcPacketView]]]],
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Run CTTC emitter on both causal_sync (primary) and offline_upper_bound across all 9 captures."""
    cal_by_mode: dict[str, dict[str, Any]] = {}
    emit_rows: list[dict[str, Any]] = []

    for mode_name in ("causal_sync", "offline_upper_bound"):
        cal_by_mode[mode_name] = {}
        for cid, splits in views_by_mode[mode_name].items():
            cal = calibrate_cttc_capture_train(splits["train"])
            cal_by_mode[mode_name][cid] = cal
            for v in splits["test"]:
                emit_rows.append(_emit_cttc_view(v, cal))

    return emit_rows, {"calibration_by_mode": cal_by_mode, "test_rows": len(emit_rows)}


# ---------------------------------------------------------------------------
# 4. Controlled Digital Intervention Arm Emitter (Reusing Frozen Natural Calibration)
# ---------------------------------------------------------------------------


def run_controlled_emitter(
    controlled_views: Mapping[str, Any],
    ofdm_cal: Mapping[str, Any],
    pluto_cal_causal: Mapping[str, Any],
    pluto_pos_prior_p1: Sequence[float],
    cttc_cal_causal: Mapping[str, Mapping[str, Any]],
) -> list[dict[str, Any]]:
    """Run frozen natural-arm emitters on physically separated controlled intervention copies."""
    x_hdr = np.column_stack([PLUTO_HEADER_21, np.ones(21, dtype=np.complex128)])
    pinv_hdr = np.linalg.pinv(x_hdr)
    emit_rows: list[dict[str, Any]] = []

    # A. Pluto controlled interventions
    for cond, vlist in controlled_views["pluto"].items():
        for v in vlist:
            row = _emit_pluto_view(v, pluto_cal_causal, pluto_pos_prior_p1, pinv_hdr)
            row["corpus"] = "pluto"
            row["condition"] = cond
            row["mother_record_id"] = v.pair_id
            emit_rows.append(row)

    # B. CTTC controlled interventions (all 9 captures)
    for cond, by_cap in controlled_views["cttc"].items():
        for cid, vlist in by_cap.items():
            cal = cttc_cal_causal[cid]
            for v in vlist:
                row = _emit_cttc_view(v, cal)
                row["corpus"] = "cttc"
                row["condition"] = cond
                row["mother_record_id"] = v.packet_id
                emit_rows.append(row)

    # C. OFDM controlled collinear pi-jump audit (100% blind to condition label)
    for cond, triples in controlled_views["ofdm"].items():
        for prev_v, ref_v, cur_v in triples:
            assert_view_clean(prev_v)
            assert_view_clean(ref_v)
            assert_view_clean(cur_v)
            w_old_pilots = prev_v.rx_pilots / prev_v.pilot_tx
            w_old_used = _ofdm_interp_full(w_old_pilots, prev_v.pilot_scs, prev_v.used_scs)
            w_ref_pilots = ref_v.rx_pilots / ref_v.pilot_tx
            w_ref_used = _ofdm_interp_full(w_ref_pilots, ref_v.pilot_scs, ref_v.used_scs)
            h_cur_pilots = cur_v.rx_pilots / cur_v.pilot_tx
            b_cur_used = _ofdm_interp_full(h_cur_pilots, cur_v.pilot_scs, cur_v.used_scs)
            causal_guard_var = max(cur_v.causal_guard_sym02_var, 0.5 * cur_v.causal_guard_prior_tti_var, 1e-8)
            causal_demod_var = causal_guard_var + float(ofdm_cal["sigma2_cv_cal"])

            det_vs_prev = _ofdm_detect_against_operator(
                h_pilots=h_cur_pilots,
                pilot_scs=cur_v.pilot_scs,
                w_op_pilots=w_old_pilots,
                w_op_used=w_old_used,
                b_fallback_used=b_cur_used,
                causal_noise_var=causal_demod_var,
                cal=ofdm_cal,
            )
            det_pure = _ofdm_detect_against_operator(
                h_pilots=h_cur_pilots,
                pilot_scs=cur_v.pilot_scs,
                w_op_pilots=w_ref_pilots,
                w_op_used=w_ref_used,
                b_fallback_used=b_cur_used,
                causal_noise_var=causal_demod_var,
                cal=ofdm_cal,
            )
            y8 = cur_v.rx_payload_sym8_used
            p_old_uncorrected = ofdm_16qam_bit0_probs(y8, w_ref_used, causal_demod_var)
            p_new = ofdm_16qam_bit0_probs(y8, b_cur_used, causal_demod_var)
            p_gated = np.full(len(y8), 0.5, dtype=np.float64) if det_pure["conflict"] else p_old_uncorrected
            emit_rows.append(
                {
                    "corpus": "ofdm_collinear_audit",
                    "capture_id": cur_v.capture_id,
                    "condition": cond,
                    "mother_record_id": f"ofdm_tti_{cur_v.tti}",
                    "tti": int(cur_v.tti),
                    "operator_version": cur_v.operator_version,
                    "decision_cutoff": dict(cur_v.decision_cutoff),
                    "pure_Q": round(float(det_pure["Q"]), 12),
                    "pure_Q_norm": round(float(det_pure["Q_norm"]), 12),
                    "pure_trig_Q": bool(det_pure["trig_q"]),
                    "pure_trig_gain": bool(det_pure["trig_gain"]),
                    "pure_conflict": bool(det_pure["conflict"]),
                    "pure_gain_innov_mag": round(float(det_pure["gain_innov_mag"]), 6),
                    "pure_gain_innov_ang": round(float(det_pure["gain_innov_ang"]), 6),
                    "prev_tti_conflict": bool(det_vs_prev["conflict"]),
                    "prev_tti_trig_gain": bool(det_vs_prev["trig_gain"]),
                    "probs": {
                        "old_uncorrected": _round_probs(p_old_uncorrected),
                        "new_pilot_only": _round_probs(p_new),
                        "gain_gated_abstain": _round_probs(p_gated),
                    },
                }
            )

    return emit_rows
