"""Stage 7 Phase I CPU Experiment E3: Frozen Stage 3 6-Encoder C4 Scalar Feedback Bridge.

Protocol classification: frozen-real-cache / controlled-feedback.
Uses the unmodified frozen Stage 3 encoders from EM-FloatFormer:
  1. full_iq (plus coarse-binned Bayes diagnostic)
  2. hand_b8
  3. equivariant_b8_s17
  4. plain_b8_s17
  5. hand_b4
  6. 2-bit relative (counterexample with h = (0, 0))

Tests four Stage 3 conditions:
  - C1_coherent_2db
  - C2_discrete_walk (d=0.08, t_p=6, independent drift calibration + zero crosstalk)
  - C5_snr_0db & C5_snr_6db (within-condition scale invariance kappa in {0.5, 2.0} + cross-SNR audit)
Plus controlled CFO probe-axis angle-mismatch formula check at delta_theta in {0, +-pi/8, +-pi/4, +-3pi/8}.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from scipy.special import ndtr

from stats_contract import (
    ALPHA_CAL,
    ALPHA_TEST,
    clopper_pearson_ci,
    compute_F_certified,
    directional_verdict,
    empirical_bernstein_ci,
    paired_binary_diff_ci,
    propagate_diff_interval,
    tost_verdict,
)


def _resolve_matched_dir() -> Path:
    env_dir = os.environ.get("EMFF_MATCHED_CACHE_DIR")
    if env_dir:
        return Path(env_dir)
    # Portable relative resolution inside EM-FloatFormer:
    # research/stage7_feedback_weighting/phase1_cpu/run_e3_stage3.py -> research/matched_cache
    rel_candidate = Path(__file__).resolve().parents[2] / "matched_cache"
    if rel_candidate.is_dir():
        return rel_candidate
    raise FileNotFoundError(
        "Could not locate research/matched_cache. Run inside the EM-FloatFormer repository "
        "or set EMFF_MATCHED_CACHE_DIR to the matched_cache directory."
    )


MATCHED_DIR = _resolve_matched_dir()
if str(MATCHED_DIR) not in sys.path:
    sys.path.insert(0, str(MATCHED_DIR))

from physical import Hand  # noqa: E402
import learned as learned_mod  # noqa: E402


ROOTS = np.array([1.0 + 0j, 1j, -1.0 + 0j, -1j], dtype=np.complex128)
RE4 = np.array([1.0, 0.0, -1.0, 0.0], dtype=np.float64)
IM4 = np.array([0.0, 1.0, 0.0, -1.0], dtype=np.float64)
GRAY_U = RE4 + IM4  # (+1, +1, -1, -1)
GRAY_B = RE4 - IM4  # (+1, -1, -1, +1)

TWO_DB_SNR = 10.0 ** 0.2
N_SAMPLES = 3

CONDITIONS = {
    "C1_coherent_2db": {"snr_db": 2.0, "drift_type": "coherent", "d": 0.0, "t_p": 0},
    "C2_discrete_walk": {"snr_db": 2.0, "drift_type": "discrete", "d": 0.08, "t_p": 6},
    "C5_snr_0db": {"snr_db": 0.0, "drift_type": "coherent", "d": 0.0, "t_p": 0},
    "C5_snr_6db": {"snr_db": 6.0, "drift_type": "coherent", "d": 0.0, "t_p": 0},
}

ENCODERS = (
    "full_iq",
    "hand_b8",
    "equivariant_b8_s17",
    "plain_b8_s17",
    "hand_b4",
    "2bit_relative",
)
PHYSICAL_GROUP = ("hand_b4", "hand_b8", "equivariant_b8_s17")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def load_stage3_encoders() -> Tuple[Dict[str, object], Dict[str, str]]:
    eq_path = MATCHED_DIR / "weights" / "equivariant_b8_s17.npz"
    pl_path = MATCHED_DIR / "weights" / "plain_b8_s17.npz"
    models = {
        "hand_b4": Hand(4),
        "hand_b8": Hand(8),
        "equivariant_b8_s17": learned_mod.load(eq_path),
        "plain_b8_s17": learned_mod.load(pl_path),
    }
    hashes = {
        "equivariant_b8_s17.npz": sha256_file(eq_path),
        "plain_b8_s17.npz": sha256_file(pl_path),
        "physical.py": sha256_file(MATCHED_DIR / "physical.py"),
        "learned.py": sha256_file(MATCHED_DIR / "learned.py"),
    }
    return models, hashes


def sample_blocks(
    n_blocks: int,
    cond_cfg: dict,
    tau: float,
    seed: int,
) -> Dict[str, np.ndarray]:
    """Generate independent C4 old-packet + controlled scalar feedback blocks.

    Coordinate alignment with Theorem 3:
      - U1 = (X1 + G_ch) mod 4 is the old apparent received phase X_old in C4.
      - W = (-G_ch) mod 4 is the independent uniform C4 calibration rotation at t=0.
      - Target symbol Q = (U1 + W) mod 4 = X1; specified Gray bit = Re(Q) + Im(Q) = x1*U + x2*B.
      - Under discrete walk (C2_discrete_walk), pilot at t_p experiences independent drift D_p
        from symmetric 4-ary Markov chain (d=0.08, t_p=6 steps), so pilot calibration state is
        W_p = (W + D_p) mod 4.
      - Same Gaussian draw Z_fb produces analog Y_j = 2 - sqrt(2)*S_j(W_p) + tau*Z_fb and
        1-bit comparator V_j = sign(2 - Y_j) for j in {0 (U, d_+), 1 (B, d_-)}.
    """
    rng = np.random.default_rng(seed)
    snr = 10.0 ** (cond_cfg["snr_db"] / 10.0)
    noise_sd = math.sqrt(1.0 / (2.0 * snr))
    norm = math.sqrt(float(N_SAMPLES))

    x_old = rng.integers(0, 4, size=n_blocks, dtype=np.int64)  # U1 in {0,1,2,3}
    x2_old = rng.integers(0, 4, size=n_blocks, dtype=np.int64)  # U2 for 2-bit relative encoder
    w0 = rng.integers(0, 4, size=n_blocks, dtype=np.int64)     # W = (-G_ch) mod 4 independent of old packet
    q_true = (x_old + w0) % 4                                  # Target transmitted symbol X1
    bit_true = GRAY_U[q_true]                                  # Re(Q) + Im(Q) in {-1, +1}

    # Generate 3-sample complex baseband observations Y1, Y2
    sig1 = ROOTS[x_old] / norm
    sig2 = ROOTS[x2_old] / norm
    y1 = sig1[:, None] + rng.normal(0.0, noise_sd, (n_blocks, N_SAMPLES)) + 1j * rng.normal(0.0, noise_sd, (n_blocks, N_SAMPLES))
    y2 = sig2[:, None] + rng.normal(0.0, noise_sd, (n_blocks, N_SAMPLES)) + 1j * rng.normal(0.0, noise_sd, (n_blocks, N_SAMPLES))

    # Discrete symmetric C4 drift from t=0 to t_p
    drift = np.zeros(n_blocks, dtype=np.int64)
    if cond_cfg["drift_type"] == "discrete" and cond_cfg["t_p"] > 0 and cond_cfg["d"] > 0.0:
        d = float(cond_cfg["d"])
        probs = [1.0 - d, d / 3.0, d / 3.0, d / 3.0]
        for _ in range(int(cond_cfg["t_p"])):
            drift = (drift + rng.choice(4, size=n_blocks, p=probs)) % 4
    w_pilot = (w0 + drift) % 4

    # Controlled scalar feedback (same analog noise Z_fb produces both Y and V per port)
    z_fb = rng.normal(0.0, 1.0, size=n_blocks)
    y_port0 = 2.0 - math.sqrt(2.0) * GRAY_U[w_pilot] + tau * z_fb
    y_port1 = 2.0 - math.sqrt(2.0) * GRAY_B[w_pilot] + tau * z_fb
    v_port0 = np.where(2.0 - y_port0 >= 0.0, 1.0, -1.0)
    v_port1 = np.where(2.0 - y_port1 >= 0.0, 1.0, -1.0)

    # Independent tie-break coin for exact h_j == 0 cases (e.g. 2bit_relative or exact ties)
    tie_sign = rng.choice([-1.0, 1.0], size=n_blocks)
    tie_port = rng.integers(0, 2, size=n_blocks, dtype=np.int64)

    return {
        "x_old": x_old,
        "w0": w0,
        "w_pilot": w_pilot,
        "drift": drift,
        "q_true": q_true,
        "bit_true": bit_true,
        "y1": y1,
        "y2": y2,
        "z_fb": z_fb,
        "y_port0": y_port0,
        "y_port1": y_port1,
        "v_port0": v_port0,
        "v_port1": v_port1,
        "tie_sign": tie_sign,
        "tie_port": tie_port,
    }


def encoder_posterior_a1(enc_name: str, models: Dict[str, object], y1: np.ndarray, y2: np.ndarray, snr_db: float) -> np.ndarray:
    """Return frozen posterior a1(u) = P_enc(U1 = u | cache), shape (N, 4)."""
    n = len(y1)
    if enc_name == "full_iq":
        t1 = y1.sum(axis=1) / math.sqrt(float(N_SAMPLES))
        snr = 10.0 ** (snr_db / 10.0)
        logits = 2.0 * snr * (t1[:, None] * ROOTS[None, :].conj()).real
        logits = logits - logits.max(axis=1, keepdims=True)
        ex = np.exp(logits)
        return ex / ex.sum(axis=1, keepdims=True)
    if enc_name == "2bit_relative":
        # Strictly relative-phase-only 2-bit cache: invariant to (Y1, Y2) -> (i*Y1, i*Y2) => a1 = uniform!
        return np.full((n, 4), 0.25, dtype=np.float64)
    mobj = models[enc_name]
    codes = np.asarray(mobj.encode(y1), dtype=np.int64)
    return np.asarray(mobj.table[codes], dtype=np.float64)


def coarse_bin_id(h1: np.ndarray, h2: np.ndarray) -> np.ndarray:
    """Blueprint Section IV E3 item 2: 17 coarse bins (zero bucket + 8 angular x 2 radial <=0.5 vs >0.5)."""
    r = np.hypot(h1, h2)
    ang = np.mod(np.arctan2(h2, h1), 2.0 * math.pi)
    ang_bin = np.minimum(7, np.floor(ang / (math.pi / 4.0)).astype(np.int64))
    rad_bin = (r > 0.5).astype(np.int64)
    b = 1 + ang_bin * 2 + rad_bin
    return np.where(r <= 1e-12, 0, b)


def full_symbol_posteriors(a1: np.ndarray, eta_eff: float, port: np.ndarray, v_obs: np.ndarray) -> np.ndarray:
    """Exact 4-ary symbol posterior P(Q = q | a1, port, V) via C4 convolution.

    For port=0 (U): p(W | V) = [(1+V*eta)/4, (1+V*eta)/4, (1-V*eta)/4, (1-V*eta)/4].
    For port=1 (B): p(W | V) = [(1+V*eta)/4, (1-V*eta)/4, (1-V*eta)/4, (1+V*eta)/4].
    """
    n = len(a1)
    vp = (1.0 + v_obs * eta_eff) * 0.25
    vm = (1.0 - v_obs * eta_eff) * 0.25
    pw = np.empty((n, 4), dtype=np.float64)
    p0_mask = (port == 0)
    pw[p0_mask, 0] = vp[p0_mask]
    pw[p0_mask, 1] = vp[p0_mask]
    pw[p0_mask, 2] = vm[p0_mask]
    pw[p0_mask, 3] = vm[p0_mask]
    p1_mask = ~p0_mask
    pw[p1_mask, 0] = vp[p1_mask]
    pw[p1_mask, 1] = vm[p1_mask]
    pw[p1_mask, 2] = vm[p1_mask]
    pw[p1_mask, 3] = vp[p1_mask]

    # Circular convolution: post[q] = sum_u a1[u] * pw[(q - u) mod 4]
    post = np.zeros((n, 4), dtype=np.float64)
    for q in range(4):
        for u in range(4):
            post[:, q] += a1[:, u] * pw[:, (q - u) % 4]
    return post


def evaluate_condition(
    cond_name: str,
    models: Dict[str, object],
    n_cal_fit: int,
    n_cal_est: int,
    n_test: int,
    tau: float,
    base_seed: int,
    L_cal: int,
    L_test: int,
) -> dict:
    """Run locked E3 calibration + testing protocol on one Stage 3 condition."""
    cond_cfg = CONDITIONS[cond_name]
    s_param = 2.0 / (tau * tau)
    eta_clean = 2.0 * float(ndtr(math.sqrt(s_param))) - 1.0
    F_val, F_lo, F_hi = compute_F_certified(s_param)
    cp_theory = (1.0 - (4.0 / 3.0) * cond_cfg["d"]) ** cond_cfg["t_p"] if cond_cfg["drift_type"] == "discrete" else 1.0

    # Generate three completely independent splits sharing underlying blocks across all 6 encoders
    cal_fit = sample_blocks(n_cal_fit, cond_cfg, tau, base_seed + 1)
    cal_est = sample_blocks(n_cal_est, cond_cfg, tau, base_seed + 2)
    test = sample_blocks(n_test, cond_cfg, tau, base_seed + 3)

    # Independent empirical calibration of port bias & drift matrix on cal_est
    # Diagonal: E[V_0 * U(W0)], E[V_1 * B(W0)]; Off-diagonal (crosstalk): E[V_0 * B(W0)], E[V_1 * U(W0)]
    u_w0_cal = GRAY_U[cal_est["w0"]]
    b_w0_cal = GRAY_B[cal_est["w0"]]
    diag0_cal = cal_est["v_port0"] * u_w0_cal
    diag1_cal = cal_est["v_port1"] * b_w0_cal
    off01_cal = cal_est["v_port0"] * b_w0_cal
    off10_cal = cal_est["v_port1"] * u_w0_cal

    eta_eff_theory = cp_theory * eta_clean
    d0_m, d0_lo, d0_hi, _ = empirical_bernstein_ci(diag0_cal, 2.0, ALPHA_CAL, L_cal)
    d1_m, d1_lo, d1_hi, _ = empirical_bernstein_ci(diag1_cal, 2.0, ALPHA_CAL, L_cal)
    o01_m, o01_lo, o01_hi, _ = empirical_bernstein_ci(off01_cal, 2.0, ALPHA_CAL, L_cal)
    o10_m, o10_lo, o10_hi, _ = empirical_bernstein_ci(off10_cal, 2.0, ALPHA_CAL, L_cal)

    # Also test exact channel drift & zero-crosstalk on test split (delta = 0.02)
    u_w0_te = GRAY_U[test["w0"]]
    b_w0_te = GRAY_B[test["w0"]]
    td0_m, td0_lo, td0_hi, _ = empirical_bernstein_ci(test["v_port0"] * u_w0_te, 2.0, ALPHA_TEST, L_test)
    td1_m, td1_lo, td1_hi, _ = empirical_bernstein_ci(test["v_port1"] * b_w0_te, 2.0, ALPHA_TEST, L_test)
    to01_m, to01_lo, to01_hi, _ = empirical_bernstein_ci(test["v_port0"] * b_w0_te, 2.0, ALPHA_TEST, L_test)
    to10_m, to10_lo, to10_hi, _ = empirical_bernstein_ci(test["v_port1"] * u_w0_te, 2.0, ALPHA_TEST, L_test)

    channel_verdicts = {
        f"E3_{cond_name}_diag0_eta_eff": tost_verdict(td0_lo - eta_eff_theory, td0_hi - eta_eff_theory, 0.02),
        f"E3_{cond_name}_diag1_eta_eff": tost_verdict(td1_lo - eta_eff_theory, td1_hi - eta_eff_theory, 0.02),
        f"E3_{cond_name}_off01_zero_crosstalk": tost_verdict(to01_lo, to01_hi, 0.02),
        f"E3_{cond_name}_off10_zero_crosstalk": tost_verdict(to10_lo, to10_hi, 0.02),
    }

    # Use independent empirical eta_eff CI [min(d0_lo, d1_lo), max(d0_hi, d1_hi)] clamped to [0, 1] for distribution-free predictions,
    # while also recording exact analytical eta_eff_theory!
    eta_ci = (max(0.0, min(d0_lo, d1_lo)), min(1.0, max(d0_hi, d1_hi)))

    def sign_with_tie(val: np.ndarray, tie_coin: np.ndarray) -> np.ndarray:
        return np.where(val > 0.0, 1.0, np.where(val < 0.0, -1.0, tie_coin))

    def sign_avg_tie(val: np.ndarray) -> np.ndarray:
        # Average sign at exact tie is 0.0 (blueprint E3 item 3)
        return np.where(val > 0.0, 1.0, np.where(val < 0.0, -1.0, 0.0))

    def route_guided(h1: np.ndarray, h2: np.ndarray, tie_port: np.ndarray) -> np.ndarray:
        a1_abs = np.abs(h1)
        a2_abs = np.abs(h2)
        return np.where(a1_abs > a2_abs, 0, np.where(a2_abs > a1_abs, 1, tie_port))

    enc_results = {}
    enc_verdicts = {}
    delta_ber = 0.015
    delta_mse_norm = 0.02

    for enc_name in ENCODERS:
        a1_fit = encoder_posterior_a1(enc_name, models, cal_fit["y1"], cal_fit["y2"], cond_cfg["snr_db"])
        a1_cal = encoder_posterior_a1(enc_name, models, cal_est["y1"], cal_est["y2"], cond_cfg["snr_db"])
        a1_te = encoder_posterior_a1(enc_name, models, test["y1"], test["y2"], cond_cfg["snr_db"])

        h1_fit, h2_fit = a1_fit @ RE4, a1_fit @ IM4
        h1_cal, h2_cal = a1_cal @ RE4, a1_cal @ IM4
        h1_te, h2_te = a1_te @ RE4, a1_te @ IM4

        # Fit split: pick strongest fixed blind port for BER & MSE (no peeking at test!)
        x1_fit, x2_fit = RE4[cal_fit["x_old"]], IM4[cal_fit["x_old"]]
        m_hard_fit_0 = float(np.mean(sign_avg_tie(h1_fit) * x1_fit))
        m_hard_fit_1 = float(np.mean(sign_avg_tie(h2_fit) * x2_fit))
        best_blind_port_ber = 0 if m_hard_fit_0 >= m_hard_fit_1 else 1

        m_soft_fit_0 = float(np.mean(2.0 * h1_fit * x1_fit - h1_fit * h1_fit))
        m_soft_fit_1 = float(np.mean(2.0 * h2_fit * x2_fit - h2_fit * h2_fit))
        best_blind_port_mse = 0 if m_soft_fit_0 >= m_soft_fit_1 else 1

        # Independent calibration split: estimate m_hard and m_soft WITHOUT assuming h_hat == h!
        x1_cal, x2_cal = RE4[cal_est["x_old"]], IM4[cal_est["x_old"]]
        g_port_cal = route_guided(h1_cal, h2_cal, cal_est["tie_port"])
        h_g_cal = np.where(g_port_cal == 0, h1_cal, h2_cal)
        x_g_cal = np.where(g_port_cal == 0, x1_cal, x2_cal)

        # Calibration CIs for Guided, Port0, Port1
        cal_stats = {}
        for tag, h_v, x_v in (
            ("guided", h_g_cal, x_g_cal),
            ("port0", h1_cal, x1_cal),
            ("port1", h2_cal, x2_cal),
        ):
            mh_m, mh_lo, mh_hi, _ = empirical_bernstein_ci(sign_avg_tie(h_v) * x_v, 2.0, ALPHA_CAL, L_cal)
            ms_m, ms_lo, ms_hi, _ = empirical_bernstein_ci(2.0 * h_v * x_v - h_v * h_v, 4.0, ALPHA_CAL, L_cal)
            cal_stats[tag] = {
                "m_hard": mh_m,
                "m_hard_ci": [mh_lo, mh_hi],
                "m_soft": ms_m,
                "m_soft_ci": [ms_lo, ms_hi],
            }

        # Test split evaluations
        bit_te = test["bit_true"]
        q_te = test["q_true"]
        g_port_te = route_guided(h1_te, h2_te, test["tie_port"])
        p0_te = np.zeros(n_test, dtype=np.int64)
        p1_te = np.ones(n_test, dtype=np.int64)
        unif_port_te = test["tie_port"]
        best_port_te = np.full(n_test, best_blind_port_ber, dtype=np.int64)

        # 1-bit comparator V and analog tanh posterior t(Y) = tanh(sqrt(2)*(2-Y)/tau^2)
        t_an_0 = np.tanh(math.sqrt(2.0) * (2.0 - test["y_port0"]) / (tau * tau))
        t_an_1 = np.tanh(math.sqrt(2.0) * (2.0 - test["y_port1"]) / (tau * tau))

        def eval_routing(port_arr: np.ndarray) -> dict:
            h_sel = np.where(port_arr == 0, h1_te, h2_te)
            v_sel = np.where(port_arr == 0, test["v_port0"], test["v_port1"])
            t_sel = np.where(port_arr == 0, t_an_0, t_an_1)

            # 1-bit hard decision & soft MSE (normalized by /4 so loss in [0, 1])
            pred_1bit_soft = eta_eff_theory * v_sel * h_sel
            pred_1bit_hard = sign_with_tie(pred_1bit_soft, test["tie_sign"])
            err_1bit = (pred_1bit_hard != bit_te).astype(np.int64)
            mse_1bit_norm = 0.25 * ((bit_te - pred_1bit_soft) ** 2)
            mse_gain_1bit_norm = 0.25 - mse_1bit_norm  # baseline 0-predictor has (bit_te - 0)^2 / 4 = 0.25

            # Analog scalar Y soft MSE (for discrete walk, old harmonic scales by cp_theory!)
            pred_an_soft = (cp_theory * t_sel) * h_sel
            pred_an_hard = sign_with_tie(pred_an_soft, test["tie_sign"])
            err_an = (pred_an_hard != bit_te).astype(np.int64)
            mse_an_norm = 0.25 * ((bit_te - pred_an_soft) ** 2)
            mse_gain_an_norm = 0.25 - mse_an_norm

            # Full 4-ary symbol posterior (1-bit comparator)
            post4 = full_symbol_posteriors(a1_te, eta_eff_theory, port_arr, v_sel)
            # Deterministic tie-break on argmax
            sym_pred = np.argmax(post4, axis=1)
            sym_err = (sym_pred != q_te).astype(np.int64)
            p_true_sym = np.clip(post4[np.arange(n_test), q_te], 1e-12, 1.0)
            sym_nll = -np.log(p_true_sym)
            # Multi-class Brier score: sum_k (p_k - 1_{k=q})^2 in [0, 2]
            onehot = np.zeros_like(post4)
            onehot[np.arange(n_test), q_te] = 1.0
            sym_brier = np.sum((post4 - onehot) ** 2, axis=1)

            return {
                "err_1bit": err_1bit,
                "err_an": err_an,
                "mse_gain_1bit_norm": mse_gain_1bit_norm,
                "mse_gain_an_norm": mse_gain_an_norm,
                "sym_err": sym_err,
                "sym_nll": sym_nll,
                "sym_brier": sym_brier,
            }

        r_guided = eval_routing(g_port_te)
        r_p0 = eval_routing(p0_te)
        r_p1 = eval_routing(p1_te)
        r_unif = eval_routing(unif_port_te)
        r_best = r_p0 if best_blind_port_ber == 0 else r_p1
        best_tag = "port0" if best_blind_port_ber == 0 else "port1"

        # 1. Observed vs Calibrated-Predicted BER & MSE-gain TOST for Guided and Best-Blind
        obs_g_ber = float(np.mean(r_guided["err_1bit"]))
        obs_g_ber_ci = clopper_pearson_ci(int(np.sum(r_guided["err_1bit"])), n_test, ALPHA_TEST / L_test)
        # Propagate pred BER = (1 - eta_eff * m_hard) / 2 over cal_est CIs (use exact eta_eff_theory & also empirical eta_ci)
        mh_g_lo, mh_g_hi = cal_stats["guided"]["m_hard_ci"]
        pred_g_ber = 0.5 * (1.0 - eta_eff_theory * cal_stats["guided"]["m_hard"])
        # Exact interval for 0.5*(1 - eta * mh) over eta in eta_ci, mh in [mh_lo, mh_hi]
        prod_corners_g = [e * m for e in eta_ci for m in (mh_g_lo, mh_g_hi)]
        pred_g_ber_ci = (0.5 * (1.0 - max(prod_corners_g)), 0.5 * (1.0 - min(prod_corners_g)))
        diff_g_ber_ci = propagate_diff_interval(obs_g_ber_ci, pred_g_ber_ci)
        v_g_ber_tost = tost_verdict(diff_g_ber_ci[0], diff_g_ber_ci[1], delta_ber)

        obs_b_ber = float(np.mean(r_best["err_1bit"]))
        obs_b_ber_ci = clopper_pearson_ci(int(np.sum(r_best["err_1bit"])), n_test, ALPHA_TEST / L_test)
        mh_b_lo, mh_b_hi = cal_stats[best_tag]["m_hard_ci"]
        pred_b_ber = 0.5 * (1.0 - eta_eff_theory * cal_stats[best_tag]["m_hard"])
        prod_corners_b = [e * m for e in eta_ci for m in (mh_b_lo, mh_b_hi)]
        pred_b_ber_ci = (0.5 * (1.0 - max(prod_corners_b)), 0.5 * (1.0 - min(prod_corners_b)))
        diff_b_ber_ci = propagate_diff_interval(obs_b_ber_ci, pred_b_ber_ci)
        v_b_ber_tost = tost_verdict(diff_b_ber_ci[0], diff_b_ber_ci[1], delta_ber)

        # Normalized MSE gain (/4) TOST: 1-bit & analog for Guided
        mg1_m, mg1_lo, mg1_hi, _ = empirical_bernstein_ci(r_guided["mse_gain_1bit_norm"], 1.0, ALPHA_TEST, L_test)
        ms_g_lo, ms_g_hi = cal_stats["guided"]["m_soft_ci"]
        pred_mg1 = 0.25 * (eta_eff_theory ** 2) * cal_stats["guided"]["m_soft"]
        p_mg1_corners = [0.25 * (e ** 2) * m for e in eta_ci for m in (ms_g_lo, ms_g_hi)]
        diff_mg1_ci = propagate_diff_interval((mg1_lo, mg1_hi), (min(p_mg1_corners), max(p_mg1_corners)))
        v_mg1_tost = tost_verdict(diff_mg1_ci[0], diff_mg1_ci[1], delta_mse_norm)

        mga_m, mga_lo, mga_hi, _ = empirical_bernstein_ci(r_guided["mse_gain_an_norm"], 1.0, ALPHA_TEST, L_test)
        pred_mga = 0.25 * (cp_theory ** 2) * F_val * cal_stats["guided"]["m_soft"]
        p_mga_corners = [0.25 * (cp_theory ** 2) * fv * m for fv in (F_lo, F_hi) for m in (ms_g_lo, ms_g_hi)]
        diff_mga_ci = propagate_diff_interval((mga_lo, mga_hi), (min(p_mga_corners), max(p_mga_corners)))
        v_mga_tost = tost_verdict(diff_mga_ci[0], diff_mga_ci[1], delta_mse_norm)

        # Analog vs 1-bit paired check: BER must be identical (0.0 diff!), MSE strictly better when h != 0
        an_vs_1b_ber_est, an_vs_1b_ber_lo, an_vs_1b_ber_hi = paired_binary_diff_ci(
            r_guided["err_1bit"], r_guided["err_an"], ALPHA_TEST / L_test
        )
        an_vs_1b_mse_diff = r_guided["mse_gain_an_norm"] - r_guided["mse_gain_1bit_norm"]
        an_mse_m, an_mse_lo, an_mse_hi, _ = empirical_bernstein_ci(an_vs_1b_mse_diff, 1.0, ALPHA_TEST, L_test)

        # 2. Guided BER advantage over BOTH fixed ports (Port 0 and Port 1)
        adv0_est, adv0_lo, adv0_hi = paired_binary_diff_ci(r_p0["err_1bit"], r_guided["err_1bit"], ALPHA_TEST / L_test)
        adv1_est, adv1_lo, adv1_hi = paired_binary_diff_ci(r_p1["err_1bit"], r_guided["err_1bit"], ALPHA_TEST / L_test)
        min_adv_lo = min(adv0_lo, adv1_lo)
        min_adv_hi = min(adv0_hi, adv1_hi)
        v_sep_005 = directional_verdict(min_adv_lo, min_adv_hi, 0.005)

        # Blind port asymmetry (explicitly diagnostic for plain_b8_s17!)
        p0_vs_p1_est, p0_vs_p1_lo, p0_vs_p1_hi = paired_binary_diff_ci(r_p0["err_1bit"], r_p1["err_1bit"], ALPHA_TEST / L_test)

        # 3. Full 4-ary symbol zero-gap TOST (Guided vs Best-Blind: Top-1 SER, NLL, Brier)
        sym_ser_est, sym_ser_lo, sym_ser_hi = paired_binary_diff_ci(r_guided["sym_err"], r_best["sym_err"], ALPHA_TEST / L_test)
        v_sym_ser_zero = tost_verdict(sym_ser_lo, sym_ser_hi, delta_ber)

        sym_nll_diff = r_guided["sym_nll"] - r_best["sym_nll"]
        # Bound range conservatively by max observed/theoretical log(1/p_min)
        nll_range = float(max(2.0, np.max(np.abs(sym_nll_diff)) * 2.0))
        snll_m, snll_lo, snll_hi, _ = empirical_bernstein_ci(sym_nll_diff, nll_range, ALPHA_TEST, L_test)
        v_sym_nll_zero = tost_verdict(snll_lo, snll_hi, 0.02)

        sym_brier_diff = r_guided["sym_brier"] - r_best["sym_brier"]
        sb_m, sb_lo, sb_hi, _ = empirical_bernstein_ci(sym_brier_diff, 4.0, ALPHA_TEST, L_test)
        v_sym_brier_zero = tost_verdict(sb_lo, sb_hi, 0.015)

        # 4. Positive scale invariance test (kappa in {0.5, 2.0}): MUST have 0 flips!
        scale_flips = {}
        for kappa in (0.5, 2.0):
            rk = route_guided(kappa * h1_te, kappa * h2_te, test["tie_port"])
            hk = np.where(rk == 0, kappa * h1_te, kappa * h2_te)
            vk = np.where(rk == 0, test["v_port0"], test["v_port1"])
            dk = sign_with_tie(eta_eff_theory * vk * hk, test["tie_sign"])
            d0 = sign_with_tie(eta_eff_theory * np.where(g_port_te == 0, test["v_port0"], test["v_port1"]) * np.where(g_port_te == 0, h1_te, h2_te), test["tie_sign"])
            scale_flips[f"kappa_{kappa}"] = {
                "route_flips": int(np.sum(rk != g_port_te)),
                "hard_decision_flips": int(np.sum(dk != d0)),
            }
        scale_ok = all(v["route_flips"] == 0 and v["hard_decision_flips"] == 0 for v in scale_flips.values())

        # Optional coarse-binned Bayes table check for full_iq (Blueprint E3 item 2)
        coarse_diag = None
        if enc_name == "full_iq":
            bins_cal = coarse_bin_id(h1_cal, h2_cal)
            bins_te = coarse_bin_id(h1_te, h2_te)
            bin_h1 = np.zeros(17, dtype=np.float64)
            bin_h2 = np.zeros(17, dtype=np.float64)
            for b in range(17):
                mask = (bins_cal == b)
                if np.any(mask):
                    bin_h1[b] = float(np.mean(RE4[cal_est["x_old"][mask]]))
                    bin_h2[b] = float(np.mean(IM4[cal_est["x_old"][mask]]))
            ch1_te, ch2_te = bin_h1[bins_te], bin_h2[bins_te]
            c_port = route_guided(ch1_te, ch2_te, test["tie_port"])
            c_h = np.where(c_port == 0, ch1_te, ch2_te)
            c_v = np.where(c_port == 0, test["v_port0"], test["v_port1"])
            c_err = (sign_with_tie(eta_eff_theory * c_v * c_h, test["tie_sign"]) != bit_te).astype(np.int64)
            coarse_diag = {
                "num_bins": 17,
                "coarse_guided_ber": float(np.mean(c_err)),
                "pred_coarse_guided_ber": 0.5 * (1.0 - eta_eff_theory * float(np.mean(np.maximum(np.abs(ch1_te), np.abs(ch2_te))))),
            }

        # Record core per-encoder verdicts
        enc_verdicts[f"E3_{cond_name}_{enc_name}_guided_ber_tost"] = v_g_ber_tost
        enc_verdicts[f"E3_{cond_name}_{enc_name}_blind_ber_tost"] = v_b_ber_tost
        enc_verdicts[f"E3_{cond_name}_{enc_name}_guided_mse1b_tost"] = v_mg1_tost
        enc_verdicts[f"E3_{cond_name}_{enc_name}_guided_msean_tost"] = v_mga_tost
        enc_verdicts[f"E3_{cond_name}_{enc_name}_sym_ser_zero"] = v_sym_ser_zero
        enc_verdicts[f"E3_{cond_name}_{enc_name}_sym_nll_zero"] = v_sym_nll_zero
        enc_verdicts[f"E3_{cond_name}_{enc_name}_sym_brier_zero"] = v_sym_brier_zero
        enc_verdicts[f"E3_{cond_name}_{enc_name}_scale_invariance"] = "PASS" if scale_ok else "FAIL"

        enc_results[enc_name] = {
            "best_blind_port_fit": best_blind_port_ber,
            "ber_guided": obs_g_ber,
            "ber_guided_ci": list(obs_g_ber_ci),
            "ber_guided_pred": pred_g_ber,
            "ber_guided_diff_ci": list(diff_g_ber_ci),
            "ber_port0": float(np.mean(r_p0["err_1bit"])),
            "ber_port1": float(np.mean(r_p1["err_1bit"])),
            "ber_uniform_blind": float(np.mean(r_unif["err_1bit"])),
            "ber_best_blind": obs_b_ber,
            "ber_best_blind_pred": pred_b_ber,
            "ber_best_blind_diff_ci": list(diff_b_ber_ci),
            "guided_ber_adv_vs_port0": {"est": adv0_est, "ci": [adv0_lo, adv0_hi]},
            "guided_ber_adv_vs_port1": {"est": adv1_est, "ci": [adv1_lo, adv1_hi]},
            "verdict_separation_gt_005": v_sep_005,
            "blind_port0_minus_port1_ber": {"est": p0_vs_p1_est, "ci": [p0_vs_p1_lo, p0_vs_p1_hi]},
            "mse_gain_1bit_norm": {"emp": mg1_m, "pred": pred_mg1, "diff_ci": list(diff_mg1_ci)},
            "mse_gain_analog_norm": {"emp": mga_m, "pred": pred_mga, "diff_ci": list(diff_mga_ci)},
            "analog_minus_1bit_mse_gain": {"est": an_mse_m, "ci": [an_mse_lo, an_mse_hi]},
            "analog_vs_1bit_ber_diff": {"est": an_vs_1b_ber_est, "ci": [an_vs_1b_ber_lo, an_vs_1b_ber_hi]},
            "full_symbol_guided_acc": 1.0 - float(np.mean(r_guided["sym_err"])),
            "full_symbol_best_blind_acc": 1.0 - float(np.mean(r_best["sym_err"])),
            "full_symbol_ser_diff": {"est": sym_ser_est, "ci": [sym_ser_lo, sym_ser_hi], "verdict": v_sym_ser_zero},
            "full_symbol_nll_diff": {"est": snll_m, "ci": [snll_lo, snll_hi], "verdict": v_sym_nll_zero},
            "full_symbol_brier_diff": {"est": sb_m, "ci": [sb_lo, sb_hi], "verdict": v_sym_brier_zero},
            "scale_invariance": scale_flips,
            "coarse_binned_diag": coarse_diag,
            "verdicts": {
                "guided_ber_tost": v_g_ber_tost,
                "blind_ber_tost": v_b_ber_tost,
                "guided_mse1b_tost": v_mg1_tost,
                "guided_msean_tost": v_mga_tost,
                "sym_ser_zero": v_sym_ser_zero,
                "sym_nll_zero": v_sym_nll_zero,
                "sym_brier_zero": v_sym_brier_zero,
                "scale_invariance": "PASS" if scale_ok else "FAIL",
            },
        }

    # Physical group separation gate: at least one of (hand_b4, hand_b8, equivariant_b8_s17) passes > +0.005 BER
    phys_sep_verdicts = [enc_results[e]["verdict_separation_gt_005"] for e in PHYSICAL_GROUP]
    if any(v == "PASS" for v in phys_sep_verdicts):
        phys_group_sep = "PASS"
    elif all(v == "FAIL" for v in phys_sep_verdicts):
        phys_group_sep = "FAIL"
    else:
        phys_group_sep = "INCONCLUSIVE"
    enc_verdicts[f"E3_{cond_name}_physical_group_separation"] = phys_group_sep

    return {
        "condition": cond_name,
        "snr_db": cond_cfg["snr_db"],
        "drift_type": cond_cfg["drift_type"],
        "cp_theory": cp_theory,
        "eta_clean": eta_clean,
        "eta_eff_theory": eta_eff_theory,
        "F_certified": {"val": F_val, "lo": F_lo, "hi": F_hi},
        "channel_calibration_est": {
            "diag0": [d0_m, d0_lo, d0_hi],
            "diag1": [d1_m, d1_lo, d1_hi],
            "off01": [o01_m, o01_lo, o01_hi],
            "off10": [o10_m, o10_lo, o10_hi],
        },
        "channel_test_audit": {
            "diag0": [td0_m, td0_lo, td0_hi],
            "diag1": [td1_m, td1_lo, td1_hi],
            "off01": [to01_m, to01_lo, to01_hi],
            "off10": [to10_m, to10_lo, to10_hi],
            "verdicts": channel_verdicts,
        },
        "physical_group_separation_verdict": phys_group_sep,
        "encoders": enc_results,
        "verdicts": {**channel_verdicts, **enc_verdicts},
    }


def run_cross_snr_and_cfo_diagnostics(models: Dict[str, object], n_diag: int, tau: float, seed: int) -> dict:
    """Two exploratory diagnostics explicitly requested by Blueprint Section IV E3 item 5:
    (a) Cross-SNR route-flip / angle-shift audit between C5_snr_0db and C5_snr_6db using frozen 2 dB tables;
    (b) CFO probe-axis angle-mismatch check at delta_theta in {0, +-pi/8, +-pi/4, +-3pi/8}.
    """
    rng = np.random.default_rng(seed)
    # (a) Cross-SNR paired noise coupling: same underlying normalized noise direction scaled to 0 dB vs 6 dB
    x_old = rng.integers(0, 4, size=n_diag, dtype=np.int64)
    z_unit = rng.normal(0.0, 1.0, (n_diag, N_SAMPLES)) + 1j * rng.normal(0.0, 1.0, (n_diag, N_SAMPLES))
    sig = ROOTS[x_old] / math.sqrt(float(N_SAMPLES))
    y1_0db = sig[:, None] + math.sqrt(1.0 / (2.0 * 1.0)) * z_unit
    y1_6db = sig[:, None] + math.sqrt(1.0 / (2.0 * (10.0 ** 0.6))) * z_unit

    cross_snr = {}
    for enc_name in ("hand_b4", "hand_b8", "equivariant_b8_s17", "plain_b8_s17"):
        a0 = encoder_posterior_a1(enc_name, models, y1_0db, y1_0db, 0.0)
        a6 = encoder_posterior_a1(enc_name, models, y1_6db, y1_6db, 6.0)
        h0 = np.column_stack((a0 @ RE4, a0 @ IM4))
        h6 = np.column_stack((a6 @ RE4, a6 @ IM4))
        r0 = (np.abs(h0[:, 1]) > np.abs(h0[:, 0])).astype(np.int64)
        r6 = (np.abs(h6[:, 1]) > np.abs(h6[:, 0])).astype(np.int64)
        ang0 = np.arctan2(h0[:, 1], h0[:, 0])
        ang6 = np.arctan2(h6[:, 1], h6[:, 0])
        ang_diff = np.abs(np.arctan2(np.sin(ang6 - ang0), np.cos(ang6 - ang0)))
        cross_snr[enc_name] = {
            "route_flip_rate_0db_vs_6db": float(np.mean(r0 != r6)),
            "mean_abs_angle_diff_rad": float(np.mean(ang_diff)),
            "median_abs_angle_diff_rad": float(np.median(ang_diff)),
        }

    # (b) CFO probe-axis angle-mismatch formula check at delta_theta in {0, +-pi/8, +-pi/4, +-3pi/8}
    # Probe axes: d_0(theta) = (cos theta, sin theta), d_1(theta) = (cos(theta - pi/2), sin(theta - pi/2))
    # where theta = pi/4 + delta_theta. Exact formula: effective coefficients (alpha*h1 + beta*h2, -beta*h1 + alpha*h2)
    cfo_blocks = sample_blocks(n_diag, CONDITIONS["C1_coherent_2db"], tau, seed + 55)
    w_vec = np.column_stack((RE4[cfo_blocks["w0"]], IM4[cfo_blocks["w0"]]))
    bit_te = cfo_blocks["bit_true"]
    z_fb = cfo_blocks["z_fb"]
    angles = [0.0, math.pi / 8.0, -math.pi / 8.0, math.pi / 4.0, -math.pi / 4.0, 3.0 * math.pi / 8.0, -3.0 * math.pi / 8.0]

    cfo_check = {}
    for enc_name in ("hand_b4", "equivariant_b8_s17"):
        a1 = encoder_posterior_a1(enc_name, models, cfo_blocks["y1"], cfo_blocks["y2"], 2.0)
        h1, h2 = a1 @ RE4, a1 @ IM4
        # Route fixed by nominal cache (argmax |h_j|)
        g_port = (np.abs(h2) > np.abs(h1)).astype(np.int64)
        rows = []
        for dth in angles:
            th = math.pi / 4.0 + dth
            gc = 2.0 * float(ndtr(2.0 * math.cos(th) / tau)) - 1.0
            gs = 2.0 * float(ndtr(2.0 * math.sin(th) / tau)) - 1.0
            alpha = 0.5 * (gc + gs)
            beta = 0.5 * (gc - gs)

            # Port 0 axis: (cos th, sin th); Port 1 axis: (sin th, -cos th) [matches d_+=(1,1)/sqrt2, d_-=(1,-1)/sqrt2 at dth=0!]
            d0_axis = np.array([math.cos(th), math.sin(th)])
            d1_axis = np.array([math.sin(th), -math.cos(th)])
            y0 = 2.0 - 2.0 * (w_vec @ d0_axis) + tau * z_fb
            y1 = 2.0 - 2.0 * (w_vec @ d1_axis) + tau * z_fb
            v0 = np.where(2.0 - y0 >= 0.0, 1.0, -1.0)
            v1 = np.where(2.0 - y1 >= 0.0, 1.0, -1.0)

            # Empirical correlation E[bit_true * V_j] for fixed port 0 & port 1 vs exact (alpha*h1 + beta*h2, -beta*h1 + alpha*h2)
            # Use true X_old components for exact conditional check!
            c0_pred = alpha * h1 + beta * h2
            c1_pred = -beta * h1 + alpha * h2
            # Guided BER using nominal sign(h_sel) * V_sel vs exact oracle sign(c_sel) * V_sel
            h_sel = np.where(g_port == 0, h1, h2)
            v_sel = np.where(g_port == 0, v0, v1)
            c_sel = np.where(g_port == 0, c0_pred, c1_pred)
            ber_nom = float(np.mean(np.where(v_sel * h_sel >= 0.0, 1.0, -1.0) != bit_te))
            ber_pred_nom = 0.5 * (1.0 - float(np.mean(np.sign(h_sel) * c_sel)))
            ber_opt_sign = 0.5 * (1.0 - float(np.mean(np.abs(c_sel))))
            rows.append({
                "delta_theta_rad": round(dth, 6),
                "delta_theta_pi_eighths": round(dth / (math.pi / 8.0), 3),
                "alpha": alpha,
                "beta": beta,
                "emp_nominal_guided_ber": ber_nom,
                "pred_nominal_guided_ber": ber_pred_nom,
                "abs_err": abs(ber_nom - ber_pred_nom),
                "pred_opt_sign_ber": ber_opt_sign,
            })
        cfo_check[enc_name] = rows

    return {"cross_snr_audit": cross_snr, "cfo_angle_formula_check": cfo_check}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path("results/phase1_e3_stage3.json"))
    ap.add_argument("--smoke", action="store_true", help="Fast smoke test with reduced N (not for formal pass)")
    args = ap.parse_args()

    n_cal_fit = 2048 if args.smoke else 32768
    n_cal_est = 2048 if args.smoke else 32768
    n_test = 4096 if args.smoke else 65536
    n_diag = 4096 if args.smoke else 65536
    tau = 2.0

    # Pre-declared Bonferroni interval counts across 4 conditions x (4 channel + 6 encoders x ~10 intervals)
    L_cal = 4 * (4 + 6 * 6)
    L_test = 4 * (4 + 6 * 10)

    t0 = time.perf_counter()
    models, hashes = load_stage3_encoders()

    cond_results = {}
    all_verdicts = {}
    for idx, cname in enumerate(CONDITIONS.keys()):
        res = evaluate_condition(
            cname,
            models,
            n_cal_fit=n_cal_fit,
            n_cal_est=n_cal_est,
            n_test=n_test,
            tau=tau,
            base_seed=20260800 + idx * 100,
            L_cal=L_cal,
            L_test=L_test,
        )
        cond_results[cname] = res
        all_verdicts.update(res["verdicts"])

    diag = run_cross_snr_and_cfo_diagnostics(models, n_diag=n_diag, tau=tau, seed=20260999)

    overall = (
        "FAIL"
        if any(v == "FAIL" for v in all_verdicts.values())
        else ("PASS" if all(v == "PASS" for v in all_verdicts.values()) else "INCONCLUSIVE")
    )

    payload = {
        "mode": "smoke" if args.smoke else "formal_preregistered",
        "protocol_tag": "frozen-real-cache / controlled-feedback",
        "tau": tau,
        "N_cal_fit": n_cal_fit,
        "N_cal_est": n_cal_est,
        "N_test": n_test,
        "alpha_cal": ALPHA_CAL,
        "alpha_test": ALPHA_TEST,
        "L_cal_bonferroni": L_cal,
        "L_test_bonferroni": L_test,
        "frozen_encoder_sha256": hashes,
        "elapsed_seconds": round(time.perf_counter() - t0, 3),
        "overall_verdict": overall,
        "verdict_counts": {
            k: sum(1 for v in all_verdicts.values() if v == k)
            for k in ("PASS", "FAIL", "INCONCLUSIVE")
        },
        "conditions": cond_results,
        "exploratory_diagnostics": diag,
    }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"DONE mode={payload['mode']} overall={overall} counts={payload['verdict_counts']} elapsed={payload['elapsed_seconds']}s")


if __name__ == "__main__":
    main()
