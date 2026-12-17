#!/usr/bin/env python3
"""
Deterministic CPU verification suite for:
  - Theorem 1: Exact Accuracy-vs-NLL Reversal Law & Accuracy-Preserving Minimax Calibration
  - Theorem 2: Counterfactual Waveform-Swap Attribution & Strictly Proper Scoring
  - Theorem 3: Hierarchical Session-Packet Variance Law, Type-I Explosion & Cost-Optimal Sizing

Dependencies: Python 3.10+ standard library + NumPy only.
Usage:
  python verify.py          # Run full suite and write results.json
  python verify.py --check  # Re-run full suite and verify exact agreement with results.json
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path
from typing import Any

import numpy as np


# ---------------------------------------------------------------------------
# Pure-Python + NumPy Mathematical Helpers (zero SciPy dependency)
# ---------------------------------------------------------------------------

def sigmoid(z: np.ndarray) -> np.ndarray:
    """Numerically stable logistic sigmoid."""
    z = np.asarray(z, dtype=np.float64)
    out = np.empty_like(z, dtype=np.float64)
    pos = z >= 0.0
    out[pos] = 1.0 / (1.0 + np.exp(-z[pos]))
    ez = np.exp(z[~pos])
    out[~pos] = ez / (1.0 + ez)
    return out


def logistic_nll(z: np.ndarray, y: np.ndarray) -> np.ndarray:
    """Exact per-sample binary logistic NLL log(1 + exp(-y * z)) in nats."""
    return np.logaddexp(0.0, -(y * z))


def binary_entropy(eps: float) -> float:
    """Binary Shannon entropy H_2(eps) in nats."""
    if eps <= 0.0 or eps >= 1.0:
        return 0.0
    return -(eps * math.log(eps) + (1.0 - eps) * math.log(1.0 - eps))


def mix_floor_prob(z: np.ndarray, tau: float, eta: float) -> np.ndarray:
    """Two-parameter strictly sign-preserving map p_tilde(z) = (1 - eta) * sigmoid(tau * z) + eta / 2."""
    return (1.0 - eta) * sigmoid(tau * z) + 0.5 * eta


def mix_floor_nll(z: np.ndarray, y: np.ndarray, tau: float, eta: float) -> np.ndarray:
    """Per-sample NLL under mixture-floor map for labels y in {-1, +1}."""
    s = sigmoid(y * tau * z)
    q = (1.0 - eta) * s + 0.5 * eta
    return -np.log(q)


def fit_eta_convex(z_dev: np.ndarray, y_dev: np.ndarray, tau: float) -> tuple[float, float, float, float]:
    """
    Exact convex Newton-Raphson solver for unique minimizer eta*(tau) in [0, 1 - 1e-9]
    of dev-fold NLL L_tau(eta) = -mean(log((1 - eta) * s_i + eta / 2)).
    Returns (eta_opt, nll_opt, d1_at_0, d2_min_observed).
    """
    s = sigmoid(y_dev * tau * z_dev)
    diff = s - 0.5
    # Closed-form endpoint derivatives (Theorem 1b-2 eq. 1.11)
    d1_0 = float(np.mean(diff / s))
    d1_1 = float(np.mean(2.0 * diff))
    if d1_0 >= 0.0:
        eta_opt = 0.0
        q = s
        d2 = float(np.mean((diff / q) ** 2))
        return eta_opt, float(-np.mean(np.log(q))), d1_0, d2
    if d1_1 <= 0.0:
        eta_opt = 1.0 - 1e-6
        q = (1.0 - eta_opt) * s + 0.5 * eta_opt
        d2 = float(np.mean((diff / q) ** 2))
        return eta_opt, float(-np.mean(np.log(q))), d1_0, d2

    # Bracketed safeguarded Newton on strictly convex [0, 1]
    lo, hi = 0.0, 1.0
    eta = 0.1
    d2_min = float("inf")
    for _ in range(60):
        q = (1.0 - eta) * s + 0.5 * eta
        g = float(np.mean(diff / q))
        h = float(np.mean((diff / q) ** 2))
        d2_min = min(d2_min, h)
        if abs(g) < 1e-13:
            break
        if g < 0.0:
            lo = eta
        else:
            hi = eta
        cand = eta - g / h
        if lo < cand < hi:
            eta = cand
        else:
            eta = 0.5 * (lo + hi)
    q = (1.0 - eta) * s + 0.5 * eta
    return float(eta), float(-np.mean(np.log(q))), d1_0, float(d2_min)


def fit_mix_floor_dev(z_dev: np.ndarray, y_dev: np.ndarray) -> dict[str, float]:
    """
    Jointly fit (tau, eta) strictly on dev fold via coarse-to-fine 1D search over tau > 0
    with exact convex inner optimization over eta*(tau).
    """
    best = {"tau": 1.0, "eta": 0.0, "dev_nll": float("inf"), "d1_at_0": 0.0, "d2_min": 0.0}
    taus = np.geomspace(0.05, 5.0, 120)
    for tau in taus:
        eta, loss, d1_0, d2_min = fit_eta_convex(z_dev, y_dev, float(tau))
        if loss < best["dev_nll"]:
            best = {"tau": float(tau), "eta": eta, "dev_nll": loss, "d1_at_0": d1_0, "d2_min": d2_min}

    # Local golden-section refinement around best tau
    lo = max(1e-3, best["tau"] / 1.35)
    hi = best["tau"] * 1.35
    phi = 0.5 * (math.sqrt(5.0) - 1.0)
    c = hi - phi * (hi - lo)
    d = lo + phi * (hi - lo)
    fc = fit_eta_convex(z_dev, y_dev, c)[1]
    fd = fit_eta_convex(z_dev, y_dev, d)[1]
    for _ in range(35):
        if fc < fd:
            hi, d, fd = d, c, fc
            c = hi - phi * (hi - lo)
            fc = fit_eta_convex(z_dev, y_dev, c)[1]
        else:
            lo, c, fc = c, d, fd
            d = lo + phi * (hi - lo)
            fd = fit_eta_convex(z_dev, y_dev, d)[1]
    tau_opt = 0.5 * (lo + hi)
    eta_opt, loss_opt, d1_0, d2_min = fit_eta_convex(z_dev, y_dev, tau_opt)
    return {
        "tau": float(tau_opt),
        "eta": float(eta_opt),
        "dev_nll": float(loss_opt),
        "d1_at_0": float(d1_0),
        "d2_min": float(d2_min),
    }


def fit_pure_temp_dev(z_dev: np.ndarray, y_dev: np.ndarray) -> tuple[float, float]:
    """Fit pure temperature scaling (eta = 0) on dev fold via golden-section search."""
    def obj(tau: float) -> float:
        return float(np.mean(logistic_nll(tau * z_dev, y_dev)))

    taus = np.geomspace(0.02, 5.0, 120)
    vals = [obj(float(t)) for t in taus]
    idx = int(np.argmin(vals))
    lo = float(taus[max(0, idx - 1)])
    hi = float(taus[min(len(taus) - 1, idx + 1)])
    phi = 0.5 * (math.sqrt(5.0) - 1.0)
    c = hi - phi * (hi - lo)
    d = lo + phi * (hi - lo)
    fc, fd = obj(c), obj(d)
    for _ in range(40):
        if fc < fd:
            hi, d, fd = d, c, fc
            c = hi - phi * (hi - lo)
            fc = obj(c)
        else:
            lo, c, fc = c, d, fd
            d = lo + phi * (hi - lo)
            fd = obj(d)
    tau_opt = 0.5 * (lo + hi)
    return float(tau_opt), obj(tau_opt)


def _betacf(a: float, b: float, x: float) -> float:
    """Lentz continued fraction for regularized incomplete beta I_x(a, b)."""
    qab = a + b
    qap = a + 1.0
    qam = a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < 1e-30:
        d = 1e-30
    d = 1.0 / d
    h = d
    for m in range(1, 200):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        if abs(d) < 1e-30:
            d = 1e-30
        c = 1.0 + aa / c
        if abs(c) < 1e-30:
            c = 1e-30
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        if abs(d) < 1e-30:
            d = 1e-30
        c = 1.0 + aa / c
        if abs(c) < 1e-30:
            c = 1e-30
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-14:
            break
    return h


def betainc_reg(a: float, b: float, x: float) -> float:
    """Regularized incomplete beta function I_x(a, b)."""
    if x <= 0.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    bt = math.exp(
        math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
        + a * math.log(x) + b * math.log(1.0 - x)
    )
    if x < (a + 1.0) / (a + b + 2.0):
        return bt * _betacf(a, b, x) / a
    return 1.0 - bt * _betacf(b, a, 1.0 - x) / b


def student_t_cdf(t: float, df: int) -> float:
    """Exact Student-t CDF for integer degrees of freedom df >= 1."""
    x = df / (df + t * t)
    ib = betainc_reg(0.5 * df, 0.5, x)
    if t >= 0.0:
        return 1.0 - 0.5 * ib
    return 0.5 * ib


def student_t_ppf(p: float, df: int) -> float:
    """Exact inverse Student-t CDF via bisection (p in (0.5, 1))."""
    lo, hi = 0.0, 1.0
    while student_t_cdf(hi, df) < p:
        hi *= 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if student_t_cdf(mid, df) < p:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ---------------------------------------------------------------------------
# Theorem 1 Verification: Accuracy-vs-NLL Reversal & Calibration Recovery
# ---------------------------------------------------------------------------

def _generate_stage8b1_fold(
    seed: int,
    n_in: int,
    n_ood: int,
    alpha_clear_in: float,
    alpha_clear_ood: float,
    mu_clear: float,
    sig_clear: float,
    sig_ambig: float,
    p_semantic_flip: float,
    flip_mag: float,
    mu_a3_in: float = 1.045,
) -> dict[str, np.ndarray]:
    """
    Generate a physically grounded two-regime Stage 8B-1 panel (in-schema + out-of-schema).
    Uses independent deterministic RNG streams for host logits and A3 baseline logits.
    - Baseline A3: calibrated Bayes linear discriminant on in-schema; abstains (z=0, p=0.5) on OOD.
    - Host: heterogeneous SNR/compositional-weight mixture across both regimes:
        * Clear packets: strong margin |z| ~ N(mu_clear, sig_clear^2), except a small fraction
          p_semantic_flip of high-confidence semantic sign-inversion slips (|z| = flip_mag).
        * Ambiguous packets: near-boundary signal with non-vanishing readout dispersion sig_ambig.
    """
    rng_host = np.random.default_rng(seed)
    rng_a3 = np.random.default_rng(seed + 100000)

    n_tot = n_in + n_ood
    y = rng_host.choice(np.array([-1.0, 1.0]), size=n_tot)
    is_ood = np.zeros(n_tot, dtype=bool)
    is_ood[n_in:] = True

    # Host logits across heterogeneous clear vs. ambiguous mixture
    clear_mask = np.zeros(n_tot, dtype=bool)
    clear_mask[:n_in] = rng_host.random(n_in) < alpha_clear_in
    clear_mask[n_in:] = rng_host.random(n_ood) < alpha_clear_ood

    mag_clear = np.abs(mu_clear + sig_clear * rng_host.standard_normal(n_tot))
    sem_flip = clear_mask & (rng_host.random(n_tot) < p_semantic_flip)
    z_clear = np.where(sem_flip, -y * flip_mag, y * mag_clear)
    z_ambig = 0.01 * y + sig_ambig * rng_host.standard_normal(n_tot)
    z_raw = np.where(clear_mask, z_clear, z_ambig)

    # Baseline A3 logits (independent stream)
    z_a3 = np.zeros(n_tot, dtype=np.float64)
    z_a3[:n_in] = 2.0 * (mu_a3_in ** 2) * y[:n_in] + 2.0 * mu_a3_in * rng_a3.standard_normal(n_in)
    a3_ood_tiebreak = rng_a3.choice(np.array([-1.0, 1.0]), size=n_ood)

    return {
        "y": y,
        "is_ood": is_ood,
        "z_a3": z_a3,
        "a3_ood_tiebreak": a3_ood_tiebreak,
        "z_raw": z_raw,
    }


def verify_theorem1() -> dict[str, Any]:
    # --- Panel A: Stage 8B-1 Operating Point (Host Acc ~ 69.5%, OOD ~ 71.7%, Raw NLL ~ 0.577 > A3 ~ 0.516) ---
    dev_a = _generate_stage8b1_fold(
        202601, n_in=256, n_ood=256,
        alpha_clear_in=0.41, alpha_clear_ood=0.44,
        mu_clear=4.8, sig_clear=1.0, sig_ambig=0.45,
        p_semantic_flip=0.025, flip_mag=12.5,
        mu_a3_in=1.045,
    )
    test_a = _generate_stage8b1_fold(
        202602, n_in=640, n_ood=640,
        alpha_clear_in=0.41, alpha_clear_ood=0.44,
        mu_clear=4.8, sig_clear=1.0, sig_ambig=0.45,
        p_semantic_flip=0.025, flip_mag=12.5,
        mu_a3_in=1.045,
    )

    y = test_a["y"]
    is_ood = test_a["is_ood"]
    z_raw = test_a["z_raw"]
    z_a3 = test_a["z_a3"]

    # 1. Exact margin-loss identity check (Theorem 1a)
    nll_direct = logistic_nll(z_raw, y)
    nll_decomp = np.logaddexp(0.0, -np.abs(z_raw)) + np.where(y * z_raw < 0.0, np.abs(z_raw), 0.0)
    decomp_max_abs_err = float(np.max(np.abs(nll_direct - nll_decomp)))
    assert decomp_max_abs_err < 1e-14

    err_mask = (y * z_raw) < 0.0
    eps_raw = float(np.mean(err_mask))
    term_mag = float(np.mean(np.logaddexp(0.0, -np.abs(z_raw))))
    term_err_pen = float(eps_raw * np.mean(np.abs(z_raw[err_mask])))
    nll_raw_full = float(np.mean(nll_direct))
    assert abs((term_mag + term_err_pen) - nll_raw_full) < 1e-13

    # Baseline A3 metrics
    a3_pred = np.where(z_a3 >= 0.0, 1.0, -1.0)
    a3_pred[is_ood] = test_a["a3_ood_tiebreak"]
    acc_a3_all = float(np.mean(a3_pred == y))
    acc_a3_in = float(np.mean(a3_pred[~is_ood] == y[~is_ood]))
    acc_a3_ood = float(np.mean(a3_pred[is_ood] == y[is_ood]))
    nll_a3_all = float(np.mean(logistic_nll(z_a3, y)))
    nll_a3_in = float(np.mean(logistic_nll(z_a3[~is_ood], y[~is_ood])))
    nll_a3_ood = float(np.mean(logistic_nll(z_a3[is_ood], y[is_ood])))

    # Host raw metrics
    pred_raw = np.where(z_raw >= 0.0, 1.0, -1.0)
    acc_host_all = float(np.mean(pred_raw == y))
    acc_host_in = float(np.mean(pred_raw[~is_ood] == y[~is_ood]))
    acc_host_ood = float(np.mean(pred_raw[is_ood] == y[is_ood]))

    # Verify strict Accuracy-vs-NLL Reversal on Panel A
    assert acc_host_all > acc_a3_all, f"Expected Host Acc > A3 Acc, got {acc_host_all} vs {acc_a3_all}"
    assert acc_host_ood > acc_a3_ood + 0.15, "Expected Host OOD Acc >> A3 OOD Acc"
    assert nll_raw_full > nll_a3_all, f"Expected Reversal raw NLL > A3 NLL, got {nll_raw_full} vs {nll_a3_all}"

    # Fit accuracy-preserving calibration STRICTLY on independent dev fold (N_dev = 512)
    cal_fit = fit_mix_floor_dev(dev_a["z_raw"], dev_a["y"])
    tau_hat, eta_hat = cal_fit["tau"], cal_fit["eta"]

    # Verify closed-form L'_tau(0) = 0.5 * (1 - mean(exp(-y * tau * z))) identity on dev fold
    d1_0_closed = 0.5 * (1.0 - float(np.mean(np.exp(-dev_a["y"] * tau_hat * dev_a["z_raw"]))))
    d1_0_err = abs(cal_fit["d1_at_0"] - d1_0_closed)
    assert d1_0_err < 1e-12
    assert cal_fit["d2_min"] > 0.0
    assert eta_hat > 0.0, "Expected strictly positive mixture floor eta_hat > 0"

    # Evaluate calibrated host on held-out 1,280-packet test panel
    p_cal = mix_floor_prob(z_raw, tau_hat, eta_hat)
    pred_cal = np.where(p_cal >= 0.5, 1.0, -1.0)
    decision_flips_a = int(np.sum(pred_cal != pred_raw))
    acc_cal_all = float(np.mean(pred_cal == y))
    nll_cal_vec = mix_floor_nll(z_raw, y, tau_hat, eta_hat)
    nll_cal_full = float(np.mean(nll_cal_vec))
    max_nll_cal = float(np.max(nll_cal_vec))
    cap_bound = math.log(2.0 / eta_hat)

    assert decision_flips_a == 0
    assert acc_cal_all == acc_host_all
    assert nll_cal_full < 0.485, f"Expected calibrated NLL < 0.485, got {nll_cal_full}"
    assert nll_cal_full < nll_a3_all, f"Expected calibrated NLL < A3 NLL, got {nll_cal_full} vs {nll_a3_all}"
    assert max_nll_cal < cap_bound

    # Compare against pure temperature scaling (eta = 0) on Panel A
    tau_pure, _ = fit_pure_temp_dev(dev_a["z_raw"], dev_a["y"])
    nll_pure_full = float(np.mean(logistic_nll(tau_pure * z_raw, y)))
    assert nll_cal_full < nll_pure_full, "Expected mixture-floor to strictly beat pure temperature scaling"

    # --- Panel B: High-In-Domain Two-Regime Panel (~88.1% In-Domain, ~70.16% OOD) ---
    dev_b = _generate_stage8b1_fold(
        202603, n_in=256, n_ood=256,
        alpha_clear_in=0.80, alpha_clear_ood=0.44,
        mu_clear=4.8, sig_clear=1.0, sig_ambig=0.55,
        p_semantic_flip=0.045, flip_mag=12.5,
        mu_a3_in=1.045,
    )
    test_b = _generate_stage8b1_fold(
        202604, n_in=640, n_ood=640,
        alpha_clear_in=0.80, alpha_clear_ood=0.44,
        mu_clear=4.8, sig_clear=1.0, sig_ambig=0.55,
        p_semantic_flip=0.045, flip_mag=12.5,
        mu_a3_in=1.045,
    )
    yb = test_b["y"]
    ood_b = test_b["is_ood"]
    z_raw_b = test_b["z_raw"]
    pred_raw_b = np.where(z_raw_b >= 0.0, 1.0, -1.0)
    acc_b_all = float(np.mean(pred_raw_b == yb))
    acc_b_in = float(np.mean(pred_raw_b[~ood_b] == yb[~ood_b]))
    acc_b_ood = float(np.mean(pred_raw_b[ood_b] == yb[ood_b]))
    nll_b_raw = float(np.mean(logistic_nll(z_raw_b, yb)))
    assert nll_b_raw > nll_a3_all

    cal_b = fit_mix_floor_dev(dev_b["z_raw"], dev_b["y"])
    p_cal_b = mix_floor_prob(z_raw_b, cal_b["tau"], cal_b["eta"])
    pred_cal_b = np.where(p_cal_b >= 0.5, 1.0, -1.0)
    flips_b = int(np.sum(pred_cal_b != pred_raw_b))
    nll_b_cal = float(np.mean(mix_floor_nll(z_raw_b, yb, cal_b["tau"], cal_b["eta"])))
    assert flips_b == 0
    assert nll_b_cal < 0.45 < nll_a3_all

    # --- Panel C: Heavy-Tailed Outlier & Adversarial Minimax Verification (Theorem 1b-1) ---
    # Inject 2% extreme corrupted wrong logits (|Z| = 25) into test_a without changing dev_a
    z_corrupt = z_raw.copy()
    wrong_idx = np.where(y * z_raw < 0.0)[0]
    n_spikes = int(round(0.02 * len(z_raw)))
    spike_idx = wrong_idx[:n_spikes]
    z_corrupt[spike_idx] = np.sign(z_corrupt[spike_idx]) * 25.0

    nll_corrupt_raw = float(np.mean(logistic_nll(z_corrupt, y)))
    nll_corrupt_pure_temp = float(np.mean(logistic_nll(tau_pure * z_corrupt, y)))
    nll_corrupt_mix_vec = mix_floor_nll(z_corrupt, y, tau_hat, eta_hat)
    nll_corrupt_mix_floor = float(np.mean(nll_corrupt_mix_vec))
    assert nll_corrupt_mix_floor < nll_corrupt_pure_temp - 0.10
    assert nll_corrupt_mix_floor < nll_corrupt_raw - 0.40
    assert float(np.max(nll_corrupt_mix_vec)) < cap_bound

    # Adversarial worst-case conditional error placement at fixed eps = 0.30
    eps_adv = 0.30
    h2_eps = binary_entropy(eps_adv)
    c_star = math.log((1.0 - eps_adv) / eps_adv)
    # Two-point adversarial law: prob (1-eps) correct at z1=0.5, prob eps wrong at z2=20.0
    g_star_nll = (1.0 - eps_adv) * math.log1p(math.exp(-c_star)) + eps_adv * math.log1p(math.exp(c_star))
    temp_adv_nll = (1.0 - eps_adv) * math.log1p(math.exp(-0.5 * 0.5)) + eps_adv * math.log1p(math.exp(0.5 * 20.0))
    assert abs(g_star_nll - h2_eps) < 1e-14
    assert temp_adv_nll > 3.0 > h2_eps

    return {
        "panel_stage8b1": {
            "n_dev": 512,
            "n_test": 1280,
            "decomp_max_abs_err": decomp_max_abs_err,
            "nll_mag_term": round(term_mag, 6),
            "nll_error_penalty_term": round(term_err_pen, 6),
            "envelope_lower_2eps_ln2": round(2.0 * eps_raw * math.log(2.0), 6),
            "envelope_upper_H2_eps": round(binary_entropy(eps_raw), 6),
            "a3_acc_all": round(acc_a3_all, 6),
            "a3_acc_in": round(acc_a3_in, 6),
            "a3_acc_ood": round(acc_a3_ood, 6),
            "a3_nll_all": round(nll_a3_all, 6),
            "a3_nll_in": round(nll_a3_in, 6),
            "a3_nll_ood": round(nll_a3_ood, 6),
            "host_raw_acc_all": round(acc_host_all, 6),
            "host_raw_acc_in": round(acc_host_in, 6),
            "host_raw_acc_ood": round(acc_host_ood, 6),
            "host_raw_nll_all": round(nll_raw_full, 6),
            "dev_tau_hat": round(tau_hat, 6),
            "dev_eta_hat": round(eta_hat, 6),
            "dev_d1_at_0_closed_err": d1_0_err,
            "host_cal_acc_all": round(acc_cal_all, 6),
            "host_cal_decision_flips": decision_flips_a,
            "host_cal_nll_all": round(nll_cal_full, 6),
            "host_cal_max_sample_nll": round(max_nll_cal, 6),
            "host_cal_theoretical_cap": round(cap_bound, 6),
            "host_pure_temp_nll_all": round(nll_pure_full, 6),
            "reversal_verified": bool(acc_host_all > acc_a3_all and nll_raw_full > nll_a3_all),
            "recovery_beats_a3_both": bool(acc_cal_all > acc_a3_all and nll_cal_full < 0.485 and nll_cal_full < nll_a3_all),
        },
        "panel_high_indomain_two_regime": {
            "host_acc_all": round(acc_b_all, 6),
            "host_acc_in": round(acc_b_in, 6),
            "host_acc_ood": round(acc_b_ood, 6),
            "host_raw_nll_all": round(nll_b_raw, 6),
            "dev_tau_hat": round(cal_b["tau"], 6),
            "dev_eta_hat": round(cal_b["eta"], 6),
            "host_cal_decision_flips": flips_b,
            "host_cal_nll_all": round(nll_b_cal, 6),
            "recovery_beats_a3_both": bool(flips_b == 0 and nll_b_cal < 0.45 and nll_b_cal < nll_a3_all),
        },
        "heavy_tail_and_minimax_stress": {
            "corrupt_2pct_raw_nll": round(nll_corrupt_raw, 6),
            "corrupt_2pct_pure_temp_nll": round(nll_corrupt_pure_temp, 6),
            "corrupt_2pct_mix_floor_nll": round(nll_corrupt_mix_floor, 6),
            "minimax_eps": eps_adv,
            "minimax_H2_eps": round(h2_eps, 6),
            "minimax_g_star_nll": round(g_star_nll, 6),
            "adversarial_temp_nll": round(temp_adv_nll, 6),
        },
    }


# ---------------------------------------------------------------------------
# Theorem 2 Verification: Counterfactual Waveform-Swap Attribution
# ---------------------------------------------------------------------------

def js_divergence_binary(p: np.ndarray, q: np.ndarray) -> np.ndarray:
    """Binary Jensen-Shannon divergence in nats."""
    p = np.clip(p, 1e-12, 1.0 - 1e-12)
    q = np.clip(q, 1e-12, 1.0 - 1e-12)
    m = 0.5 * (p + q)
    kl_pm = p * np.log(p / m) + (1.0 - p) * np.log((1.0 - p) / (1.0 - m))
    kl_qm = q * np.log(q / m) + (1.0 - q) * np.log((1.0 - q) / (1.0 - m))
    return 0.5 * (kl_pm + kl_qm)


def compute_swap_attribution(
    rng: np.random.Generator,
    W: np.ndarray,
    q_idx: np.ndarray,
    model_fn,
    n_swaps: int = 16,
) -> dict[str, np.ndarray]:
    """
    Single-window independent swap intervention W^{(-j)} averaged over n_swaps
    independent permutations per window, computing squared-shift, TV, and JS sensitivities.
    """
    N, m = W.shape
    p_base = model_fn(q_idx, W)
    delta_sq = np.zeros((N, m), dtype=np.float64)
    delta_tv = np.zeros((N, m), dtype=np.float64)
    delta_js = np.zeros((N, m), dtype=np.float64)

    for j in range(m):
        for _ in range(n_swaps):
            perm = rng.permutation(N)
            W_swap = W.copy()
            W_swap[:, j] = W[perm, j]
            p_swap = model_fn(q_idx, W_swap)
            diff = np.abs(p_base - p_swap)
            delta_sq[:, j] += diff ** 2
            delta_tv[:, j] += diff
            delta_js[:, j] += js_divergence_binary(p_base, p_swap)

    delta_sq /= n_swaps
    delta_tv /= n_swaps
    delta_js /= n_swaps
    return {"sq": delta_sq, "tv": delta_tv, "js": delta_js}


def verify_theorem2() -> dict[str, Any]:
    rng = np.random.default_rng(20261202)
    N = 2000
    m = 8
    rho_sp = 0.98
    beta = 2.0

    # Fixed causal window j* = 2 and strongly correlated bystander j_corr = 5 (rho = 0.98)
    j_star = 2
    j_corr = 5
    q_idx = rng.integers(0, 4, size=N)  # 4 query template phrasings

    W = rng.standard_normal((N, m))
    W[:, j_corr] = rho_sp * W[:, j_star] + math.sqrt(1.0 - rho_sp ** 2) * rng.standard_normal(N)
    empirical_rho = float(np.corrcoef(W[:, j_star], W[:, j_corr])[0, 1])

    # True physical target Y generated strictly from W_{j*}
    p_true = sigmoid(beta * W[:, j_star])
    Y = (rng.random(N) < p_true).astype(np.float64)

    # Four evaluated models:
    # (1) Clean causal model routing strictly from W_{j*}
    def model_causal(q, X):
        return sigmoid(beta * X[:, j_star])

    # (2) Slightly leaky causal model (2% bystander weight leakage)
    def model_leaky(q, X):
        return sigmoid(beta * X[:, j_star] + 0.04 * X[:, j_corr])

    # (3) Spurious shortcut model secretly routing through correlated bystander W_{j_corr}
    def model_shortcut(q, X):
        return sigmoid(beta * X[:, j_corr])

    # (4) Template-only model depending solely on query text Q (zero waveform dependence)
    tpl_probs = np.array([0.35, 0.65, 0.42, 0.58])

    def model_template(q, X):
        return tpl_probs[q]

    # Observational natural accuracy comparison (causal vs shortcut nearly indistinguishable!)
    acc_causal = float(np.mean((model_causal(q_idx, W) >= 0.5) == (Y >= 0.5)))
    acc_shortcut = float(np.mean((model_shortcut(q_idx, W) >= 0.5) == (Y >= 0.5)))

    # Purely observational attribution on model_causal: squared Pearson correlation with p_causal
    p_c = model_causal(q_idx, W)
    obs_r2 = np.array([float(np.corrcoef(W[:, j], p_c)[0, 1] ** 2) for j in range(m)])
    obs_share = obs_r2 / float(np.sum(obs_r2))
    obs_causal_share = float(obs_share[j_star])
    obs_bystander_share = float(obs_share[j_corr])

    # Counterfactual single-window swap attribution
    sw_causal = compute_swap_attribution(rng, W, q_idx, model_causal, n_swaps=16)
    sw_leaky = compute_swap_attribution(rng, W, q_idx, model_leaky, n_swaps=16)
    sw_shortcut = compute_swap_attribution(rng, W, q_idx, model_shortcut, n_swaps=16)
    sw_template = compute_swap_attribution(rng, W, q_idx, model_template, n_swaps=16)

    def summarize_shares(delta_mat: np.ndarray) -> dict[str, float]:
        mean_vec = np.mean(delta_mat, axis=0)
        total = float(np.sum(mean_vec))
        if total == 0.0:
            return {"total_grounding": 0.0, "j_star_share": 0.0, "j_corr_share": 0.0, "other_max_share": 0.0}
        shares = mean_vec / total
        others = [float(shares[j]) for j in range(m) if j not in (j_star, j_corr)]
        return {
            "total_grounding": round(total, 6),
            "j_star_share": round(float(shares[j_star]), 6),
            "j_corr_share": round(float(shares[j_corr]), 6),
            "other_max_share": round(max(others), 6),
        }

    sum_causal_sq = summarize_shares(sw_causal["sq"])
    sum_causal_js = summarize_shares(sw_causal["js"])
    sum_leaky_sq = summarize_shares(sw_leaky["sq"])
    sum_shortcut_sq = summarize_shares(sw_shortcut["sq"])
    sum_template_sq = summarize_shares(sw_template["sq"])

    # Verify variance identity E[Delta_{j*}] = 2 * Var(g(Q, W_{j*})) (Theorem 2b eq. 2.10)
    exact_2var = float(2.0 * np.var(p_c))
    emp_delta_jstar = float(np.mean(sw_causal["sq"][:, j_star]))
    assert abs(emp_delta_jstar - exact_2var) < 0.01

    assert sum_causal_sq["j_star_share"] == 1.0
    assert sum_causal_sq["j_corr_share"] == 0.0
    assert sum_leaky_sq["j_star_share"] > 0.995
    assert sum_shortcut_sq["j_corr_share"] == 1.0 and sum_shortcut_sq["j_star_share"] == 0.0
    assert sum_template_sq["total_grounding"] == 0.0

    # Exact Pythagorean identity & strict propriety on finite swap ensemble (Theorem 2b-3)
    R_ens = 64
    w0 = W[0:1]
    q0 = q_idx[0:1]
    p0 = float(model_leaky(q0, w0)[0])
    # Build exact empirical ensemble of R_ens single-draw shift vectors for w0
    ens = np.zeros((R_ens, m), dtype=np.float64)
    for r in range(R_ens):
        for j in range(m):
            w_tmp = w0.copy()
            w_tmp[0, j] = W[r + 1, j]
            ens[r, j] = (p0 - float(model_leaky(q0, w_tmp)[0])) ** 2

    true_delta = np.mean(ens, axis=0)
    irred_var = float(np.mean(np.sum((ens - true_delta[None, :]) ** 2, axis=1)))

    # Test competing attribution claims
    q_uniform = np.full(m, float(np.sum(true_delta)) / m)
    q_obs_split = np.zeros(m)
    q_obs_split[j_star] = 0.5 * float(np.sum(true_delta))
    q_obs_split[j_corr] = 0.5 * float(np.sum(true_delta))
    q_wrong_window = np.zeros(m)
    q_wrong_window[j_corr] = float(np.sum(true_delta))

    pyth_max_err = 0.0
    claim_losses = {}
    for name, q_vec in [
        ("true_delta", true_delta),
        ("obs_50_50_split", q_obs_split),
        ("uniform", q_uniform),
        ("fabricated_bystander", q_wrong_window),
    ]:
        lhs = float(np.mean(np.sum((q_vec[None, :] - ens) ** 2, axis=1)))
        rhs = irred_var + float(np.sum((q_vec - true_delta) ** 2))
        pyth_max_err = max(pyth_max_err, abs(lhs - rhs))
        claim_losses[name] = round(lhs, 8)

    assert pyth_max_err < 1e-13
    assert claim_losses["true_delta"] < claim_losses["obs_50_50_split"]
    assert claim_losses["true_delta"] < claim_losses["uniform"]
    assert claim_losses["true_delta"] < claim_losses["fabricated_bystander"]

    return {
        "n_packets": N,
        "m_windows": m,
        "rho_sp_target": rho_sp,
        "rho_sp_empirical": round(empirical_rho, 6),
        "natural_acc_causal": round(acc_causal, 6),
        "natural_acc_shortcut": round(acc_shortcut, 6),
        "observational_r2_share": {
            "j_star_share": round(obs_causal_share, 6),
            "j_corr_share": round(obs_bystander_share, 6),
        },
        "swap_causal_sq": sum_causal_sq,
        "swap_causal_js": sum_causal_js,
        "swap_leaky_sq": sum_leaky_sq,
        "swap_shortcut_sq": sum_shortcut_sq,
        "swap_template_sq": sum_template_sq,
        "variance_identity_check": {
            "empirical_mean_delta_jstar": round(emp_delta_jstar, 6),
            "theoretical_2var_g": round(exact_2var, 6),
        },
        "strict_propriety_pythagorean": {
            "max_identity_abs_err": pyth_max_err,
            "irreducible_mc_variance": round(irred_var, 8),
            "expected_quad_loss_by_claim": claim_losses,
        },
    }


# ---------------------------------------------------------------------------
# Theorem 3 Verification: Hierarchical Variance, Type-I Explosion & (S*, n*)
# ---------------------------------------------------------------------------

def verify_theorem3() -> dict[str, Any]:
    rng = np.random.default_rng(20261203)

    sigma_sess = 0.05
    sigma_pkt = 0.15
    sigma_tot2 = sigma_sess ** 2 + sigma_pkt ** 2
    rho_icc = (sigma_sess ** 2) / sigma_tot2  # exact 0.10

    # --- (3a) Naive Pooled Packet Test Type-I Explosion vs Hierarchical Session t-Test ---
    S_fixed = 4
    df_sess = S_fixed - 1
    t_crit_sess_2s = student_t_ppf(0.975, df_sess)  # two-sided alpha = 0.05
    z_crit_2s = 1.959963984540054
    M_null = 20000

    sweep_results = []
    for n_pkt in [10, 50, 100, 500, 2000]:
        # Sufficient-statistics exact simulation for (M_null, S_fixed) sessions:
        # Session mean: alpha_s + epsbar_s, where epsbar_s ~ N(0, sigma_pkt^2 / n)
        # Within-session SS: sum_s (n - 1) * s_s^2 ~ sigma_pkt^2 * chi^2_{S*(n-1)}
        alpha_s = rng.normal(0.0, sigma_sess, size=(M_null, S_fixed))
        eps_bar = rng.normal(0.0, sigma_pkt / math.sqrt(n_pkt), size=(M_null, S_fixed))
        sess_means = alpha_s + eps_bar
        grand_mean = np.mean(sess_means, axis=1)

        # Exact between-session SS and within-session SS (independent by Cochran's theorem)
        ss_between = n_pkt * np.sum((sess_means - grand_mean[:, None]) ** 2, axis=1)
        ss_within = (sigma_pkt ** 2) * rng.chisquare(df=S_fixed * (n_pkt - 1), size=M_null)
        N_tot = S_fixed * n_pkt
        s2_pool = (ss_between + ss_within) / (N_tot - 1)
        t_pool = grand_mean / np.sqrt(s2_pool / N_tot)

        # Hierarchical session-level t_{S-1} statistic
        s2_sess = np.sum((sess_means - grand_mean[:, None]) ** 2, axis=1) / (S_fixed - 1)
        t_sess = grand_mean / np.sqrt(s2_sess / S_fixed)

        type1_pool = float(np.mean(np.abs(t_pool) > z_crit_2s))
        type1_sess = float(np.mean(np.abs(t_sess) > t_crit_sess_2s))
        deff_val = 1.0 + (n_pkt - 1) * rho_icc
        theo_var = (sigma_sess ** 2) / S_fixed + (sigma_pkt ** 2) / (S_fixed * n_pkt)
        emp_var = float(np.var(grand_mean, ddof=1))
        theo_ratio = deff_val / (1.0 - ((n_pkt - 1) / (N_tot - 1)) * rho_icc)
        emp_ratio = theo_var / float(np.mean(s2_pool / N_tot))

        sweep_results.append({
            "S": S_fixed,
            "n_per_session": n_pkt,
            "deff": round(deff_val, 4),
            "n_eff": round(N_tot / deff_val, 4),
            "naive_pooled_type1_error": round(type1_pool, 5),
            "session_t_test_type1_error": round(type1_sess, 5),
            "emp_var_grand_mean": round(emp_var, 8),
            "theo_var_grand_mean": round(theo_var, 8),
            "theo_var_underest_ratio": round(theo_ratio, 4),
            "emp_var_underest_ratio": round(emp_ratio, 4),
        })

    # Verify headline n=500, S=4 explosion > 0.70 while session t-test stays ~0.05
    rec_500 = [r for r in sweep_results if r["n_per_session"] == 500][0]
    assert rec_500["naive_pooled_type1_error"] > 0.70
    assert 0.042 <= rec_500["session_t_test_type1_error"] <= 0.058

    # --- (3b) Irreducible Session-Count Floor S_min (Gaussian vs Exact Student t_{S-1}) ---
    mu_true = 0.04
    z_alpha = 1.6448536269514722  # one-sided alpha = 0.05
    z_beta = 0.8416212335729143   # power 1 - beta = 0.80
    s_min_gauss = ((z_alpha + z_beta) ** 2) * (sigma_sess ** 2) / (mu_true ** 2)
    s_min_guenther = s_min_gauss + 0.5 * (z_alpha ** 2) + 1.0

    # Evaluate exact power at n = 10,000 (~ infinity) across S = 8..14 via 50,000 MC trials
    M_pow = 50000
    n_inf = 10000
    se_sess_inf = math.sqrt(sigma_sess ** 2 + (sigma_pkt ** 2) / n_inf)
    power_curve = []
    s_min_t_exact = None
    for S_cand in range(8, 15):
        t_crit_1s = student_t_ppf(0.95, S_cand - 1)
        sm = rng.normal(mu_true, se_sess_inf, size=(M_pow, S_cand))
        gm = np.mean(sm, axis=1)
        sd = np.std(sm, axis=1, ddof=1)
        t_stat = gm / (sd / math.sqrt(S_cand))
        pwr = float(np.mean(t_stat > t_crit_1s))
        power_curve.append({
            "S": S_cand,
            "t_crit_1s_alpha05": round(t_crit_1s, 6),
            "power_at_n10000": round(pwr, 5),
        })
        if s_min_t_exact is None and pwr >= 0.80:
            s_min_t_exact = S_cand

    assert s_min_t_exact is not None
    assert s_min_t_exact > math.ceil(s_min_gauss)  # unknown-variance t penalty strictly raises S_min!

    # --- (3c) Exact Cauchy-Schwarz Cost-Optimal Allocation (S*, n*) ---
    c_setup = 100.0
    c_pkt = 0.25
    C_tot = 2500.0

    n_star = math.sqrt((c_setup * sigma_pkt ** 2) / (c_pkt * sigma_sess ** 2))
    S_star = C_tot / (c_setup + n_star * c_pkt)
    V_min = ((math.sqrt(c_setup) * sigma_sess + math.sqrt(c_pkt) * sigma_pkt) ** 2) / C_tot

    alloc_comparison = []
    sq_id_max_err = 0.0
    for n_try in [10.0, 16.0, 30.0, n_star, 120.0, 300.0, 2100.0]:
        S_try = C_tot / (c_setup + n_try * c_pkt)
        V_try = (sigma_sess ** 2) / S_try + (sigma_pkt ** 2) / (S_try * n_try)
        lhs = C_tot * V_try
        rhs = (
            (math.sqrt(c_setup) * sigma_sess + math.sqrt(c_pkt) * sigma_pkt) ** 2
            + (math.sqrt(n_try * c_pkt) * sigma_sess - math.sqrt(c_setup) * sigma_pkt / math.sqrt(n_try)) ** 2
        )
        sq_id_max_err = max(sq_id_max_err, abs(lhs - rhs))
        alloc_comparison.append({
            "n_per_session": round(n_try, 4),
            "S_sessions": round(S_try, 4),
            "variance": round(V_try, 8),
            "variance_ratio_vs_opt": round(V_try / V_min, 5),
        })

    assert sq_id_max_err < 1e-14
    opt_rec = [r for r in alloc_comparison if abs(r["n_per_session"] - n_star) < 1e-9][0]
    heavy_pkt_rec = [r for r in alloc_comparison if abs(r["n_per_session"] - 2100.0) < 1e-9][0]
    assert abs(opt_rec["variance_ratio_vs_opt"] - 1.0) < 1e-9
    assert heavy_pkt_rec["variance_ratio_vs_opt"] > 4.5

    return {
        "parameters": {
            "sigma_sess": sigma_sess,
            "sigma_pkt": sigma_pkt,
            "rho_icc": round(rho_icc, 6),
        },
        "type1_explosion_sweep_S4": sweep_results,
        "session_count_floor": {
            "mu_true": mu_true,
            "alpha_1s": 0.05,
            "target_power": 0.80,
            "s_min_gauss_exact": round(s_min_gauss, 6),
            "s_min_gauss_ceil": math.ceil(s_min_gauss),
            "s_min_guenther_approx": round(s_min_guenther, 6),
            "s_min_student_t_exact": s_min_t_exact,
            "power_curve_n10000": power_curve,
        },
        "cost_optimal_allocation": {
            "c_setup": c_setup,
            "c_pkt": c_pkt,
            "C_tot": C_tot,
            "n_star_exact": round(n_star, 6),
            "S_star_exact": round(S_star, 6),
            "V_min_exact": round(V_min, 8),
            "square_completion_max_abs_err": sq_id_max_err,
            "budget_matched_comparison": alloc_comparison,
        },
    }


# ---------------------------------------------------------------------------
# Entrypoint & Exact Check Mode
# ---------------------------------------------------------------------------

def run_all() -> dict[str, Any]:
    return {
        "schema_version": "1.0",
        "theorem1_calibration_reversal": verify_theorem1(),
        "theorem2_waveform_attribution": verify_theorem2(),
        "theorem3_hierarchical_transfer": verify_theorem3(),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic verification for Calibration & Attribution theorems.")
    parser.add_argument("--check", action="store_true", help="Verify exact reproducibility against results.json.")
    args = parser.parse_args()

    out_path = Path(__file__).resolve().parent / "results.json"
    computed = run_all()

    if args.check:
        if not out_path.exists():
            print("ERROR: results.json not found for --check", file=sys.stderr)
            return 2
        expected = json.loads(out_path.read_text(encoding="utf-8"))
        computed_str = json.dumps(computed, indent=2, sort_keys=True)
        expected_str = json.dumps(expected, indent=2, sort_keys=True)
        if computed_str != expected_str:
            print("MISMATCH: freshly computed results differ from results.json", file=sys.stderr)
            return 1
        print("PASS: verify.py --check matched results.json bit-for-bit across Theorems 1, 2, and 3.")
        return 0

    out_path.write_text(json.dumps(computed, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("WROTE results.json successfully.")
    t1 = computed["theorem1_calibration_reversal"]["panel_stage8b1"]
    t2 = computed["theorem2_waveform_attribution"]
    t3 = computed["theorem3_hierarchical_transfer"]
    print(
        f"[T1] Host Acc={t1['host_raw_acc_all']:.4f} (OOD={t1['host_raw_acc_ood']:.4f}) vs "
        f"A3 Acc={t1['a3_acc_all']:.4f} (OOD={t1['a3_acc_ood']:.4f}); "
        f"Raw NLL={t1['host_raw_nll_all']:.4f} > A3={t1['a3_nll_all']:.4f} -> "
        f"Cal NLL={t1['host_cal_nll_all']:.4f} (flips={t1['host_cal_decision_flips']})"
    )
    print(
        f"[T2] rho={t2['rho_sp_empirical']:.4f}: Obs share=({t2['observational_r2_share']['j_star_share']:.3f}, "
        f"{t2['observational_r2_share']['j_corr_share']:.3f}) -> "
        f"Swap causal=({t2['swap_causal_sq']['j_star_share']:.4f}, {t2['swap_causal_sq']['j_corr_share']:.4f}), "
        f"leaky={t2['swap_leaky_sq']['j_star_share']:.4f}, template_G={t2['swap_template_sq']['total_grounding']:.4f}"
    )
    r500 = [r for r in t3["type1_explosion_sweep_S4"] if r["n_per_session"] == 500][0]
    print(
        f"[T3] S=4,n=500: Pooled Type-I={r500['naive_pooled_type1_error']:.4f} vs "
        f"Session t_3={r500['session_t_test_type1_error']:.4f}; "
        f"S_min_Gauss={t3['session_count_floor']['s_min_gauss_exact']:.2f}, "
        f"S_min_t={t3['session_count_floor']['s_min_student_t_exact']}; "
        f"n*={t3['cost_optimal_allocation']['n_star_exact']:.1f}, "
        f"S*={t3['cost_optimal_allocation']['S_star_exact']:.2f}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
