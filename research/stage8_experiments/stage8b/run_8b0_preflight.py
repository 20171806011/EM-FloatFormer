"""Stage 8B-0: Pre-GPU Analytical JSON Audit & Cached-Tap Diagnostic / Schur Fusion Engine.

Strictly implements STAGE8_OPTIMAL_PROTOCOL.md (§4 Step 8B-0) and stage8b_gpu_spec.json:
  1. Pre-flight analytical audit of existing Stage 7 Phase II results JSONs across
     Qwen/Qwen3.5-4B (BF16), Qwen/Qwen3.5-9B (Mixed-NF4), and Qwen/Qwen3.8-27B (Mixed-NF4):
       - Layer-depth attenuation profile (25% / 50% / 75% / 100% depths)
       - Prose vs soft collapse & logit-overconfidence vs representation-loss separation
       - Pre-host connector DPI gap & observable telescoping components
       - W4 Theorem 2 quantization audit parity & 27B bit-exact 2-bank parity
  2. Exports `run_8b0_on_taps_dict(taps_dict, ...)` for $0-GPU execution on extracted `.pt`
     taps (either locally or immediately inside the Colab L4 session prior to Stage 8B-2):
       - Exact 5-term telescoping late-layer risk decomposition (Theorem T11.1(2))
       - Dev-calibrated post-hoc scalar temperature scaling T*_l > 0 (Theorem T11.3(1))
       - Whitened signal-to-noise singular spectrum & Shannon effective rank `erank`
       - $0-GPU multi-tap RMSNorm Schur-complement / BLUE fusion (Theorem T11.3(2)):
         `[RMSNorm(h^(16)), RMSNorm(h^(32)), RMSNorm(h^(48))]` (F1), F2, and F3,
         plus the exact `skip_8b2b` decision gate.

Zero GPU / 0.00 CU required.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
from pathlib import Path
import sys
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import logsumexp
from scipy.stats import t as student_t
import torch
import torch.nn as nn
import torch.nn.functional as F


STAGE8B_DIR = Path(__file__).resolve().parent
DEFAULT_STAGE7_JSON_DIR = STAGE8B_DIR.parents[1] / "phase2_results"
DEFAULT_OUT_JSON = STAGE8B_DIR / "results_8b0_json_preflight.json"

EXPECTED_STAGE7_PANEL_SHA256 = "d92d29e50cc17d8463110f977f385cda69015f3b2236240fd7fd24008a0d7de7"
BONFERRONI_L_8B = 12
ALPHA_FWER_8B = 0.05
ALPHA_BONF_8B = ALPHA_FWER_8B / BONFERRONI_L_8B


def paired_t_ci(diff: np.ndarray, alpha: float = 0.05) -> Dict[str, float]:
    """Exact two-sided paired Student-t confidence interval."""
    arr = np.asarray(diff, dtype=np.float64)
    n = int(arr.size)
    mean = float(np.mean(arr)) if n > 0 else 0.0
    if n <= 1:
        return {"n": n, "mean": mean, "se": 0.0, "ci_lo": mean, "ci_hi": mean}
    sd = float(np.std(arr, ddof=1))
    se = sd / math.sqrt(float(n))
    if se == 0.0:
        return {"n": n, "mean": mean, "se": 0.0, "ci_lo": mean, "ci_hi": mean}
    crit = float(student_t.ppf(1.0 - alpha / 2.0, n - 1))
    return {
        "n": n,
        "mean": mean,
        "se": se,
        "ci_lo": mean - crit * se,
        "ci_hi": mean + crit * se,
    }


def paired_t_with_bonferroni(diff: np.ndarray, n_contrasts: int = BONFERRONI_L_8B) -> Dict[str, Any]:
    """Return both nominal 95% CI and Bonferroni-adjusted (99.58% for L=12) CI."""
    return {
        "ci95": paired_t_ci(diff, alpha=0.05),
        "ci_bonf": paired_t_ci(diff, alpha=0.05 / float(n_contrasts)),
    }


def rmsnorm_np(x: np.ndarray, eps: float = 1e-6) -> np.ndarray:
    """Parameter-free row-wise RMSNorm matching Pre-RMSNorm / T11.3(2) specification."""
    arr = np.asarray(x, dtype=np.float32)
    rms = np.sqrt(np.mean(arr * arr, axis=-1, keepdims=True) + float(eps))
    return (arr / rms).astype(np.float32)


def _logits_nll_and_acc(logits: np.ndarray, y: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
    z = np.asarray(logits, dtype=np.float64)
    labels = np.asarray(y, dtype=np.int64)
    lse = logsumexp(z, axis=-1)
    nll = lse - z[np.arange(len(labels)), labels]
    acc = (np.argmax(z, axis=-1) == labels).astype(np.float64)
    return nll, acc


def fit_temperature_scaling(
    logits_dev: np.ndarray,
    y_dev: np.ndarray,
    logits_eval: Optional[Dict[str, np.ndarray]] = None,
    t_bounds: Tuple[float, float] = (0.02, 100.0),
) -> Dict[str, Any]:
    """Fit post-hoc scalar temperature T* > 0 strictly on dev logits via bounded Brent search."""
    z_dv = np.asarray(logits_dev, dtype=np.float64)
    y_dv = np.asarray(y_dev, dtype=np.int64)
    raw_dv_nll, raw_dv_acc = _logits_nll_and_acc(z_dv, y_dv)

    def _obj(log_t: float) -> float:
        inv_t = math.exp(-log_t)
        nll, _ = _logits_nll_and_acc(z_dv * inv_t, y_dv)
        return float(np.mean(nll))

    res = minimize_scalar(
        _obj,
        bounds=(math.log(t_bounds[0]), math.log(t_bounds[1])),
        method="bounded",
        options={"xatol": 1e-8},
    )
    t_opt = float(math.exp(float(res.x)))
    cal_dv_nll, cal_dv_acc = _logits_nll_and_acc(z_dv / t_opt, y_dv)
    # Check T=1.0 is never beaten by numerical drift on dev
    if float(np.mean(cal_dv_nll)) > float(np.mean(raw_dv_nll)):
        t_opt = 1.0
        cal_dv_nll, cal_dv_acc = raw_dv_nll, raw_dv_acc

    out_eval: Dict[str, Any] = {}
    if logits_eval:
        for k, z_ev in logits_eval.items():
            z_e = np.asarray(z_ev, dtype=np.float64)
            z_cal = z_e / t_opt
            probs_raw = np.exp(z_e - logsumexp(z_e, axis=-1, keepdims=True))
            probs_cal = np.exp(z_cal - logsumexp(z_cal, axis=-1, keepdims=True))
            out_eval[k] = {
                "logits_cal": z_cal,
                "probs_raw": probs_raw,
                "probs_cal": probs_cal,
            }

    return {
        "optimal_temperature_T": t_opt,
        "raw_dev_nll": float(np.mean(raw_dv_nll)),
        "temp_cal_dev_nll": float(np.mean(cal_dv_nll)),
        "dev_overconfidence_nll_drop": float(np.mean(raw_dv_nll - cal_dv_nll)),
        "raw_dev_acc": float(np.mean(raw_dv_acc)),
        "temp_cal_dev_acc": float(np.mean(cal_dv_acc)),
        "eval": out_eval,
    }


def _standardize_np(x_tr: np.ndarray, *others: np.ndarray) -> Tuple[np.ndarray, ...]:
    mu = x_tr.mean(axis=0, keepdims=True)
    sd = x_tr.std(axis=0, keepdims=True)
    sd = np.where(sd < 1e-6, 1.0, sd)
    res = [(x_tr - mu) / sd]
    for arr in others:
        res.append((arr - mu) / sd)
    return tuple(res)


def _fit_probe_logits_cpu(
    x_tr_raw: np.ndarray,
    y_tr: np.ndarray,
    x_dev_raw: np.ndarray,
    y_dev: np.ndarray,
    eval_inputs: Dict[str, np.ndarray],
    num_classes: int = 16,
    seed: int = 20260800,
    fast_mode: bool = False,
    use_rmsnorm_only: bool = False,
) -> Dict[str, Any]:
    """Fit Tier-1 affine and Tier-2 GELU-96 probes returning exact raw logits + probs."""
    torch.manual_seed(seed)
    eval_keys = list(eval_inputs.keys())
    if use_rmsnorm_only:
        scaled = (
            x_tr_raw.astype(np.float32),
            x_dev_raw.astype(np.float32),
            *[eval_inputs[k].astype(np.float32) for k in eval_keys],
        )
    else:
        scaled = _standardize_np(
            x_tr_raw.astype(np.float32),
            x_dev_raw.astype(np.float32),
            *[eval_inputs[k].astype(np.float32) for k in eval_keys],
        )
    x_tr = torch.from_numpy(scaled[0])
    x_dv = torch.from_numpy(scaled[1])
    x_ev = {k: torch.from_numpy(scaled[2 + i]) for i, k in enumerate(eval_keys)}
    y_tr_t = torch.from_numpy(y_tr.astype(np.int64))
    y_dv_t = torch.from_numpy(y_dev.astype(np.int64))
    in_dim = int(x_tr.shape[1])

    # Tier 1: Affine multinomial probe
    wd_grid = (1e-2, 1e-1, 1.0, 5.0, 20.0) if not fast_mode else (1e-1, 1.0, 10.0)
    epochs_lin = 100 if not fast_mode else 35
    best_lin_loss = float("inf")
    best_lin_sd = None
    best_lin_wd = 1.0
    for wd in wd_grid:
        torch.manual_seed(seed + 101)
        lin = nn.Linear(in_dim, num_classes)
        nn.init.zeros_(lin.weight)
        nn.init.zeros_(lin.bias)
        opt = torch.optim.AdamW(lin.parameters(), lr=3e-2, weight_decay=wd)
        loc_best = float("inf")
        loc_sd = None
        for ep in range(epochs_lin):
            opt.zero_grad(set_to_none=True)
            loss = F.cross_entropy(lin(x_tr), y_tr_t)
            loss.backward()
            opt.step()
            if (ep + 1) % 10 == 0 or ep == epochs_lin - 1:
                with torch.no_grad():
                    dv_l = float(F.cross_entropy(lin(x_dv), y_dv_t).item())
                if dv_l < loc_best:
                    loc_best = dv_l
                    loc_sd = {k: v.detach().clone() for k, v in lin.state_dict().items()}
        if loc_best < best_lin_loss:
            best_lin_loss = loc_best
            best_lin_sd = loc_sd
            best_lin_wd = wd

    lin_best = nn.Linear(in_dim, num_classes)
    assert best_lin_sd is not None
    lin_best.load_state_dict(best_lin_sd)
    lin_best.eval()
    with torch.no_grad():
        dv_logits_1 = lin_best(x_dv).numpy().astype(np.float64)
        ev_logits_1 = {k: lin_best(x_ev[k]).numpy().astype(np.float64) for k in eval_keys}

    # Tier 2: Width-96 GELU MLP
    wd_mlp_grid = (1e-2, 1e-1, 5e-1) if not fast_mode else (1e-1,)
    epochs_mlp = 120 if not fast_mode else 40
    best_mlp_loss = float("inf")
    best_mlp_sd = None
    best_mlp_wd = 0.1
    for wd in wd_mlp_grid:
        torch.manual_seed(seed + 202)
        mlp = nn.Sequential(
            nn.LayerNorm(in_dim),
            nn.Linear(in_dim, 96),
            nn.GELU(),
            nn.Dropout(0.15),
            nn.Linear(96, num_classes),
        )
        opt = torch.optim.AdamW(mlp.parameters(), lr=3e-3, weight_decay=wd)
        loc_best = float("inf")
        loc_sd = None
        for ep in range(epochs_mlp):
            mlp.train()
            opt.zero_grad(set_to_none=True)
            loss = F.cross_entropy(mlp(x_tr), y_tr_t)
            loss.backward()
            torch.nn.utils.clip_grad_norm_(mlp.parameters(), 1.0)
            opt.step()
            if (ep + 1) % 10 == 0 or ep == epochs_mlp - 1:
                mlp.eval()
                with torch.no_grad():
                    dv_l = float(F.cross_entropy(mlp(x_dv), y_dv_t).item())
                if dv_l < loc_best:
                    loc_best = loc_best if dv_l >= loc_best else dv_l
                    loc_sd = {k: v.detach().clone() for k, v in mlp.state_dict().items()}
        if loc_best < best_mlp_loss:
            best_mlp_loss = loc_best
            best_mlp_sd = loc_sd
            best_mlp_wd = wd

    mlp_best = nn.Sequential(
        nn.LayerNorm(in_dim),
        nn.Linear(in_dim, 96),
        nn.GELU(),
        nn.Dropout(0.15),
        nn.Linear(96, num_classes),
    )
    assert best_mlp_sd is not None
    mlp_best.load_state_dict(best_mlp_sd)
    mlp_best.eval()
    with torch.no_grad():
        dv_logits_2 = mlp_best(x_dv).numpy().astype(np.float64)
        ev_logits_2 = {k: mlp_best(x_ev[k]).numpy().astype(np.float64) for k in eval_keys}

    return {
        "tier1_affine": {
            "weight_decay": best_lin_wd,
            "dev_logits": dv_logits_1,
            "eval_logits": ev_logits_1,
        },
        "tier2_gelu96": {
            "weight_decay": best_mlp_wd,
            "dev_logits": dv_logits_2,
            "eval_logits": ev_logits_2,
        },
    }


def _shannon_erank(eigvals: np.ndarray) -> float:
    """Exact Roy-Vetterli Shannon effective rank exp(H(p)) for nonnegative spectrum."""
    vals = np.asarray(eigvals, dtype=np.float64)
    pos = vals[vals > 1e-15]
    if pos.size == 0:
        return 0.0
    tot = float(np.sum(pos))
    if tot <= 0.0:
        return 0.0
    p = pos / tot
    ent = -float(np.sum(p * np.log(p)))
    return float(math.exp(ent))


def compute_whitened_snr_spectrum(
    h_tr: np.ndarray,
    y_tr: np.ndarray,
    num_classes: int = 16,
    shrinkage_alpha: float = 1e-2,
) -> Dict[str, Any]:
    """Compute top-16 whitened signal-to-noise eigenvalues and erank(Sigma_sig Sigma_noise^{-1}).

    Uses exact thin-SVD Woodbury whitening so D=5120 with N=1024 runs in O(N^2 D) without
    ever materializing a D x D matrix.
    """
    x = np.asarray(h_tr, dtype=np.float64)
    y = np.asarray(y_tr, dtype=np.int64)
    n, d = x.shape
    global_mean = np.mean(x, axis=0, keepdims=True)

    # Class conditional means and priors
    means = np.zeros((num_classes, d), dtype=np.float64)
    priors = np.zeros((num_classes,), dtype=np.float64)
    residuals = np.empty_like(x)
    for c in range(num_classes):
        mask = y == c
        cnt = int(np.sum(mask))
        if cnt > 0:
            mu_c = np.mean(x[mask], axis=0)
            means[c] = mu_c
            priors[c] = cnt / float(n)
            residuals[mask] = x[mask] - mu_c
        else:
            means[c] = global_mean[0]
            priors[c] = 0.0

    # Within-class noise SVD: Sigma_noise_hat = (R^T R) / max(1, n - num_classes)
    dof = max(1, n - num_classes)
    _, s_noise, vt_noise = np.linalg.svd(residuals / math.sqrt(float(dof)), full_matrices=False)
    noise_eigs_emp = s_noise * s_noise  # nonzero empirical noise eigenvalues (<= min(N, D))
    mean_var = float(np.sum(noise_eigs_emp) / max(1, d))
    reg = max(1e-8, float(shrinkage_alpha) * max(mean_var, 1e-8))

    # Full D-dimensional regularized noise spectrum: (1 - alpha)*eig + reg on subspace, reg on orthogonal complement
    one_minus_a = 1.0 - float(shrinkage_alpha)
    reg_sub_eigs = one_minus_a * noise_eigs_emp + reg
    n_rem = max(0, d - len(reg_sub_eigs))
    if n_rem > 0:
        full_noise_eigs = np.concatenate([reg_sub_eigs, np.full(n_rem, reg, dtype=np.float64)])
    else:
        full_noise_eigs = reg_sub_eigs
    noise_erank = _shannon_erank(full_noise_eigs)

    # Signal root B in R^{C x D}: Sigma_sig = B^T B where B_c = sqrt(p_c) * (mu_c - global_mean)
    b_mat = np.sqrt(priors)[:, None] * (means - global_mean)  # (C, D)
    # Apply Sigma_noise^{-1/2} to B^T via V_noise:
    # Sigma_noise^{-1/2} v = V diag(reg_sub_eigs^{-1/2} - reg^{-1/2}) V^T v + reg^{-1/2} v
    inv_sqrt_reg = 1.0 / math.sqrt(reg)
    inv_sqrt_sub = 1.0 / np.sqrt(reg_sub_eigs)
    bv = b_mat @ vt_noise.T  # (C, r_sub)
    b_whitened = b_mat * inv_sqrt_reg + (bv * (inv_sqrt_sub - inv_sqrt_reg)[None, :]) @ vt_noise  # (C, D)

    # Eigenvalues of Sigma_sig Sigma_noise^{-1} equal eigenvalues of b_whitened @ b_whitened^T (C x C)!
    gram_w = b_whitened @ b_whitened.T
    gram_w = 0.5 * (gram_w + gram_w.T)
    w_eigs = np.linalg.eigvalsh(gram_w)[::-1]
    w_eigs = np.maximum(w_eigs, 0.0)
    if len(w_eigs) < 16:
        w_eigs = np.pad(w_eigs, (0, 16 - len(w_eigs)))
    top16_eigs = w_eigs[:16]
    top16_sv = np.sqrt(top16_eigs)

    return {
        "top16_whitened_eigenvalues": [round(float(v), 6) for v in top16_eigs],
        "top16_whitened_singular_values": [round(float(v), 6) for v in top16_sv],
        "fisher_snr_trace": float(np.sum(w_eigs)),
        "erank_sig_inv_noise": _shannon_erank(w_eigs),
        "erank_noise_cov": noise_erank,
        "noise_ridge_reg": reg,
    }


def schur_complement_snr_step(
    g_base: np.ndarray,
    sigma_base: np.ndarray,
    g_new: float,
    b_cross: np.ndarray,
    d_new: float,
    s0: float = 1.0,
) -> Dict[str, float]:
    """Exact Theorem T11.3(2) BLUE Schur-complement SNR gain for adding one scalar tap projection."""
    g_t = np.asarray(g_base, dtype=np.float64).reshape(-1)
    sig_t = np.asarray(sigma_base, dtype=np.float64)
    b = np.asarray(b_cross, dtype=np.float64).reshape(-1)
    inv_sig_g = np.linalg.solve(sig_t, g_t)
    inv_sig_b = np.linalg.solve(sig_t, b)
    snr_before = float(s0 * (g_t @ inv_sig_g))
    schur_denom = float(d_new - (b @ inv_sig_b))
    innov_num = float(g_new - (b @ inv_sig_g))

    if schur_denom <= 1e-12:
        gain = 0.0
    else:
        gain = float(s0 * (innov_num * innov_num) / schur_denom)

    # Cross-check against full block-matrix inverse
    k = len(g_t)
    sig_full = np.zeros((k + 1, k + 1), dtype=np.float64)
    sig_full[:k, :k] = sig_t
    sig_full[:k, k] = b
    sig_full[k, :k] = b
    sig_full[k, k] = d_new
    g_full = np.append(g_t, g_new)
    if schur_denom > 1e-9:
        snr_after_block = float(s0 * (g_full @ np.linalg.solve(sig_full, g_full)))
    else:
        snr_after_block = snr_before
    return {
        "snr_before": snr_before,
        "snr_after": snr_before + gain,
        "snr_after_block_check": snr_after_block,
        "schur_gain": gain,
        "schur_denom": schur_denom,
        "innovation_loading": innov_num,
        "identity_abs_err": abs((snr_before + gain) - snr_after_block),
    }


def compute_five_term_telescoping(
    b_early: float,
    b_late: float,
    b_tilde_early: float,
    b_tilde_late: float,
    p_early: float,
    p_late: float,
    g_early: float,
    g_late: float,
    r_early: float,
    r_late: float,
) -> Dict[str, float]:
    """Exact Theorem T11.1(2) 5-term telescoping late-minus-early risk decomposition:

    Delta R = Delta B + Delta(B_tilde - B) + Delta(P - B_tilde) + Delta(G - P) + Delta(R - G).
    """
    delta_b = float(b_late - b_early)
    delta_nf4 = float((b_tilde_late - b_late) - (b_tilde_early - b_early))
    delta_pos = float((p_late - b_tilde_late) - (p_early - b_tilde_early))
    delta_approx = float((g_late - p_late) - (g_early - p_early))
    delta_fit_overconf = float((r_late - g_late) - (r_early - g_early))
    delta_r_direct = float(r_late - r_early)
    delta_r_sum = delta_b + delta_nf4 + delta_pos + delta_approx + delta_fit_overconf
    telescoping_err = abs(delta_r_sum - delta_r_direct)
    assert telescoping_err < 1e-10, f"5-term telescoping identity violated: err={telescoping_err}"
    return {
        "R_early": float(r_early),
        "R_late": float(r_late),
        "Delta_R_total": delta_r_direct,
        "term1_Delta_B_full_bayes": delta_b,
        "term2_Delta_NF4_vs_BF16": delta_nf4,
        "term3_Delta_single_pos_exposure": delta_pos,
        "term4_Delta_head_approx_G_minus_P": delta_approx,
        "term5_Delta_fit_and_overconf_R_minus_G": delta_fit_overconf,
        "telescoping_sum_check": delta_r_sum,
        "telescoping_abs_err": telescoping_err,
    }


def _normalize_taps_input(taps_dict: Dict[str, Any]) -> Dict[str, Any]:
    """Normalize either a Stage 7 saved `.pt` payload or a flat Stage 8B taps dict."""
    if "extracted" in taps_dict and isinstance(taps_dict["extracted"], dict):
        ext = taps_dict["extracted"]
    else:
        ext = taps_dict

    if "taps_by_mode" in ext:
        taps_c16 = np.asarray(ext["taps_by_mode"]["c16"], dtype=np.float32)
        taps_erased = (
            np.asarray(ext["taps_by_mode"]["erased"], dtype=np.float32)
            if "erased" in ext["taps_by_mode"]
            else None
        )
        pre_c16 = (
            np.asarray(ext["prehost_by_mode"]["c16"], dtype=np.float32)
            if "prehost_by_mode" in ext and "c16" in ext["prehost_by_mode"]
            else None
        )
    elif "taps_c16" in ext:
        taps_c16 = np.asarray(ext["taps_c16"], dtype=np.float32)
        taps_erased = np.asarray(ext["taps_erased"], dtype=np.float32) if "taps_erased" in ext else None
        pre_c16 = np.asarray(ext["pre_c16"], dtype=np.float32) if "pre_c16" in ext else None
    else:
        raise KeyError("Expected `taps_by_mode['c16']` or `taps_c16` in taps_dict.")

    n_total, n_depths, n_pos, hidden_size = taps_c16.shape
    assert n_depths == 4 and n_pos == 2, f"Expected (N, 4, 2, D) taps, got {taps_c16.shape}"

    depth_indices = list(ext.get("depth_indices", [16, 32, 48, 64]))
    positions = list(ext.get("positions", ["last_soft", "last_prose"]))
    split_slices = taps_dict.get("split_slices") or ext.get("split_slices")
    if split_slices is None:
        # Default Stage 7 2,048-packet split (1024/512/512) or proportional 2:1:1
        n_tr = n_total // 2
        n_dv = n_total // 4
        split_slices = {"train": (0, n_tr), "dev": (n_tr, n_tr + n_dv), "test": (n_tr + n_dv, n_total)}

    states_all = taps_dict.get("states_all")
    if states_all is None:
        states_all = ext.get("states_all")
    if states_all is None:
        raise KeyError("`taps_dict` (or accompanying `panel`) must supply `states_all` labels.")
    states_all = np.asarray(states_all, dtype=np.int64)
    num_classes = int(taps_dict.get("num_classes", max(2, int(np.max(states_all)) + 1)))

    bf16_taps = taps_dict.get("bf16_ref_taps_c16")
    if bf16_taps is not None:
        bf16_taps = np.asarray(bf16_taps, dtype=np.float32)

    return {
        "taps_c16": taps_c16,
        "taps_erased": taps_erased,
        "pre_c16": pre_c16,
        "bf16_taps": bf16_taps,
        "depth_indices": [int(d) for d in depth_indices],
        "positions": [str(p) for p in positions],
        "split_slices": {k: (int(v[0]), int(v[1])) for k, v in split_slices.items()},
        "states_all": states_all,
        "num_classes": num_classes,
        "hidden_size": int(hidden_size),
    }


def run_8b0_on_taps_dict(
    taps_dict: Dict[str, Any],
    panel: Optional[Dict[str, Any]] = None,
    menu_eval_fn: Optional[Callable[[Dict[str, Any], np.ndarray, np.ndarray], Dict[str, Any]]] = None,
    fast_mode: bool = False,
    seed: int = 20260800,
) -> Dict[str, Any]:
    """Execute complete $0-GPU Step 8B-0 diagnostic & Schur/BLUE fusion on extracted taps.

    Implements:
      1. Dev-calibrated temperature scaling on all depths x positions (highlighting L48/L64)
      2. Whitened signal-to-noise singular spectrum & Shannon effective rank `erank`
      3. Exact 5-term telescoping late-layer decomposition (Theorem T11.1(2))
      4. Multi-tap RMSNorm Schur/BLUE fusion (`[RMSNorm(h^(16)), RMSNorm(h^(32)), RMSNorm(h^(48))]`,
         F2 `[RMSNorm(h^(16)_soft), RMSNorm(h^(48)_prose)]`, F3) + analytical Schur SNR verification
      5. Pre-GPU `skip_8b2b` gate decision (`temp_cal_L64_prose_acc >= 0.75` and `schur_menu_nll <= 0.162`).
    """
    t0 = time.perf_counter()
    merged = dict(taps_dict)
    if panel is not None:
        if "states_all" not in merged and "states_all" in panel:
            merged["states_all"] = panel["states_all"]
        if "split_slices" not in merged and "split_slices" in panel:
            merged["split_slices"] = panel["split_slices"]

    norm = _normalize_taps_input(merged)
    taps = norm["taps_c16"]
    taps_er = norm["taps_erased"]
    pre_c16 = norm["pre_c16"]
    bf16_taps = norm["bf16_taps"]
    depths = norm["depth_indices"]
    positions = norm["positions"]
    tr_s, tr_e = norm["split_slices"]["train"]
    dv_s, dv_e = norm["split_slices"]["dev"]
    te_s, te_e = norm["split_slices"]["test"]
    y_all = norm["states_all"]
    y_tr, y_dv, y_te = y_all[tr_s:tr_e], y_all[dv_s:dv_e], y_all[te_s:te_e]
    num_classes = norm["num_classes"]

    # Optional pre-host / Bayes floor estimate B_l
    pre_bayes_nll: Optional[float] = None
    if panel is not None and "phys_all" in panel and num_classes == 16:
        p_phys = np.clip(np.asarray(panel["phys_all"][te_s:te_e], dtype=np.float64), 1e-12, 1.0)
        p_phys /= p_phys.sum(axis=-1, keepdims=True)
        pre_bayes_nll = float(np.mean(-np.log(p_phys[np.arange(len(y_te)), y_te])))
    elif pre_c16 is not None:
        pre_probes = _fit_probe_logits_cpu(
            pre_c16[tr_s:tr_e],
            y_tr,
            pre_c16[dv_s:dv_e],
            y_dv,
            {"test": pre_c16[te_s:te_e]},
            num_classes=num_classes,
            seed=seed + 11,
            fast_mode=fast_mode,
        )
        tcal_pre = fit_temperature_scaling(
            pre_probes["tier2_gelu96"]["dev_logits"],
            y_dv,
            {"test": pre_probes["tier2_gelu96"]["eval_logits"]["test"]},
        )
        nll_pre, _ = _logits_nll_and_acc(tcal_pre["eval"]["test"]["logits_cal"], y_te)
        pre_bayes_nll = float(np.mean(nll_pre))

    # 1 & 2. Per-tap temperature scaling, whitened singular spectrum, and risk ladder
    per_tap_diagnostics: Dict[str, Any] = {}
    joint_pos_bayes_by_depth: Dict[int, float] = {}
    bf16_joint_bayes_by_depth: Dict[int, float] = {}

    for di, l_idx in enumerate(depths):
        # Joint [last_soft, last_prose] nonlinear temp-calibrated proxy for B_tilde_l
        joint_tr = np.concatenate([rmsnorm_np(taps[tr_s:tr_e, di, 0, :]), rmsnorm_np(taps[tr_s:tr_e, di, 1, :])], axis=-1)
        joint_dv = np.concatenate([rmsnorm_np(taps[dv_s:dv_e, di, 0, :]), rmsnorm_np(taps[dv_s:dv_e, di, 1, :])], axis=-1)
        joint_te = np.concatenate([rmsnorm_np(taps[te_s:te_e, di, 0, :]), rmsnorm_np(taps[te_s:te_e, di, 1, :])], axis=-1)
        j_fit = _fit_probe_logits_cpu(
            joint_tr,
            y_tr,
            joint_dv,
            y_dv,
            {"test": joint_te},
            num_classes=num_classes,
            seed=seed + 50 + di,
            fast_mode=fast_mode,
            use_rmsnorm_only=True,
        )
        j_cal1 = fit_temperature_scaling(j_fit["tier1_affine"]["dev_logits"], y_dv, {"test": j_fit["tier1_affine"]["eval_logits"]["test"]})
        j_cal2 = fit_temperature_scaling(j_fit["tier2_gelu96"]["dev_logits"], y_dv, {"test": j_fit["tier2_gelu96"]["eval_logits"]["test"]})
        j_best_cal = j_cal1 if j_cal1["temp_cal_dev_nll"] <= j_cal2["temp_cal_dev_nll"] else j_cal2
        j_te_nll, _ = _logits_nll_and_acc(j_best_cal["eval"]["test"]["logits_cal"], y_te)
        joint_pos_bayes_by_depth[di] = float(np.mean(j_te_nll))

        if bf16_taps is not None:
            bf_tr = np.concatenate([rmsnorm_np(bf16_taps[tr_s:tr_e, di, 0, :]), rmsnorm_np(bf16_taps[tr_s:tr_e, di, 1, :])], axis=-1)
            bf_dv = np.concatenate([rmsnorm_np(bf16_taps[dv_s:dv_e, di, 0, :]), rmsnorm_np(bf16_taps[dv_s:dv_e, di, 1, :])], axis=-1)
            bf_te = np.concatenate([rmsnorm_np(bf16_taps[te_s:te_e, di, 0, :]), rmsnorm_np(bf16_taps[te_s:te_e, di, 1, :])], axis=-1)
            bf_fit = _fit_probe_logits_cpu(
                bf_tr, y_tr, bf_dv, y_dv, {"test": bf_te},
                num_classes=num_classes, seed=seed + 70 + di, fast_mode=fast_mode, use_rmsnorm_only=True,
            )
            bf_cal = fit_temperature_scaling(bf_fit["tier2_gelu96"]["dev_logits"], y_dv, {"test": bf_fit["tier2_gelu96"]["eval_logits"]["test"]})
            bf_nll, _ = _logits_nll_and_acc(bf_cal["eval"]["test"]["logits_cal"], y_te)
            bf16_joint_bayes_by_depth[di] = float(np.mean(bf_nll))
        else:
            bf16_joint_bayes_by_depth[di] = pre_bayes_nll if pre_bayes_nll is not None else joint_pos_bayes_by_depth[di]

        for pi, p_name in enumerate(positions):
            key = f"L{l_idx}_{p_name}"
            x_tr = taps[tr_s:tr_e, di, pi, :]
            x_dv = taps[dv_s:dv_e, di, pi, :]
            eval_map: Dict[str, np.ndarray] = {"test": taps[te_s:te_e, di, pi, :]}
            if taps_er is not None:
                eval_map["test_erased"] = taps_er[te_s:te_e, di, pi, :]

            probes = _fit_probe_logits_cpu(
                x_tr, y_tr, x_dv, y_dv, eval_map,
                num_classes=num_classes, seed=seed + 100 + di * 13 + pi * 5, fast_mode=fast_mode,
            )
            spec_info = compute_whitened_snr_spectrum(x_tr, y_tr, num_classes=num_classes)

            tier_out: Dict[str, Any] = {}
            for tname in ("tier1_affine", "tier2_gelu96"):
                dv_z = probes[tname]["dev_logits"]
                te_z = probes[tname]["eval_logits"]["test"]
                raw_nll, raw_acc = _logits_nll_and_acc(te_z, y_te)
                tcal = fit_temperature_scaling(dv_z, y_dv, {"test": te_z})
                cal_nll, cal_acc = _logits_nll_and_acc(tcal["eval"]["test"]["logits_cal"], y_te)
                tier_out[tname] = {
                    "weight_decay": probes[tname]["weight_decay"],
                    "optimal_temperature_T": round(tcal["optimal_temperature_T"], 5),
                    "raw_dev_nll": tcal["raw_dev_nll"],
                    "temp_cal_dev_nll": tcal["temp_cal_dev_nll"],
                    "raw_test_nll": float(np.mean(raw_nll)),
                    "temp_cal_test_nll": float(np.mean(cal_nll)),
                    "overconfidence_test_nll_component": float(np.mean(raw_nll - cal_nll)),
                    "raw_test_acc": float(np.mean(raw_acc)),
                    "temp_cal_test_acc": float(np.mean(cal_acc)),
                    "_dev_probs_raw": np.exp(dv_z - logsumexp(dv_z, axis=-1, keepdims=True)),
                    "_test_probs_raw": tcal["eval"]["test"]["probs_raw"],
                    "_dev_probs_cal": np.exp(
                        (dv_z / tcal["optimal_temperature_T"])
                        - logsumexp(dv_z / tcal["optimal_temperature_T"], axis=-1, keepdims=True)
                    ),
                    "_test_probs_cal": tcal["eval"]["test"]["probs_cal"],
                    "_raw_nll_arr": raw_nll,
                    "_cal_nll_arr": cal_nll,
                }

            # Risk ladder at (di, pi):
            # R_l = raw tier1_affine test NLL
            # G_l = temp-calibrated tier1_affine test NLL (removes finite-sample logit-scale overconfidence)
            # P_l = min(G_l, temp-calibrated tier2_gelu96 test NLL) (nonlinear single-position proxy)
            # B_tilde_l = min(P_l, joint [soft, prose] temp-calibrated nonlinear proxy)
            # B_l = min(B_tilde_l, bf16 / pre-host Bayes proxy)
            r_val = tier_out["tier1_affine"]["raw_test_nll"]
            g_val = tier_out["tier1_affine"]["temp_cal_test_nll"]
            p_val = min(g_val, tier_out["tier2_gelu96"]["temp_cal_test_nll"])
            bt_val = min(p_val, joint_pos_bayes_by_depth[di])
            b_val = min(bt_val, bf16_joint_bayes_by_depth[di])

            per_tap_diagnostics[key] = {
                "depth_index": di,
                "layer": l_idx,
                "position": p_name,
                "whitened_spectrum": spec_info,
                "risk_ladder": {
                    "B_full_bayes_proxy": b_val,
                    "B_tilde_nf4_seq_proxy": bt_val,
                    "P_single_tap_bayes_proxy": p_val,
                    "G_cal_affine_infimum_proxy": g_val,
                    "R_raw_fitted_affine": r_val,
                },
                "tiers": {
                    tn: {k: v for k, v in tv.items() if not k.startswith("_")}
                    for tn, tv in tier_out.items()
                },
                "_internal_tiers": tier_out,
            }

    # 3. Exact 5-Term Telescoping Late-Layer Decomposition (L_early -> L_mid / L_precliff / L_final)
    telescoping_audits: Dict[str, Any] = {}
    for pi, p_name in enumerate(positions):
        early_key = f"L{depths[0]}_{p_name}"
        e_lad = per_tap_diagnostics[early_key]["risk_ladder"]
        for di in range(1, len(depths)):
            late_key = f"L{depths[di]}_{p_name}"
            l_lad = per_tap_diagnostics[late_key]["risk_ladder"]
            telescoping_audits[f"{early_key}_to_{late_key}"] = compute_five_term_telescoping(
                b_early=e_lad["B_full_bayes_proxy"],
                b_late=l_lad["B_full_bayes_proxy"],
                b_tilde_early=e_lad["B_tilde_nf4_seq_proxy"],
                b_tilde_late=l_lad["B_tilde_nf4_seq_proxy"],
                p_early=e_lad["P_single_tap_bayes_proxy"],
                p_late=l_lad["P_single_tap_bayes_proxy"],
                g_early=e_lad["G_cal_affine_infimum_proxy"],
                g_late=l_lad["G_cal_affine_infimum_proxy"],
                r_early=e_lad["R_raw_fitted_affine"],
                r_late=l_lad["R_raw_fitted_affine"],
            )

    # 4. Zero-GPU Multi-Tap RMSNorm Schur-Complement / BLUE Fusion (Theorem T11.3(2))
    # Map canonical fusion sets onto relative depth indices (0: 25%, 1: 50%, 2: 75%, 3: 100%)
    fusion_specs = {
        f"F1_L{depths[0]}_L{depths[1]}_L{depths[2]}_soft": [(0, 0), (1, 0), (2, 0)],
        f"F2_L{depths[0]}_soft_L{depths[2]}_prose": [(0, 0), (2, 1)],
        f"F3_L{depths[0]}_both_L{depths[1]}_L{depths[2]}_soft": [(0, 0), (0, 1), (1, 0), (2, 0)],
    }

    # Baseline S0: best single tap on dev (matching Stage 7 layer selection rule)
    best_s0_key = min(
        per_tap_diagnostics.keys(),
        key=lambda k: min(
            per_tap_diagnostics[k]["tiers"]["tier1_affine"]["raw_dev_nll"],
            per_tap_diagnostics[k]["tiers"]["tier2_gelu96"]["raw_dev_nll"],
        ),
    )
    s0_t1_dv = per_tap_diagnostics[best_s0_key]["tiers"]["tier1_affine"]["raw_dev_nll"]
    s0_t2_dv = per_tap_diagnostics[best_s0_key]["tiers"]["tier2_gelu96"]["raw_dev_nll"]
    best_s0_tier = "tier1_affine" if s0_t1_dv <= s0_t2_dv else "tier2_gelu96"
    s0_int = per_tap_diagnostics[best_s0_key]["_internal_tiers"][best_s0_tier]
    s0_state_nll = s0_int["_raw_nll_arr"]

    # Also specifically track S0_early_soft (e.g. L16_last_soft on 27B)
    early_soft_key = f"L{depths[0]}_{positions[0]}"
    es_int = per_tap_diagnostics[early_soft_key]["_internal_tiers"]["tier1_affine"]

    # Analytical BLUE Schur SNR step audit along top linear discriminant direction of early_soft
    def _tap_scalar_discriminant_stats(di: int, pi: int, dir_vec: np.ndarray) -> np.ndarray:
        h_norm = rmsnorm_np(taps[tr_s:tr_e, di, pi, :]).astype(np.float64)
        return h_norm @ dir_vec

    h0_norm = rmsnorm_np(taps[tr_s:tr_e, 0, 0, :]).astype(np.float64)
    # Top discriminant axis: difference between highest-index and lowest-index state centroids
    mu_hi = np.mean(h0_norm[y_tr >= (num_classes // 2)], axis=0)
    mu_lo = np.mean(h0_norm[y_tr < (num_classes // 2)], axis=0)
    disc_dir = mu_hi - mu_lo
    disc_dir /= max(1e-12, float(np.linalg.norm(disc_dir)))
    s_bin = np.where(y_tr >= (num_classes // 2), 1.0, -1.0)

    proj_taps_1d = [
        _tap_scalar_discriminant_stats(0, 0, disc_dir),
        _tap_scalar_discriminant_stats(1, 0, disc_dir),
        _tap_scalar_discriminant_stats(2, 0, disc_dir),
        _tap_scalar_discriminant_stats(2, 1, disc_dir),
    ]
    g_vec = np.array([float(np.mean(u * s_bin)) for u in proj_taps_1d], dtype=np.float64)
    res_1d = np.vstack([u - g * s_bin for u, g in zip(proj_taps_1d, g_vec)])  # (4, N_tr)
    cov_1d = (res_1d @ res_1d.T) / max(1, len(y_tr) - 2) + 1e-6 * np.eye(4)

    schur_step_1_to_2 = schur_complement_snr_step(
        g_base=g_vec[:1], sigma_base=cov_1d[:1, :1], g_new=float(g_vec[1]), b_cross=cov_1d[:1, 1], d_new=float(cov_1d[1, 1])
    )
    schur_step_2_to_3 = schur_complement_snr_step(
        g_base=g_vec[:2], sigma_base=cov_1d[:2, :2], g_new=float(g_vec[2]), b_cross=cov_1d[:2, 2], d_new=float(cov_1d[2, 2])
    )
    schur_step_early_to_prose = schur_complement_snr_step(
        g_base=g_vec[:1], sigma_base=cov_1d[:1, :1], g_new=float(g_vec[3]), b_cross=cov_1d[:1, 3], d_new=float(cov_1d[3, 3])
    )

    # Fit actual RMSNorm-concatenated Schur/BLUE multi-tap heads on train, select wd & temp on dev
    fusion_results: Dict[str, Any] = {}
    best_fusion_name = ""
    best_fusion_dev_nll = float("inf")
    best_fusion_menu_nll: Optional[float] = None

    s0_menu_res: Optional[Dict[str, Any]] = None
    if menu_eval_fn is not None and panel is not None and num_classes == 16:
        s0_menu_res = menu_eval_fn(panel, es_int["_dev_probs_raw"], es_int["_test_probs_raw"])

    for idx_f, (fname, tap_coords) in enumerate(fusion_specs.items()):
        f_tr = np.concatenate([rmsnorm_np(taps[tr_s:tr_e, d_i, p_i, :]) for d_i, p_i in tap_coords], axis=-1)
        f_dv = np.concatenate([rmsnorm_np(taps[dv_s:dv_e, d_i, p_i, :]) for d_i, p_i in tap_coords], axis=-1)
        f_te = np.concatenate([rmsnorm_np(taps[te_s:te_e, d_i, p_i, :]) for d_i, p_i in tap_coords], axis=-1)

        f_probes = _fit_probe_logits_cpu(
            f_tr,
            y_tr,
            f_dv,
            y_dv,
            {"test": f_te},
            num_classes=num_classes,
            seed=seed + 300 + idx_f * 19,
            fast_mode=fast_mode,
            use_rmsnorm_only=True,
        )
        tcal_f = fit_temperature_scaling(
            f_probes["tier1_affine"]["dev_logits"],
            y_dv,
            {"test": f_probes["tier1_affine"]["eval_logits"]["test"]},
        )
        f_te_nll, f_te_acc = _logits_nll_and_acc(tcal_f["eval"]["test"]["logits_cal"], y_te)
        dv_cal_z = f_probes["tier1_affine"]["dev_logits"] / tcal_f["optimal_temperature_T"]
        dv_probs_f = np.exp(dv_cal_z - logsumexp(dv_cal_z, axis=-1, keepdims=True))
        te_probs_f = tcal_f["eval"]["test"]["probs_cal"]

        entry: Dict[str, Any] = {
            "taps_included": [f"L{depths[d_i]}_{positions[p_i]}" for d_i, p_i in tap_coords],
            "concat_dim": int(f_tr.shape[1]),
            "weight_decay": f_probes["tier1_affine"]["weight_decay"],
            "optimal_temperature_T": round(tcal_f["optimal_temperature_T"], 5),
            "dev_state_nll": tcal_f["temp_cal_dev_nll"],
            "test_state_nll": float(np.mean(f_te_nll)),
            "test_state_acc": float(np.mean(f_te_acc)),
            "state_nll_gain_vs_early_soft": paired_t_with_bonferroni(es_int["_raw_nll_arr"] - f_te_nll),
            "state_nll_gain_vs_selected_s0": paired_t_with_bonferroni(s0_state_nll - f_te_nll),
        }

        if menu_eval_fn is not None and panel is not None and num_classes == 16:
            f_menu = menu_eval_fn(panel, dv_probs_f, te_probs_f)
            entry["stage6_menu_nll"] = float(f_menu["pooled"]["max_EIG_window"]["nll"])
            entry["stage6_menu_acc"] = float(f_menu["pooled"]["max_EIG_window"]["acc"])
            if s0_menu_res is not None:
                entry["menu_nll_gain_vs_early_soft"] = paired_t_with_bonferroni(
                    s0_menu_res["_guided_losses"] - f_menu["_guided_losses"]
                )

        fusion_results[fname] = entry
        if tcal_f["temp_cal_dev_nll"] < best_fusion_dev_nll:
            best_fusion_dev_nll = tcal_f["temp_cal_dev_nll"]
            best_fusion_name = fname
            best_fusion_menu_nll = entry.get("stage6_menu_nll")

    # Strip internal arrays from per_tap_diagnostics before returning
    clean_per_tap = {
        k: { sk: sv for sk, sv in v.items() if not sk.startswith("_") }
        for k, v in per_tap_diagnostics.items()
    }

    final_prose_key = f"L{depths[-1]}_{positions[1]}"
    precliff_prose_key = f"L{depths[-2]}_{positions[1]}"
    temp_cal_final_prose_acc = clean_per_tap[final_prose_key]["tiers"]["tier1_affine"]["temp_cal_test_acc"]
    temp_cal_final_prose_nll = clean_per_tap[final_prose_key]["tiers"]["tier1_affine"]["temp_cal_test_nll"]
    raw_final_prose_nll = clean_per_tap[final_prose_key]["tiers"]["tier1_affine"]["raw_test_nll"]

    # Exact skip_8b2b gate per stage8b_gpu_spec.json lines 91-94
    menu_check_val = best_fusion_menu_nll if best_fusion_menu_nll is not None else float("inf")
    skip_8b2b = bool((temp_cal_final_prose_acc >= 0.75) and (menu_check_val <= 0.162))

    return {
        "protocol_step": "8B-0_cached_tap_diagnostic_and_schur_fusion",
        "gpu_cu_spent": 0.0,
        "wall_s": round(time.perf_counter() - t0, 3),
        "depth_indices": depths,
        "positions": positions,
        "hidden_size": norm["hidden_size"],
        "split_sizes": {k: int(v[1] - v[0]) for k, v in norm["split_slices"].items()},
        "selected_s0_single_tap": {
            "tap": best_s0_key,
            "tier": best_s0_tier,
            "test_state_nll": float(np.mean(s0_state_nll)),
            "early_soft_tap": early_soft_key,
            "early_soft_test_state_nll": clean_per_tap[early_soft_key]["tiers"]["tier1_affine"]["raw_test_nll"],
            "early_soft_stage6_menu_nll": (
                float(s0_menu_res["pooled"]["max_EIG_window"]["nll"]) if s0_menu_res is not None else None
            ),
        },
        "late_layer_overconfidence_summary": {
            "precliff_prose_tap": precliff_prose_key,
            "precliff_prose_raw_nll": clean_per_tap[precliff_prose_key]["tiers"]["tier1_affine"]["raw_test_nll"],
            "precliff_prose_temp_cal_nll": clean_per_tap[precliff_prose_key]["tiers"]["tier1_affine"]["temp_cal_test_nll"],
            "precliff_prose_acc": clean_per_tap[precliff_prose_key]["tiers"]["tier1_affine"]["temp_cal_test_acc"],
            "final_prose_tap": final_prose_key,
            "final_prose_raw_nll": raw_final_prose_nll,
            "final_prose_temp_cal_nll": temp_cal_final_prose_nll,
            "final_prose_overconfidence_drop_nat": float(raw_final_prose_nll - temp_cal_final_prose_nll),
            "final_prose_temp_cal_acc": temp_cal_final_prose_acc,
        },
        "per_tap_diagnostics": clean_per_tap,
        "five_term_telescoping": telescoping_audits,
        "schur_blue_fusion": {
            "analytical_1d_schur_steps": {
                "d0_soft_to_d1_soft": schur_step_1_to_2,
                "d01_soft_to_d2_soft": schur_step_2_to_3,
                "d0_soft_to_d2_prose": schur_step_early_to_prose,
            },
            "best_fusion_on_dev": best_fusion_name,
            "best_fusion_stage6_menu_nll": best_fusion_menu_nll,
            "fusion_arms": fusion_results,
        },
        "gate_8b0_decision": {
            "temp_cal_final_prose_acc": temp_cal_final_prose_acc,
            "threshold_acc_ge": 0.75,
            "best_schur_menu_nll": best_fusion_menu_nll,
            "threshold_menu_nll_le": 0.162,
            "skip_8b2b_shortcut_training": skip_8b2b,
            "unlock_8b2b_shortcut_training": not skip_8b2b,
        },
    }


def analyze_stage7_jsons(stage7_json_dir: Path) -> Dict[str, Any]:
    """Perform exact analytical 8B-0 pre-flight audit on existing Stage 7 4B/9B/27B JSONs."""
    files = {
        "4b": stage7_json_dir / "stage7_phase2_4b_bf16_results.json",
        "9b": stage7_json_dir / "stage7_phase2_9b_mixed_nf4_results.json",
        "27b": stage7_json_dir / "stage7_phase2_27b_mixed_nf4_results.json",
    }
    loaded: Dict[str, Dict[str, Any]] = {}
    file_hashes: Dict[str, str] = {}
    for scale, fp in files.items():
        if not fp.is_file():
            raise FileNotFoundError(f"Missing Stage 7 results JSON for {scale}: {fp}")
        raw_bytes = fp.read_bytes()
        file_hashes[scale] = hashlib.sha256(raw_bytes).hexdigest()
        loaded[scale] = json.loads(raw_bytes.decode("utf-8"))

    # 1. Verify panel SHA-256 & W4 Theorem 2 parity across all 3 scales
    panel_shas = {s: d["panel_sha256"] for s, d in loaded.items()}
    panel_parity_ok = all(sha == EXPECTED_STAGE7_PANEL_SHA256 for sha in panel_shas.values())
    assert panel_parity_ok, f"Stage 7 panel SHA mismatch: {panel_shas}"

    per_scale_summary: Dict[str, Any] = {}
    uniform_16_nll = math.log(16.0)

    for scale, data in loaded.items():
        host = data["host"]
        gpu = data["gpu_extraction"]
        cpu = data["cpu_evaluation"]
        depths = gpu["depth_indices"]
        grid = cpu["tap_depth_position_grid"]

        # W4 Theorem 2 audit parity check
        q_mode = host["quant_mode"]
        q_aud = host.get("quant_audit")
        if q_mode == "bf16":
            w4_ok = q_aud is None
        else:
            exp_mlp = 96 if scale == "9b" else 192
            w4_ok = bool(
                q_aud is not None
                and q_aud.get("passes_w4_theorem2_redline") is True
                and q_aud.get("mlp_quantized_count") == exp_mlp
                and q_aud.get("mlp_unquantized_count") == 0
                and len(q_aud.get("forbidden_quantized", [])) == 0
            )
            assert w4_ok, f"W4 audit failed for {scale}: {q_aud}"

        if scale == "27b":
            b2 = host.get("bit_exact_self_test", {})
            assert b2.get("bit_exact_ok") is True and all(
                v == 0.0 for v in b2.get("max_abs_err_by_depth", {}).values()
            ), f"27B 2-bank bit-exact audit failed: {b2}"

        # Layer-depth attenuation & prose-vs-soft profile
        depth_profile: List[Dict[str, Any]] = []
        for di, l_idx in enumerate(depths):
            rel_pct = int(round(100.0 * (di + 1) / len(depths)))
            ks = f"L{l_idx}_last_soft"
            kp = f"L{l_idx}_last_prose"
            s_t1, s_t2 = grid[ks]["tier1_affine"], grid[ks]["tier2_gelu96"]
            p_t1, p_t2 = grid[kp]["tier1_affine"], grid[kp]["tier2_gelu96"]

            # Lower bound on pure logit-scale overconfidence: any NLL above tier0 constant (2.7723)
            # or above tier2_gelu96 is strictly removable by shrinkage/temperature calibration,
            # whereas argmax accuracy is invariant under monotonic scalar temperature T > 0!
            s_overconf_lb = max(0.0, float(s_t1["test_state_nll"]) - min(uniform_16_nll, float(s_t2["test_state_nll"])))
            p_overconf_lb = max(0.0, float(p_t1["test_state_nll"]) - min(uniform_16_nll, float(p_t2["test_state_nll"])))

            depth_profile.append(
                {
                    "relative_depth_pct": rel_pct,
                    "layer": int(l_idx),
                    "soft_tier1_nll": round(float(s_t1["test_state_nll"]), 4),
                    "soft_tier1_acc": round(float(s_t1["test_state_acc"]), 4),
                    "soft_tier2_nll": round(float(s_t2["test_state_nll"]), 4),
                    "soft_tier2_acc": round(float(s_t2["test_state_acc"]), 4),
                    "prose_tier1_nll": round(float(p_t1["test_state_nll"]), 4),
                    "prose_tier1_acc": round(float(p_t1["test_state_acc"]), 4),
                    "prose_tier2_nll": round(float(p_t2["test_state_nll"]), 4),
                    "prose_tier2_acc": round(float(p_t2["test_state_acc"]), 4),
                    "prose_minus_soft_tier1_nll": round(float(p_t1["test_state_nll"] - s_t1["test_state_nll"]), 4),
                    "prose_minus_soft_tier1_acc": round(float(p_t1["test_state_acc"] - s_t1["test_state_acc"]), 4),
                    "soft_overconf_nll_lb": round(s_overconf_lb, 4),
                    "prose_overconf_nll_lb": round(p_overconf_lb, 4),
                    "soft_erasure_gain_mean": round(float(s_t1["test_state_nll_gain_vs_erasure"]["mean"]), 4),
                    "prose_erasure_gain_mean": round(float(p_t1["test_state_nll_gain_vs_erasure"]["mean"]), 4),
                }
            )

        sel = cpu["selected_on_dev"]
        pre = cpu["pre_host_connector"]
        ora = cpu["pure_physical_oracle"]
        sel_menu = cpu["selected_tap_real_stage6_menu"]["pooled"]["max_EIG_window"]
        pre_menu = pre["real_stage6_menu"]["pooled"]["max_EIG_window"]
        ora_menu = ora["real_stage6_menu"]["pooled"]["max_EIG_window"]
        sb_name = cpu["selected_tap_real_stage6_menu"]["strongest_blind_name"]
        sb_menu = cpu["selected_tap_real_stage6_menu"]["pooled"][sb_name]
        cf_menu = cpu["counterfactuals"]["real_stage6_menu"]
        cf_state = cpu["counterfactuals"]["state_posterior_nll"]

        # Observable early-to-final decomposition from Stage 7 JSON
        d_first, d_last = depth_profile[0], depth_profile[-1]
        per_scale_summary[scale] = {
            "model_id": host["model_id"],
            "revision": host["revision"],
            "quant_mode": q_mode,
            "w4_thm2_parity_ok": w4_ok,
            "quant_audit": q_aud,
            "hidden_size": int(host["hidden_size"]),
            "num_layers": int(gpu["num_layers"]),
            "frozen_param_count": int(host["frozen_param_count"]),
            "stage7_peak_vram_gib": float(gpu["peak_vram_gib"]),
            "stage7_gpu_extract_wall_s": float(gpu["gpu_extract_wall_s"]),
            "selected_tap": f"L{sel['layer']}_{sel['position']}/{sel['tier']}",
            "selected_state_nll": round(float(sel["test_state_nll"]), 4),
            "selected_state_acc": round(float(sel["test_state_acc"]), 4),
            "pre_host_state_nll": round(float(pre["test_state_nll"]), 4),
            "pre_host_state_acc": round(float(pre["test_state_acc"]), 4),
            "state_dpi_plus_head_gap_nat": round(float(sel["test_state_nll"] - pre["test_state_nll"]), 4),
            "stage6_menu_comparison": {
                "selected_tap_nll": round(float(sel_menu["nll"]), 4),
                "selected_tap_acc": round(float(sel_menu["acc"]), 4),
                "pre_host_16b_nll": round(float(pre_menu["nll"]), 4),
                "pre_host_16b_acc": round(float(pre_menu["acc"]), 4),
                "pure_physical_oracle_nll": round(float(ora_menu["nll"]), 4),
                "pure_physical_oracle_acc": round(float(ora_menu["acc"]), 4),
                "strongest_blind_name": sb_name,
                "strongest_blind_nll": round(float(sb_menu["nll"]), 4),
                "strongest_blind_acc": round(float(sb_menu["acc"]), 4),
                "host_vs_prehost_menu_gain_ci95": cf_menu["gain_vs_prehost_nll_ci95"],
                "host_16b_vs_4b_menu_gain_ci95": cf_menu["gain_16bit_vs_4bit_nll_ci95"],
                "host_vs_erasure_menu_gain_ci95": cf_menu["gain_vs_erasure_nll_ci95"],
            },
            "controlled_m0_4_cos2": round(float(cpu["controlled_m0_4_diagnostic"]["mean_cos_sq_alignment"]), 4),
            "depth_attenuation_profile": depth_profile,
            "collapse_diagnosis": {
                "early_25pct_prose_beat_soft_acc": bool(d_first["prose_tier1_acc"] > d_first["soft_tier1_acc"]),
                "early_to_final_soft_acc_drop": round(float(d_first["soft_tier1_acc"] - d_last["soft_tier1_acc"]), 4),
                "early_to_final_prose_acc_drop": round(float(d_first["prose_tier1_acc"] - d_last["prose_tier1_acc"]), 4),
                "early_to_final_prose_tier1_nll_jump": round(
                    float(d_last["prose_tier1_nll"] - d_first["prose_tier1_nll"]), 4
                ),
                "early_to_final_prose_tier2_nll_jump": round(
                    float(d_last["prose_tier2_nll"] - d_first["prose_tier2_nll"]), 4
                ),
                "exact_temp_scaled_final_prose_tier1_acc": d_last["prose_tier1_acc"],
                "exact_temp_scaled_final_prose_tier2_acc": d_last["prose_tier2_acc"],
                "state_gain_vs_erasure_ci95": cf_state["gain_vs_erasure_ci95"],
            },
        }

    # Analytical proof on skip_8b2b from 27B JSON alone:
    # Scalar temperature scaling T* > 0 is strictly order-preserving on logits, so
    # temp_cal_27b_L64_prose_acc == raw_27b_L64_prose_acc == 0.1328125 < 0.75!
    acc_27b_l64_prose = per_scale_summary["27b"]["collapse_diagnosis"]["exact_temp_scaled_final_prose_tier1_acc"]
    acc_27b_l64_gelu = per_scale_summary["27b"]["collapse_diagnosis"]["exact_temp_scaled_final_prose_tier2_acc"]
    analytical_skip_8b2b_possible = bool(acc_27b_l64_prose >= 0.75)

    return {
        "protocol_id": "stage8b-0-json-preflight-v1.0",
        "gpu_cu_spent": 0.0,
        "input_stage7_json_sha256": file_hashes,
        "panel_sha256": EXPECTED_STAGE7_PANEL_SHA256,
        "all_scales_panel_sha256_identical": panel_parity_ok,
        "all_scales_w4_thm2_audit_pass": all(v["w4_thm2_parity_ok"] for v in per_scale_summary.values()),
        "scales": per_scale_summary,
        "cross_scale_synthesis": {
            "t11_3_interior_prose_peak_4b_9b_vs_27b": {
                "4b_L8_prose_minus_soft_acc": per_scale_summary["4b"]["depth_attenuation_profile"][0]["prose_minus_soft_tier1_acc"],
                "9b_L8_prose_minus_soft_acc": per_scale_summary["9b"]["depth_attenuation_profile"][0]["prose_minus_soft_tier1_acc"],
                "27b_L16_prose_minus_soft_acc": per_scale_summary["27b"]["depth_attenuation_profile"][0]["prose_minus_soft_tier1_acc"],
                "27b_L48_prose_tier1_acc": per_scale_summary["27b"]["depth_attenuation_profile"][2]["prose_tier1_acc"],
                "27b_L64_prose_tier1_acc": acc_27b_l64_prose,
                "27b_L64_prose_tier2_acc": acc_27b_l64_gelu,
            },
            "t11_1_27b_late_collapse_separation": {
                "L64_prose_raw_affine_nll": per_scale_summary["27b"]["depth_attenuation_profile"][3]["prose_tier1_nll"],
                "L64_prose_gelu96_nll": per_scale_summary["27b"]["depth_attenuation_profile"][3]["prose_tier2_nll"],
                "uniform_16_state_nll": round(uniform_16_nll, 4),
                "min_overconfidence_inflation_nat": round(
                    per_scale_summary["27b"]["depth_attenuation_profile"][3]["prose_tier1_nll"]
                    - per_scale_summary["27b"]["depth_attenuation_profile"][3]["prose_tier2_nll"],
                    4,
                ),
                "min_genuine_representation_loss_nat": round(
                    per_scale_summary["27b"]["depth_attenuation_profile"][3]["prose_tier2_nll"]
                    - per_scale_summary["27b"]["pre_host_state_nll"],
                    4,
                ),
            },
            "t11_2_routing_headroom_vs_threshold_01875": {
                "theory_threshold_m8_K2": 0.1875,
                "stage7_m4_cos2_4b": per_scale_summary["4b"]["controlled_m0_4_cos2"],
                "stage7_m4_cos2_9b": per_scale_summary["9b"]["controlled_m0_4_cos2"],
                "stage7_m4_cos2_27b": per_scale_summary["27b"]["controlled_m0_4_cos2"],
            },
            "pre_gpu_8b2b_gate_analytical_verdict": {
                "temp_cal_27b_L64_prose_affine_acc_exact": acc_27b_l64_prose,
                "temp_cal_27b_L64_prose_gelu96_acc_exact": acc_27b_l64_gelu,
                "required_acc_to_skip_8b2b": 0.75,
                "can_temperature_scaling_alone_skip_8b2b": analytical_skip_8b2b_possible,
                "justification": (
                    "Monotonic scalar temperature scaling T* > 0 preserves argmax class predictions identically; "
                    f"27B L64_last_prose accuracy remains {acc_27b_l64_prose:.4f} (affine) / {acc_27b_l64_gelu:.4f} (GELU-96) "
                    "<< 0.75, proving genuine pre-cliff/late-layer representation attenuation and mathematically "
                    "unlocking Stage 8B-2 L16->L48 BF16 shortcut training once Stage 8A passes Gate 1."
                ),
            },
        },
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 8B-0 Pre-Flight JSON Audit & Cached-Tap Diagnostic.")
    ap.add_argument("--stage7-json-dir", type=Path, default=DEFAULT_STAGE7_JSON_DIR)
    ap.add_argument("--taps-pt", type=Path, default=None, help="Optional cached Stage 7/8B .pt taps file.")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT_JSON)
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    report = analyze_stage7_jsons(args.stage7_json_dir)

    if args.taps_pt is not None and args.taps_pt.is_file():
        saved = torch.load(args.taps_pt, map_location="cpu", weights_only=False)
        report["cached_taps_pt_audit"] = run_8b0_on_taps_dict(saved)

    report["wall_s"] = round(time.perf_counter() - t0, 4)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    tmp_out = args.out.parent / f".{args.out.name}.tmp"
    tmp_out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp_out, args.out)

    s27 = report["scales"]["27b"]
    syn = report["cross_scale_synthesis"]
    print(
        f"[8B0_PREFLIGHT_OK] out={args.out} panel_sha_ok={report['all_scales_panel_sha256_identical']} "
        f"w4_ok={report['all_scales_w4_thm2_audit_pass']} "
        f"27b_dpi_gap={s27['stage6_menu_comparison']['host_vs_prehost_menu_gain_ci95']['mean']:+.4f} "
        f"27b_L64_prose_acc={syn['pre_gpu_8b2b_gate_analytical_verdict']['temp_cal_27b_L64_prose_affine_acc_exact']:.4f} "
        f"skip_8b2b={syn['pre_gpu_8b2b_gate_analytical_verdict']['can_temperature_scaling_alone_skip_8b2b']}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
