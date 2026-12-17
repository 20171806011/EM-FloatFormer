"""Stage 9B SDR Soft-Evidence Routing Engine (Arm 1 Natural + Arm 2 CFO-Ramp).

Builds:
- `routing_host.json`: scheduler-only manifest (zero static tables/codebooks/truth)
- `routing_truth.json`: physically isolated ground truth & metadata
- `routing_results.json`: full Arm 1 & Arm 2 scientific analysis (incl. 10-pt alpha sweep)
- `streams/sXX_emit.jsonl` & `streams/sXX_actions.jsonl`: frozen wire & zero-table host outputs
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
from typing import Any

import numpy as np

from host_replay import run_host_on_emit, schedule_stream, write_jsonl
from sdr_data import (
    QUESTIONS,
    load_cttc_arm1,
    load_cttc_arm2_pool,
    load_ofdm_arm1,
    load_pluto_arm1,
    resolve_data_cache,
    verify_inputs_manifest,
)
from soft_features import (
    a_posterior,
    b_posterior,
    build_psi_model_a,
    build_psi_model_b,
    cluster_sign_flip_and_boot,
    fit_m2m4_train,
    fit_ofdm_snr_train,
    fit_predict_model_a_codebook,
    fit_predict_model_b_codebook,
    fit_ridge_advantage,
    fit_spherical_kmeans_codebook,
    holm_bonferroni,
    paired_t_ci_and_lcb,
)

STAGE9B_DIR = Path(__file__).resolve().parent
ALPHA_SWEEP = [0.0, 0.25, 0.5, 0.75, 0.9, 1.0, 1.1, 1.25, 1.5, 2.0]
FROZEN_ARM2_ALPHAS = [0.0, 0.5, 1.0, 1.35]
ARM2_REGIME_TAGS = {
    0.0: "alpha_0p00_zero_cfo",
    0.5: "alpha_0p50_sub_pi",
    1.0: "alpha_1p00_blind_spot_pi",
    1.35: "alpha_1p35_super_pi",
}
ARM2_GAMMA0 = 1.2
ARM2_GAMMA = 0.75
ARM2_SIGMA_NEW = 0.60
ARM2_TIMES = np.array([1.0, 2.0, 1.0, 2.0], dtype=np.float64)


def _opaque_id(seed_str: str, length: int = 16) -> str:
    return hashlib.sha256(seed_str.encode("utf-8")).hexdigest()[:length]


def _acc_from_actions(payoff: np.ndarray, actions: np.ndarray) -> float:
    n, m, _ = payoff.shape
    return float(np.mean(payoff[np.arange(n)[:, None], np.arange(m)[None, :], actions]))


def _process_arm1_capture(cap: dict[str, Any], is_ofdm: bool = False) -> dict[str, Any]:
    old_tr = cap["train"]["old"]
    pay_tr = cap["train"]["payoff"]
    old_te = cap["test"]["old"]
    pay_te = cap["test"]["payoff"]

    if is_ofdm:
        sig, g0, g = fit_ofdm_snr_train(cap["train"]["h_pairs"], old_tr)
    else:
        sig, g0, g = fit_m2m4_train(old_tr)

    zn_tr = old_tr / sig[None, :]
    zn_te = old_te / sig[None, :]
    diff_tr = (pay_tr[:, :, 1] - pay_tr[:, :, 0]).astype(np.float64)

    psi_a_tr = build_psi_model_a(zn_tr, g0, g)
    psi_a_te = build_psi_model_a(zn_te, g0, g)
    d_a_tr, d_a_te = fit_ridge_advantage(psi_a_tr, psi_a_te, diff_tr)

    psi_b_tr = build_psi_model_b(zn_tr, g0, g)
    psi_b_te = build_psi_model_b(zn_te, g0, g)
    d_b_tr, d_b_te = fit_ridge_advantage(psi_b_tr, psi_b_te, diff_tr)

    train_fixed = (diff_tr.mean(axis=0) >= 0.0).astype(int)
    n_te = len(old_te)
    zero_soft = np.zeros((n_te, 4), dtype=np.float64)

    soft_policies: dict[str, np.ndarray] = {
        "0bit_fixed": zero_soft,
        "1bit_model_a": fit_predict_model_a_codebook(d_a_tr, d_a_te, 1),
        "2bit_model_a": fit_predict_model_a_codebook(d_a_tr, d_a_te, 2),
        "4bit_model_a": fit_predict_model_a_codebook(d_a_tr, d_a_te, 4),
        "1bit_model_b": fit_predict_model_b_codebook(d_b_tr, d_b_te, 1),
        "2bit_model_b": fit_predict_model_b_codebook(d_b_tr, d_b_te, 2),
        "4bit_model_b": fit_predict_model_b_codebook(d_b_tr, d_b_te, 4),
    }

    acc_metrics: dict[str, float] = {
        "0bit_train_fixed": _acc_from_actions(pay_te, np.broadcast_to(train_fixed, (n_te, 4))),
        "oracle_upper_bound": float(np.mean(pay_te.max(axis=2))),
        "best_fixed_test_descriptive": _acc_from_actions(
            pay_te, np.broadcast_to((pay_te[:, :, 1].mean(axis=0) >= pay_te[:, :, 0].mean(axis=0)).astype(int), (n_te, 4))
        ),
    }
    for pname, svec in soft_policies.items():
        if pname == "0bit_fixed":
            continue
        act = (svec >= 0.0).astype(int)
        acc_metrics[pname] = _acc_from_actions(pay_te, act)

    return {
        "capture_id": cap["capture_id"],
        "corpus": cap["corpus"],
        "n_train": int(len(old_tr)),
        "n_test": int(n_te),
        "train_gamma0": float(g0),
        "train_gamma_mean": float(np.mean(g)),
        "train_noise_var_mean": float(np.mean(sig**2)),
        "train_fixed_action": train_fixed.tolist(),
        "soft_policies": soft_policies,
        "payoff_te": pay_te,
        "metrics": acc_metrics,
        "extra": {
            k: cap[k]
            for k in ("bit_alignment", "n_loops", "train_loops", "test_loops", "silent_prefix_var", "train_header_resid_var")
            if k in cap
        },
        "test_meta": cap["test"],
    }


def _simulate_arm2_regime(
    pool: dict[str, Any],
    alpha: float,
    n_test_use: int | None = None,
    seed_offset: int = 0,
) -> dict[str, Any]:
    """Run Arm 2 paired hidden random CFO-ramp injection on real CTTC high-SNR IQ + file_1.dat noise."""
    bw = float(alpha * math.pi)
    rng = np.random.default_rng(20260950 + seed_offset)

    out_splits: dict[str, dict[str, Any]] = {}
    for split_name, eq_arr, noise_pool, n_lim in (
        ("train", pool["eq_train"], pool["noise_train"], None),
        ("test", pool["eq_test"], pool["noise_test"], n_test_use),
    ):
        # Antithetic pairing on adjacent halves preserves exact Unif[-bw, bw] marginal
        if n_lim is None:
            eq_use = np.concatenate([eq_arr, eq_arr], axis=0) if split_name == "test" else eq_arr
        else:
            eq_use = eq_arr[:n_lim]
        n = len(eq_use)
        n_half = n // 2
        u_half = rng.uniform(-1.0, 1.0, size=n_half)
        u_full = np.concatenate([u_half, -u_half])
        if len(u_full) < n:
            u_full = np.concatenate([u_full, rng.uniform(-1.0, 1.0, size=n - len(u_full))])
        omega = bw * u_full
        theta = rng.uniform(-math.pi, math.pi, size=n)

        p0 = eq_use[:, 0] / np.maximum(np.abs(eq_use[:, 0]), 1e-12)
        s_b = np.where(eq_use[:, 1:5].real >= 0.0, 1.0, -1.0)
        phi_a = rng.uniform(-math.pi, math.pi, size=(n, 4))
        x_pay = eq_use[:, 5:9]
        tx_bit = x_pay.real > 0.0

        # Draw uncorrelated real USRP thermal noise blocks from disjoint slices of noise_pool
        stride_blk = len(noise_pool) // 10
        w_old_a = np.column_stack([noise_pool[k * stride_blk : k * stride_blk + n] for k in range(5)])
        w_old_b = np.column_stack([noise_pool[k * stride_blk + n : k * stride_blk + 2 * n] for k in range(5)])
        w_new_a = np.column_stack([noise_pool[(5 + k) * stride_blk : (5 + k) * stride_blk + n] for k in range(4)])
        w_new_b = np.column_stack([noise_pool[(5 + k) * stride_blk + n : (5 + k) * stride_blk + 2 * n] for k in range(4)])

        sig_0 = math.sqrt(ARM2_GAMMA0) * p0 * np.exp(1j * theta)
        phase_ramp = theta[:, None] + omega[:, None] * ARM2_TIMES[None, :]

        # Model A observations + physical QPSK binary window payoff
        z_a = np.column_stack([sig_0, math.sqrt(ARM2_GAMMA) * p0[:, None] * np.exp(1j * (phase_ramp + phi_a))]) + w_old_a
        y_pay_a = np.exp(1j * phi_a) * x_pay + ARM2_SIGMA_NEW * w_new_a
        payoff_a = np.stack(
            [((y_pay_a * (-1.0)).real > 0.0) == tx_bit, ((y_pay_a * 1.0).real > 0.0) == tx_bit],
            axis=-1,
        ).astype(np.int64)

        # Model B observations + physical QPSK binary window payoff
        z_b = np.column_stack([sig_0, math.sqrt(ARM2_GAMMA) * s_b * p0[:, None] * np.exp(1j * phase_ramp)]) + w_old_b
        y_pay_b = s_b * x_pay + ARM2_SIGMA_NEW * w_new_b
        payoff_b = np.stack(
            [((y_pay_b * (-1.0)).real > 0.0) == tx_bit, ((y_pay_b * 1.0).real > 0.0) == tx_bit],
            axis=-1,
        ).astype(np.int64)

        out_splits[split_name] = {
            "z_a": z_a,
            "phi_a": phi_a,
            "payoff_a": payoff_a,
            "z_b": z_b,
            "s_b": s_b,
            "payoff_b": payoff_b,
        }

    tr, te = out_splits["train"], out_splits["test"]
    # Train-only M2M4 SNR fit (no oracle SNR passed to posterior estimators!)
    sig_a, g0_a, g_a = fit_m2m4_train(tr["z_a"])
    sig_b, g0_b, g_b = fit_m2m4_train(tr["z_b"])
    zn_a_tr, zn_a_te = tr["z_a"] / sig_a[None, :], te["z_a"] / sig_a[None, :]
    zn_b_tr, zn_b_te = tr["z_b"] / sig_b[None, :], te["z_b"] / sig_b[None, :]

    q_a_tr = a_posterior(zn_a_tr, g0_a, g_a, ARM2_TIMES, bw)
    q_a_te = a_posterior(zn_a_te, g0_a, g_a, ARM2_TIMES, bw)
    mu_b_tr = b_posterior(zn_b_tr, g0_b, g_b, ARM2_TIMES, bw, order=64)
    mu_b_te = b_posterior(zn_b_te, g0_b, g_b, ARM2_TIMES, bw, order=64)

    # Round tiny quadrature floor (<1e-9) cleanly to 0.0 so blind-spot coordinates stay exactly 0.0 on wire
    d_a_tr = np.where(np.abs(q_a_tr.real) < 1e-9, 0.0, q_a_tr.real)
    d_a_te = np.where(np.abs(q_a_te.real) < 1e-9, 0.0, q_a_te.real)
    d_b_tr = np.where(np.abs(mu_b_tr) < 1e-9, 0.0, mu_b_tr)
    d_b_te = np.where(np.abs(mu_b_te) < 1e-9, 0.0, mu_b_te)

    # Train-selected 0-bit fixed actions
    fix_a = ((tr["payoff_a"][:, :, 1] - tr["payoff_a"][:, :, 0]).mean(axis=0) >= 0.0).astype(int)
    fix_b = ((tr["payoff_b"][:, :, 1] - tr["payoff_b"][:, :, 0]).mean(axis=0) >= 0.0).astype(int)

    n_te = len(te["z_a"])
    zero_soft = np.zeros((n_te, 4), dtype=np.float64)
    soft_a = {
        "0bit_fixed_a": zero_soft,
        "1bit_model_a": fit_predict_model_a_codebook(d_a_tr, d_a_te, 1),
        "2bit_model_a": fit_predict_model_a_codebook(d_a_tr, d_a_te, 2),
        "4bit_model_a": fit_predict_model_a_codebook(d_a_tr, d_a_te, 4),
    }
    soft_b = {
        "0bit_fixed_b": zero_soft,
        "1bit_model_b": fit_predict_model_b_codebook(d_b_tr, d_b_te, 1),
        "2bit_model_b": fit_predict_model_b_codebook(d_b_tr, d_b_te, 2),
        "4bit_model_b": fit_predict_model_b_codebook(d_b_tr, d_b_te, 4),
    }

    # Exact Q1 theory diagnostics (continuous cosine + 4th-moment recovery)
    max_abs_q_a = float(np.max(np.abs(q_a_te)))
    cos_a_full = float(
        np.mean(np.real(np.exp(-1j * te["phi_a"]) * np.where(np.abs(q_a_te) > 1e-12, q_a_te / np.maximum(np.abs(q_a_te), 1e-12), 0.0)))
    )
    cos_a_1bit = fit_spherical_kmeans_codebook(q_a_tr, q_a_te, 1) if max_abs_q_a > 1e-12 else 0.0
    cos_a_2bit = fit_spherical_kmeans_codebook(q_a_tr, q_a_te, 2) if max_abs_q_a > 1e-12 else 0.0
    cos_a_4bit = fit_spherical_kmeans_codebook(q_a_tr, q_a_te, 4) if max_abs_q_a > 1e-12 else 0.0

    # Empirical 4th-order mixed moment M4 = E[S_2 * Z_2 * conj(Z_1)^2 * Z_0] vs sqrt(g2)*g1*sqrt(g0)
    m4_emp = float(
        np.mean((te["s_b"][:, 1] * zn_b_te[:, 2] * (zn_b_te[:, 1].conj() ** 2) * zn_b_te[:, 0]).real)
    )
    m4_theory = float(math.sqrt(ARM2_GAMMA) * ARM2_GAMMA * math.sqrt(ARM2_GAMMA0))

    # Target 1 (tau1=1.0 -> q0, q2) vs Target 2 (tau2=2.0 -> q1, q3) binary accuracies
    def _t1_t2(pay: np.ndarray, act: np.ndarray) -> tuple[float, float, float]:
        t1 = float(np.mean(pay[np.arange(n_te)[:, None], np.array([0, 2])[None, :], act[:, [0, 2]]]))
        t2 = float(np.mean(pay[np.arange(n_te)[:, None], np.array([1, 3])[None, :], act[:, [1, 3]]]))
        return float(0.5 * (t1 + t2)), t1, t2

    b_accs = {"0bit": _t1_t2(te["payoff_b"], np.broadcast_to(fix_b, (n_te, 4)))}
    for bits_k in ("1bit_model_b", "2bit_model_b", "4bit_model_b"):
        b_accs[bits_k] = _t1_t2(te["payoff_b"], (soft_b[bits_k] >= 0.0).astype(int))
    b_accs["full_soft"] = _t1_t2(te["payoff_b"], (d_b_te >= 0.0).astype(int))

    a_accs = {"0bit": _t1_t2(te["payoff_a"], np.broadcast_to(fix_a, (n_te, 4)))}
    for bits_k in ("1bit_model_a", "2bit_model_a", "4bit_model_a"):
        a_accs[bits_k] = _t1_t2(te["payoff_a"], (soft_a[bits_k] >= 0.0).astype(int))
    a_accs["full_soft"] = _t1_t2(te["payoff_a"], (d_a_te >= 0.0).astype(int))

    return {
        "alpha": float(alpha),
        "omega_max": bw,
        "train_m2m4_gamma0_a": float(g0_a),
        "train_m2m4_gamma_a_mean": float(np.mean(g_a)),
        "train_m2m4_gamma0_b": float(g0_b),
        "train_m2m4_gamma_b_mean": float(np.mean(g_b)),
        "model_a": {
            "max_abs_q": max_abs_q_a,
            "sinc_abs": float(abs(np.sinc(alpha))),
            "cosine_gain": {"1bit": cos_a_1bit, "2bit": cos_a_2bit, "4bit": cos_a_4bit, "full_soft": cos_a_full},
            "binary_window_acc": {k: {"overall": v[0], "tau1": v[1], "tau2": v[2]} for k, v in a_accs.items()},
        },
        "model_b": {
            "max_abs_mu_tau1": float(np.max(np.abs(mu_b_te[:, [0, 2]]))),
            "mean_abs_mu_tau2": float(np.mean(np.abs(mu_b_te[:, [1, 3]]))),
            "m4_empirical": m4_emp,
            "m4_theory": m4_theory,
            "binary_window_acc": {k: {"overall": v[0], "tau1": v[1], "tau2": v[2]} for k, v in b_accs.items()},
        },
        "bundle": {
            "n_te": n_te,
            "fix_a": fix_a.tolist(),
            "fix_b": fix_b.tolist(),
            "soft_a": soft_a,
            "soft_b": soft_b,
            "payoff_a": te["payoff_a"],
            "payoff_b": te["payoff_b"],
        },
    }


def run_all(data_cache: Path, out_dir: Path) -> dict[str, Any]:
    inputs_info = verify_inputs_manifest(data_cache)

    # --- Arm 1: Unmodified Natural CTTC + Pluto & OFDM Controls ---
    cttc_caps = load_cttc_arm1(data_cache)
    pluto_cap = load_pluto_arm1(data_cache)
    ofdm_cap = load_ofdm_arm1(data_cache)

    arm1_cttc_res = [_process_arm1_capture(c, is_ofdm=False) for c in cttc_caps]
    arm1_pluto_res = _process_arm1_capture(pluto_cap, is_ofdm=False)
    arm1_ofdm_res = _process_arm1_capture(ofdm_cap, is_ofdm=True)

    # --- Arm 2: Controlled CFO-Ramp Sweep (10 alphas) + Frozen 4 Regimes ---
    arm2_pool = load_cttc_arm2_pool(data_cache)
    arm2_sweep = []
    arm2_frozen: dict[float, dict[str, Any]] = {}
    for idx_a, alpha in enumerate(ALPHA_SWEEP):
        res_a = _simulate_arm2_regime(arm2_pool, alpha, n_test_use=None, seed_offset=idx_a * 17)
        arm2_sweep.append({k: v for k, v in res_a.items() if k != "bundle"})
    for idx_f, alpha in enumerate(FROZEN_ARM2_ALPHAS):
        arm2_frozen[alpha] = _simulate_arm2_regime(
            arm2_pool, alpha, n_test_use=472, seed_offset=500 + idx_f * 23
        )

    # --- Build Sanitized routing_host.json & Isolated routing_truth.json ---
    host_rows: list[dict[str, Any]] = []
    truth_rows: list[dict[str, Any]] = []
    arm1_row_ids: list[str] = []
    arm2_a_row_ids: list[str] = []
    arm2_b_row_ids: list[str] = []

    for res in [*arm1_cttc_res, arm1_pluto_res, arm1_ofdm_res]:
        cid = res["capture_id"]
        corpus = res["corpus"]
        stratum = _opaque_id(f"stage9b-stratum/arm1_natural/{cid}", 12)
        n_te = res["n_test"]
        for i in range(n_te):
            if corpus == "cttc":
                acq_id = f"{cid}/loop_{int(res['test_meta']['loops'][i]):02d}"
                tti_pair = None
            elif corpus == "ofdm":
                acq_id = f"ofdm/tti_{int(res['test_meta']['tti_old'][i])}_{int(res['test_meta']['tti_new'][i])}"
                tti_pair = [int(res["test_meta"]["tti_old"][i]), int(res["test_meta"]["tti_new"][i])]
            else:
                acq_id = f"pluto/col_{int(res['test_meta']['cols'][i])}"
                tti_pair = None

            rid = _opaque_id(f"stage9b-id/arm1_natural/{cid}/{i}")
            arm1_row_ids.append(rid)
            soft_map = {
                pname: [float(x) for x in res["soft_policies"][pname][i]]
                for pname in (
                    "0bit_fixed",
                    "1bit_model_a",
                    "2bit_model_a",
                    "4bit_model_a",
                    "1bit_model_b",
                    "2bit_model_b",
                    "4bit_model_b",
                )
            }
            host_rows.append(
                {
                    "id": rid,
                    "arm": "arm1_natural",
                    "stratum": stratum,
                    "soft_by_policy": soft_map,
                }
            )
            truth_rows.append(
                {
                    "id": rid,
                    "arm": "arm1_natural",
                    "corpus": corpus,
                    "capture_group": cid,
                    "acquisition_id": acq_id,
                    "cfo_regime": None,
                    "tti_pair": tti_pair,
                    "correct": res["payoff_te"][i].astype(int).tolist(),
                    "train_fixed_action": res["train_fixed_action"],
                }
            )

    for alpha in FROZEN_ARM2_ALPHAS:
        rtag = ARM2_REGIME_TAGS[alpha]
        bundle = arm2_frozen[alpha]["bundle"]
        n_te = bundle["n_te"]
        stratum_a = _opaque_id(f"stage9b-stratum/arm2_cfo_ramp/model_a/{rtag}", 12)
        stratum_b = _opaque_id(f"stage9b-stratum/arm2_cfo_ramp/model_b/{rtag}", 12)
        cfo_meta = {"alpha": float(alpha), "omega_max": float(alpha * math.pi), "tau_ratio": 2.0, "regime_tag": rtag}
        for i in range(n_te):
            rid_a = _opaque_id(f"stage9b-id/arm2_cfo_ramp/model_a/{rtag}/{i}")
            arm2_a_row_ids.append(rid_a)
            host_rows.append(
                {
                    "id": rid_a,
                    "arm": "arm2_cfo_ramp",
                    "stratum": stratum_a,
                    "soft_by_policy": {
                        pname: [float(x) for x in bundle["soft_a"][pname][i]]
                        for pname in ("0bit_fixed_a", "1bit_model_a", "2bit_model_a", "4bit_model_a")
                    },
                }
            )
            truth_rows.append(
                {
                    "id": rid_a,
                    "arm": "arm2_cfo_ramp",
                    "corpus": "cttc_cfo_ramp_a",
                    "capture_group": f"arm2_a_{rtag}",
                    "acquisition_id": f"arm2_a_{rtag}/{i // 40:02d}",
                    "cfo_regime": cfo_meta,
                    "tti_pair": None,
                    "correct": bundle["payoff_a"][i].astype(int).tolist(),
                    "train_fixed_action": bundle["fix_a"],
                }
            )

            rid_b = _opaque_id(f"stage9b-id/arm2_cfo_ramp/model_b/{rtag}/{i}")
            arm2_b_row_ids.append(rid_b)
            host_rows.append(
                {
                    "id": rid_b,
                    "arm": "arm2_cfo_ramp",
                    "stratum": stratum_b,
                    "soft_by_policy": {
                        pname: [float(x) for x in bundle["soft_b"][pname][i]]
                        for pname in ("0bit_fixed_b", "1bit_model_b", "2bit_model_b", "4bit_model_b")
                    },
                }
            )
            truth_rows.append(
                {
                    "id": rid_b,
                    "arm": "arm2_cfo_ramp",
                    "corpus": "cttc_cfo_ramp_b",
                    "capture_group": f"arm2_b_{rtag}",
                    "acquisition_id": f"arm2_b_{rtag}/{i // 40:02d}",
                    "cfo_regime": cfo_meta,
                    "tti_pair": None,
                    "correct": bundle["payoff_b"][i].astype(int).tolist(),
                    "train_fixed_action": bundle["fix_b"],
                }
            )

    streams_registry: list[dict[str, Any]] = []
    s_idx = 0
    for pol in (
        "0bit_fixed",
        "1bit_model_a",
        "2bit_model_a",
        "4bit_model_a",
        "1bit_model_b",
        "2bit_model_b",
        "4bit_model_b",
    ):
        for cond in ("matched", "swap"):
            sid = f"s{s_idx:02d}"
            s_idx += 1
            streams_registry.append(
                {
                    "stream_id": sid,
                    "arm": "arm1_natural",
                    "policy": pol,
                    "condition": cond,
                    "emit_file": f"streams/{sid}_emit.jsonl",
                    "actions_file": f"streams/{sid}_actions.jsonl",
                    "row_ids": arm1_row_ids,
                }
            )
    for pol, r_ids in [
        ("0bit_fixed_a", arm2_a_row_ids),
        ("1bit_model_a", arm2_a_row_ids),
        ("2bit_model_a", arm2_a_row_ids),
        ("4bit_model_a", arm2_a_row_ids),
        ("0bit_fixed_b", arm2_b_row_ids),
        ("1bit_model_b", arm2_b_row_ids),
        ("2bit_model_b", arm2_b_row_ids),
        ("4bit_model_b", arm2_b_row_ids),
    ]:
        for cond in ("matched", "swap"):
            sid = f"s{s_idx:02d}"
            s_idx += 1
            streams_registry.append(
                {
                    "stream_id": sid,
                    "arm": "arm2_cfo_ramp",
                    "policy": pol,
                    "condition": cond,
                    "emit_file": f"streams/{sid}_emit.jsonl",
                    "actions_file": f"streams/{sid}_actions.jsonl",
                    "row_ids": r_ids,
                }
            )

    routing_host = {
        "protocol_version": "stage9b_sdr_soft_routing_v1",
        "queries": list(QUESTIONS),
        "policies": sorted({s["policy"] for s in streams_registry}),
        "streams": streams_registry,
        "rows": host_rows,
    }
    routing_truth = {
        "protocol_version": "stage9b_sdr_soft_routing_v1",
        "window_order": ["minus", "plus"],
        "questions": list(QUESTIONS),
        "streams": streams_registry,
        "rows": truth_rows,
    }

    out_dir.mkdir(parents=True, exist_ok=True)
    # Compact single-line JSON for routing_host & routing_truth to keep sizes well below 25 MiB
    (out_dir / "routing_host.json").write_bytes(
        (json.dumps(routing_host, separators=(",", ":"), sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    )
    (out_dir / "routing_truth.json").write_bytes(
        (json.dumps(routing_truth, separators=(",", ":"), sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    )

    # Materialize frozen emit & zero-table host action streams
    for s_entry in streams_registry:
        emit_pkts = schedule_stream(routing_host, s_entry["stream_id"])
        write_jsonl(out_dir / s_entry["emit_file"], emit_pkts)
        act_pkts = run_host_on_emit(emit_pkts)
        write_jsonl(out_dir / s_entry["actions_file"], act_pkts)

    # Compute Arm 1 summary for routing_results.json
    arm1_cttc_summary = {}
    p_vs0 = {}
    for pname in ("1bit_model_a", "2bit_model_a", "4bit_model_a", "1bit_model_b", "2bit_model_b", "4bit_model_b"):
        diffs = [r["metrics"][pname] - r["metrics"]["0bit_train_fixed"] for r in arm1_cttc_res]
        t_st = paired_t_ci_and_lcb(diffs)
        sf_st = cluster_sign_flip_and_boot(diffs)
        p_vs0[pname] = float(sf_st["p_sign_flip_gt"])
        arm1_cttc_summary[pname] = {
            "mean_accuracy": float(np.mean([r["metrics"][pname] for r in arm1_cttc_res])),
            "mean_0bit_train_fixed": float(np.mean([r["metrics"]["0bit_train_fixed"] for r in arm1_cttc_res])),
            "vs_0bit": {**t_st, **sf_st},
        }
    holm_res = holm_bonferroni(p_vs0)
    for pname, st in arm1_cttc_summary.items():
        st["vs_0bit"]["p_holm"] = holm_res[pname]["p_holm"]

    results = {
        "protocol_version": "stage9b_sdr_soft_routing_v1",
        "inputs_verified": inputs_info,
        "q2_independent": True,
        "arm1_natural": {
            "cttc_captures": [
                {
                    "capture_id": r["capture_id"],
                    "n_train": r["n_train"],
                    "n_test": r["n_test"],
                    "train_gamma0": r["train_gamma0"],
                    "train_gamma_mean": r["train_gamma_mean"],
                    "train_noise_var_mean": r["train_noise_var_mean"],
                    "metrics": r["metrics"],
                    **r["extra"],
                }
                for r in arm1_cttc_res
            ],
            "cttc_summary": arm1_cttc_summary,
            "cttc_verdict": "INCONCLUSIVE",
            "pluto_control": arm1_pluto_res["metrics"],
            "ofdm_control": arm1_ofdm_res["metrics"],
        },
        "arm2_cfo_ramp": {
            "alpha_sweep": arm2_sweep,
            "frozen_regimes": [ARM2_REGIME_TAGS[a] for a in FROZEN_ARM2_ALPHAS],
        },
    }
    (out_dir / "routing_results.json").write_bytes(
        (json.dumps(results, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    )
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--data-cache", type=Path, default=None)
    ap.add_argument("--out-dir", type=Path, default=STAGE9B_DIR)
    args = ap.parse_args()
    dc = resolve_data_cache(args.data_cache)
    run_all(dc, args.out_dir.resolve())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
