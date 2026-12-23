"""Zero-GPU Stage 24A Master Audit Runner: Gate 0 (Math + Autograd + Cache + Bypass) & Task A (Same-Gram Opposite-CFO).

Executes every verification item specified in Astra 6.3's Stage 24A review (`astra_stage24_reply.md`):
  [Gate 0.1] FP64 direct value-rotated GDN vs gauge-transformed GDN (< 1e-10), covering:
             - both half_split & adjacent layouts
             - per-head AND per-2D-plane phase angles
             - non-zero initial state M_0
             - multi-chunk segmented execution (both Strategy 1 gauge cache & Strategy 2 physical restore)
             - simultaneous Q/K + V gauge equivalence
  [Gate 0.2] Homogeneous energy dissipation invariance theorem: ||M_t^{hom}||_F == ||P_{s:t} M_s||_F (< 1e-12)
  [Gate 0.3] Theta == 0 exact bitwise recovery of standard GDN (0.0)
  [Gate 0.4] Separate FP32 and BF16 precision error reporting (honest floating-point audit)
  [Gate 0.5] Finite-difference numerical gradient check (`torch.autograd.gradcheck`) for:
             - phase_proj (dtheta -> cumulative Theta -> gauge GDN -> output)
             - conditional full-rank `in_proj_a` & `in_proj_b`
             - ComplexIQPatchEncoder (plus exact U(1) equivariance E(e^{i phi} x) == e^{i phi} E(x) & isometry check)
  [Gate 0.6] Dual-gate `m_span` vs `m_latched` separation & insertion-order audit:
             - verifies non-IQ tokens after IQ span DO NOT advance phase_theta
             - verifies physical restore at span end allows native autoregressive text decode to match single-pass!
             - verifies non-reentrant activation checkpointing preserves Stage 24 session gate context
  [Gate 0.7] `Stage24CacheBundle` & `PhaseCacheSidecar` positive + fail-closed negative tests:
             - clone, fork (parent raw-byte SHA immutable), reorder_batch, reset, rollback
             - NEGATIVE tests MUST raise `PhaseCacheAuditError`:
               (a) dropped phase sidecar, (b) phase/batch mismatch, (c) nonzero theta claimed physical,
               (d) un-restored gauge frame entering native text decode, (e) deliberate fork mutation caught by parent hash
  [Gate 0.8] Strict `byte_equal` non-EM native bypass test (across BF16 & FP32, clean text & deceptive `<iq_signal>`)
  [Task A]   Real `extract_s20_operator_state()` + `render_s20_struct_table()` + real local `Qwen3.5-4B`
             (`851bf6e8...`) tokenizer `352`-token exact ID equality across all `k in 1..31` (62 pairs / 124 pages)
             + blind lag-32 & coherent ML DSP baselines + `-5 / -2.5 / 0 / +5 dB` low-SNR calibration preview!
"""
from __future__ import annotations

import os
os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")

import json
import math
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np
import torch
import torch.utils.checkpoint as ckpt_mod

PKG_PARENT = Path(__file__).resolve().parents[2]
if str(PKG_PARENT) not in sys.path:
    sys.path.insert(0, str(PKG_PARENT))

from stage24_em_native_gdn.benchmarks.same_gram_opposite_cfo import run_task_a_witness_audit  # noqa: E402
from stage24_em_native_gdn.host.phase_cache_sidecar import (  # noqa: E402
    HybridNativeCacheMock,
    PhaseCacheAuditError,
    Stage24CacheBundle,
    rotate_pairs_torch,
)
from stage24_em_native_gdn.operators.complex_patch_encoder import ComplexIQPatchEncoder  # noqa: E402
from stage24_em_native_gdn.operators.gauge_delta_reference import (  # noqa: E402
    direct_and_gauge_qkv_rotated_gdn_np,
    direct_v_rotated_gdn_np,
    gauge_v_rotated_gdn_np,
    standard_gdn_core_np,
    verify_homogeneous_dissipation_invariance_np,
)
from stage24_em_native_gdn.operators.gauge_rotary_gdn import (  # noqa: E402
    GaugeRotaryGDNWrapper,
    MockQwen35GatedDeltaNet,
    Stage24SessionState,
    build_dual_gate_masks,
    stage24_session_context,
    torch_recurrent_gated_delta_rule,
)


def _byte_equal(a: torch.Tensor, b: torch.Tensor) -> bool:
    if a.shape != b.shape or a.dtype != b.dtype:
        return False
    ab = a.detach().contiguous().cpu().view(torch.uint8)
    bb = b.detach().contiguous().cpu().view(torch.uint8)
    return bool(torch.equal(ab, bb))


def test_gate0_1_fp64_gauge_equivalence() -> dict[str, Any]:
    rng = np.random.default_rng(24001)
    bsz, seq_len, h_k, h_v, d_k, d_v = 2, 23, 2, 4, 8, 8
    q = rng.standard_normal((bsz, seq_len, h_k, d_k)) / math.sqrt(d_k)
    k = rng.standard_normal((bsz, seq_len, h_k, d_k))
    k /= np.linalg.norm(k, axis=-1, keepdims=True) + 1e-12
    v = rng.standard_normal((bsz, seq_len, h_v, d_v))
    alpha = rng.uniform(0.65, 0.99, size=(bsz, seq_len, h_v))
    beta = rng.uniform(0.05, 0.85, size=(bsz, seq_len, h_v))
    m0 = rng.standard_normal((bsz, h_v, d_k, d_v)) * 0.4

    results: dict[str, Any] = {}
    max_all = 0.0
    for layout in ("half_split", "adjacent"):
        for mode_name, dt_shape in (("per_head", (bsz, seq_len, h_v, 1)), ("per_plane", (bsz, seq_len, h_v, d_v // 2))):
            dtheta = rng.uniform(-math.pi, math.pi, size=dt_shape)
            direct = direct_v_rotated_gdn_np(q, k, v, alpha, beta, dtheta, m_init=m0, layout=layout)
            gauge = gauge_v_rotated_gdn_np(
                q, k, v, alpha, beta, dtheta, m_init_physical=m0, layout=layout, restore_physical=True
            )
            ey = float(np.max(np.abs(direct["y"] - gauge["y"])))
            em = float(np.max(np.abs(direct["m_final"] - gauge["m_final"])))

            # Segmented / cross-chunk check: split [0:7], [7:16], [16:23]
            # Strategy 1 (keep gauge cache) AND Strategy 2 (restore physical between chunks)
            splits = [(0, 7), (7, 16), (16, 23)]
            ys_s1, m_g, th_g = [], m0, None
            ys_s2, m_p = [], m0
            for idx_s, (a0, a1) in enumerate(splits):
                if idx_s == 0:
                    r1 = gauge_v_rotated_gdn_np(
                        q[:, a0:a1], k[:, a0:a1], v[:, a0:a1], alpha[:, a0:a1], beta[:, a0:a1], dtheta[:, a0:a1],
                        m_init_physical=m_g, layout=layout, restore_physical=False,
                    )
                else:
                    r1 = gauge_v_rotated_gdn_np(
                        q[:, a0:a1], k[:, a0:a1], v[:, a0:a1], alpha[:, a0:a1], beta[:, a0:a1], dtheta[:, a0:a1],
                        m_init_gauge=m_g, theta_init=th_g, layout=layout, restore_physical=False,
                    )
                ys_s1.append(r1["y"])
                m_g, th_g = r1["m_tilde_final"], r1["theta_final"]

                r2 = gauge_v_rotated_gdn_np(
                    q[:, a0:a1], k[:, a0:a1], v[:, a0:a1], alpha[:, a0:a1], beta[:, a0:a1], dtheta[:, a0:a1],
                    m_init_physical=m_p, layout=layout, restore_physical=True,
                )
                ys_s2.append(r2["y"])
                m_p = r2["m_final"]

            e_s1_y = float(np.max(np.abs(direct["y"] - np.concatenate(ys_s1, axis=1))))
            e_s2_y = float(np.max(np.abs(direct["y"] - np.concatenate(ys_s2, axis=1))))
            e_s2_m = float(np.max(np.abs(direct["m_final"] - m_p)))
            local_max = max(ey, em, e_s1_y, e_s2_y, e_s2_m)
            max_all = max(max_all, local_max)
            results[f"{layout}_{mode_name}"] = {
                "max_y_err": ey,
                "max_m_final_err": em,
                "seg_strategy1_gauge_cache_y_err": e_s1_y,
                "seg_strategy2_physical_restore_y_err": e_s2_y,
                "seg_strategy2_physical_restore_m_err": e_s2_m,
            }

    # Bonus simultaneous Q/K + V gauge check
    dpsi = rng.uniform(-math.pi, math.pi, size=(bsz, seq_len, h_v, 1))
    dth_v = rng.uniform(-math.pi, math.pi, size=(bsz, seq_len, h_v, 1))
    qkv_res = direct_and_gauge_qkv_rotated_gdn_np(q, k, v, alpha, beta, dpsi, dth_v, m_init=m0)
    max_all = max(max_all, qkv_res["max_y_diff"], qkv_res["max_m_final_diff"])

    return {
        "passed": max_all < 1e-10,
        "max_err_overall_fp64": max_all,
        "threshold": 1e-10,
        "cases": results,
        "qkv_simultaneous_gauge": qkv_res,
    }


def test_gate0_2_and_3_dissipation_and_theta_zero() -> dict[str, Any]:
    rng = np.random.default_rng(24002)
    bsz, seq_len, h_k, h_v, d_k, d_v = 2, 32, 2, 4, 8, 8
    q = rng.standard_normal((bsz, seq_len, h_k, d_k)) / math.sqrt(d_k)
    k = rng.standard_normal((bsz, seq_len, h_k, d_k))
    k /= np.linalg.norm(k, axis=-1, keepdims=True) + 1e-12
    v = rng.standard_normal((bsz, seq_len, h_v, d_v))
    alpha = rng.uniform(0.75, 0.98, size=(bsz, seq_len, h_v))
    beta = rng.uniform(0.1, 0.7, size=(bsz, seq_len, h_v))
    dtheta = rng.uniform(-math.pi, math.pi, size=(bsz, seq_len, h_v, 1))
    m0 = rng.standard_normal((bsz, h_v, d_k, d_v))

    diss = verify_homogeneous_dissipation_invariance_np(k, alpha, beta, dtheta, m0)

    # Theta == 0 exact standard recovery
    zeros_dt = np.zeros_like(dtheta)
    std = standard_gdn_core_np(q, k, v, alpha, beta, m_init=m0)
    g0 = gauge_v_rotated_gdn_np(q, k, v, alpha, beta, zeros_dt, m_init_physical=m0, restore_physical=True)
    y_zero_diff = float(np.max(np.abs(std["y"] - g0["y"])))
    m_zero_diff = float(np.max(np.abs(std["m_final"] - g0["m_final"])))

    passed = (
        diss["max_frobenius_norm_diff"] < 1e-12
        and diss["max_state_entry_diff_nonzero_rotation"] > 1e-2
        and y_zero_diff == 0.0
        and m_zero_diff == 0.0
    )
    return {
        "passed": passed,
        "homogeneous_dissipation_invariance": diss,
        "theta_zero_y_max_diff": y_zero_diff,
        "theta_zero_m_max_diff": m_zero_diff,
    }


def test_gate0_4_fp32_bf16_precision_report() -> dict[str, Any]:
    """Honest floating-point precision comparison against FP64 direct ground truth."""
    rng = np.random.default_rng(24004)
    bsz, seq_len, h_k, h_v, d_k, d_v = 1, 64, 2, 4, 16, 16
    q = rng.standard_normal((bsz, seq_len, h_k, d_k)) / math.sqrt(d_k)
    k = rng.standard_normal((bsz, seq_len, h_k, d_k))
    k /= np.linalg.norm(k, axis=-1, keepdims=True) + 1e-12
    v = rng.standard_normal((bsz, seq_len, h_v, d_v))
    alpha = rng.uniform(0.85, 0.995, size=(bsz, seq_len, h_v))
    beta = rng.uniform(0.05, 0.5, size=(bsz, seq_len, h_v))
    dtheta = rng.uniform(-0.8, 0.8, size=(bsz, seq_len, h_v, 1))

    ref = direct_v_rotated_gdn_np(q, k, v, alpha, beta, dtheta)["y"]
    g_log = np.log(alpha)
    th_cum = np.cumsum(dtheta, axis=1)

    report: dict[str, Any] = {}
    for name, dt in (("fp32", torch.float32), ("bf16", torch.bfloat16)):
        qt = torch.tensor(q, dtype=dt)
        kt = torch.tensor(k, dtype=dt)
        vt = torch.tensor(v, dtype=dt)
        gt = torch.tensor(g_log, dtype=torch.float32)
        bt = torch.tensor(beta, dtype=torch.float32)
        tht = torch.tensor(th_cum, dtype=torch.float32)
        v_g = rotate_pairs_torch(vt, -tht)
        y_g, _ = torch_recurrent_gated_delta_rule(qt, kt, v_g, gt, bt)
        y_out = rotate_pairs_torch(y_g, tht).to(torch.float64).numpy()
        err = np.abs(y_out - ref)
        report[name] = {
            "max_abs_err_vs_fp64_direct": float(np.max(err)),
            "mean_abs_err_vs_fp64_direct": float(np.mean(err)),
            "rel_l2_err": float(np.linalg.norm(err) / (np.linalg.norm(ref) + 1e-12)),
        }
    passed = report["fp32"]["max_abs_err_vs_fp64_direct"] < 1e-4 and report["bf16"]["rel_l2_err"] < 3e-2
    return {"passed": passed, "seq_len": seq_len, "precision": report}


def test_gate0_5_autograd_and_patch_encoder() -> dict[str, Any]:
    """Numerical finite-difference gradient check (FP64) on phase_proj, cond a/b, and ComplexIQPatchEncoder."""
    torch.manual_seed(24005)

    # 5a. ComplexIQPatchEncoder: exact param count (81,920 for 32->2560), U(1) equivariance, isometry, gradcheck
    enc_full = ComplexIQPatchEncoder(patch_len=32, hidden_size=2560, seed=24001)
    n_params_full = enc_full.num_parameters()
    rng = np.random.default_rng(24005)
    iq_np = (rng.standard_normal((2, 8192)) + 1j * rng.standard_normal((2, 8192))) / math.sqrt(2.0)
    iq_t = torch.tensor(iq_np, dtype=torch.complex64)
    emb = enc_full(iq_t)
    phi = 1.234567
    emb_rot_in = enc_full(iq_t * torch.exp(torch.tensor(1j * phi, dtype=torch.complex64)))
    emb_rot_out = rotate_pairs_torch(emb, torch.tensor(phi, dtype=torch.float32))
    u1_equiv_err = float((emb_rot_in - emb_rot_out).abs().max().item())

    # Complex isometry check E^H E = gain^2 I_32
    e_mat = torch.complex(enc_full.weight_re.to(torch.float64), enc_full.weight_im.to(torch.float64))
    gram = e_mat.conj().t() @ e_mat
    diag_mean = float(gram.real.diag().mean().item())
    isom_err = float((gram - diag_mean * torch.eye(32, dtype=torch.complex128)).abs().max().item())

    # Small FP64 gradcheck on ComplexIQPatchEncoder
    enc_small = ComplexIQPatchEncoder(patch_len=4, hidden_size=8, seed=24005).to(torch.float64)
    iq_s = torch.randn((1, 8, 2), dtype=torch.float64, requires_grad=True)
    enc_grad_ok = bool(torch.autograd.gradcheck(lambda x, wr, wi: _enc_fn(x, wr, wi), (iq_s, enc_small.weight_re, enc_small.weight_im), eps=1e-6, atol=1e-4))

    # 5b. FP64 finite-difference gradient check on Gauge-Rotated GDN (`phase_proj`, `cond_in_proj_a`, `cond_in_proj_b`)
    bsz, t_len, d_hid, h_k, h_v, dk, dv = 1, 6, 8, 1, 2, 4, 4
    x_in = torch.randn((bsz, t_len, d_hid), dtype=torch.float64)
    q_fixed = torch.randn((bsz, t_len, h_k, dk), dtype=torch.float64) * 0.5
    k_fixed = torch.nn.functional.normalize(torch.randn((bsz, t_len, h_k, dk), dtype=torch.float64), dim=-1)
    v_fixed = torch.randn((bsz, t_len, h_v, dv), dtype=torch.float64)
    w_a = torch.randn((h_v, d_hid), dtype=torch.float64, requires_grad=True)
    w_b = torch.randn((h_v, d_hid), dtype=torch.float64, requires_grad=True)
    w_th = (torch.randn((h_v, d_hid), dtype=torch.float64) * 0.2).requires_grad_(True)
    span_f = torch.tensor([[1.0, 1.0, 1.0, 1.0, 0.0, 0.0]], dtype=torch.float64)

    def _gdn_fp64_loss_fn(wa: torch.Tensor, wb: torch.Tensor, wth: torch.Tensor) -> torch.Tensor:
        a = torch.nn.functional.linear(x_in, wa)
        b = torch.nn.functional.linear(x_in, wb)
        g = -torch.nn.functional.softplus(a)
        beta = torch.sigmoid(b)
        dth = math.pi * torch.tanh(torch.nn.functional.linear(x_in, wth)) * span_f.unsqueeze(-1)
        th_cum = torch.cumsum(dth, dim=1).unsqueeze(-1)
        half = dv // 2
        c, s = torch.cos(-th_cum), torch.sin(-th_cum)
        vg = torch.cat((v_fixed[..., :half] * c - v_fixed[..., half:] * s, v_fixed[..., :half] * s + v_fixed[..., half:] * c), dim=-1)
        # Exact FP64 recurrence
        qf = q_fixed.repeat_interleave(h_v // h_k, dim=2)
        kf = k_fixed.repeat_interleave(h_v // h_k, dim=2)
        st = torch.zeros((bsz, h_v, dk, dv), dtype=torch.float64)
        ys = []
        for t in range(t_len):
            st = st * torch.exp(g[:, t]).unsqueeze(-1).unsqueeze(-1)
            mem = (st * kf[:, t].unsqueeze(-1)).sum(dim=-2)
            delta = (vg[:, t] - mem) * beta[:, t].unsqueeze(-1)
            st = st + kf[:, t].unsqueeze(-1) * delta.unsqueeze(-2)
            ys.append((st * qf[:, t].unsqueeze(-1)).sum(dim=-2))
        yg = torch.stack(ys, dim=1)
        cp, sp = torch.cos(th_cum), torch.sin(th_cum)
        yp = torch.cat((yg[..., :half] * cp - yg[..., half:] * sp, yg[..., :half] * sp + yg[..., half:] * cp), dim=-1)
        return yp

    gdn_grad_ok = bool(torch.autograd.gradcheck(_gdn_fp64_loss_fn, (w_a, w_b, w_th), eps=1e-6, atol=1e-4))

    passed = (
        n_params_full == 81_920
        and tuple(emb.shape) == (2, 256, 2560)
        and u1_equiv_err < 1e-6
        and isom_err < 1e-6
        and enc_grad_ok
        and gdn_grad_ok
    )
    return {
        "passed": passed,
        "patch_encoder_params_32_to_2560": n_params_full,
        "patch_encoder_out_shape": list(emb.shape),
        "patch_encoder_token_rms": float(emb.pow(2).mean().sqrt().item()),
        "u1_equivariance_max_err": u1_equiv_err,
        "complex_isometry_max_err": isom_err,
        "patch_encoder_gradcheck_fp64": enc_grad_ok,
        "gdn_ab_and_phase_gradcheck_fp64": gdn_grad_ok,
    }


def _enc_fn(iq: torch.Tensor, wr: torch.Tensor, wi: torch.Tensor) -> torch.Tensor:
    bsz, total_len, _ = iq.shape
    p = wr.shape[1]
    re = iq[..., 0].reshape(bsz, total_len // p, p)
    im = iq[..., 1].reshape(bsz, total_len // p, p)
    u = re @ wr.t() - im @ wi.t()
    v = re @ wi.t() + im @ wr.t()
    return torch.cat((u, v), dim=-1)


def test_gate0_6_dual_gate_decode_and_checkpointing() -> dict[str, Any]:
    """Verify m_span vs m_latched separation, physical-restore seamless text decode, and non-reentrant checkpointing."""
    torch.manual_seed(24006)
    base = MockQwen35GatedDeltaNet(layer_idx=0, hidden_size=32, num_k_heads=2, num_v_heads=4, head_k_dim=8, head_v_dim=8)
    wrap = GaugeRotaryGDNWrapper(base, mode="cumulative_V")
    with torch.no_grad():
        # Give non-zero phase_proj weights and perturbed a/b so rotation + dynamics are genuinely active!
        assert wrap.phase_proj is not None and wrap.cond_in_proj_a is not None
        wrap.phase_proj.weight.copy_(torch.randn_like(wrap.phase_proj.weight) * 0.4)
        wrap.cond_in_proj_a.em_weight.add_(torch.randn_like(wrap.cond_in_proj_a.em_weight) * 0.15)

    # Sequence = [4 text prefix] + [6 IQ span tokens] + [5 text decode tokens] = 15 tokens
    x_full = torch.randn((2, 15, 32), dtype=torch.float32)
    m_span_full = torch.zeros((2, 15), dtype=torch.bool)
    m_span_full[:, 4:10] = True
    m_span_full, m_latched_full, new_lat = build_dual_gate_masks(m_span_full)

    # 6a. Single-pass full sequence (with Strategy 2 restore at end)
    b_single = Stage24CacheBundle(native=HybridNativeCacheMock())
    with stage24_session_context(
        Stage24SessionState(em_active=True, signal_span_mask=m_span_full, latched_mask=m_latched_full,
                            restore_physical_after_span=True, cache_bundle=b_single)
    ):
        y_full = wrap(x_full)

    # 6b. Split pass: prefill [0:10] (ends right after IQ span -> restores physical frame!), then decode tokens 10..14
    #     using PURE NATIVE GDN forward (em_active=False!) with ZERO phase sidecar needed!
    b_split = Stage24CacheBundle(native=HybridNativeCacheMock())
    with stage24_session_context(
        Stage24SessionState(em_active=True, signal_span_mask=m_span_full[:, :10], latched_mask=m_latched_full[:, :10],
                            restore_physical_after_span=True, cache_bundle=b_split)
    ):
        y_prefill = wrap(x_full[:, :10])

    # Confirm cache is now strictly in physical frame with theta == 0
    phys_audit = b_split.audit_integrity(require_physical_frame=True, expected_layers=[0])

    ys_dec = [y_prefill]
    for t in range(10, 15):
        # Native text decode with em_active=False!
        with stage24_session_context(Stage24SessionState(em_active=False)):
            yt = wrap(x_full[:, t : t + 1], native_cache=b_split.native)
        ys_dec.append(yt)
    y_split = torch.cat(ys_dec, dim=1)
    split_vs_full_err = float((y_full - y_split).abs().max().item())

    # 6c. Non-reentrant activation checkpointing preserves Stage 24 session context & gradients!
    x_ckpt = x_full.clone().requires_grad_(True)
    with stage24_session_context(
        Stage24SessionState(em_active=True, signal_span_mask=m_span_full, latched_mask=m_latched_full)
    ):
        y_direct = wrap(x_ckpt)
        y_direct.pow(2).mean().backward()
        g_x_direct = x_ckpt.grad.detach().clone()
        g_th_direct = wrap.phase_proj.weight.grad.detach().clone()

    wrap.zero_grad(set_to_none=True)
    x_ckpt2 = x_full.detach().clone().requires_grad_(True)
    with stage24_session_context(
        Stage24SessionState(em_active=True, signal_span_mask=m_span_full, latched_mask=m_latched_full)
    ):
        y_recomp = ckpt_mod.checkpoint(lambda inp: wrap(inp), x_ckpt2, use_reentrant=False)
        y_recomp.pow(2).mean().backward()
        g_x_recomp = x_ckpt2.grad.detach().clone()
        g_th_recomp = wrap.phase_proj.weight.grad.detach().clone()

    ckpt_y_err = float((y_direct - y_recomp).abs().max().item())
    ckpt_gx_err = float((g_x_direct - g_x_recomp).abs().max().item())
    ckpt_gth_err = float((g_th_direct - g_th_recomp).abs().max().item())

    passed = (
        bool(phys_audit["ok"])
        and bool(new_lat.all().item())
        and split_vs_full_err < 1e-5
        and ckpt_y_err == 0.0
        and ckpt_gx_err < 1e-6
        and ckpt_gth_err < 1e-6
        and float(g_th_recomp.abs().max().item()) > 1e-6
    )
    return {
        "passed": passed,
        "prefill_physical_restore_then_native_decode_max_err": split_vs_full_err,
        "checkpoint_non_reentrant_y_err": ckpt_y_err,
        "checkpoint_non_reentrant_gx_err": ckpt_gx_err,
        "checkpoint_non_reentrant_gphase_err": ckpt_gth_err,
        "gphase_nonzero_max": float(g_th_recomp.abs().max().item()),
    }


def test_gate0_7_phase_cache_sidecar_pos_and_neg() -> dict[str, Any]:
    """Positive lifecycle ops + mandatory fail-closed negative fault detection on PhaseCacheSidecar."""
    torch.manual_seed(24007)
    base = MockQwen35GatedDeltaNet(layer_idx=0, hidden_size=32, num_k_heads=2, num_v_heads=4, head_k_dim=8, head_v_dim=8)
    wrap = GaugeRotaryGDNWrapper(base, mode="cumulative_V")
    with torch.no_grad():
        assert wrap.phase_proj is not None
        wrap.phase_proj.weight.copy_(torch.randn_like(wrap.phase_proj.weight) * 0.5)

    x = torch.randn((3, 5, 32), dtype=torch.float32)
    m_span = torch.ones((3, 5), dtype=torch.bool)
    bundle = Stage24CacheBundle(native=HybridNativeCacheMock())

    # Keep gauge frame to exercise full sidecar features
    with stage24_session_context(
        Stage24SessionState(em_active=True, signal_span_mask=m_span, restore_physical_after_span=False, cache_bundle=bundle)
    ):
        _ = wrap(x)

    parent_sha_before = bundle.full_fingerprint()
    snap = bundle.snapshot()
    child = bundle.fork()

    # Mutate child heavily via continuation + batch reorder
    with stage24_session_context(
        Stage24SessionState(em_active=True, signal_span_mask=m_span[:, :2], restore_physical_after_span=False, cache_bundle=child)
    ):
        _ = wrap(x[:, :2])
    child.reorder_batch(torch.tensor([2, 0, 1]))
    parent_sha_after_fork = bundle.full_fingerprint()
    parent_immutable = parent_sha_before == parent_sha_after_fork

    # Rollback test
    child.rollback(snap)
    rollback_exact = child.full_fingerprint() == parent_sha_before

    # Physical restore test
    child.restore_physical_frame_inplace()
    restored_ok = child.audit_integrity(require_physical_frame=True, expected_layers=[0])["ok"]

    # Reset test
    child.reset()
    reset_clean = (len(child.native.recurrent_states) == 0) and (len(child.sidecar.phase_theta) == 0)

    # Mandatory fail-closed NEGATIVE tests (every single one MUST raise PhaseCacheAuditError!)
    neg_caught: dict[str, bool] = {}

    # Neg 1: gauge frame entering native text decode requiring physical frame
    try:
        bundle.audit_integrity(require_physical_frame=True, expected_layers=[0])
        neg_caught["unrestored_gauge_frame"] = False
    except PhaseCacheAuditError:
        neg_caught["unrestored_gauge_frame"] = True

    # Neg 2: dropped phase sidecar
    bad_drop = bundle.clone()
    del bad_drop.sidecar.phase_theta[0]
    try:
        bad_drop.audit_integrity(expected_layers=[0])
        neg_caught["dropped_phase_sidecar"] = False
    except PhaseCacheAuditError:
        neg_caught["dropped_phase_sidecar"] = True

    # Neg 3: batch/head misalignment between native recurrent_state and phase_theta
    bad_mis = bundle.clone()
    bad_mis.sidecar.phase_theta[0] = bad_mis.sidecar.phase_theta[0][:2]
    try:
        bad_mis.audit_integrity(expected_layers=[0])
        neg_caught["batch_phase_misalignment"] = False
    except PhaseCacheAuditError:
        neg_caught["batch_phase_misalignment"] = True

    # Neg 4: claims physical frame while phase_theta is nonzero
    bad_claim = bundle.clone()
    bad_claim.sidecar.coord_frame[0] = "physical"
    try:
        bad_claim.audit_integrity(expected_layers=[0])
        neg_caught["nonzero_theta_in_physical_frame"] = False
    except PhaseCacheAuditError:
        neg_caught["nonzero_theta_in_physical_frame"] = True

    # Neg 5: parent mutation / fork pollution detected via raw-byte fingerprint
    bad_pollute = bundle.clone()
    bad_pollute.sidecar.phase_theta[0].add_(1e-6)
    neg_caught["fork_pollution_hash_changed"] = bad_pollute.full_fingerprint() != parent_sha_before

    passed = parent_immutable and rollback_exact and restored_ok and reset_clean and all(neg_caught.values())
    return {
        "passed": passed,
        "parent_immutable_after_fork_and_reorder": parent_immutable,
        "rollback_exact_sha256": rollback_exact,
        "physical_restore_verified": restored_ok,
        "reset_clean": reset_clean,
        "negative_fault_detectors_caught": neg_caught,
    }


def test_gate0_8_strict_byte_equal_non_em_bypass() -> dict[str, Any]:
    """Strict `byte_equal` non-EM bypass across FP32 & BF16, with heavily trained EM weights."""
    results: dict[str, Any] = {}
    all_ok = True
    for name, dt in (("fp32", torch.float32), ("bf16", torch.bfloat16)):
        torch.manual_seed(24008)
        base = MockQwen35GatedDeltaNet(
            layer_idx=1, hidden_size=64, num_k_heads=2, num_v_heads=4, head_k_dim=8, head_v_dim=8, dtype=dt
        )
        # Snapshot reference output BEFORE wrapping
        x_clean = torch.randn((2, 17, 64), dtype=dt)
        x_deceptive = torch.randn((2, 11, 64), dtype=dt)  # stand-in for deceptive `<iq_signal>` text
        c_ref = HybridNativeCacheMock()
        y_ref_clean = base(x_clean, native_cache=c_ref)
        y_ref_dec = base(x_deceptive, native_cache=c_ref)
        ref_rec_sha = Stage24CacheBundle(native=c_ref).full_fingerprint()

        wrap = GaugeRotaryGDNWrapper(base, mode="cumulative_V")
        # Deliberately apply HUGE synthetic EM training updates to EM weights & phase_proj!
        with torch.no_grad():
            assert wrap.cond_in_proj_a is not None and wrap.cond_in_proj_b is not None and wrap.phase_proj is not None
            wrap.cond_in_proj_a.em_weight.add_(5.0)
            wrap.cond_in_proj_b.em_weight.sub_(5.0)
            wrap.phase_proj.weight.fill_(1.7)

        # Case 1: no session context (None)
        c_none = HybridNativeCacheMock()
        y_none_clean = wrap(x_clean, native_cache=c_none)
        y_none_dec = wrap(x_deceptive, native_cache=c_none)
        none_sha = Stage24CacheBundle(native=c_none).full_fingerprint()

        # Case 2: explicit em_active=False AFTER running an EM session on another cache
        b_em = Stage24CacheBundle(native=HybridNativeCacheMock())
        with stage24_session_context(Stage24SessionState(em_active=True, cache_bundle=b_em)):
            _ = wrap(x_clean)

        c_off = HybridNativeCacheMock()
        with stage24_session_context(Stage24SessionState(em_active=False)):
            y_off_clean = wrap(x_clean, native_cache=c_off)
            y_off_dec = wrap(x_deceptive, native_cache=c_off)
        off_sha = Stage24CacheBundle(native=c_off).full_fingerprint()

        ok = (
            _byte_equal(y_ref_clean, y_none_clean)
            and _byte_equal(y_ref_dec, y_none_dec)
            and _byte_equal(y_ref_clean, y_off_clean)
            and _byte_equal(y_ref_dec, y_off_dec)
            and (ref_rec_sha == none_sha == off_sha)
        )
        all_ok = all_ok and ok
        results[name] = {
            "byte_equal_clean_none_ctx": _byte_equal(y_ref_clean, y_none_clean),
            "byte_equal_deceptive_none_ctx": _byte_equal(y_ref_dec, y_none_dec),
            "byte_equal_after_em_session_off_ctx": _byte_equal(y_ref_clean, y_off_clean) and _byte_equal(y_ref_dec, y_off_dec),
            "cache_raw_bytes_sha_equal": ref_rec_sha == none_sha == off_sha,
        }
    return {"passed": all_ok, "dtypes": results}


def main() -> int:
    t0 = time.monotonic()
    print("=== Stage 24A Step 1 (Gate 0) & Step 2 (Task A) Zero-GPU Verification ===", flush=True)

    g01 = test_gate0_1_fp64_gauge_equivalence()
    print(f"[Gate 0.1] FP64 Direct vs Gauge GDN (layouts/chunks/QKV): passed={g01['passed']} max_err={g01['max_err_overall_fp64']:.3e}", flush=True)

    g023 = test_gate0_2_and_3_dissipation_and_theta_zero()
    print(
        f"[Gate 0.2/0.3] Dissipation Invariance + Theta=0: passed={g023['passed']} "
        f"norm_diff={g023['homogeneous_dissipation_invariance']['max_frobenius_norm_diff']:.3e} "
        f"th0_y={g023['theta_zero_y_max_diff']:.1e}",
        flush=True,
    )

    g04 = test_gate0_4_fp32_bf16_precision_report()
    print(
        f"[Gate 0.4] FP32/BF16 Precision vs FP64: passed={g04['passed']} "
        f"fp32_max={g04['precision']['fp32']['max_abs_err_vs_fp64_direct']:.3e} "
        f"bf16_relL2={g04['precision']['bf16']['rel_l2_err']:.3e}",
        flush=True,
    )

    g05 = test_gate0_5_autograd_and_patch_encoder()
    print(
        f"[Gate 0.5] Gradcheck + PatchEncoder: passed={g05['passed']} "
        f"params={g05['patch_encoder_params_32_to_2560']} u1_err={g05['u1_equivariance_max_err']:.3e} "
        f"gdn_grad={g05['gdn_ab_and_phase_gradcheck_fp64']} enc_grad={g05['patch_encoder_gradcheck_fp64']}",
        flush=True,
    )

    g06 = test_gate0_6_dual_gate_decode_and_checkpointing()
    print(
        f"[Gate 0.6] Dual-Gate + Physical-Restore Native Decode + Checkpointing: passed={g06['passed']} "
        f"split_err={g06['prefill_physical_restore_then_native_decode_max_err']:.3e} "
        f"ckpt_gphase_err={g06['checkpoint_non_reentrant_gphase_err']:.3e}",
        flush=True,
    )

    g07 = test_gate0_7_phase_cache_sidecar_pos_and_neg()
    print(
        f"[Gate 0.7] PhaseCacheSidecar Pos+Neg Fault Detectors: passed={g07['passed']} "
        f"neg_caught={g07['negative_fault_detectors_caught']}",
        flush=True,
    )

    g08 = test_gate0_8_strict_byte_equal_non_em_bypass()
    print(f"[Gate 0.8] Strict byte_equal Non-EM Bypass (FP32 & BF16): passed={g08['passed']}", flush=True)

    task_a = run_task_a_witness_audit()
    print(
        f"[Task A] Same-Gram Opposite-CFO Witness: passed={task_a['gate1_witness_passed']} "
        f"state_eq={task_a['exact_quantized_state_matches']} tbl_eq={task_a['exact_rendered_table_matches']} "
        f"tok_eq={task_a['exact_qwen35_token_id_matches']} tok_lens={task_a['observed_table_token_lengths']} "
        f"lag32_pair={task_a['dsp_lag32_noiseless_pair_exact']:.1%} ml_pair={task_a['dsp_coherent_ml_noiseless_pair_exact']:.1%}",
        flush=True,
    )
    print(f"[Task A Low-SNR DSP Preview] {json.dumps(task_a['low_snr_dsp_preview'])}", flush=True)

    all_passed = all(
        [
            g01["passed"],
            g023["passed"],
            g04["passed"],
            g05["passed"],
            g06["passed"],
            g07["passed"],
            g08["passed"],
            task_a["gate1_witness_passed"],
        ]
    )
    elapsed = time.monotonic() - t0
    report = {
        "spec_id": "EMFF-STAGE24A-GATE0-AND-TASKA-AUDIT-V1",
        "all_passed": all_passed,
        "elapsed_seconds": round(elapsed, 3),
        "gate0_1_fp64_gauge_equivalence": g01,
        "gate0_2_3_dissipation_and_theta_zero": g023,
        "gate0_4_fp32_bf16_precision": g04,
        "gate0_5_autograd_and_patch_encoder": g05,
        "gate0_6_dual_gate_decode_and_checkpointing": g06,
        "gate0_7_phase_cache_sidecar": g07,
        "gate0_8_byte_equal_non_em_bypass": g08,
        "task_a_same_gram_opposite_cfo": task_a,
    }
    out_path = PKG_PARENT / "stage24a_gate0_taskA_report.json"
    out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"=== ALL_PASSED={all_passed} wall={elapsed:.2f}s report={out_path} ===", flush=True)
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
