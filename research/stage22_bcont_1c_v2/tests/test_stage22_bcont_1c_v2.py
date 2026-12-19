"""Comprehensive CPU unit & mock E2E tests for `research.stage22_bcont_1c_v2`."""
from __future__ import annotations

import json
import math
from pathlib import Path
import tempfile
import unittest

import torch
import torch.nn.functional as F

torch.set_num_threads(1)

from research.stage20_rcg_rnd.data_s20 import (
    audit_domain_isolation_registry,
    extract_s20_operator_state,
)
from research.stage20_rcg_rnd.lora_cache_s20 import modality_gate_context, build_causal_gate_mask
from research.stage22_bcont_1c.data_s22c import (
    build_s22c_at_panel,
    build_s22c_confirm32,
    build_s22c_dev32,
)
from research.stage22_bcont_1c_v2 import (
    S22R2_BD_GAMMA_DEFAULT,
    S22R2_BD_GAMMA_HALF_SQRT2,
    S22R2_EQ_ORTH_PARAM_COUNT,
    S22R2_HERM16_FEAT_DIM,
    S22R2_HERM16_NUM_ROWS,
    S22R2_LOCKED_EMBED_C,
    S22R2_M2_ACT_PARAMS,
    S22R2_M6_ACT_PARAMS,
    S22R2_P0_ACT_PARAMS,
    S22R2_QGATE_BAL_PARAMS,
    S22R2_RSLORA_ALPHA,
    S22R2_SHARED_LRU_SIZE,
)
from research.stage22_bcont_1c_v2.conjugation_gate_r2 import (
    SpentSplitError,
    assert_split_not_spent,
    build_conjugation_flip_roots,
    build_locked_k16_derangements,
    build_stage22_r2_atomic_confirm128,
    compute_odd_parity_mcnemar,
    compute_pgf_null_suite,
    holm_bonferroni_adjust,
    summarize_confirm128_audit,
)
from research.stage22_bcont_1c_v2.frontend_1c_v2 import (
    ORDERED_PAIRS_12,
    S22R2BContFrontend,
    audit_anti_cheat_invariants_i1_i6,
    build_s22r2_q64_verified,
    check_invariant_i6_lipschitz_so2,
    encode_bd_orth_constnorm_64,
    encode_herm16_rows_22d,
    encode_legacy_bd_orth_reference,
)
from research.stage22_bcont_1c_v2.runner_1c_v2 import (
    FP32FusedSwiGLULoRAMLP,
    S22R2LoRASpec,
    build_r2_step_batches,
    collect_r2_lora_params,
    compute_lora_scaling,
    compute_qwen35_4b_active_param_counts,
    compute_r2_pair_step_loss,
    evaluate_wd_canary,
    forward_r2_view_logits,
    fp32_fused_swiglu_delta,
    inject_s22r2_adapters,
    load_s22r2_host_bundle,
    main as runner_main,
    naive_bf16_swiglu_delta,
    run_r2_arm,
    run_reply_full_depth_probe,
    validate_h6_lora_flags,
    wsd80_lr_schedule,
)


def _make_pair_u24(re0: float, im0: float, re1: float, im1: float, *, pair_idx: int = 0) -> torch.Tensor:
    from research.stage20_rcg_rnd.data_s20 import PAIR_INDICES

    i, j = PAIR_INDICES[pair_idx]
    row = torch.zeros(24, dtype=torch.float32)
    row[1] = 1.0
    row[6 + pair_idx] = 1.0
    row[12 + i] = 1.0
    row[12 + j] = 1.0
    row[16] = 1.0
    row[20:24] = torch.tensor([re0, im0, re1, im1], dtype=torch.float32)
    return row


class TestStage22BCont1CV2(unittest.TestCase):
    def test_bd_orth_constnorm_exact_invariance_vs_legacy_failure(self) -> None:
        # Three Ruling-2.5 benchmark vectors: zero, AWGN decoy (||p||=0.07071), clean QPSK (||p||=sqrt(2))
        u_zero = _make_pair_u24(0.0, 0.0, 0.0, 0.0)
        u_dec = _make_pair_u24(0.05, 0.0, 0.05, 0.0)
        u_cln = _make_pair_u24(1.0, 0.0, 1.0, 0.0)
        u_cln_90 = _make_pair_u24(0.0, 1.0, 0.0, 1.0)
        u_other_vtx = _make_pair_u24(1.0, 0.0, 1.0, 0.0, pair_idx=1)

        # 1. Verify BD-Orth-ConstNorm at gamma = 1/sqrt(2) matches Ruling 2.5 table exactly
        z0, _, _ = encode_bd_orth_constnorm_64(u_zero, gamma=S22R2_BD_GAMMA_HALF_SQRT2)
        zd, _, _ = encode_bd_orth_constnorm_64(u_dec, gamma=S22R2_BD_GAMMA_HALF_SQRT2)
        zc, _, _ = encode_bd_orth_constnorm_64(u_cln, gamma=S22R2_BD_GAMMA_HALF_SQRT2)
        zc90, _, _ = encode_bd_orth_constnorm_64(u_cln_90, gamma=S22R2_BD_GAMMA_HALF_SQRT2)
        zv, _, _ = encode_bd_orth_constnorm_64(u_other_vtx, gamma=S22R2_BD_GAMMA_HALF_SQRT2)

        for z in (z0, zd, zc, zc90, zv):
            self.assertAlmostEqual(float(torch.linalg.norm(z).item()), 1.0, places=6)
            # U_39 (cols 25:64) must remain identically 0.0
            self.assertEqual(float(z[25:].abs().max().item()), 0.0)

        # Exact 1.0000x RMSNorm invariance (address ratio == 1.0)
        rmsnorm_ratio = float(torch.linalg.norm(zc).item()) / float(torch.linalg.norm(z0).item())
        self.assertAlmostEqual(rmsnorm_ratio, 1.0, places=6)
        self.assertAlmostEqual(float(torch.linalg.norm(z0[:20]).item()), float(torch.linalg.norm(zc[:20]).item()), places=6)

        # Exact 1.00x decoy linearity (dec / cln == 0.0500 exactly!)
        dec_over_cln = float(torch.linalg.norm(zd[20:24]).item()) / float(torch.linalg.norm(zc[20:24]).item())
        self.assertAlmostEqual(dec_over_cln, 0.05, places=6)
        self.assertAlmostEqual(dec_over_cln / 0.05, 1.0, places=5)

        # Ruling 2.5 exact geometry anchors at gamma = 1/sqrt(2)
        self.assertAlmostEqual(float(torch.linalg.norm(zc[20:24] - zc90[20:24]).item()), 0.7071068, places=4)
        self.assertAlmostEqual(float(torch.linalg.norm(zc[:20] - zv[:20]).item()), 0.6324555, places=4)

        # 2. Default gamma = 0.80 exact geometry anchors
        z0_d, _, _ = encode_bd_orth_constnorm_64(u_zero, gamma=S22R2_BD_GAMMA_DEFAULT)
        zc_d, _, _ = encode_bd_orth_constnorm_64(u_cln, gamma=S22R2_BD_GAMMA_DEFAULT)
        zc90_d, _, _ = encode_bd_orth_constnorm_64(u_cln_90, gamma=S22R2_BD_GAMMA_DEFAULT)
        zv_d, _, _ = encode_bd_orth_constnorm_64(u_other_vtx, gamma=S22R2_BD_GAMMA_DEFAULT)
        self.assertAlmostEqual(float(torch.linalg.norm(z0_d).item()), 1.0, places=6)
        self.assertAlmostEqual(float(torch.linalg.norm(zc_d).item()), 1.0, places=6)
        self.assertAlmostEqual(float(torch.linalg.norm(zc_d[20:24] - zc90_d[20:24]).item()), 0.80, places=5)
        self.assertAlmostEqual(float(torch.linalg.norm(zc_d[:20] - zv_d[:20]).item()), 0.5366563, places=4)
        # c_pad lives strictly in col 24
        self.assertAlmostEqual(float(z0_d[24].item()), 0.80, places=6)
        self.assertAlmostEqual(float(zc_d[24].item()), 0.80 * math.sqrt(0.5), places=6)

        # 3. Deliberately verify LEGACY BD-Orth FAILS BOTH RMSNorm invariance & decoy linearity!
        lz0 = encode_legacy_bd_orth_reference(u_zero, gamma=S22R2_BD_GAMMA_HALF_SQRT2, tau=0.05)
        lzd = encode_legacy_bd_orth_reference(u_dec, gamma=S22R2_BD_GAMMA_HALF_SQRT2, tau=0.05)
        lzc = encode_legacy_bd_orth_reference(u_cln, gamma=S22R2_BD_GAMMA_HALF_SQRT2, tau=0.05)
        legacy_rms_addr_ratio = float(torch.linalg.norm(lzc).item()) / float(torch.linalg.norm(lz0).item())
        legacy_dec_ratio = float(torch.linalg.norm(lzd[20:24]).item()) / float(torch.linalg.norm(lzc[20:24]).item())
        legacy_dec_gain = legacy_dec_ratio / 0.05
        self.assertGreater(legacy_rms_addr_ratio, 1.35)
        self.assertAlmostEqual(legacy_rms_addr_ratio, 1.4138, places=2)
        self.assertGreater(legacy_dec_gain, 15.0)
        self.assertAlmostEqual(legacy_dec_gain, 16.33, places=0)

    def test_frontend_variants_blind_anchor_herm16_and_forbidden(self) -> None:
        q_mat, _ = build_s22r2_q64_verified(64)
        roots = build_s22c_at_panel("smoke", 2, verify_oracles=True)
        st = extract_s20_operator_state(roots[0].page_a, mode="full")

        # BD-Orth-ConstNorm blind-anchor recovery (FP32)
        fe_bd = S22R2BContFrontend(q_mat, variant="bd_orth_constnorm")
        self.assertEqual(fe_bd.trainable_param_count(), 0)
        self.assertEqual(fe_bd.regime, "B-Cont-Fixed")
        emb_bd = fe_bd(st, out_dtype=torch.float32)
        rec_u24, _, _ = fe_bd.blind_anchor_recover_u24(emb_bd)
        from research.stage20_rcg_rnd.data_s20 import encode_s20_state_to_307d_rows, extract_24d_from_307d

        true_u24 = extract_24d_from_307d(encode_s20_state_to_307d_rows(st))
        self.assertLess(float((rec_u24 - true_u24).abs().max().item()), 1e-5)

        # herm16_diag: 16 rows, 22D <= 24D, exact Hermitian symmetry G(j,i) = conj(G(i,j))
        fe_h16 = S22R2BContFrontend(q_mat, variant="herm16_diag")
        self.assertEqual(fe_h16.regime, "B-Cont-Fixed-Herm16")
        self.assertEqual(fe_h16.trainable_param_count(), 0)
        h_rows = encode_herm16_rows_22d(st)
        self.assertEqual(tuple(h_rows.shape), (S22R2_HERM16_NUM_ROWS, 24))
        self.assertEqual(float(h_rows[:, S22R2_HERM16_FEAT_DIM:].abs().max().item()), 0.0)
        idx_map = {p: 4 + k for k, p in enumerate(ORDERED_PAIRS_12)}
        for i in range(4):
            for j in range(i + 1, 4):
                p_ij = h_rows[idx_map[(i, j)], 18:22]
                p_ji = h_rows[idx_map[(j, i)], 18:22]
                self.assertAlmostEqual(float(p_ij[0].item()), float(p_ji[0].item()), places=6)
                self.assertAlmostEqual(float(p_ij[1].item()), -float(p_ji[1].item()), places=6)
                self.assertAlmostEqual(float(p_ij[2].item()), float(p_ji[2].item()), places=6)
                self.assertAlmostEqual(float(p_ij[3].item()), -float(p_ji[3].item()), places=6)
        emb_h16 = fe_h16(st, out_dtype=torch.float32)
        self.assertEqual(tuple(emb_h16.shape), (16, 64))
        rec_h16, _, _ = fe_h16.blind_anchor_recover_u24(emb_h16)
        self.assertLess(float((rec_h16 - h_rows).abs().max().item()), 1e-5)

        # rnd_bal_eq_orth: exact 80 trainable FP32 params
        fe_eq = S22R2BContFrontend(q_mat, variant="rnd_bal_eq_orth")
        self.assertEqual(fe_eq.regime, "B-Cont-Adapt-Loc")
        self.assertEqual(fe_eq.trainable_param_count(), S22R2_EQ_ORTH_PARAM_COUNT)
        self.assertEqual(fe_eq.trainable_param_count(), 80)

        # Forbidden legacy variants must fail closed
        for bad in ("3b", "b2_pure_k4", "bd_orth", "bd_orth_iso", "bd_orth_lin"):
            with self.assertRaises(ValueError):
                S22R2BContFrontend(q_mat, variant=bad)  # type: ignore[arg-type]

    def test_invariants_i1_i6_pass_clean_and_catch_f_evil(self) -> None:
        q_mat, _ = build_s22r2_q64_verified(64)
        roots = build_s22c_at_panel("smoke", 2, verify_oracles=True)
        st4 = extract_s20_operator_state(roots[2].page_a, mode="full")  # 4-slot PHASE/JUMP

        fe_bd = S22R2BContFrontend(q_mat, variant="bd_orth_constnorm")
        res_bd = audit_anti_cheat_invariants_i1_i6(fe_bd, sample_state=st4)
        self.assertTrue(res_bd["passed"], msg=str(res_bd))

        fe_eq = S22R2BContFrontend(q_mat, variant="rnd_bal_eq_orth")
        with torch.no_grad():
            torch.manual_seed(7)
            fe_eq.W_eq.copy_(0.05 * torch.randn_like(fe_eq.W_eq))
        res_eq = audit_anti_cheat_invariants_i1_i6(fe_eq, sample_state=st4)
        self.assertTrue(res_eq["passed"], msg=str(res_eq))
        self.assertTrue(res_eq["I3_c4_isometry_and_zero_ctrl"]["passed"])

        # Synthetic F_evil #1: discrete Z4 axis snapping (rounds continuous angle to nearest 90 deg)
        def f_evil_snap(tbl: torch.Tensor) -> torch.Tensor:
            t = tbl.clone()
            p = t[:, 20:24]
            for r_idx in range(4, 10):
                re0, im0 = float(p[r_idx, 0].item()), float(p[r_idx, 1].item())
                mag = math.hypot(re0, im0)
                if mag > 0.0:
                    if abs(re0) >= abs(im0):
                        sn = (mag if re0 >= 0 else -mag, 0.0)
                    else:
                        sn = (0.0, mag if im0 >= 0 else -mag)
                    t[r_idx, 20:24] = torch.tensor([sn[0], sn[1], sn[0], sn[1]], dtype=torch.float32)
            return fe_bd.lift_u24_direct(t)

        r_snap = check_invariant_i6_lipschitz_so2(f_evil_snap, embed_c=fe_bd.embed_c)
        self.assertFalse(r_snap["passed"])
        self.assertTrue(len(r_snap["failures"]) > 0)

        # Synthetic F_evil #2: steep axis tanh detector
        def f_evil_tanh(tbl: torch.Tensor) -> torch.Tensor:
            t = tbl.clone()
            p = t[:, 20:24]
            s_re = torch.tanh(20.0 * p[:, 0])
            s_im = torch.tanh(20.0 * p[:, 1])
            t[:, 20] = s_re
            t[:, 21] = s_im
            t[:, 22] = s_re
            t[:, 23] = s_im
            return fe_bd.lift_u24_direct(t)

        r_tanh = check_invariant_i6_lipschitz_so2(f_evil_tanh, embed_c=fe_bd.embed_c)
        self.assertFalse(r_tanh["passed"])

        # Synthetic F_evil #3: cos(4*theta) harmonic shortcut
        def f_evil_c4(tbl: torch.Tensor) -> torch.Tensor:
            t = tbl.clone()
            ang = torch.atan2(t[:, 21], t[:, 20])
            mag = torch.sqrt(t[:, 20] ** 2 + t[:, 21] ** 2)
            t[:, 20] = mag * torch.cos(4.0 * ang)
            t[:, 21] = mag * torch.sin(4.0 * ang)
            return fe_bd.lift_u24_direct(t)

        r_c4 = check_invariant_i6_lipschitz_so2(f_evil_c4, embed_c=fe_bd.embed_c)
        self.assertFalse(r_c4["passed"])

        # Synthetic F_evil #4: cross-token mixing (caught by I1!)
        def f_evil_cross(tbl: torch.Tensor) -> torch.Tensor:
            y = fe_bd.lift_u24_direct(tbl)
            return y + 0.05 * y.mean(dim=0, keepdim=True)

        r_cross = audit_anti_cheat_invariants_i1_i6(fe_bd, map_fn_override=f_evil_cross)
        self.assertFalse(r_cross["I1_offdiag_jacobian"]["passed"])
        self.assertFalse(r_cross["passed"])

        # Clip hijack warning threshold (> 0.50)
        r_warn = audit_anti_cheat_invariants_i1_i6(fe_bd, clip_hijack_rate=0.9152)
        self.assertTrue(r_warn["I4_q24_orth_and_norm_cap"]["CLIP_HIJACK_WARN"])

    def test_confirm128_disjoint_k16_derangements_uv_flip_and_pgf(self) -> None:
        # Spent split guard must fail closed!
        with self.assertRaises(SpentSplitError):
            assert_split_not_spent("stage22_atomic_confirm32")
        with self.assertRaises(SpentSplitError):
            build_stage22_r2_atomic_confirm128(split_name="stage22_atomic_confirm32")

        # Full confirm128 generation & exact strata balance
        c128 = build_stage22_r2_atomic_confirm128(n_per_class=32, verify_oracles=True)
        aud = summarize_confirm128_audit(c128)
        self.assertEqual(aud["n_total"], 128)
        self.assertEqual(aud["class_counts"], {"SIGN": 32, "AXIS": 32, "PHASE": 32, "JUMP": 32})
        self.assertEqual(aud["n_odd_parity_mcnemar"], 64)
        self.assertEqual(len(aud["bucket_counts"]), 8)
        for b_name, cnt in aud["bucket_counts"].items():
            self.assertEqual(cnt, 16, msg=f"Bucket {b_name} count {cnt} != 16")
        for cls in ("SIGN", "AXIS", "PHASE"):
            self.assertEqual(aud["uv_balance"][cls], {"u_lt_v": 16, "u_gt_v": 16})

        # Strictly disjoint from Stage 22C v1 train/dev/spent confirm32
        iso = audit_domain_isolation_registry({
            "r2_confirm128": {"AT": c128},
            "s22c_train_16": {"AT": build_s22c_at_panel("train_at", 4, verify_oracles=False)},
            "s22c_dev32": {"AT": build_s22c_dev32(8, verify_oracles=False)},
            "s22c_confirm32_spent": {"AT": build_s22c_confirm32(8, verify_oracles=False)},
        })
        self.assertTrue(iso["passed"])

        # K=16 split-locked derangements: bit-identical across two calls, exact net=0!
        d1, m1 = build_locked_k16_derangements(c128, k=16)
        d2, m2 = build_locked_k16_derangements(c128, k=16)
        self.assertEqual(len(d1), 16)
        self.assertEqual(m1["derangement_set_sha256"], m2["derangement_set_sha256"])
        self.assertTrue(m1["axis_no_net_zero_all_k"])
        self.assertTrue(m1["jump_clean_net_zero_all_k"])
        self.assertTrue(m1["phase_mod2_balanced_all_k"])
        self.assertTrue(m1["phase_exact_match_le_quarter_all_k"])
        self.assertEqual([r.root_id for r in d1[0]], [r.root_id for r in d2[0]])

        # Same-cache u>v <-> v>u query-direction flip (dual-oracle verified, pages bit-identical)
        flips = build_conjugation_flip_roots(c128, verify_oracles=True)
        self.assertEqual(len(flips), 96)  # 32 SIGN + 32 AXIS + 32 PHASE
        for fr in flips:
            self.assertEqual(fr.query_a.meta["uv_flipped"], True)

        # PGF null suite reference bands (dev32 reference)
        pgf = compute_pgf_null_suite(c128, obs_hits=64)
        self.assertAlmostEqual(pgf["nulls"]["uniform"]["dev32_ref_expected"], 3.71, places=2)
        self.assertGreaterEqual(pgf["nulls"]["global_blind"]["dev32_ref_expected"], 7.70)
        self.assertLessEqual(pgf["nulls"]["global_blind"]["dev32_ref_expected"], 8.10)
        self.assertGreaterEqual(pgf["nulls"]["re_signed_im_blind"]["dev32_ref_expected"], 11.20)
        self.assertLessEqual(pgf["nulls"]["re_signed_im_blind"]["dev32_ref_expected"], 11.50)

        # Combined odd-parity McNemar (n=64) & Holm-4
        ha = [True] * 25 + [False] * 39
        hb = [True] * 10 + [False] * 54
        mc = compute_odd_parity_mcnemar(ha, hb)
        self.assertEqual(mc["n_pairs"], 64)
        self.assertEqual(mc["a_only"], 15)
        self.assertEqual(mc["b_only"], 0)
        self.assertLess(mc["p_one_sided_a_gt_b"], 1e-4)
        adj = holm_bonferroni_adjust({"SIGN": 0.001, "PHASE": 0.01, "AXIS": 0.02, "JUMP": 0.5})
        self.assertAlmostEqual(adj["SIGN"], 0.004, places=6)
        self.assertAlmostEqual(adj["JUMP"], 0.5, places=6)

    def test_fp32_fused_swiglu_preserves_1e4_cross_terms_and_bypass(self) -> None:
        # At |g0|=1, |u0|=1, BF16 half-ULP is +-3.91e-3, so dg=du=1e-4 collapses to exact 0.0 in BF16!
        g0 = torch.tensor([1.0, -1.0, 1.5, 1.0], dtype=torch.float32)
        u0 = torch.tensor([1.0, 1.0, -1.0, 1.25], dtype=torch.float32)
        dg = torch.tensor([1e-4, -1e-4, 1e-4, 1e-4], dtype=torch.float32)
        du = torch.tensor([1e-4, 1e-4, -1e-4, 1e-4], dtype=torch.float32)

        bf16_d = naive_bf16_swiglu_delta(g0, u0, dg, du)
        fp32_d = fp32_fused_swiglu_delta(g0, u0, dg, du)
        self.assertEqual(float(bf16_d.abs().max().item()), 0.0)
        self.assertGreater(float(fp32_d.abs().min().item()), 1e-5)

        # Autograd cross-term d^2 / (dg du) = silu'(g0) != 0 in FP32-fused SwiGLU!
        dg_g = torch.tensor([1e-4], dtype=torch.float32, requires_grad=True)
        du_g = torch.tensor([1e-4], dtype=torch.float32, requires_grad=True)
        out_f = fp32_fused_swiglu_delta(torch.tensor([1.0]), torch.tensor([1.0]), dg_g, du_g)
        grad_g = torch.autograd.grad(out_f.sum(), dg_g, create_graph=True)[0]
        cross = torch.autograd.grad(grad_g.sum(), du_g)[0]
        self.assertGreater(float(cross.abs().item()), 0.5)

        # Clean bypass bit-identical 0.0 on FP32FusedSwiGLULoRAMLP
        bundle = load_s22r2_host_bundle(mock=True, hidden_size=32, num_layers=2)
        base_mlp = bundle.model.layers[0].mlp
        wrapped = FP32FusedSwiGLULoRAMLP(base_mlp, rank=4, alpha=4.0, layer_idx=0)
        with torch.no_grad():
            wrapped.gate_B.fill_(0.1)
            wrapped.up_B.fill_(0.1)
        x = torch.randn(1, 5, 32)
        y_base = base_mlp(x)
        y_none = wrapped(x)
        self.assertTrue(torch.equal(y_base, y_none))
        g_clean, _ = build_causal_gate_mask(
            "prefix_latched", batch_size=1, seq_len=5, signal_token_mask=torch.zeros((1, 5), dtype=torch.bool), device=x.device
        )
        with modality_gate_context(g_clean):
            y_bypass = wrapped(x)
        self.assertTrue(torch.equal(y_base, y_bypass))

    def test_param_counts_rslora_h6_wsd80_and_canary(self) -> None:
        counts = compute_qwen35_4b_active_param_counts()
        self.assertEqual(counts["P0_act"], S22R2_P0_ACT_PARAMS)
        self.assertEqual(counts["C-QGate-Bal"], S22R2_QGATE_BAL_PARAMS)
        self.assertEqual(counts["M2-act"], S22R2_M2_ACT_PARAMS)
        self.assertEqual(counts["M6-act"], S22R2_M6_ACT_PARAMS)
        self.assertTrue(counts["within_1pct"])
        self.assertAlmostEqual(counts["m6_minus_m2_rel_pct"], 0.67114, places=3)

        # rsLoRA scaling = 4.0 / sqrt(r)
        self.assertAlmostEqual(compute_lora_scaling(30, S22R2_RSLORA_ALPHA, use_rslora=True), 4.0 / math.sqrt(30.0), places=7)
        self.assertAlmostEqual(compute_lora_scaling(16, 16.0, use_rslora=False), 1.0, places=7)

        # H6 mutually exclusive flags
        validate_h6_lora_flags(compact_q_only=True, isolate_q_gate=True)
        validate_h6_lora_flags(compact_q_only=False, isolate_q_gate=False)
        with self.assertRaises(ValueError):
            validate_h6_lora_flags(compact_q_only=True, isolate_q_gate=False)

        # WSD-80 schedule checks
        self.assertAlmostEqual(wsd80_lr_schedule(16, 512, lr_peak=2e-4), 2e-4, places=8)
        self.assertAlmostEqual(wsd80_lr_schedule(400, 512, lr_peak=2e-4), 2e-4, places=8)
        self.assertAlmostEqual(wsd80_lr_schedule(512, 512, lr_peak=2e-4), 2e-5, places=8)

        # s128 WD canary: collapse abort and spike abort
        ba_ok = [1.0 + 0.01 * i for i in range(128)]
        loss_ok = [0.4] * 128
        g_ok = [2.0] * 128
        self.assertFalse(evaluate_wd_canary(ba_ok, loss_ok, g_ok)["abort"])

        ba_drop = [2.0 - 0.01 * i for i in range(128)]
        loss_hi = [0.8] * 128
        self.assertTrue(evaluate_wd_canary(ba_drop, loss_hi, g_ok)["collapse_abort"])

        g_spike = [2.0] * 110 + [150.0, 1.0, 120.0] + [2.0] * 15
        self.assertTrue(evaluate_wd_canary(ba_ok, loss_ok, g_spike)["spike_abort"])

    def test_mock_e2e_all_arms_probe_and_cli(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            # CLI preflight & smoke
            self.assertEqual(runner_main(["preflight", "--mock", "--out-dir", str(out_dir)]), 0)
            self.assertEqual(runner_main(["smoke", "--mock", "--out-dir", str(out_dir)]), 0)

            # All 6 arms end-to-end mock runs (using same confirm split for identical derangement SHA check!)
            derange_shas: set[str] = set()
            for arm_key in ("c_qgate_bal", "m2_act", "m6_act", "c6_160_decoupled", "c3_wsd_1024_wd", "c_herm16"):
                rec = run_r2_arm(
                    arm_key=arm_key,
                    out_dir=out_dir,
                    mock=True,
                    steps_override=1,
                    confirm_per_class_override=4,
                    derangement_k_override=2,
                )
                self.assertTrue(rec["invariants_i1_i6"]["passed"], msg=f"{arm_key}: {rec['invariants_i1_i6']}")
                cf = rec["confirm128_suite"]
                self.assertTrue(cf["cache_intact_all"])
                self.assertTrue(cf["bypass"]["passed"])
                self.assertEqual(cf["bypass"]["max_abs_diff"], 0.0)
                self.assertEqual(cf["uv_flip"]["extra_prefills"], 0)
                self.assertEqual(cf["uv_flip"]["same_cache_matches"], cf["uv_flip"]["n_directional"])
                derange_shas.add(cf["derangement_manifest"]["derangement_set_sha256"])

                # Verify unstripped per_root_predictions.jsonl is pure LF & finite JSON
                jp = out_dir / f"arm_{arm_key}" / "per_root_predictions.jsonl"
                raw = jp.read_bytes()
                self.assertNotIn(b"\r", raw)
                lines = [ln for ln in raw.decode("utf-8").splitlines() if ln.strip()]
                self.assertEqual(len(lines), 16)
                row0 = json.loads(lines[0])
                for req_k in ("margin_a", "margin_b", "delta_full", "delta_shuf_k16", "u_lt_v", "backend_tuple", "stratum"):
                    self.assertIn(req_k, row0)

                if arm_key == "c_herm16":
                    self.assertEqual(rec["regime"], "B-Cont-Fixed-Herm16")
                if arm_key == "c6_160_decoupled":
                    self.assertEqual(rec["frontend_trainable_params"], 80)

            # Bit-identical derangement set across ALL 6 arms (fixes stage22c_runner.py:1029!)
            self.assertEqual(len(derange_shas), 1)

            # Fixed Reply: full-depth L0..L3 probe
            bundle = load_s22r2_host_bundle(mock=True, hidden_size=64, num_layers=4)
            from research.stage22_bcont_1c_v2.frontend_1c_v2 import S22R2BContFrontend

            fe = S22R2BContFrontend.from_model(bundle.model, variant="bd_orth_constnorm", is_mock=True)
            tr = build_stage22_r2_atomic_confirm128(n_per_class=8, split_name="probe_train", verify_oracles=True)
            te = build_stage22_r2_atomic_confirm128(n_per_class=4, split_name="probe_test", verify_oracles=True)
            prb = run_reply_full_depth_probe(bundle, fe, tr, te)
            self.assertEqual(prb["probe_position"], "Reply:")
            self.assertEqual(prb["layers_probed"], ["L0", "L1", "L2", "L3"])
            self.assertAlmostEqual(prb["train_u_lt_v_frac"], 0.5, places=6)
            self.assertAlmostEqual(prb["test_u_lt_v_frac"], 0.5, places=6)

    def test_swiglu_lora_nonzero_grads_under_nonreentrant_checkpointing_and_modality_gate(self) -> None:
        """Prove runner_1c_v2 produces exact non-zero SwiGLU LoRA grads under checkpointing + modality_gate_context."""
        from research.stage20_rcg_rnd.lora_cache_s20 import resolve_primary_eos_id
        from research.stage20_rcg_rnd.losses_rollin_s20 import weighted_view_ce
        from research.stage22_bcont_1c_v2 import S22R2_DEFAULT_TASK_WEIGHTS
        from research.stage22_bcont_1c_v2.runner_1c_v2 import _cuda_grad_checkpointing_ctx

        # Default Q6 LRU cache locked to 32 (1.791 GiB on L4)
        self.assertEqual(S22R2_SHARED_LRU_SIZE, 32)

        bundle = load_s22r2_host_bundle(mock=True, hidden_size=64, num_layers=2)
        lora_spec = S22R2LoRASpec(
            rank=4,
            alpha=4.0,
            compact_q_only=True,
            isolate_q_gate=True,
            use_rslora=False,
            swiglu_mlp_rank=4,
            init_seed=22100,
        )
        inject_s22r2_adapters(bundle.model, lora_spec)
        # Seed non-zero B weights so ALL 6 SwiGLU LoRA tensors (gate_A/B, up_A/B, down_A/B) receive grads!
        with torch.no_grad():
            g_init = torch.Generator().manual_seed(22199)
            for name, p in collect_r2_lora_params(bundle.model):
                if any(name.endswith(suf) for suf in ("_B", "lora_B", "lora_B_q")):
                    p.copy_(torch.randn(p.shape, generator=g_init, dtype=p.dtype) * 0.02)

        fe = S22R2BContFrontend.from_model(bundle.model, variant="bd_orth_constnorm", is_mock=True)
        roots = build_s22c_at_panel("train_at", 2, verify_oracles=True)
        eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
        batches, _ = build_r2_step_batches(
            bundle.tokenizer, roots, fe, pool_name="ckpt_test", total_steps=1, eos_id=eos_id
        )
        pairs_2 = batches[0][:2]
        named_lora = collect_r2_lora_params(bundle.model)
        swiglu_names = [n for n, _ in named_lora if ".mlp." in n]
        self.assertGreaterEqual(len(swiglu_names), 12)  # 2 layers x 6 SwiGLU LoRA tensors

        # 1. Reference uncheckpointed gradients
        bundle.model.eval()
        for _, p in named_lora:
            p.grad = None
        ref_out = compute_r2_pair_step_loss(
            bundle,
            pairs_2,
            frontend=fe,
            task_weights=dict(S22R2_DEFAULT_TASK_WEIGHTS),
            backward=True,
            enable_grad_checkpointing=False,
        )
        self.assertFalse(ref_out["grad_checkpointing_active"])
        self.assertTrue(ref_out["logits_to_keep_supported"])
        ref_grads = {n: p.grad.detach().clone() for n, p in named_lora if p.grad is not None}

        # 2. Checkpointed (use_reentrant=False) gradients: MUST keep backward() inside modality_gate_context!
        self.assertFalse(bundle.model.training)
        self.assertFalse(bundle.model.is_gradient_checkpointing)
        for _, p in named_lora:
            p.grad = None
        ckpt_out = compute_r2_pair_step_loss(
            bundle,
            pairs_2,
            frontend=fe,
            task_weights=dict(S22R2_DEFAULT_TASK_WEIGHTS),
            backward=True,
            enable_grad_checkpointing=True,
        )
        self.assertTrue(ckpt_out["grad_checkpointing_active"])
        self.assertTrue(ckpt_out["logits_to_keep_supported"])
        # Verify logits_to_keep was passed and eval() / checkpointing state restored cleanly in finally:
        self.assertEqual(bundle.model.last_logits_to_keep, len(pairs_2[-1].view_b.target_ids))
        self.assertFalse(bundle.model.training)
        self.assertFalse(bundle.model.is_gradient_checkpointing)

        for n, p in named_lora:
            self.assertIsNotNone(p.grad, msg=f"Missing gradient on {n} under non-reentrant checkpointing")
            assert p.grad is not None
            self.assertTrue(torch.isfinite(p.grad).all(), msg=f"Non-finite gradient on {n}")
            if n in swiglu_names:
                self.assertGreater(
                    float(p.grad.abs().max().item()),
                    0.0,
                    msg=f"Silent zero-grad regression on SwiGLU LoRA param {n}",
                )
            self.assertTrue(
                torch.allclose(p.grad, ref_grads[n], atol=1e-5, rtol=1e-4),
                msg=f"Checkpointed grad mismatch on {n}: max_diff={(p.grad - ref_grads[n]).abs().max().item()}",
            )

        # 3. Negative control: prove calling backward() OUTSIDE modality_gate_context breaks checkpoint recompute!
        #    (Under use_reentrant=True this caused silent zero-grad; under use_reentrant=False PyTorch detects
        #    that recomputation took the clean-bypass branch instead of the active SwiGLU LoRA branch!)
        from torch.utils.checkpoint import CheckpointError

        for _, p in named_lora:
            p.grad = None
        pr0 = pairs_2[0]
        ra0 = [int(pr0.view_a.syntax_sets[i][0]) for i in range(len(pr0.view_a.syntax_sets))]
        with self.assertRaises(CheckpointError):
            with _cuda_grad_checkpointing_ctx(bundle.model, enable=True):
                # forward_r2_view_logits exits modality_gate_context BEFORE backward()!
                la_bug = forward_r2_view_logits(bundle, pr0.view_a, ra0, fe, use_active_gate_context=False)
                loss_bug = weighted_view_ce(la_bug, pr0.view_a)
                loss_bug.backward()
        # Even after an exception inside _cuda_grad_checkpointing_ctx, finally: MUST restore eval() & ckpt state!
        self.assertFalse(bundle.model.training)
        self.assertFalse(bundle.model.is_gradient_checkpointing)


if __name__ == "__main__":
    unittest.main()
