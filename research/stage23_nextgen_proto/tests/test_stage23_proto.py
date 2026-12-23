"""CPU unit & saddle-breaking tests for Stage 23 `BiPrefix-GDN-v1` and `Track 1C-Raw`.

Runs strictly single-threaded (`torch.set_num_threads(1)`), zero network/GPU/Lean,
zero edits outside `research/stage23_nextgen_proto/`.
"""
from __future__ import annotations

import math
from pathlib import Path
import unittest

import torch

torch.set_num_threads(1)

from research.stage23_nextgen_proto import (
    DEFAULT_NOPE_SKEW_END,
    DEFAULT_NOPE_SKEW_START,
    STAGE23_ARCH_TAG,
    BiPrefixAttentionLayer,
    BiPrefixGDNConfig,
    BiPrefixGDNEMFF,
    EMFFBypassLatch,
    SkewBilinearNoPEAttention,
    StreamingCausalGDNLayer,
    Track1CRawClassifier,
    Track1CRawConfig,
    UnslicedHolonomyInjector,
    build_biprefix_attention_mask,
    build_symplectic_j_matrix,
    build_track1c_raw_split,
    compute_3point_wilson_loop,
    compute_unsliced_holonomy_features,
    karatsuba_conj_mul,
    run_track1c_raw_comparison,
    train_track1c_raw_arm,
)
from research.stage23_nextgen_proto.track1c_raw_karatsuba import (
    STRATUM_ACTIVE,
    STRATUM_NULL_68,
    STRATUM_POWER_68,
)


def _assert_all_finite(obj: object) -> None:
    if isinstance(obj, dict):
        for v in obj.values():
            _assert_all_finite(v)
    elif isinstance(obj, list):
        for v in obj:
            _assert_all_finite(v)
    elif isinstance(obj, float):
        assert math.isfinite(obj), f"Non-finite float found: {obj!r}"


class TestBiPrefixGDNEMFF(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)
        torch.manual_seed(2301)

    def test_config_validation_and_tags(self) -> None:
        cfg = BiPrefixGDNConfig()
        self.assertEqual(cfg.arch_tag, STAGE23_ARCH_TAG)
        self.assertEqual((cfg.nope_start, cfg.nope_end), (DEFAULT_NOPE_SKEW_START, DEFAULT_NOPE_SKEW_END))
        self.assertEqual(cfg.n_biprefix_layers, 3)

        with self.assertRaises(ValueError):
            BiPrefixGDNConfig(arch_tag="B-Cont-Fixed")
        with self.assertRaises(ValueError):
            BiPrefixGDNConfig(symmetric_only=True, use_skew_bilinear=True)
        with self.assertRaises(ValueError):
            BiPrefixGDNConfig(nope_start=64, nope_end=127)
        with self.assertRaises(ValueError):
            BiPrefixGDNConfig(head_dim=96, nope_start=64, nope_end=128)

    def test_symplectic_j_and_nope_skew_exact_wedge_product(self) -> None:
        j_mat = build_symplectic_j_matrix(64, dtype=torch.float64)
        self.assertEqual(tuple(j_mat.shape), (64, 64))
        eye64 = torch.eye(64, dtype=torch.float64)
        self.assertEqual(float((j_mat + j_mat.T).abs().max().item()), 0.0)
        self.assertEqual(float((j_mat @ j_mat + eye64).abs().max().item()), 0.0)

        attn = SkewBilinearNoPEAttention(
            d_model=32,
            head_dim=128,
            n_heads=2,
            nope_start=64,
            nope_end=128,
            use_skew_bilinear=True,
            symmetric_only=False,
        )
        q = torch.randn(3, 2, 7, 128)
        k = torch.randn(3, 2, 7, 128)
        scores = attn.compute_skew_scores(q, k)

        q_n = q[..., 64:128]
        k_n = k[..., 64:128]
        x1, y1 = q_n[..., :32], q_n[..., 32:]
        x2, y2 = k_n[..., :32], k_n[..., 32:]
        expected = (torch.matmul(x1, y2.transpose(-2, -1)) - torch.matmul(y1, x2.transpose(-2, -1))) / math.sqrt(64.0)
        self.assertLess(float((scores - expected).abs().max().item()), 1e-6)

        # Antisymmetry under Z2_rev swap (q <-> k) and zero diagonal for q == k.
        scores_rev = attn.compute_skew_scores(k, q)
        self.assertLess(float((scores + scores_rev.transpose(-2, -1)).abs().max().item()), 1e-6)
        self_scores = attn.compute_skew_scores(q, q)
        self.assertLess(float((self_scores + self_scores.transpose(-2, -1)).abs().max().item()), 1e-6)
        self.assertLess(float(torch.diagonal(self_scores, dim1=-2, dim2=-1).abs().max().item()), 1e-6)

        # Changing rotary channels [0:64] must not perturb NoPE [64:128] skew scores.
        q_rot = q.clone()
        q_rot[..., :64] = torch.randn_like(q_rot[..., :64])
        self.assertEqual(float((attn.compute_skew_scores(q_rot, k) - scores).abs().max().item()), 0.0)

    def test_symmetric_only_control_enforces_exact_symmetry(self) -> None:
        attn = SkewBilinearNoPEAttention(
            d_model=32,
            head_dim=128,
            n_heads=2,
            nope_start=64,
            nope_end=128,
            use_skew_bilinear=False,
            symmetric_only=True,
        )
        self.assertIsNone(attn.k_proj)
        self.assertIsNone(attn.skew_gate)
        x = torch.randn(2, 6, 32)
        sig_mask = torch.zeros((2, 6), dtype=torch.bool)
        sig_mask[:, 1:5] = True
        _, diag = attn(x, latch=EMFFBypassLatch(mode="active", sig_mask=sig_mask), return_diagnostics=True)
        self.assertEqual(diag["score_symmetry_max_abs"], 0.0)
        self.assertFalse(diag["bypassed"])

    def test_bypass_latch_is_byte_exact_identity(self) -> None:
        cfg = BiPrefixGDNConfig(
            d_model=32,
            head_dim=128,
            n_heads=1,
            n_gdn_heads=1,
            gdn_head_dim=16,
            n_biprefix_layers=3,
            n_gdn_layers=2,
            use_skew_bilinear=True,
            use_holonomy_injector=True,
            use_short_conv=True,
        )
        model = BiPrefixGDNEMFF(cfg)
        x = torch.randn(2, 8, 32)
        sig_mask = torch.zeros((2, 8), dtype=torch.bool)
        sig_mask[:, 2:6] = True
        wc = torch.complex(torch.randn(2, 1), torch.randn(2, 1))

        for latch in (
            None,
            EMFFBypassLatch(mode="frozen", sig_mask=sig_mask, holonomy_wc=wc),
            EMFFBypassLatch(mode="clean_bypass", sig_mask=sig_mask, holonomy_wc=wc),
        ):
            out = model(x, latch=latch)
            self.assertIs(out, x)
            self.assertEqual(float((out - x).abs().max().item()), 0.0)

        # Individual submodules also honor zero-touch bypass.
        bp = BiPrefixAttentionLayer(d_model=32, head_dim=128, n_heads=1)
        gdn = StreamingCausalGDNLayer(d_model=32, n_heads=1, head_dim=16)
        hol = UnslicedHolonomyInjector(32, zero_init=False)
        for mod in (bp, gdn, hol):
            out = mod(x, latch=EMFFBypassLatch(mode="clean_bypass", sig_mask=sig_mask, holonomy_wc=wc))
            self.assertIs(out, x)

    def test_biprefix_mask_ssys_immutability_and_query_blindness(self) -> None:
        cfg = BiPrefixGDNConfig(
            d_model=32,
            head_dim=128,
            n_heads=1,
            n_gdn_heads=1,
            gdn_head_dim=16,
            n_biprefix_layers=3,
            n_gdn_layers=1,
            use_skew_bilinear=True,
            use_holonomy_injector=False,
            use_short_conv=True,
        )
        model = BiPrefixGDNEMFF(cfg)
        model.eval()
        # Layout: [0:2]=S_sys, [2:6]=signal prefix, [6:8]=late query suffix.
        x = torch.randn(2, 8, 32)
        sig_mask = torch.zeros((2, 8), dtype=torch.bool)
        sig_mask[:, 2:6] = True
        latch = EMFFBypassLatch(mode="active", sig_mask=sig_mask)

        y_base = model(x, latch=latch)

        # 1) Query-blindness: mutating late query [6:8] cannot affect [0:6].
        x_qmod = x.clone()
        x_qmod[:, 6:, :] = x_qmod[:, 6:, :] + 5.0
        y_qmod = model(x_qmod, latch=latch)
        self.assertEqual(float((y_base[:, :6, :] - y_qmod[:, :6, :]).abs().max().item()), 0.0)

        # 2) S_sys immutability: mutating signal [2:6] cannot affect S_sys [0:2].
        x_smod = x.clone()
        x_smod[:, 5, :] = x_smod[:, 5, :] + 5.0
        y_smod = model(x_smod, latch=latch)
        self.assertEqual(float((y_base[:, :2, :] - y_smod[:, :2, :]).abs().max().item()), 0.0)

        # 3) Bidirectionality strictly inside signal prefix: mutating pos 5 changes pos 2.
        self.assertGreater(float((y_base[:, 2, :] - y_smod[:, 2, :]).abs().max().item()), 1e-4)

        # 4) All-False sig_mask falls back to pure causal: mutating pos 5 cannot change pos 2.
        causal_latch = EMFFBypassLatch(mode="active", sig_mask=torch.zeros((2, 8), dtype=torch.bool))
        y_c0 = model(x, latch=causal_latch)
        y_c1 = model(x_smod, latch=causal_latch)
        self.assertEqual(float((y_c0[:, :5, :] - y_c1[:, :5, :]).abs().max().item()), 0.0)

        # 5) Non-contiguous sig_mask rejected fail-closed.
        bad_mask = torch.zeros((1, 8), dtype=torch.bool)
        bad_mask[0, 1:3] = True
        bad_mask[0, 5:7] = True
        with self.assertRaises(ValueError):
            build_biprefix_attention_mask(bad_mask, 8, enforce_single_prefix_span=True)

    def test_streaming_causal_gdn_chunk_equivalence(self) -> None:
        x = torch.randn(2, 11, 24)
        latch = EMFFBypassLatch(mode="active")
        for use_conv in (False, True):
            gdn = StreamingCausalGDNLayer(
                d_model=24,
                n_heads=2,
                head_dim=12,
                use_short_conv=use_conv,
                short_conv_kernel=4,
            )
            gdn.eval()
            y_full, _ = gdn(x, latch=latch, return_state=True)

            state = gdn.init_state(2, dtype=x.dtype)
            c1, state = gdn(x[:, :3, :], latch=latch, state=state, return_state=True)
            c2, state = gdn(x[:, 3:7, :], latch=latch, state=state, return_state=True)
            c3, state = gdn(x[:, 7:, :], latch=latch, state=state, return_state=True)
            y_stream = torch.cat([c1, c2, c3], dim=1)
            self.assertLess(float((y_full - y_stream).abs().max().item()), 1e-5)

            # Strict causality check.
            x_fut = x.clone()
            x_fut[:, 6:, :] = x_fut[:, 6:, :] + 3.0
            y_fut = gdn(x_fut, latch=latch)
            self.assertEqual(float((y_full[:, :6, :] - y_fut[:, :6, :]).abs().max().item()), 0.0)

    def test_unsliced_holonomy_injector_and_3blk_qpsk_witness(self) -> None:
        # Exact 3blk-QPSK CURVED(+) and CURVED(-) positive witnesses.
        p0 = torch.tensor([[1.0 + 0.0j, 1.0 + 0.0j, 1.0 + 0.0j]], dtype=torch.complex128)
        p1_pos = torch.tensor([[1.0 + 0.0j, 0.0 + 1.0j, 1.0 + 0.0j]], dtype=torch.complex128)
        p1_neg = torch.tensor([[1.0 + 0.0j, 0.0 - 1.0j, 1.0 + 0.0j]], dtype=torch.complex128)
        p2 = torch.tensor([[1.0 + 0.0j, -1.0 + 0.0j, 1.0 + 0.0j]], dtype=torch.complex128)

        wc_pos = compute_3point_wilson_loop(p0, p1_pos, p2)
        wc_neg = compute_3point_wilson_loop(p0, p1_neg, p2)
        expected_pos = complex(3.0, 4.0) / 27.0
        self.assertLess(abs(complex(wc_pos.item()) - expected_pos), 1e-12)
        self.assertLess(abs(complex(wc_neg.item()) - expected_pos.conjugate()), 1e-12)

        feat_pos = compute_unsliced_holonomy_features(wc_pos)
        feat_neg = compute_unsliced_holonomy_features(wc_neg)
        self.assertAlmostEqual(float(feat_pos[0, 0].item()), 22.0 / 27.0, places=12)
        self.assertAlmostEqual(float(feat_pos[0, 1].item()), 1.0 / 9.0, places=12)
        self.assertAlmostEqual(float(feat_pos[0, 2].item()), 4.0 / 27.0, places=12)
        self.assertEqual(float((feat_pos[0, :2] - feat_neg[0, :2]).abs().max().item()), 0.0)
        self.assertAlmostEqual(float((feat_pos[0, 2] + feat_neg[0, 2]).item()), 0.0, places=12)

        # Closed loop W_c = 1+0j -> (0, 1, 0).
        feat_one = compute_unsliced_holonomy_features(torch.tensor([1.0 + 0.0j]))
        self.assertEqual(float((feat_one[0] - torch.tensor([0.0, 1.0, 0.0])).abs().max().item()), 0.0)

        # Zero loop W_c = 0+0j -> (1, 0, 0) with exact finite gradients:
        # d(1 - |W_c|)/d(W_c) = (0, 0) and d(Re + Im)/d(Re, Im) = (1, 1).
        wc_zero = torch.zeros((2, 2), dtype=torch.float32, requires_grad=True)
        feat_zero = compute_unsliced_holonomy_features(wc_zero)
        self.assertEqual(float((feat_zero[0] - torch.tensor([1.0, 0.0, 0.0])).abs().max().item()), 0.0)
        feat_zero[..., 0].sum().backward(retain_graph=True)
        assert wc_zero.grad is not None
        self.assertTrue(bool(torch.isfinite(wc_zero.grad).all().item()))
        self.assertEqual(float(wc_zero.grad.abs().max().item()), 0.0)
        wc_zero.grad = None
        feat_zero.sum().backward()
        assert wc_zero.grad is not None
        self.assertTrue(bool(torch.isfinite(wc_zero.grad).all().item()))
        self.assertEqual(float((wc_zero.grad - torch.ones_like(wc_zero)).abs().max().item()), 0.0)

        # Forbid dd_unit and unsigned-only bottlenecks.
        with self.assertRaises(ValueError):
            compute_3point_wilson_loop(p0, p1_pos, p2, use_dd_unit=True)
        with self.assertRaises(ValueError):
            compute_unsliced_holonomy_features(wc_pos, use_dd_unit=True)
        with self.assertRaises(ValueError):
            compute_unsliced_holonomy_features(wc_pos, unsigned_only=True)

        # Injector metadata, bias-free projection, zero-init identity, non-zero grad.
        inj = UnslicedHolonomyInjector(16, zero_init=True)
        self.assertEqual(inj.arch_tag, STAGE23_ARCH_TAG)
        self.assertEqual(inj.tier, "Tier-2-Explicit-Holonomy")
        self.assertFalse(inj.uses_dd_unit)
        self.assertFalse(inj.uses_unsigned_only)
        self.assertIsNone(inj.proj.bias)

        x = torch.randn(1, 4, 16)
        sig_mask = torch.tensor([[False, True, True, False]])
        latch = EMFFBypassLatch(mode="active", sig_mask=sig_mask, holonomy_wc=wc_pos.to(torch.complex64))
        out = inj(x, latch=latch)
        self.assertEqual(float((out - x).abs().max().item()), 0.0)
        out.sum().backward()
        assert inj.proj.weight.grad is not None
        self.assertGreater(float(inj.proj.weight.grad.abs().max().item()), 0.0)


class TestTrack1CRawKaratsuba(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_karatsuba_identity_and_no_vdot_in_source(self) -> None:
        torch.manual_seed(2302)
        xu, yu = torch.randn(32, 8, dtype=torch.float64), torch.randn(32, 8, dtype=torch.float64)
        xv, yv = torch.randn(32, 8, dtype=torch.float64), torch.randn(32, 8, dtype=torch.float64)
        re, im = karatsuba_conj_mul(xu, yu, xv, yv)
        exact = torch.complex(xu, yu).conj() * torch.complex(xv, yv)
        self.assertLess(float((re - exact.real).abs().max().item()), 1e-13)
        self.assertLess(float((im - exact.imag).abs().max().item()), 1e-13)

        re_r, im_r = karatsuba_conj_mul(xv, yv, xu, yu)
        self.assertLess(float((re - re_r).abs().max().item()), 1e-13)
        self.assertLess(float((im + im_r).abs().max().item()), 1e-13)

        # Ensure benchmark source contains zero pre-correlation vdot calls.
        src = Path(__file__).resolve().parents[1].joinpath("track1c_raw_karatsuba.py").read_text(encoding="utf-8")
        self.assertNotIn("np.vdot(", src)
        self.assertNotIn("torch.vdot(", src)

    def test_dataset_twins_and_z2_rev_invariants(self) -> None:
        batch = build_track1c_raw_split(
            n_active_pairs=32,
            n_power_ctrl=68,
            n_null_ctrl=68,
            burst_len=4,
            seed=23009,
        )
        self.assertEqual(tuple(batch.iq_tokens.shape), (32 * 2 + 68 + 68, 8, 2))
        act = batch.strata == STRATUM_ACTIVE
        pwr = batch.strata == STRATUM_POWER_68
        nul = batch.strata == STRATUM_NULL_68

        # Matched power between ACTIVE and POWER_68; zero chirality on POWER_68 and NULL_68.
        self.assertLess(
            abs(float(batch.power_truth[act].mean().item()) - float(batch.power_truth[pwr].mean().item())),
            1e-5,
        )
        self.assertLess(float(batch.im_truth[pwr].abs().max().item()), 1e-6)
        self.assertEqual(float(batch.im_truth[nul].abs().max().item()), 0.0)
        self.assertEqual(float(batch.iq_tokens[nul].abs().max().item()), 0.0)

        # Exact Z2_rev paired reversal across forward/backward twins.
        for pid in range(32):
            idxs = torch.nonzero(batch.pair_ids == pid, as_tuple=False).squeeze(-1)
            self.assertEqual(int(idxs.numel()), 2)
            i0, i1 = int(idxs[0].item()), int(idxs[1].item())
            self.assertEqual(int(batch.labels[i0].item()) + int(batch.labels[i1].item()), 1)
            self.assertLess(abs(float(batch.re_truth[i0].item() - batch.re_truth[i1].item())), 1e-6)
            self.assertLess(abs(float(batch.im_truth[i0].item() + batch.im_truth[i1].item())), 1e-6)

        cfg = Track1CRawConfig(readout_mode="full_biprefix_gdn")
        clf = Track1CRawClassifier(cfg, arm="biprefix_skew")
        self.assertIsNone(clf.iq_proj.bias)
        self.assertIsNone(clf.head.bias)
        assert clf.backbone is not None
        self.assertIsNone(clf.backbone.holonomy_injector)
        _, latch = clf.embed_sequence(batch.iq_tokens[:2])
        self.assertIsNone(latch.holonomy_wc)

    def test_skew_bilinear_breaks_z2_rev_saddle_vs_sym_only(self) -> None:
        cfg = Track1CRawConfig(
            burst_len=4,
            n_train_active_pairs=256,
            n_test_active_pairs=96,
            n_train_power_ctrl=128,
            n_train_null_ctrl=128,
            n_test_power_ctrl=68,
            n_test_null_ctrl=68,
            d_model=32,
            head_dim=128,
            n_heads=1,
            nope_start=64,
            nope_end=128,
            readout_mode="attn_kernel",
            steps=200,
            batch_size=64,
            lr=8e-3,
            seed=23001,
        )
        report = run_track1c_raw_comparison(cfg, include_unconstrained_dot=True)
        _assert_all_finite(report)
        self.assertTrue(report["distinct_from_z_corr_track1c"])
        self.assertEqual(report["arch_tag"], STAGE23_ARCH_TAG)

        skew = report["arms"]["biprefix_skew"]
        sym = report["arms"]["sym_only_ctrl"]
        dot = report["arms"]["unconstrained_dot_ctrl"]

        # Exact saddle escape at step 1 despite skew_gate initialized to 0.0.
        self.assertGreater(skew["step1_skew_gate_grad_norm"], 0.0)
        # Skew-bilinear solves raw I/Q conjugation cleanly with matched controls.
        self.assertGreaterEqual(skew["active_binary_acc"], 0.95)
        self.assertGreaterEqual(skew["strict_pair_acc"], 0.90)
        self.assertGreaterEqual(skew["z2_flip_rate"], 0.95)
        self.assertGreaterEqual(skew["power_68"]["abstain_acc"], 0.90)
        self.assertEqual(skew["null_68"]["abstain_acc"], 1.0)
        # Symmetric-only attention control stays near chance on Z2_rev odd parity.
        self.assertLessEqual(sym["active_binary_acc"], 0.62)
        self.assertLessEqual(sym["strict_pair_acc"], 0.30)
        # Unconstrained dot-attention metric sanity (finite & reported transparently).
        self.assertGreaterEqual(dot["active_binary_acc"], 0.0)
        self.assertLessEqual(dot["active_binary_acc"], 1.0)

    def test_full_biprefix_gdn_stack_smoke(self) -> None:
        cfg = Track1CRawConfig(
            burst_len=4,
            n_train_active_pairs=32,
            n_test_active_pairs=16,
            n_train_power_ctrl=16,
            n_train_null_ctrl=16,
            n_test_power_ctrl=16,
            n_test_null_ctrl=16,
            d_model=32,
            head_dim=128,
            n_heads=1,
            n_gdn_heads=1,
            gdn_head_dim=16,
            n_biprefix_layers=1,
            n_gdn_layers=1,
            readout_mode="full_biprefix_gdn",
            steps=5,
            batch_size=16,
            lr=5e-3,
            seed=23077,
        )
        tr = build_track1c_raw_split(
            n_active_pairs=cfg.n_train_active_pairs,
            n_power_ctrl=cfg.n_train_power_ctrl,
            n_null_ctrl=cfg.n_train_null_ctrl,
            burst_len=cfg.burst_len,
            seed=cfg.seed,
        )
        te = build_track1c_raw_split(
            n_active_pairs=cfg.n_test_active_pairs,
            n_power_ctrl=cfg.n_test_power_ctrl,
            n_null_ctrl=cfg.n_test_null_ctrl,
            burst_len=cfg.burst_len,
            seed=cfg.seed + 101,
        )
        res = train_track1c_raw_arm(cfg, arm="biprefix_skew", train_batch=tr, test_batch=te)
        _assert_all_finite(res)
        self.assertGreater(res["step1_skew_gate_grad_norm"], 0.0)


if __name__ == "__main__":
    unittest.main()
