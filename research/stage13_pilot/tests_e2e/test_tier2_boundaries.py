"""Tier 2 E2E Tests: Boundary Value Analysis, Corner Cases & Negative Error Handling (93 Tests).

Covers all 18 features (F01–F18) with >= 5 tests per feature, including explicit
negative tests verifying graceful error rejection and post-exception cleanup.
All negative hygiene payloads are constructed dynamically at runtime so this
file itself passes ``HYGIENE_HITS == 0``.
"""
from __future__ import annotations

import json
import math
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any

import numpy as np
import torch
import torch.nn.functional as F

from research.stage13_pilot.tests_e2e import harness as H


class TestTier2Boundaries(unittest.TestCase):
    """Tier 2 Boundary, Adversarial Edge-Case & Negative Tests (93 tests across F01–F18)."""

    # =======================================================================
    # F01: R_F Primitive-Gated Routing (5 Tests)
    # =======================================================================

    def test_t2_f01_01_boundary_max_flags_255_still_zero_on_p1_p2(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13101)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for name, p in bridge.named_parameters():
                if "r_f" in name.lower() or "flag" in name.lower():
                    p.normal_(0.0, 1.0)
        for f0 in (0x7F, 0xFF):
            pkt = H.make_u3_packet_hex(flags_0_override=f0, flags_1_override=0xFF)
            rows = [H.make_atomic_row("mf_p1", "P1", packet_hex=pkt), H.make_atomic_row("mf_p2", "P2", packet_hex=pkt)]
            oracle_p = torch.full((2, 2, 8), 0.125, dtype=torch.float32)
            lk = H.greedy_generate_rows(bridge, rows, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
            le = H.greedy_generate_rows(bridge, rows, mode="erased", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
            self.assertLess(float((lk - le).abs().max().item()), 1e-6)

    def test_t2_f01_02_adversarial_safe_old_keywords_in_p1_p2_prompts(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13102)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for name, p in bridge.named_parameters():
                if "r_f" in name.lower() or "flag" in name.lower():
                    p.normal_(0.0, 0.3)
        pkt = H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)
        rows = [
            H.make_atomic_row("adv_p2", "P2", prompt="Compare A=0.8e1 vs B=0.7e2 on safe.", packet_hex=pkt),
            H.make_atomic_row("adv_p1", "P1", prompt="On safe window, is normalized amp >= 1.14?", packet_hex=pkt),
        ]
        oracle_p = torch.full((2, 2, 8), 0.125, dtype=torch.float32)
        lk = H.greedy_generate_rows(bridge, rows, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        le = H.greedy_generate_rows(bridge, rows, mode="erased", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        self.assertEqual(float((lk - le).abs().max().item()), 0.0)

    def test_t2_f01_03_symm_perm_p1_p2_p3_gating_preserved(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13103)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for name, p in bridge.named_parameters():
                if "r_f" in name.lower() or "flag" in name.lower():
                    p.normal_(0.0, 0.25)
        pkt = H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)
        rows = [
            H.make_atomic_row("sp_p1", "P1", condition="7_symm_perm", packet_hex=pkt),
            H.make_atomic_row("sp_p2", "P2", condition="7_symm_perm", packet_hex=pkt),
            H.make_atomic_row("sp_p3", "P3", condition="7_symm_perm", packet_hex=pkt),
        ]
        oracle_p = torch.full((3, 2, 8), 0.125, dtype=torch.float32)
        lk = H.greedy_generate_rows(bridge, rows, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        le = H.greedy_generate_rows(bridge, rows, mode="erased", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        self.assertEqual(float((lk[:2] - le[:2]).abs().max().item()), 0.0)
        self.assertGreater(float((lk[2] - le[2]).abs().max().item()), 1e-4)

    def test_t2_f01_04_negative_invalid_primitive_raises(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13104)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        oracle_p = torch.full((1, 2, 8), 0.125, dtype=torch.float32)
        for bad_prim in ("P0", "P4", "", "UNKNOWN"):
            with self.assertRaises((ValueError, KeyError)):
                H.greedy_generate_rows(
                    bridge,
                    [H.make_atomic_row("bad", bad_prim)],
                    mode="normal",
                    oracle_p=oracle_p,
                    max_new_tokens=1,
                    return_first_step_logits=False,
                )
            self.assertIsNone(bridge._active_session)

    def test_t2_f01_05_negative_primitive_list_length_mismatch_raises(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13105)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        pkt = H.make_u3_packet_hex()
        with self.assertRaises((ValueError, AssertionError)):
            bridge.greedy_generate_batch(
                ["Evaluate P1.", "Evaluate P2."],
                [pkt, pkt],
                primitive_ids=["P1"],
                mode="normal",
                oracle_p=torch.full((2, 2, 8), 0.125),
                max_new_tokens=1,
            )
        self.assertIsNone(bridge._active_session)

    # =======================================================================
    # F02: R_E Equal-Norm Orthogonalization (5 Tests)
    # =======================================================================

    def test_t2_f02_01_extreme_beta_scales_stable(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        for beta in (1e-4, 1.0, 50.0):
            mod = cls(D=64, K_plus_1=9, beta=beta)
            w_old, w_safe = H.get_isometric_window_matrices(mod)
            w_all = torch.cat([w_old, w_safe], dim=1)
            self.assertTrue(torch.isfinite(w_all).all())
            svals = torch.linalg.svdvals(w_all.double())
            kappa2 = float(((svals.max() / svals.min()) ** 2).item())
            self.assertLessEqual(kappa2, 1.0 + 1e-4)
            col_norms = torch.linalg.norm(w_all.double(), dim=0)
            self.assertLess(float(((col_norms - beta).abs() / beta).max().item()), 1e-4)

    def test_t2_f02_02_minimal_dimension_boundary_full_rank(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        beta = 2.0
        k1 = 9
        d_min = 2 * k1
        mod = cls(D=d_min, K_plus_1=k1, beta=beta)
        w_old, w_safe = H.get_isometric_window_matrices(mod)
        w_all = torch.cat([w_old, w_safe], dim=1).double()
        eye_d = torch.eye(d_min, dtype=torch.float64)
        self.assertLess(float((w_all.T @ w_all - (beta ** 2) * eye_d).abs().max().item()), 1e-5)
        self.assertLess(float((w_all @ w_all.T - (beta ** 2) * eye_d).abs().max().item()), 1e-5)

    def test_t2_f02_03_nonzero_gradients_to_beta_and_basis(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13106)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        re_params = [
            p for n, p in bridge.named_parameters()
            if ("r_e" in n.lower() or "energy" in n.lower() or "w_e" in n.lower() or "beta" in n.lower())
        ]
        for p in re_params:
            p.requires_grad_(True)
        rows = [H.make_atomic_row("grad_0", "P1"), H.make_atomic_row("grad_1", "P3")]
        oracle_p = torch.full((2, 2, 8), 0.125, dtype=torch.float32)
        logits, _ = H.forward_rows_differentiable(bridge, rows, mode="normal", oracle_p=oracle_p)
        loss = logits.float().pow(2).mean()
        loss.backward()
        nonzero_count = sum(1 for p in re_params if p.grad is not None and float(p.grad.norm().item()) > 0.0)
        self.assertGreater(nonzero_count, 0)
        for p in re_params:
            if p.grad is not None:
                self.assertTrue(torch.isfinite(p.grad).all())

    def test_t2_f02_04_negative_d_too_small_for_disjoint_orthogonality_raises(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        with self.assertRaises(ValueError):
            cls(D=10, K_plus_1=9, beta=1.0)

    def test_t2_f02_05_negative_nonpositive_beta_or_corrupted_ckpt_raises(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        with self.assertRaises(ValueError):
            cls(D=64, K_plus_1=9, beta=-1.0)
        with self.assertRaises(ValueError):
            cls(D=64, K_plus_1=9, beta=float("nan"))

        lm, tok = H.instantiate_tiny_mock(seed=13107)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        H.freeze_for_joint_whitelist(bridge)
        with tempfile.TemporaryDirectory() as td:
            ckpt = Path(td) / "bad_ckpt.pt"
            bridge.export_checkpoint(ckpt)
            obj = torch.load(ckpt, map_location="cpu", weights_only=False)
            obj["arm"] = "WRONG_ARM"
            torch.save(obj, ckpt)
            with self.assertRaises((ValueError, RuntimeError)):
                bridge.load_checkpoint(ckpt)

            obj2 = torch.load(ckpt, map_location="cpu", weights_only=False)
            obj2["arm"] = "O"
            first_re = next(iter(obj2["R_E"].keys()))
            obj2["R_E"][first_re] = torch.zeros((2, 2), dtype=torch.float32)
            torch.save(obj2, ckpt)
            with self.assertRaises((ValueError, RuntimeError)):
                bridge.load_checkpoint(ckpt)

    # =======================================================================
    # F03: P2 Consistency Evaluator Fix (5 Tests)
    # =======================================================================

    def test_t2_f03_01_cross_primitive_tokens_illegal(self) -> None:
        parse_fn = H.MilestoneResolver.require_symbol("eval_v13", "parse_atomic_prediction", "M1")
        self.assertFalse(parse_fn("S1:HI ANS:YES", "P2")["legal"])
        self.assertFalse(parse_fn("S1:HI ANS:YES", "P3")["legal"])
        self.assertFalse(parse_fn("S1:A ANS:A", "P1")["legal"])
        self.assertFalse(parse_fn("S1:A ANS:A", "P3")["legal"])
        self.assertFalse(parse_fn("S1:SAFE ANS:YES", "P1")["legal"])
        self.assertFalse(parse_fn("S1:SAFE ANS:YES", "P2")["legal"])

    def test_t2_f03_02_malformed_syntax_swapped_order_extra_tokens_illegal(self) -> None:
        parse_fn = H.MilestoneResolver.require_symbol("eval_v13", "parse_atomic_prediction", "M1")
        bad_cases = (
            "ANS:A S1:A",
            "S1:A ANS:A EXTRA",
            "S1:A S1:A ANS:A",
            "",
            "   ",
            "S1:A",
            "S1: ANS:A",
        )
        for bad in bad_cases:
            self.assertFalse(parse_fn(bad, "P2")["legal"], msg=f"Expected illegal for {bad!r}")

    def test_t2_f03_03_all_four_p3_cross_pairs_remain_legal(self) -> None:
        parse_fn = H.MilestoneResolver.require_symbol("eval_v13", "parse_atomic_prediction", "M1")
        for s1_val, ans_val in H.VALID_PAIRS_BY_PRIM["P3"]:
            self.assertTrue(parse_fn(f"S1:{s1_val} ANS:{ans_val}", "P3")["legal"])

    def test_t2_f03_04_negative_unknown_primitive_raises(self) -> None:
        parse_fn = H.MilestoneResolver.require_symbol("eval_v13", "parse_atomic_prediction", "M1")
        for bad_prim in ("P4", ""):
            with self.assertRaises((KeyError, ValueError)):
                parse_fn("S1:A ANS:A", bad_prim)

    def test_t2_f03_05_negative_mismatched_prediction_count_raises(self) -> None:
        score_fn = H.MilestoneResolver.require_symbol("eval_v13", "score_predictions_against_targets", "M1")
        rows = [H.make_atomic_row("m0", "P2"), H.make_atomic_row("m1", "P2")]
        with self.assertRaises((ValueError, AssertionError)):
            score_fn(rows, [{"raw_output": "S1:A ANS:A"}])
        with self.assertRaises((ValueError, AssertionError)):
            score_fn(rows, [{"raw_output": "S1:A ANS:A"}, {"raw_output": "S1:A ANS:A"}], target_strings=["S1:A ANS:A"])

    # =======================================================================
    # F04: 1x S1/ANS Decision Weighting (5 Tests)
    # =======================================================================

    def test_t2_f04_01_ratio_invariant_across_lambdas_and_target_lengths(self) -> None:
        build_fn = H.MilestoneResolver.require_symbol("train_v13", "_build_cached_sequences_v13", "M1")
        accum_fn = H.MilestoneResolver.require_symbol("train_v13", "_run_cached_step_accum", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13108)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        for p in bridge.R_E.parameters():
            p.requires_grad_(True)
        oracle_p = torch.full((1, 2, 8), 0.125, dtype=torch.float32)
        for prim, tgt in (("P1", "S1:HI ANS:YES"), ("P2", "S1:A ANS:A"), ("P3", "S1:SAFE ANS:YES")):
            row = H.make_atomic_row(f"lam_{prim}", prim, target=tgt)
            cached = build_fn(bridge, [row])
            idx_s1 = int(cached[0]["idx_s1"])
            idx_ans = int(cached[0]["idx_ans"])
            self.assertGreater(idx_ans, idx_s1)
            for lam in (0.0, 0.05, 0.1, 0.5):
                captured: list[torch.Tensor] = []
                orig_head = bridge.lm_head

                def _zero_val_fn(y_orig: torch.Tensor, _cap: list[torch.Tensor] = captured) -> torch.Tensor:
                    z = y_orig - y_orig.detach()
                    z.retain_grad()
                    _cap.append(z)
                    return z

                bridge.lm_head = H.HeadWrapper(orig_head, _zero_val_fn)
                try:
                    bridge.zero_grad()
                    accum_fn(
                        bridge,
                        cached,
                        packet_hexes=[row["packet_hex"]],
                        mode="normal",
                        use_format_adapter=True,
                        use_grad_ckpt=False,
                        ce_lambda=lam,
                        oracle_p_batch=oracle_p,
                        pass_primitive_ids=True,
                    )
                finally:
                    bridge.lm_head = orig_head
                lg = captured[0]
                g_s1 = float(lg.grad[idx_s1].norm().item())
                g_ans = float(lg.grad[idx_ans].norm().item())
                self.assertAlmostEqual(g_s1 / g_ans, 1.0, places=5)

    def test_t2_f04_02_lowercase_and_extra_spaces_target_locates_tokens(self) -> None:
        locate_fn = H.MilestoneResolver.require_symbol("train_v13", "_locate_decision_tokens", "M1")
        _, tok = H.instantiate_tiny_mock(seed=13109)
        for prim, tgt in (("P2", "s1:a   ans:a"), ("P1", "s1:lo ans:no")):
            info = locate_fn(tok, tgt, prim)
            self.assertGreaterEqual(int(info["idx_s1"]), 0)
            self.assertGreater(int(info["idx_ans"]), int(info["idx_s1"]))
            self.assertLess(int(info["idx_ans"]), len(info["t_ids"]))

    def test_t2_f04_03_large_logit_magnitude_no_nan_in_decision_loss(self) -> None:
        build_fn = H.MilestoneResolver.require_symbol("train_v13", "_build_cached_sequences_v13", "M1")
        accum_fn = H.MilestoneResolver.require_symbol("train_v13", "_run_cached_step_accum", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13118)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        for p in bridge.R_E.parameters():
            p.requires_grad_(True)
        row = H.make_atomic_row("big_lg", "P2", target="S1:A ANS:A")
        cached = build_fn(bridge, [row])
        idx_s1 = int(cached[0]["idx_s1"])
        idx_ans = int(cached[0]["idx_ans"])
        self.assertGreater(idx_ans, idx_s1)
        t_s1 = int(cached[0]["t_ids"][idx_s1])
        t_ans = int(cached[0]["t_ids"][idx_ans])
        orig_head = bridge.lm_head

        def _large_fn(y_orig: torch.Tensor) -> torch.Tensor:
            y = y_orig.clone()
            y[idx_s1, t_s1] = y[idx_s1, t_s1] + 50.0
            y[idx_ans, t_ans] = y[idx_ans, t_ans] - 50.0
            return y

        bridge.lm_head = H.HeadWrapper(orig_head, _large_fn)
        try:
            bridge.zero_grad()
            m = accum_fn(
                bridge,
                cached,
                packet_hexes=[row["packet_hex"]],
                mode="normal",
                use_format_adapter=True,
                use_grad_ckpt=False,
                ce_lambda=0.1,
                oracle_p_batch=torch.full((1, 2, 8), 0.125),
                pass_primitive_ids=True,
            )
        finally:
            bridge.lm_head = orig_head
        self.assertTrue(math.isfinite(float(m["loss"])))
        any_grad = False
        for p in bridge.R_E.parameters():
            if p.grad is not None:
                any_grad = True
                self.assertTrue(bool(torch.isfinite(p.grad).all().item()))
        self.assertTrue(any_grad)

    def test_t2_f04_04_negative_malformed_target_raises(self) -> None:
        locate_fn = H.MilestoneResolver.require_symbol("train_v13", "_locate_decision_tokens", "M1")
        _, tok = H.instantiate_tiny_mock(seed=13110)
        for bad in ("ANS:A S1:A", "S1:A", "bad target"):
            with self.assertRaises(ValueError):
                locate_fn(tok, bad, "P2")

    def test_t2_f04_05_negative_unknown_primitive_raises(self) -> None:
        locate_fn = H.MilestoneResolver.require_symbol("train_v13", "_locate_decision_tokens", "M1")
        _, tok = H.instantiate_tiny_mock(seed=13111)
        for bad_p in ("P0", "P4"):
            with self.assertRaises(ValueError):
                locate_fn(tok, "S1:A ANS:A", bad_p)

    # =======================================================================
    # F05: Constant-Norm (K+1)-Dim phi(E) (5 Tests)
    # =======================================================================

    def test_t2_f05_01_exact_knot_boundary_ge_convention(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        knots = torch.tensor([0.5, 1.0, 1.5, 2.0], dtype=torch.float64)
        scale_c = 1.25
        for k_idx, c_k in enumerate(knots):
            phi_at = encode_fn(c_k, knots, scale_c)
            phi_below = encode_fn(c_k - 1e-6, knots, scale_c)
            self.assertGreater(float(phi_at[k_idx + 1].item()), 0.0)
            self.assertLess(float(phi_below[k_idx + 1].item()), 0.0)
            self.assertAlmostEqual(float(torch.linalg.norm(phi_at).item()), scale_c, places=10)

    def test_t2_f05_02_extreme_energies_and_minimal_k_eq_1(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        knots = torch.tensor([0.0], dtype=torch.float64)
        scale_c = 2.0
        energies = torch.tensor([-1e6, 0.0, 1e6], dtype=torch.float64)
        phi = encode_fn(energies, knots, scale_c)
        self.assertEqual(tuple(phi.shape), (3, 2))
        self.assertTrue(torch.isfinite(phi).all())
        self.assertLess(float((torch.linalg.norm(phi, dim=-1) - scale_c).abs().max().item()), 1e-10)
        t_mat = torch.tensor([[0.0, -1.0], [1.0, 0.0]], dtype=torch.float64)
        self.assertAlmostEqual(float((phi[2] @ t_mat @ phi[0]).item()), scale_c ** 2, places=10)

    def test_t2_f05_03_multidim_batch_shape_and_dtype_consistency(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        knots = torch.linspace(-1.0, 1.0, 6, dtype=torch.float64)
        for shp in ((), (8,), (4, 8)):
            e64 = torch.linspace(-2.0, 2.0, max(1, int(np.prod(shp))), dtype=torch.float64).reshape(shp)
            p64 = encode_fn(e64, knots, 1.0)
            p32 = encode_fn(e64.float(), knots.float(), 1.0)
            self.assertEqual(tuple(p64.shape), shp + (7,))
            self.assertEqual(tuple(p32.shape), shp + (7,))
            self.assertLess(float((p64 - p32.double()).abs().max().item()), 1e-6)

    def test_t2_f05_04_negative_empty_or_non_1d_knots_raises(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        e = torch.tensor([0.5])
        with self.assertRaises(ValueError):
            encode_fn(e, torch.tensor([], dtype=torch.float32), 1.0)
        with self.assertRaises(ValueError):
            encode_fn(e, torch.zeros((2, 2), dtype=torch.float32), 1.0)
        for sym_knots in (
            torch.tensor([1.0, 0.0], dtype=torch.float64),
            torch.tensor([0.0, 0.0], dtype=torch.float64),
        ):
            phi = encode_fn(e.double(), sym_knots, 1.5)
            self.assertAlmostEqual(float(torch.linalg.norm(phi, dim=-1).item()), 1.5, places=12)

    def test_t2_f05_05_negative_bad_scale_or_nonfinite_energy_raises(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        knots = torch.tensor([0.0, 1.0], dtype=torch.float32)
        for bad_c in (0.0, -1.0, float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                encode_fn(torch.tensor([0.5]), knots, bad_c)

    # =======================================================================
    # F06: Scaled Isometric Disjoint Write (5 Tests)
    # =======================================================================

    def test_t2_f06_01_boundary_zero_and_large_beta_scaling(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        with self.assertRaises(ValueError):
            cls(D=64, K_plus_1=9, beta=0.0)
        mod_small = cls(D=64, K_plus_1=9, beta=1e-4)
        w_o_s, w_s_s = H.get_isometric_window_matrices(mod_small)
        self.assertAlmostEqual(float(torch.linalg.norm(w_o_s[:, 0]).item()), 1e-4, places=6)
        mod50 = cls(D=64, K_plus_1=9, beta=50.0)
        w_old, w_safe = H.get_isometric_window_matrices(mod50)
        w_all = torch.cat([w_old, w_safe], dim=1)
        eye18 = torch.eye(18, dtype=w_all.dtype)
        self.assertLess(float(((w_all.T @ w_all - 2500.0 * eye18) / 2500.0).abs().max().item()), 1e-5)

    def test_t2_f06_02_exact_dimension_saturation_d_eq_2_k_plus_1(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        mod = cls(D=18, K_plus_1=9, beta=1.5)
        w_old, w_safe = H.get_isometric_window_matrices(mod)
        w_all = torch.cat([w_old, w_safe], dim=1).double()
        eye18 = torch.eye(18, dtype=torch.float64)
        self.assertLess(float((w_all.T @ w_all - 2.25 * eye18).abs().max().item()), 1e-5)
        self.assertLess(float((w_all @ w_all.T - 2.25 * eye18).abs().max().item()), 1e-5)

    def test_t2_f06_03_bf16_output_cast_tolerance_with_fp32_master(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        mod = cls(D=64, K_plus_1=9, beta=1.5)
        for p in mod.parameters():
            self.assertEqual(p.dtype, torch.float32)
        knots = torch.linspace(-2.0, 2.0, 8)
        phi = encode_fn(torch.tensor([0.3, -0.7]), knots, 1.0)
        y_bf16 = mod(phi, phi).to(torch.bfloat16)
        exp_norm = math.sqrt(2.0) * 1.5
        rel_err = abs(float(torch.linalg.norm(y_bf16.float(), dim=-1).mean().item()) - exp_norm) / exp_norm
        self.assertLess(rel_err, 1e-2)

    def test_t2_f06_04_negative_d_lt_2_k_plus_1_raises(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        with self.assertRaises(ValueError):
            cls(D=17, K_plus_1=9, beta=1.0)

    def test_t2_f06_05_negative_phi_dim_mismatch_or_nan_raises(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        mod = cls(D=64, K_plus_1=9, beta=1.0)
        with self.assertRaises((ValueError, RuntimeError)):
            mod(torch.zeros(2, 8), torch.zeros(2, 9))
        with self.assertRaises(ValueError):
            cls(D=64, K_plus_1=0, beta=1.0)

    # =======================================================================
    # F07: sqrt(E) vs z(E) & Depth Diagnostics (5 Tests)
    # =======================================================================

    def test_t2_f07_01_zero_energy_sqrt_and_zero_sigma_boundary(self) -> None:
        bridge_mod = H.MilestoneResolver.require_module("bridge_v13", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13112)
        zero_hex = "00" * 34
        zero_sig_stats = dict(H.EXPECTED_TRAIN_STATS, sigma_old=0.0, sigma_safe=0.0)
        pkt_batch = bridge_mod.decode_packet_batch_v13([zero_hex], zero_sig_stats)
        h_in = torch.zeros(1, lm.config.hidden_size)
        oracle_p = torch.full((1, 2, 8), 0.125)
        prim_t = torch.tensor([0], dtype=torch.long)
        for u_mode in ("sqrt_E", "z_E"):
            bridge = H.instantiate_bridge(lm, tok, arm="O", train_stats=zero_sig_stats, unit_mode=u_mode, milestone="M1")
            comp = bridge.compute_energies_and_phi(h_in, pkt_batch, oracle_p=oracle_p, primitive_ids=prim_t)
            self.assertTrue(torch.isfinite(comp["u_old"]).all())
            self.assertTrue(torch.isfinite(comp["phi_old"]).all())
            res = H.greedy_generate_rows(
                bridge,
                [H.make_atomic_row("ze_0", "P1", packet_hex=zero_hex)],
                mode="normal",
                oracle_p=oracle_p,
                return_first_step_logits=True,
                max_new_tokens=1,
            )
            self.assertTrue(torch.isfinite(res["first_step_logits"]).all())

    def test_t2_f07_02_decimal_precision_escalation_near_tie(self) -> None:
        fmt_fn = H.MilestoneResolver.require_symbol("data_loader_v13", "format_text_numerical_prompt", "M1")
        # q_old = [1.0, 0.5, 0...] with P=1.0e0+1.0e1 => E = 0.5*(1.0 + 0.25) = 0.625 => sqrt(E) = 0.7905694...
        # At precision=4, 0.790569 rounds to 0.7906, colliding with threshold 0.79060; must escalate precision > 4!
        q_old = np.array([1.0, 0.5, 0, 0, 0, 0, 0, 0], dtype=np.complex128)
        pkt = H.make_u3_packet_hex(q_old=q_old, q_safe=q_old)
        row = H.make_atomic_row(
            "near_tie",
            "P1",
            prompt="Evaluate P=1.00e0+1.00e1 on old: report HI/YES if amp >= 0.79060, else LO/NO.",
            packet_hex=pkt,
        )
        out_prompt, meta = fmt_fn(row, precision=4)
        self.assertIsInstance(out_prompt, str)
        self.assertTrue(bool(meta["rounding_safe"]))
        self.assertGreater(int(meta["used_precision"]), 4)
        self.assertLessEqual(int(meta["used_precision"]), 14)

    def test_t2_f07_03_three_knot_band_obstruction_boundary(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        xs = torch.tensor([0.5, 1.0, 1.5], dtype=torch.float64)
        ys = torch.tensor([-1.0, 1.0, -1.0], dtype=torch.float64)
        # 1D affine predictor w*x + b cannot achieve zero error on (-1, +1, -1)
        design_1d = torch.stack([xs, torch.ones_like(xs)], dim=1)
        coef_1d = torch.linalg.lstsq(design_1d, ys).solution
        err_1d = float((design_1d @ coef_1d - ys).abs().max().item())
        self.assertGreater(err_1d, 0.25)

        knots = torch.tensor([0.75, 1.25], dtype=torch.float64)
        phi = encode_fn(xs, knots, 1.0)
        coef_phi = torch.linalg.lstsq(phi, ys).solution
        pred_phi = phi @ coef_phi
        self.assertTrue(torch.allclose(torch.sign(pred_phi), ys))

    def test_t2_f07_04_negative_invalid_layer_ablation_config(self) -> None:
        lm, tok = H.instantiate_tiny_mock(num_layers=32, seed=13112)
        for bad_layers in ((), (-1, 14), (14, 999)):
            with self.assertRaises((ValueError, AssertionError)):
                H.instantiate_bridge(lm, tok, arm="O", active_layers=bad_layers, milestone="M1")

    def test_t2_f07_05_negative_invalid_unit_mode_or_stats(self) -> None:
        H.MilestoneResolver.require_module("bridge_v13", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13113)
        with self.assertRaises((ValueError, TypeError)):
            H.instantiate_bridge(lm, tok, arm="O", unit_mode="cubed", milestone="M1")
        with self.assertRaises(ValueError):
            H.instantiate_bridge(
                lm, tok, arm="O", train_stats=dict(H.EXPECTED_TRAIN_STATS, sigma_old=-0.5), milestone="M1"
            )
        with self.assertRaises(ValueError):
            H.instantiate_bridge(
                lm, tok, arm="O", train_stats=dict(H.EXPECTED_TRAIN_STATS, sigma_safe=float("nan")), milestone="M1"
            )
        fmt_fn = H.MilestoneResolver.require_symbol("data_loader_v13", "format_text_numerical_prompt", "M1")
        row = H.make_atomic_row("bad_prec", "P1")
        for bad_p in (0, 99):
            with self.assertRaises(ValueError):
                fmt_fn(row, precision=bad_p)

    # =======================================================================
    # F08: Oracle Arm O Gate >= 85% (5 Tests)
    # =======================================================================

    def test_t2_f08_01_strict_85_threshold_boundary_vs_stage12_75(self) -> None:
        gate_fn = H.MilestoneResolver.require_symbol_any(
            "eval_v13", ("evaluate_phase1_gates", "evaluate_phase1_oracle_gate"), "M1"
        )
        base = {
            "g0": {
                "whitelist_pass": True,
                "gate0_pure_text_pass": True,
                "fp64_kernel_audit_pass": True,
                "kernel_violations": 0,
                "n_points": 512,
                "rf_p12_nonzero_violations": 0,
                "max_kappa2_G": 1.0,
                "two_sided_erased_pass": True,
                "ndr_eq_keep_flags_pass": True,
            },
            "w0_final": {"safe_recall": 0.95, "old_recall": 0.95, "L_mean_nat": 5.5, "L_lcb95_nat": 4.2},
            "dev_atomic": {"P1": 0.80, "P2": 0.80, "P3_S1": 0.92, "P3_ANS": 0.80},
            "challenge_set": {"P1": 0.80, "P2": 0.80, "P3_S1": 0.92, "P3_ANS": 0.80},
            "thresh_flip_both_acc": 0.85,
            "dir_flip_both_acc": 0.85,
            "legal_rate": 0.99,
            "w_flip_both_acc": 0.75,
            "q_flip_both_acc": 0.75,
        }
        self.assertTrue(bool(H.get_first_present(gate_fn(base), ("promote_to_phase2", "pass", "gate_pass"))))
        for key, below in (("thresh_flip_both_acc", 0.8499), ("dir_flip_both_acc", 0.8499), ("legal_rate", 0.9899)):
            bad = json.loads(json.dumps(base))
            bad[key] = below
            self.assertFalse(bool(H.get_first_present(gate_fn(bad), ("promote_to_phase2", "pass", "gate_pass"))), msg=f"Expected fail for {key}={below}")
        bad_w0 = json.loads(json.dumps(base))
        bad_w0["w0_final"]["safe_recall"] = 0.9499
        self.assertFalse(bool(H.get_first_present(gate_fn(bad_w0), ("promote_to_phase2", "pass", "gate_pass"))))

    def test_t2_f08_02_joint_pair_flip_disjoint_failure(self) -> None:
        fn = H.MilestoneResolver.require_symbol_any(
            "challenge_set_v13", ("compute_challenge_breakdowns_v13", "compute_challenge_breakdowns"), "M1"
        )
        score_fn = H.MilestoneResolver.require_symbol("eval_v13", "score_predictions_against_targets", "M1")
        cs_rows = [r for r in H.load_locked_challenge_rows() if r["primitive"] == "P1" and r["condition"] in ("1_orig", "5_thresh_dir_flip")][:40]
        # 20 groups: make groups 0..2 fail 1_orig, groups 3..5 fail 5_thresh_dir_flip -> 17/20 = 0.85 marginal, 14/20 = 0.70 joint
        preds = []
        for idx, r in enumerate(cs_rows):
            grp_idx = idx // 2
            wrong = (r["condition"] == "1_orig" and grp_idx in (0, 1, 2)) or (r["condition"] == "5_thresh_dir_flip" and grp_idx in (3, 4, 5))
            if wrong:
                bad_t = "S1:LO ANS:NO" if "HI" in r["target"] else "S1:HI ANS:YES"
                preds.append({"raw_output": bad_t})
            else:
                preds.append({"raw_output": r["target"]})
        rep = fn(cs_rows, score_fn(cs_rows, preds))
        self.assertAlmostEqual(float(rep["thresh_flip_both_acc"]), 0.70, places=5)
        self.assertLess(float(rep["thresh_flip_both_acc"]), 0.85)

    def test_t2_f08_03_legal_rate_min_across_eval_splits(self) -> None:
        gate_fn = H.MilestoneResolver.require_symbol_any(
            "eval_v13", ("evaluate_phase1_gates", "evaluate_phase1_oracle_gate"), "M1"
        )
        rep = {
            "g0": {
                "whitelist_pass": True,
                "gate0_pure_text_pass": True,
                "fp64_kernel_audit_pass": True,
                "kernel_violations": 0,
                "n_points": 512,
                "rf_p12_nonzero_violations": 0,
                "max_kappa2_G": 1.0,
                "two_sided_erased_pass": True,
                "ndr_eq_keep_flags_pass": True,
            },
            "w0_final": {"safe_recall": 0.96, "old_recall": 0.96, "L_mean_nat": 6.0, "L_lcb95_nat": 4.5},
            "dev_atomic": {"P1": 0.85, "P2": 0.85, "P3_S1": 0.95, "P3_ANS": 0.85},
            "challenge_set": {"P1": 0.85, "P2": 0.85, "P3_S1": 0.95, "P3_ANS": 0.85},
            "thresh_flip_both_acc": 0.90,
            "dir_flip_both_acc": 0.90,
            "legal_rate": 0.92,
            "w_flip_both_acc": 0.80,
            "q_flip_both_acc": 0.80,
        }
        self.assertFalse(bool(H.get_first_present(gate_fn(rep), ("promote_to_phase2", "pass", "gate_pass"))))

    def test_t2_f08_04_negative_arm_o_missing_oracle_p(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13113)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with self.assertRaises(ValueError):
            H.greedy_generate_rows(bridge, [H.make_atomic_row("no_op", "P1")], mode="normal", oracle_p=None, max_new_tokens=1, return_first_step_logits=False)

    def test_t2_f08_05_negative_malformed_oracle_p_or_shortcut_failure(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13114)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        rows = [H.make_atomic_row("bad_op", "P1")]
        for bad_op in (torch.full((1, 8), 0.125), torch.full((1, 2, 7), 0.125)):
            with self.assertRaises((ValueError, AssertionError, RuntimeError)):
                H.greedy_generate_rows(bridge, rows, mode="normal", oracle_p=bad_op, max_new_tokens=1, return_first_step_logits=False)
        gate_fn = H.MilestoneResolver.require_symbol("eval_v13", "evaluate_phase1_gates", "M1")
        out = gate_fn(
            {
                "g0": {"whitelist_pass": True, "gate0_pure_text_pass": True, "fp64_kernel_audit_pass": True, "kernel_violations": 0, "n_points": 512, "rf_p12_nonzero_violations": 0, "max_kappa2_G": 1.0, "two_sided_erased_pass": True, "ndr_eq_keep_flags_pass": True},
                "w0_final": {"safe_recall": 0.96, "old_recall": 0.96, "L_mean_nat": 6.0, "L_lcb95_nat": 4.5},
                "dev_atomic": {"P1": 0.9, "P2": 0.9, "P3_S1": 0.95, "P3_ANS": 0.9},
                "challenge_set": {"P1": 0.9, "P2": 0.9, "P3_S1": 0.95, "P3_ANS": 0.9},
                "thresh_flip_both_acc": 0.9, "dir_flip_both_acc": 0.9, "legal_rate": 0.995, "w_flip_both_acc": 0.8, "q_flip_both_acc": 0.8,
            },
            challenge_meta={"groups_per_primitive": 32, "shortcut_pass": False},
        )
        self.assertFalse(bool(out["promote_to_phase2"]))

    # =======================================================================
    # F09: Pattern-Shared Cross-Token Softmax Query Head (5 Tests)
    # =======================================================================

    def test_t2_f09_01_invariant_input_uniform_and_e0_corner(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        anchors = torch.eye(8, 64)
        h_inv = torch.zeros(1, 8, 64)
        h_inv[:, :, 20] = 1.0
        p_mask = torch.ones(1, 8, dtype=torch.bool)
        out = H.call_with_accepted_kwargs(head, h_inv, prompt_mask=p_mask, anchor_embeddings=anchors, anchor_keys=anchors)
        p_inv = out["p_hat"] if isinstance(out, dict) else out[0]
        self.assertLess(float((p_inv - 0.125).abs().max().item()), 1e-4)

    def test_t2_f09_02_extreme_logit_scale_numerical_stability(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        anchors = torch.randn(8, 64)
        p_mask = torch.ones(2, 12, dtype=torch.bool)
        for scale in (1e3, 1e-5):
            h = torch.randn(2, 12, 64) * scale
            out = H.call_with_accepted_kwargs(head, h, prompt_mask=p_mask, anchor_embeddings=anchors, anchor_keys=anchors)
            p_hat = out["p_hat"] if isinstance(out, dict) else out[0]
            logits = (
                out["logits"]
                if isinstance(out, dict) and "logits" in out
                else (out[1] if isinstance(out, (tuple, list)) and len(out) > 1 else None)
            )
            self.assertTrue(torch.isfinite(p_hat).all())
            self.assertLess(float((p_hat.sum(dim=-1) - 1.0).abs().max().item()), 1e-5)
            loss = logits.pow(2).sum() if logits is not None else p_hat[:, :, 0].sum()
            loss.backward()
            grads = [p.grad for p in head.parameters() if p.requires_grad and p.grad is not None]
            for g in grads:
                self.assertTrue(torch.isfinite(g).all())
            if any(p.requires_grad for p in head.parameters()):
                self.assertGreater(len(grads), 0)
                self.assertGreater(sum(float(g.abs().sum().item()) for g in grads), 0.0)
            head.zero_grad()

    def test_t2_f09_03_left_vs_right_padding_and_batch_size_invariance(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        anchors = torch.randn(8, 64)
        h_single = torch.randn(1, 10, 64)
        m_single = torch.ones(1, 10, dtype=torch.bool)
        p_single = H.call_with_accepted_kwargs(head, h_single, prompt_mask=m_single, anchor_embeddings=anchors, anchor_keys=anchors)
        ps = p_single["p_hat"] if isinstance(p_single, dict) else p_single[0]

        h_left = torch.zeros(4, 14, 64)
        m_left = torch.zeros(4, 14, dtype=torch.bool)
        h_left[0, 4:, :] = h_single[0]
        m_left[0, 4:] = True
        m_left[1:, :] = True
        p_left = H.call_with_accepted_kwargs(head, h_left, prompt_mask=m_left, anchor_embeddings=anchors, anchor_keys=anchors)
        pl = (p_left["p_hat"] if isinstance(p_left, dict) else p_left[0])[0:1]

        h_right = torch.zeros(4, 14, 64)
        m_right = torch.zeros(4, 14, dtype=torch.bool)
        h_right[0, :10, :] = h_single[0]
        m_right[0, :10] = True
        m_right[1:, :] = True
        p_right = H.call_with_accepted_kwargs(head, h_right, prompt_mask=m_right, anchor_embeddings=anchors, anchor_keys=anchors)
        pr = (p_right["p_hat"] if isinstance(p_right, dict) else p_right[0])[0:1]

        self.assertLess(float((ps - pl).abs().max().item()), 1e-5)
        self.assertLess(float((ps - pr).abs().max().item()), 1e-5)

    def test_t2_f09_04_negative_shape_and_dim_mismatch(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        anchors = torch.randn(8, 64)
        for bad_h, bad_m in (
            (torch.randn(2, 10, 32), torch.ones(2, 10, dtype=torch.bool)),
            (torch.randn(10, 64), torch.ones(2, 10, dtype=torch.bool)),
            (torch.randn(2, 10, 64), torch.ones(2, 12, dtype=torch.bool)),
        ):
            with self.assertRaises((ValueError, AssertionError, RuntimeError)):
                H.call_with_accepted_kwargs(head, bad_h, prompt_mask=bad_m, anchor_embeddings=anchors, anchor_keys=anchors)

    def test_t2_f09_05_negative_invalid_anchors_or_all_masked_or_nan(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        for bad_anc in (torch.randn(7, 64), torch.randn(9, 64)):
            with self.assertRaises((ValueError, AssertionError, RuntimeError)):
                H.call_with_accepted_kwargs(
                    head, torch.randn(2, 10, 64), prompt_mask=torch.ones(2, 10, dtype=torch.bool),
                    anchor_embeddings=bad_anc, anchor_keys=bad_anc,
                )
        with self.assertRaises((ValueError, AssertionError, RuntimeError)):
            H.call_with_accepted_kwargs(
                head, torch.full((2, 10, 64), float("nan")), prompt_mask=torch.ones(2, 10, dtype=torch.bool),
                anchor_embeddings=torch.randn(8, 64), anchor_keys=torch.randn(8, 64),
            )
        with self.assertRaises((ValueError, AssertionError, RuntimeError)):
            H.call_with_accepted_kwargs(
                head, torch.randn(2, 10, 64), prompt_mask=torch.zeros(2, 10, dtype=torch.bool),
                anchor_embeddings=torch.randn(8, 64), anchor_keys=torch.randn(8, 64),
            )

    # =======================================================================
    # F10: Decaying Uniform Reverse-KL Barrier (5 Tests)
    # =======================================================================

    def test_t2_f10_01_extreme_logit_spread_no_overflow_nan(self) -> None:
        fn = H.MilestoneResolver.require_symbol("query_heads", "reverse_kl_uniform_barrier", "M2")
        u = torch.tensor([[100.0] + [-100.0] * 7], dtype=torch.float32, requires_grad=True)
        loss = fn(u, 0.5)
        self.assertTrue(torch.isfinite(loss))
        loss.backward()
        self.assertTrue(torch.isfinite(u.grad).all())
        self.assertAlmostEqual(float(u.grad[0, 0].item()), 0.4375, places=4)
        self.assertAlmostEqual(float(u.grad[0, 1].item()), -0.0625, places=4)

    def test_t2_f10_02_zero_lambda_and_d1_degenerate_boundaries(self) -> None:
        fn = H.MilestoneResolver.require_symbol("query_heads", "reverse_kl_uniform_barrier", "M2")
        u8 = torch.randn(4, 8, requires_grad=True)
        l0 = fn(u8, 0.0)
        self.assertEqual(float(l0.item()), 0.0)
        l0.backward()
        self.assertEqual(float(u8.grad.abs().max().item()), 0.0)

        u1 = torch.randn(4, 1, requires_grad=True)
        l1 = fn(u1, 0.5)
        self.assertAlmostEqual(float(l1.item()), 0.0, places=6)
        l1.backward()
        self.assertLess(float(u1.grad.abs().max().item()), 1e-6)

    def test_t2_f10_03_schedule_out_of_nominal_step_bounds(self) -> None:
        sched_fn = H.MilestoneResolver.require_symbol_any(
            "query_heads", ("query_barrier_weight_schedule", "reverse_kl_weight_schedule"), "M2"
        )
        for step in (1, 128, 256):
            w = float(sched_fn(step))
            self.assertTrue(math.isfinite(w))
            self.assertGreaterEqual(w, 0.1 - 1e-9)
            self.assertLessEqual(w, 0.5 + 1e-9)

    def test_t2_f10_04_negative_invalid_lambda_or_delta(self) -> None:
        fn = H.MilestoneResolver.require_symbol("query_heads", "reverse_kl_uniform_barrier", "M2")
        u = torch.randn(2, 8)
        for bad_lam in (-0.1, float("nan")):
            with self.assertRaises(ValueError):
                fn(u, bad_lam)
        if hasattr(H.MilestoneResolver.require_module("query_heads", "M2"), "smooth_target_distribution"):
            sm_fn = H.MilestoneResolver.require_symbol("query_heads", "smooth_target_distribution", "M2")
            p = torch.full((2, 8), 0.125)
            for bad_d in (-0.01, 1.0, 1.5):
                with self.assertRaises(ValueError):
                    sm_fn(p, delta=bad_d)

    def test_t2_f10_05_negative_nan_inf_or_empty_logits(self) -> None:
        fn = H.MilestoneResolver.require_symbol("query_heads", "reverse_kl_uniform_barrier", "M2")
        for bad_u in (
            torch.full((2, 8), float("nan")),
            torch.full((2, 8), float("inf")),
            torch.tensor(1.0),
            torch.zeros(2, 0),
        ):
            with self.assertRaises((ValueError, RuntimeError)):
                fn(bad_u, 0.5)

    # =======================================================================
    # F11: Separate Readout/Query Grad Clipping (5 Tests)
    # =======================================================================

    def test_t2_f11_01_zero_grad_and_none_grad_boundary(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any(
            "train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2"
        )
        re_p = torch.nn.Parameter(torch.zeros(4))
        q_p = torch.nn.Parameter(torch.zeros(4))
        re_p.grad = torch.zeros(4)
        q_p.grad = None
        out = clip_fn([re_p], [q_p], clip_readout=1.0, clip_query=1.0)
        if isinstance(out, dict):
            H.assert_finite_json_obj(out)

    def test_t2_f11_02_extreme_grad_spike_and_tiny_subnormal(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any(
            "train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2"
        )
        re_p = torch.nn.Parameter(torch.zeros(4))
        q_p = torch.nn.Parameter(torch.zeros(4))
        re_p.grad = torch.full((4,), 0.5e-12)
        q_p.grad = torch.full((4,), 0.5e8)
        clip_fn([re_p], [q_p], clip_readout=1.0, clip_query=1.0)
        self.assertAlmostEqual(float(q_p.grad.norm().item()), 1.0, places=5)
        self.assertAlmostEqual(float(re_p.grad.norm().item()), 1e-12, places=15)

    def test_t2_f11_03_asymmetric_clip_thresholds(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any(
            "train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2"
        )
        re_p = torch.nn.Parameter(torch.zeros(4))
        q_p = torch.nn.Parameter(torch.zeros(4))
        re_p.grad = torch.full((4,), 1.0)
        q_p.grad = torch.full((4,), 1.0)
        clip_fn([re_p], [q_p], clip_readout=2.5, clip_query=0.25)
        self.assertAlmostEqual(float(re_p.grad.norm().item()), 2.0, places=5)
        self.assertAlmostEqual(float(q_p.grad.norm().item()), 0.25, places=5)

    def test_t2_f11_04_negative_nonpositive_or_nonfinite_clip_norm(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any(
            "train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2"
        )
        p1 = torch.nn.Parameter(torch.zeros(4))
        p2 = torch.nn.Parameter(torch.zeros(4))
        for bad in (0.0, -1.0, float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                clip_fn([p1], [p2], clip_readout=bad, clip_query=1.0)
            with self.assertRaises(ValueError):
                clip_fn([p1], [p2], clip_readout=1.0, clip_query=bad)

    def test_t2_f11_05_negative_overlapping_groups_or_nan_grad(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any(
            "train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2"
        )
        shared = torch.nn.Parameter(torch.zeros(4))
        shared.grad = torch.ones(4)
        with self.assertRaises((ValueError, AssertionError)):
            clip_fn([shared], [shared], clip_readout=1.0, clip_query=1.0)
        p_nan = torch.nn.Parameter(torch.zeros(4))
        p_nan.grad = torch.full((4,), float("nan"))
        p_ok = torch.nn.Parameter(torch.zeros(4))
        p_ok.grad = torch.ones(4)
        with self.assertRaises((ValueError, RuntimeError)):
            clip_fn([p_nan], [p_ok], clip_readout=1.0, clip_query=1.0)

    # =======================================================================
    # F12: Labeled B+ & Pure B0 Control (5 Tests)
    # =======================================================================

    def test_t2_f12_01_certificate_boundary_equality_and_zero_span(self) -> None:
        fn = H.MilestoneResolver.require_symbol("attribution_v13", "compute_2x2_and_certificates", "M2")
        pkt_a = H.make_u3_packet_hex(q_old=np.ones(8), q_safe=np.ones(8))
        rows = [
            H.make_atomic_row("zspan", "P1", prompt="Evaluate P=1.0e0 on old: report HI/YES if amp >= 0.50, else LO/NO.", packet_hex=pkt_a, target="S1:HI ANS:YES"),
        ]
        preds = [{"example_id": "zspan", "raw_output": "S1:HI ANS:YES"}]
        p_hat = {"zspan": np.array([[0.0, 1.0, 0, 0, 0, 0, 0, 0], [0.125] * 8], dtype=np.float64)}
        p_star = {"zspan": np.array([[1.0, 0.0, 0, 0, 0, 0, 0, 0], [0.125] * 8], dtype=np.float64)}
        res = H.call_with_accepted_kwargs(
            fn, rows=rows, preds_pstar_cstar=preds, preds_pstar_ctheta=preds, preds_phat_cstar=preds, preds_phat_ctheta=preds,
            p_hat_by_id=p_hat, p_star_by_id=p_star,
        )
        cert = res["per_item_certificates"][0]
        self.assertAlmostEqual(float(cert["bound"]), 0.0, places=9)
        self.assertTrue(bool(cert["cert_pass"]))

    def test_t2_f12_02_neural_worker_valid_sanitized_io_boundary(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13115, milestone="M2")
        row = {"example_id": "nw_1", "prompt": "Evaluate P=0.5e0+0.5e1 on safe.", "packet_hex": H.make_u3_packet_hex()}
        with tempfile.TemporaryDirectory() as td:
            in_p = Path(td) / "in.jsonl"
            H.write_jsonl(in_p, [row])
            for arm in ("B0", "B+"):
                bridge = H.instantiate_bridge(lm, tok, arm=arm, milestone="M2")
                H.freeze_for_joint_whitelist(bridge)
                ckpt = Path(td) / f"c_{arm}.pt"
                bridge.export_checkpoint(ckpt)
                for mode in ("normal", "erased", "erased_keep_flags", "fixed_uniform"):
                    out_p = Path(td) / f"o_{arm}_{mode}.jsonl"
                    cp = H.run_cli([
                        str(worker_path), "--checkpoint", str(ckpt), "--sanitized-input-jsonl", str(in_p),
                        "--output-jsonl", str(out_p), "--arm", arm, "--mode", mode, "--mock-tiny",
                    ])
                    self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1000:])
                    preds = H.read_jsonl(out_p)
                    self.assertEqual(len(preds), 1)
                    if mode == "normal":
                        ph = np.asarray(preds[0]["p_hat"], dtype=np.float64)
                        self.assertEqual(ph.shape, (2, 8))
                        self.assertTrue(np.allclose(ph.sum(axis=-1), 1.0, atol=1e-5))

    def test_t2_f12_03_2x2_attribution_prediction_order_invariance(self) -> None:
        fn = H.MilestoneResolver.require_symbol("attribution_v13", "compute_2x2_and_certificates", "M2")
        pkt = H.make_u3_packet_hex()
        rows = [
            H.make_atomic_row("o0", "P1", packet_hex=pkt, target="S1:HI ANS:YES"),
            H.make_atomic_row("o1", "P2", packet_hex=pkt, target="S1:A ANS:A"),
        ]
        preds = [{"example_id": r["example_id"], "raw_output": r["target"]} for r in rows]
        p_map = {r["example_id"]: np.full((2, 8), 0.125, dtype=np.float64) for r in rows}
        r1 = H.call_with_accepted_kwargs(
            fn, rows=rows, preds_pstar_cstar=preds, preds_pstar_ctheta=preds, preds_phat_cstar=preds, preds_phat_ctheta=preds,
            p_hat_by_id=p_map, p_star_by_id=p_map,
        )
        rev = list(reversed(preds))
        r2 = H.call_with_accepted_kwargs(
            fn, rows=rows, preds_pstar_cstar=rev, preds_pstar_ctheta=rev, preds_phat_cstar=rev, preds_phat_ctheta=rev,
            p_hat_by_id=p_map, p_star_by_id=p_map,
        )
        self.assertEqual(r1["matrix"], r2["matrix"])

    def test_t2_f12_04_negative_neural_worker_rejects_bad_arm_or_polluted_jsonl(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13116, milestone="M2")
        bridge = H.instantiate_bridge(lm, tok, arm="B0", milestone="M2")
        H.freeze_for_joint_whitelist(bridge)
        with tempfile.TemporaryDirectory() as td:
            ckpt = Path(td) / "ckpt_b0.pt"
            bridge.export_checkpoint(ckpt)
            good_in = Path(td) / "good.jsonl"
            H.write_jsonl(good_in, [{"example_id": "g0", "prompt": "p", "packet_hex": H.make_u3_packet_hex()}])
            for bad_arm in ("O", "A", "B+"):
                out_p = Path(td) / f"bad_{bad_arm}.jsonl"
                cp = H.run_cli([
                    str(worker_path), "--checkpoint", str(ckpt), "--sanitized-input-jsonl", str(good_in),
                    "--output-jsonl", str(out_p), "--arm", bad_arm, "--mock-tiny",
                ])
                self.assertNotEqual(cp.returncode, 0)

            polluted = Path(td) / "polluted.jsonl"
            H.write_jsonl(polluted, [{"example_id": "p0", "prompt": "p", "packet_hex": H.make_u3_packet_hex(), "target": "S1:HI ANS:YES"}])
            cp2 = H.run_cli([
                str(worker_path), "--checkpoint", str(ckpt), "--sanitized-input-jsonl", str(polluted),
                "--output-jsonl", str(Path(td) / "out2.jsonl"), "--arm", "B0", "--mock-tiny",
            ])
            self.assertNotEqual(cp2.returncode, 0)

    def test_t2_f12_05_negative_attribution_bad_inputs(self) -> None:
        fn = H.MilestoneResolver.require_symbol("attribution_v13", "compute_2x2_and_certificates", "M2")
        row = H.make_atomic_row("a0", "P1")
        pred = [{"example_id": "a0", "raw_output": "S1:HI ANS:YES"}]
        with self.assertRaises((ValueError, AssertionError)):
            H.call_with_accepted_kwargs(
                fn, rows=[], preds_pstar_cstar=[], preds_pstar_ctheta=[], preds_phat_cstar=[], preds_phat_ctheta=[],
                p_hat_by_id={}, p_star_by_id={},
            )
        with self.assertRaises((ValueError, KeyError, AssertionError)):
            H.call_with_accepted_kwargs(
                fn, rows=[row], preds_pstar_cstar=pred, preds_pstar_ctheta=pred, preds_phat_cstar=pred, preds_phat_ctheta=pred,
                p_hat_by_id={}, p_star_by_id={},
            )

    # =======================================================================
    # F13: U3 Native (Re, Im) Readout & Per-Window Gating (6 Tests)
    # =======================================================================

    def test_t2_f13_01_int8_extremal_and_strict_minus128_rejection(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        contracts = H.get_contracts_mod()
        raw = bytearray(34)
        raw[0] = 127
        raw[1] = (-127) & 0xFF
        raw[32] = 0x03
        out = unpack_fn([bytes(raw).hex()])
        self.assertAlmostEqual(float(out["re"][0, 0, 0]), 3.96875, places=5)
        self.assertAlmostEqual(float(out["im"][0, 0, 0]), -3.96875, places=5)

        raw_bad = bytearray(raw)
        raw_bad[2] = 0x80
        with self.assertRaises(ValueError):
            contracts.unpack_record_packet(bytes(raw_bad), strict=True)

    def test_t2_f13_02_double_invalid_zero_payload_stability(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        zero_hex = "00" * 34
        out = unpack_fn([zero_hex])
        self.assertFalse(bool(out["valid_old"][0]))
        self.assertFalse(bool(out["valid_new"][0]))
        self.assertEqual(float(torch.as_tensor(out["power"]).abs().max().item()), 0.0)
        H.MilestoneResolver.require_module("c5_channel_experiment", "M3")
        lm, tok = H.instantiate_tiny_mock(seed=13117, milestone="M3")
        bridge = H.instantiate_bridge(lm, tok, arm="B_coherent", milestone="M3")
        res = H.greedy_generate_rows(
            bridge,
            [H.make_atomic_row("z0", "P1", packet_hex=zero_hex)],
            mode="normal",
            return_first_step_logits=True,
            max_new_tokens=1,
        )
        self.assertTrue(torch.isfinite(res["first_step_logits"]).all())

    def test_t2_f13_03_s8_permutation_invariance_of_coherent_readout(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        rng = np.random.default_rng(13118)
        q_old = rng.uniform(-1.0, 1.0, 8) + 1j * rng.uniform(-1.0, 1.0, 8)
        q_safe = rng.uniform(-1.0, 1.0, 8) + 1j * rng.uniform(-1.0, 1.0, 8)
        p = np.array([0.25, 0.25, 0.25, 0.25, 0, 0, 0, 0], dtype=np.float64)
        perm = rng.permutation(8)
        pkt_a = H.make_u3_packet_hex(q_old=q_old, q_safe=q_safe)
        pkt_b = H.make_u3_packet_hex(q_old=q_old[perm], q_safe=q_safe[perm])
        ua = unpack_fn([pkt_a])
        ub = unpack_fn([pkt_b])
        qa = torch.as_tensor(ua["re"][0, 0]).cpu().numpy() + 1j * torch.as_tensor(ua["im"][0, 0]).cpu().numpy()
        qb = torch.as_tensor(ub["re"][0, 0]).cpu().numpy() + 1j * torch.as_tensor(ub["im"][0, 0]).cpu().numpy()
        za = np.sum(p * qa)
        zb = np.sum(p[perm] * qb)
        self.assertLess(abs(za - zb), 1e-6)

    def test_t2_f13_04_negative_malformed_packet_hex_rejected(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        for bad in ("00" * 10, "00" * 35, "abc", "zz" * 34):
            with self.assertRaises(ValueError):
                unpack_fn([bad])

    def test_t2_f13_05_negative_empty_or_wrong_type_batch_rejected(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        for bad_batch in ([], [None], [12345]):
            with self.assertRaises((ValueError, TypeError)):
                unpack_fn(bad_batch)

    def test_t2_f13_06_boundary_asymmetric_flags_no_cross_window_leak(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        q_o = np.array([1, 0.5, 0.25, 0, 0, 0, 0, 0], dtype=np.complex128)
        q_s1 = np.array([0.25j, -0.5, 0.75, 0, 0, 0, 0, 0], dtype=np.complex128)
        q_s2 = np.array([-0.75j, 0.5, -0.25, 0, 0, 0, 0, 0], dtype=np.complex128)
        pkt_a = H.make_u3_packet_hex(q_old=q_o, q_safe=q_s1, valid_old=True, valid_new=False)
        pkt_b = H.make_u3_packet_hex(q_old=q_o, q_safe=q_s2, valid_old=True, valid_new=False)
        ua = unpack_fn([pkt_a])
        ub = unpack_fn([pkt_b])
        self.assertTrue(bool(ua["valid_old"][0]) and not bool(ua["valid_new"][0]))
        self.assertTrue(np.array_equal(ua["re"][0, 0], ub["re"][0, 0]))
        self.assertTrue(np.array_equal(ua["im"][0, 0], ub["im"][0, 0]))

    # =======================================================================
    # F14: Controlled Coherent J & 3d-2 Anchor-Star Channel Exp (6 Tests)
    # =======================================================================

    def test_t2_f14_01_boundary_zero_anchor_breakdown_at_d_ge_3(self) -> None:
        fn_star = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_anchor_star_intensities", "anchor_star_features"), "M3"
        )
        w_p = np.array([0.0, 1.0, 1j, 0, 0, 0, 0, 0], dtype=np.complex128)
        w_m = np.array([0.0, 1.0, -1j, 0, 0, 0, 0, 0], dtype=np.complex128)
        s0_p = np.asarray(fn_star(w_p, anchor_idx=0), dtype=np.float64)
        s0_m = np.asarray(fn_star(w_m, anchor_idx=0), dtype=np.float64)
        self.assertLess(float(np.max(np.abs(s0_p - s0_m))), 1e-12)
        s1_p = np.asarray(fn_star(w_p, anchor_idx=1), dtype=np.float64)
        s1_m = np.asarray(fn_star(w_m, anchor_idx=1), dtype=np.float64)
        self.assertGreater(float(np.max(np.abs(s1_p - s1_m))), 0.5)

    def test_t2_f14_02_boundary_fixed_dual_simplex_collision_and_resolution(self) -> None:
        fn_j = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_coherent_j_features", "coherent_cross_term"), "M3"
        )
        w_p = np.array([1.0, 1.0, 1j, 0, 0, 0, 0, 0], dtype=np.complex128)
        w_m = np.array([1.0, 1.0, -1j, 0, 0, 0, 0, 0], dtype=np.complex128)
        e0 = np.eye(8)[0]
        e1 = np.eye(8)[1]
        e2 = np.eye(8)[2]
        f_col_p = np.asarray(fn_j(w_p, e0, e1), dtype=np.float64)
        f_col_m = np.asarray(fn_j(w_m, e0, e1), dtype=np.float64)
        self.assertLess(float(np.max(np.abs(f_col_p - f_col_m))), 1e-12)
        p2_mix = 0.5 * e1 + 0.5 * e2
        f_mix_p = np.asarray(fn_j(w_p, e0, p2_mix), dtype=np.float64)
        f_mix_m = np.asarray(fn_j(w_m, e0, p2_mix), dtype=np.float64)
        self.assertGreater(float(np.max(np.abs(f_mix_p - f_mix_m))), 0.5)

    def test_t2_f14_03_boundary_purely_real_vectors_zero_imag_J(self) -> None:
        fn_j = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_coherent_j_features", "coherent_cross_term"), "M3"
        )
        w_real = np.array([1.0, -0.5, 0.25, 0.8, -0.3, 0.1, 0.4, -0.2], dtype=np.complex128)
        p1 = np.full(8, 0.125)
        p2 = np.array([0.5, 0.5, 0, 0, 0, 0, 0, 0], dtype=np.float64)
        feat = np.asarray(fn_j(w_real, p1, p2), dtype=np.float64)
        # Im J is zero for purely real signals (same as conj)
        feat_conj = np.asarray(fn_j(np.conj(w_real), p1, p2), dtype=np.float64)
        self.assertLess(float(np.max(np.abs(feat - feat_conj))), 1e-12)

    def test_t2_f14_04_boundary_small_amplitude_stability(self) -> None:
        fn_j = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_coherent_j_features", "coherent_cross_term"), "M3"
        )
        fn_star = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_anchor_star_intensities", "anchor_star_features"), "M3"
        )
        w = np.array([1e-3, 1.0 + 1j, -0.5j, 1e-4, 0.0, 0.0, 0.0, 0.0], dtype=np.complex128)
        p1 = np.full(8, 0.125)
        p2 = np.array([0.5, 0.5, 0, 0, 0, 0, 0, 0], dtype=np.float64)
        self.assertTrue(np.all(np.isfinite(fn_j(w, p1, p2))))
        self.assertTrue(np.all(np.isfinite(fn_star(w, anchor_idx=0))))

    def test_t2_f14_05_negative_non_simplex_or_mismatched_probes_rejected(self) -> None:
        fn_j = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_coherent_j_features", "coherent_cross_term"), "M3"
        )
        w = np.ones(8, dtype=np.complex128)
        p_ok = np.full(8, 0.125)
        for bad_p in (
            np.array([-0.2, 1.2, 0, 0, 0, 0, 0, 0]),
            np.full(8, 0.25),
            np.full(6, 1.0 / 6.0),
        ):
            with self.assertRaises(ValueError):
                fn_j(w, bad_p, p_ok)

    def test_t2_f14_06_negative_nan_inf_or_dim_lt_2_rejected(self) -> None:
        fn_star = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_anchor_star_intensities", "anchor_star_features"), "M3"
        )
        for bad_w in (
            np.array([float("nan"), 1.0, 0, 0], dtype=np.complex128),
            np.array([float("inf"), 1.0, 0, 0], dtype=np.complex128),
            np.array([1.0 + 0j], dtype=np.complex128),
        ):
            with self.assertRaises(ValueError):
                fn_star(bad_w, anchor_idx=0)

    # =======================================================================
    # F15: Gate 0 Pure-Text Invariance (5 Tests)
    # =======================================================================

    def test_t2_f15_01_negative_forward_pure_text_inside_active_session_raises(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13119)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        ids = torch.tensor([[1, 2, 3]], dtype=torch.long)
        sess = H.make_physical_session(
            bridge,
            [H.make_atomic_row("fpt", "P1")],
            mode="normal",
            oracle_p=torch.full((1, 2, 8), 0.125),
        )
        with bridge.physical_session(sess):
            with self.assertRaises(RuntimeError):
                bridge.forward_pure_text(input_ids=ids)
        self.assertIsNone(bridge._active_session)

    def test_t2_f15_02_negative_stray_hook_detected_and_rejected(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13120)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl", max_rows=2)
        target_mod = next(m for _, m in lm.named_modules())
        handle = target_mod.register_forward_hook(lambda m, i, o: o)
        try:
            with self.assertRaises(RuntimeError):
                bridge.forward_pure_text(input_ids=torch.tensor([[1, 2, 3]], dtype=torch.long))
            with self.assertRaises(RuntimeError):
                H.call_with_accepted_kwargs(cap_fn, lm, tok, gate0_rows, decode_steps=2)
        finally:
            handle.remove()

    def test_t2_f15_03_negative_logit_perturbation_fails_gate0_audit(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        g0_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_gate0_pure_text_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13121)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl", max_rows=4)
        native_ref = H.call_with_accepted_kwargs(cap_fn, lm, tok, gate0_rows, decode_steps=2)
        orig_fwd = bridge.forward_pure_text

        def _perturbed_fwd(*args: Any, **kwargs: Any) -> Any:
            out = orig_fwd(*args, **kwargs)
            if isinstance(out, dict) and "logits" in out:
                out = dict(out)
                out["logits"] = out["logits"] + 1e-4
            elif hasattr(out, "logits"):
                out.logits = out.logits + 1e-4
            return out

        bridge.forward_pure_text = _perturbed_fwd
        rep = g0_fn(bridge, native_ref, decode_steps=2)
        self.assertFalse(bool(rep["gate0_pass"]))
        self.assertGreater(float(rep["max_abs_logit_diff"]), 0.0)

    def test_t2_f15_04_boundary_decode_steps_1_and_empty_prompt(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        g0_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_gate0_pure_text_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13122)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        rows = [{"example_id": "empty_0", "prompt": "", "reset_cache": True}]
        native_ref = H.call_with_accepted_kwargs(cap_fn, lm, tok, rows, decode_steps=1)
        rep = g0_fn(bridge, native_ref, decode_steps=1)
        self.assertTrue(bool(rep["gate0_pass"]))

    def test_t2_f15_05_negative_nonfinite_logits_fail_gate0(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13123)
        orig_lm_fwd = lm.forward

        def _nan_fwd(*args: Any, **kwargs: Any) -> Any:
            out = orig_lm_fwd(*args, **kwargs)
            if isinstance(out, dict) and "logits" in out:
                out["logits"] = out["logits"] * float("nan")
            elif hasattr(out, "logits"):
                out.logits = out.logits * float("nan")
            return out

        lm.forward = _nan_fwd
        with self.assertRaises((AssertionError, ValueError, RuntimeError)):
            H.call_with_accepted_kwargs(
                cap_fn, lm, tok, [{"example_id": "nan0", "prompt": "hello", "reset_cache": True}], decode_steps=1
            )

    # =======================================================================
    # F16: FP64 Kernel Audit & Subprocess Isolation Guard (6 Tests)
    # =======================================================================

    def test_t2_f16_01_negative_fp64_audit_rejects_under_512_points(self) -> None:
        audit_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_fp64_kernel_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13124)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        rows = H.load_allowlist_rows("dev_atomic.jsonl", max_rows=10)
        rep: Any = None
        raised = False
        try:
            rep = H.call_with_accepted_kwargs(audit_fn, bridge, rows, H.EXPECTED_TRAIN_STATS, min_points=512, rel_tol=1e-5)
        except (ValueError, AssertionError):
            raised = True
        if not raised:
            self.assertIsInstance(rep, dict)
            self.assertFalse(bool(rep["kernel_audit_pass"]))
            self.assertLess(int(rep["n_points"]), 512)

    def test_t2_f16_02_negative_fp64_audit_catches_stats_and_kernel_perturbation(self) -> None:
        audit_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_fp64_kernel_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13125)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl")
        rows_512 = [dict(r, example_id=f"{r['example_id']}_{k}") for k in range(2) for r in dev_rows]
        bad_stats = dict(H.EXPECTED_TRAIN_STATS, s_0=H.EXPECTED_TRAIN_STATS["s_0"] + 10.0)
        rep = H.call_with_accepted_kwargs(audit_fn, bridge, rows_512, bad_stats, min_points=512, rel_tol=1e-5)
        self.assertFalse(bool(rep["kernel_audit_pass"]))
        self.assertGreaterEqual(int(rep["violations"]), 1)

    def test_t2_f16_03_negative_worker_rejects_polluted_missing_and_bad_hex_jsonl(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13126, milestone="M2")
        bridge = H.instantiate_bridge(lm, tok, arm="B0", milestone="M2")
        H.freeze_for_joint_whitelist(bridge)
        with tempfile.TemporaryDirectory() as td:
            ckpt = Path(td) / "ckpt_b0.pt"
            bridge.export_checkpoint(ckpt)
            for idx, bad_row in enumerate([
                {"example_id": "x0", "prompt": "p", "packet_hex": H.make_u3_packet_hex(), "oracle_p": [0.125] * 8},
                {"example_id": "x1", "prompt": "p"},
                {"example_id": "x2", "prompt": "p", "packet_hex": "00" * 33},
            ]):
                in_p = Path(td) / f"bad_{idx}.jsonl"
                H.write_jsonl(in_p, [bad_row])
                cp = H.run_cli([
                    str(worker_path), "--checkpoint", str(ckpt), "--sanitized-input-jsonl", str(in_p),
                    "--output-jsonl", str(Path(td) / f"out_{idx}.jsonl"), "--arm", "B0", "--mock-tiny",
                ])
                self.assertNotEqual(cp.returncode, 0)

    def test_t2_f16_04_negative_worker_rejects_forbidden_arms_and_arm_mismatch(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13127, milestone="M2")
        bridge = H.instantiate_bridge(lm, tok, arm="B0", milestone="M2")
        H.freeze_for_joint_whitelist(bridge)
        with tempfile.TemporaryDirectory() as td:
            ckpt = Path(td) / "ckpt_b0.pt"
            bridge.export_checkpoint(ckpt)
            in_p = Path(td) / "in.jsonl"
            H.write_jsonl(in_p, [{"example_id": "ok", "prompt": "p", "packet_hex": H.make_u3_packet_hex()}])
            for arm_arg in ("A", "O", "invalid_arm", "B+"):
                cp = H.run_cli([
                    str(worker_path), "--checkpoint", str(ckpt), "--sanitized-input-jsonl", str(in_p),
                    "--output-jsonl", str(Path(td) / f"out_{arm_arg}.jsonl"), "--arm", arm_arg, "--mock-tiny",
                ])
                self.assertNotEqual(cp.returncode, 0)

    def test_t2_f16_05_negative_runtime_isolation_catches_injected_banned_module_allows_3p(self) -> None:
        H.MilestoneResolver.require_symbol("neural_worker_v13", "_assert_runtime_isolation", "M2")
        probe = (
            "import sys, types\n"
            f"sys.path.insert(0, {str(H.REPO_ROOT)!r})\n"
            "from research.stage13_pilot.neural_worker_v13 import _assert_runtime_isolation as iso\n"
            "sys.modules['accelerate.data_loader'] = types.ModuleType('accelerate.data_loader')\n"
            "iso()\n"
            "sys.modules['baselines'] = types.ModuleType('baselines')\n"
            "try:\n"
            "    iso()\n"
            "except RuntimeError:\n"
            "    print('CAUGHT_BANNED_OK')\n"
            "else:\n"
            "    raise AssertionError('Expected RuntimeError for banned module')\n"
        )
        cp = H.run_cli(["-c", probe])
        self.assertEqual(cp.returncode, 0, msg=cp.stdout + "\n" + cp.stderr[-1000:])
        self.assertIn("CAUGHT_BANNED_OK", cp.stdout)

    def test_t2_f16_06_negative_two_sided_erased_and_ndr_perturbation_detected(self) -> None:
        ndr_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_ndr_eq_keep_flags", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13128)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl", max_rows=4)
        orig_gen = bridge.greedy_generate_batch

        def _skew_ndr(*args: Any, **kwargs: Any) -> Any:
            out = orig_gen(*args, **kwargs)
            if kwargs.get("mode") == "ndr" and isinstance(out, tuple) and len(out) == 2:
                res_list, lg_list = out
                lg_new = [t + 1e-3 if t is not None else t for t in lg_list]
                return res_list, lg_new
            return out

        bridge.greedy_generate_batch = _skew_ndr
        rep = H.call_with_accepted_kwargs(ndr_fn, bridge, dev_rows)
        self.assertGreater(float(rep["max_first_step_abs_logit_diff"]), 0.0)

    # =======================================================================
    # F17: Zero-Leak Colab Launcher & Cleanup (5 Tests)
    # =======================================================================

    def test_t2_f17_01_negative_refuses_launch_when_active_assignments_nonzero(self) -> None:
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        calls: list[list[str]] = []

        def _fake_run(args: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
            calls.append(list(args))
            return subprocess.CompletedProcess(args, 0, "Active assignments: 1\nUsage rate: 1.50/hr\n", "")

        orig_run = mod.run_cmd
        orig_res = getattr(mod, "resolve_colab_exe", None)
        try:
            mod.run_cmd = _fake_run
            if orig_res is not None:
                mod.resolve_colab_exe = lambda: "colab"
            with self.assertRaises(RuntimeError):
                mod.main(["--phase", "1"])
        finally:
            mod.run_cmd = orig_run
            if orig_res is not None:
                mod.resolve_colab_exe = orig_res
        self.assertFalse(any("new" in " ".join(c) for c in calls))

    def test_t2_f17_02_negative_all_bf16_pools_unavailable_exits_75_no_t4(self) -> None:
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        calls: list[list[str]] = []

        def _fake_run(args: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
            calls.append(list(args))
            if "usage" in " ".join(args):
                return subprocess.CompletedProcess(args, 0, "Active assignments: 0\nUsage rate: 0.00/hr\n", "")
            return subprocess.CompletedProcess(args, 1, "", "no capacity")

        orig_run = mod.run_cmd
        orig_res = getattr(mod, "resolve_colab_exe", None)
        orig_sleep = mod.time.sleep
        try:
            mod.run_cmd = _fake_run
            mod.time.sleep = lambda _: None
            if orig_res is not None:
                mod.resolve_colab_exe = lambda: "colab"
            rc = mod.main(["--phase", "1"])
        finally:
            mod.run_cmd = orig_run
            mod.time.sleep = orig_sleep
            if orig_res is not None:
                mod.resolve_colab_exe = orig_res
        self.assertEqual(int(rc), 75)
        self.assertFalse(any("T4" in " ".join(c) for c in calls))

    def test_t2_f17_03_timeout_recheck_reuses_late_active_session(self) -> None:
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        fn = H.MilestoneResolver.require_symbol("launch_colab_stage13", "try_provision_bf16_pools", "M1")
        sess_name = getattr(mod, "SESSION_NAME", "stage13_pilot")

        def _fake_run(args: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
            joined = " ".join(args)
            if "new" in joined:
                raise subprocess.TimeoutExpired(args, 65)
            if "usage" in joined:
                return subprocess.CompletedProcess(args, 0, "Active assignments: 1\n", "")
            if "sessions" in joined:
                return subprocess.CompletedProcess(args, 0, f"{sess_name} RUNNING\n", "")
            return subprocess.CompletedProcess(args, 0, "ok", "")

        orig_run = mod.run_cmd
        try:
            mod.run_cmd = _fake_run
            gpu_tier, probe_log = fn(colab_exe="colab", session=sess_name)
        finally:
            mod.run_cmd = orig_run
        self.assertEqual(str(gpu_tier), "A100")
        self.assertTrue(any(str(entry.get("status", "")) == "PROVISIONED_ON_RECHECK" for entry in probe_log))

    def test_t2_f17_04_cleanup_guaranteed_on_remote_exec_failure(self) -> None:
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        calls: list[list[str]] = []

        def _fake_run(args: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
            calls.append(list(args))
            joined = " ".join(args)
            if "usage" in joined:
                return subprocess.CompletedProcess(args, 0, "Active assignments: 0\nUsage rate: 0.00/hr\n", "")
            if "new" in joined:
                return subprocess.CompletedProcess(args, 0, "connected", "")
            if "exec" in joined and "_prep" not in joined:
                return subprocess.CompletedProcess(args, 1, "", "remote error")
            return subprocess.CompletedProcess(args, 0, "ok", "")

        orig_run = mod.run_cmd
        orig_res = getattr(mod, "resolve_colab_exe", None)
        orig_sleep = mod.time.sleep
        rc: Any = None
        raised = False
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "fail_cleanup"
            try:
                mod.run_cmd = _fake_run
                mod.time.sleep = lambda _: None
                if orig_res is not None:
                    mod.resolve_colab_exe = lambda: "colab"
                try:
                    rc = mod.main(["--phase", "1", "--out-dir", str(out_dir)])
                except (RuntimeError, subprocess.CalledProcessError):
                    raised = True
            finally:
                mod.run_cmd = orig_run
                mod.time.sleep = orig_sleep
                if orig_res is not None:
                    mod.resolve_colab_exe = orig_res
        if not raised:
            self.assertIsNotNone(rc)
            self.assertNotEqual(int(rc), 0)
        self.assertTrue(any("stop" in " ".join(c) for c in calls))

    def test_t2_f17_05_boundary_external_out_dir_never_leaks_drive_or_user(self) -> None:
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        with tempfile.TemporaryDirectory() as td:
            ext_out = Path(td) / "external_results"

            def _fake_run(args: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
                joined = " ".join(args)
                if "usage" in joined:
                    return subprocess.CompletedProcess(args, 0, "Active assignments: 0\nUsage rate: 0.00/hr\n", "")
                if "new" in joined:
                    return subprocess.CompletedProcess(args, 0, "connected", "")
                if "download" in joined:
                    import tarfile
                    tar_p = Path(args[-1])
                    tar_p.parent.mkdir(parents=True, exist_ok=True)
                    rep_f = Path(td) / "stage13_report.json"
                    rep_f.write_text('{"status": "COMPLETED"}\n', encoding="utf-8")
                    with tarfile.open(tar_p, "w:gz") as tf:
                        tf.add(rep_f, arcname="stage13_report.json")
                    return subprocess.CompletedProcess(args, 0, "ok", "")
                return subprocess.CompletedProcess(args, 0, "ok", "")

            orig_run = mod.run_cmd
            orig_res = getattr(mod, "resolve_colab_exe", None)
            try:
                mod.run_cmd = _fake_run
                if orig_res is not None:
                    mod.resolve_colab_exe = lambda: "colab"
                mod.main(["--phase", "1", "--out-dir", str(ext_out)])
            finally:
                mod.run_cmd = orig_run
                if orig_res is not None:
                    mod.resolve_colab_exe = orig_res
            meta = ext_out / "launcher_meta.json"
            self.assertTrue(meta.is_file())
            self.assertEqual(int(H.run_hygiene_scan([meta])["hygiene_hits"]), 0)

    # =======================================================================
    # F18: Repo Purity, Hygiene & Git Push (5 Self-Contained Tests)
    # =======================================================================

    def test_t2_f18_01_negative_hygiene_catches_drive_email_secret_and_username(self) -> None:
        """[Self-Contained] Verify hygiene scanner catches drive paths, emails, credentials, and username."""
        contracts = H.get_contracts_mod()
        drive_leak = chr(67) + ":/work/x"
        email_leak = "alice" + chr(64) + "example.com"
        cred_leak = "ghp" + "_" + ("A" * 20)
        leak_samples = [
            ("drive_path", drive_leak),
            ("email", email_leak),
            ("credential", cred_leak),
        ]
        user_val = os.environ.get("USERNAME", "").strip()
        if user_val and (len(user_val) >= 4 or not user_val.isascii()):
            leak_samples.append(("local_user_identifier", f"owner = '{user_val}'"))

        with tempfile.TemporaryDirectory() as td:
            for idx, (exp_rule, content) in enumerate(leak_samples):
                f = Path(td) / f"leak_{idx}.txt"
                f.write_text(content + "\n", encoding="utf-8")
                res = contracts.check_hygiene([f])
                self.assertGreaterEqual(int(res["hygiene_hits"]), 1, msg=f"Missed {exp_rule}")
                rules = {h["rule"] for h in res["hits"]}
                self.assertIn(exp_rule, rules)

    def test_t2_f18_02_negative_rejects_duplicate_json_keys_and_nan(self) -> None:
        """[Self-Contained] Verify hygiene and CI scanners reject duplicate JSON keys and NaN."""
        contracts = H.get_contracts_mod()
        ci_mod = H.get_hygiene_ci_mod()
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            dup_json = td_p / "dup.json"
            dup_json.write_text('{"k": 1, "k": 2}\n', encoding="utf-8")
            nan_jsonl = td_p / "nan.jsonl"
            nan_jsonl.write_text('{"x": NaN}\n', encoding="utf-8")

            r1 = contracts.check_hygiene([dup_json])
            r2 = contracts.check_hygiene([nan_jsonl])
            self.assertGreaterEqual(int(r1["hygiene_hits"]), 1)
            self.assertGreaterEqual(int(r2["hygiene_hits"]), 1)
            with self.assertRaises(ValueError):
                ci_mod.scan_file_hygiene(td_p, "dup.json")
            with self.assertRaises(ValueError):
                ci_mod.scan_file_hygiene(td_p, "nan.jsonl")

    def test_t2_f18_03_negative_broken_markdown_link_rejected(self) -> None:
        """[Self-Contained] Verify CI scan_file_hygiene rejects broken relative Markdown links."""
        ci_mod = H.get_hygiene_ci_mod()
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            md_f = td_p / "broken.md"
            md_f.write_text("# Broken\nSee [missing](./does_not_exist.md).\n", encoding="utf-8")
            with self.assertRaises(ValueError) as ctx:
                ci_mod.scan_file_hygiene(td_p, "broken.md")
            self.assertIn("Missing relative link", str(ctx.exception))

    def test_t2_f18_04_boundary_max_file_bytes_and_symlink_rejected(self) -> None:
        """[Self-Contained] Verify hygiene scanner flags files exceeding max_file_bytes and symlinks."""
        contracts = H.get_contracts_mod()
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            big_f = td_p / "oversize.txt"
            big_f.write_bytes(b"a" * 2048)
            res = contracts.check_hygiene([big_f], max_file_bytes=1024)
            self.assertGreaterEqual(int(res["hygiene_hits"]), 1)
            self.assertIn("max_file_bytes", {h["rule"] for h in res["hits"]})

            target_f = td_p / "target.txt"
            target_f.write_text("clean\n", encoding="utf-8")
            link_f: Path | None = td_p / "link.txt"
            try:
                os.symlink(target_f, link_f)
            except (OSError, NotImplementedError):
                link_f = None
            if link_f is not None:
                res_sym = contracts.check_hygiene([link_f])
                self.assertGreaterEqual(int(res_sym["hygiene_hits"]), 1)
                self.assertIn("symlink", {h["rule"] for h in res_sym["hits"]})

    def test_t2_f18_05_boundary_backslash_drive_path_caught_and_pt_log_ignored(self) -> None:
        """[Self-Contained] Verify escaped backslash drive path is caught and *.pt/*.log are gitignored."""
        contracts = H.get_contracts_mod()
        bs_path = chr(68) + ":" + chr(92) * 2 + "cache" + chr(92) * 2 + "model"
        with tempfile.TemporaryDirectory() as td:
            py_f = Path(td) / "leak.py"
            py_f.write_text(f"X = '{bs_path}'\n", encoding="utf-8")
            res = contracts.check_hygiene([py_f])
            self.assertGreaterEqual(int(res["hygiene_hits"]), 1)
            self.assertIn("drive_path", {h["rule"] for h in res["hits"]})

        cp = subprocess.run(
            ["git", "-C", str(H.REPO_ROOT), "check-ignore", "research/stage13_pilot/x.pt", "research/stage13_pilot/run.log"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        self.assertEqual(cp.returncode, 0, msg=cp.stdout + cp.stderr)
