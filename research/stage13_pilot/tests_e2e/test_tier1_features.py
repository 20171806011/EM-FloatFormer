"""Tier 1 E2E Tests: Happy-Path & Contract Verification across Features F01–F18 (95 Tests).

Every test is self-contained, deterministic, and opaque-box against ``PROJECT.md``
Interface Contracts. Pending M1–M3 modules resolve through ``MilestoneResolver``
(skipping ONLY when the target module or GPU phase directory is absent on disk,
while failing immediately on broken existing modules or missing symbols).
"""
from __future__ import annotations

import ast
import importlib.util
import json
import math
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any

import numpy as np
import torch
import torch.nn.functional as F

from research.stage13_pilot.tests_e2e import harness as H


def _extract_effective_we_blocks(
    bridge: Any,
    layer_idx: int,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Extract effective (W_old, W_safe, W_all) matrices (D, K+1) from Stage13Bridge."""
    if hasattr(bridge, "get_effective_energy_matrices"):
        res = bridge.get_effective_energy_matrices(layer_idx)
        if isinstance(res, dict):
            w_old = res["old"]
            w_safe = res["safe"]
        else:
            w_old, w_safe = res[0], res[1]
        return w_old.detach().float(), w_safe.detach().float(), torch.cat([w_old, w_safe], dim=1).detach().float()

    if hasattr(bridge, "energy_writes"):
        mod = bridge.energy_writes[str(layer_idx)] if isinstance(bridge.energy_writes, torch.nn.ModuleDict) else bridge.energy_writes[layer_idx]
        if hasattr(mod, "get_window_matrices") or hasattr(mod, "get_effective_matrices"):
            w_old, w_safe = H.get_isometric_window_matrices(mod)
            return w_old.detach().float(), w_safe.detach().float(), torch.cat([w_old, w_safe], dim=1).detach().float()
        if hasattr(mod, "effective_weight"):
            w = mod.effective_weight().detach().float()
            k1 = w.shape[1] // 2
            return w[:, :k1], w[:, k1:], w

    if hasattr(bridge, "R_E"):
        key = f"L{layer_idx}" if f"L{layer_idx}" in bridge.R_E else str(layer_idx)
        mod = bridge.R_E[key] if isinstance(bridge.R_E, torch.nn.ModuleDict) else bridge.R_E
        if hasattr(mod, "get_window_matrices") or hasattr(mod, "get_effective_matrices"):
            w_old, w_safe = H.get_isometric_window_matrices(mod)
            return w_old.detach().float(), w_safe.detach().float(), torch.cat([w_old, w_safe], dim=1).detach().float()
        if hasattr(mod, "effective_weight"):
            w = mod.effective_weight().detach().float()
            k1 = w.shape[1] // 2
            return w[:, :k1], w[:, k1:], w

    raise AssertionError(
        f"Stage13Bridge exposes neither get_effective_energy_matrices nor energy_writes/R_E effective weights for layer {layer_idx}."
    )


def _gram_diagnostics(w_mat: torch.Tensor) -> tuple[float, float, float]:
    """Return (kappa2_G, max_off_diag_cos, col_norm_ratio)."""
    w64 = w_mat.detach().to(torch.float64)
    norms = torch.linalg.norm(w64, dim=0)
    norm_ratio = float((norms.max() / norms.min().clamp_min(1e-12)).item())
    gram = w64.T @ w64
    svals = torch.linalg.svdvals(w64)
    kappa2 = float(((svals.max() / svals.min().clamp_min(1e-12)) ** 2).item())
    unit = w64 / norms.unsqueeze(0).clamp_min(1e-12)
    cos_mat = unit.T @ unit
    off = cos_mat - torch.eye(cos_mat.shape[0], dtype=torch.float64)
    max_off = float(off.abs().max().item()) if off.numel() > 1 else 0.0
    return kappa2, max_off, norm_ratio


class TestTier1Features(unittest.TestCase):
    """Tier 1 Happy-Path & Contract Tests (95 tests across F01–F18)."""

    # =======================================================================
    # F01: R_F Primitive-Gated Routing (M1)
    # =======================================================================

    def test_t1_f01_01_p1_p2_zero_flag_delta_vs_p3_nonzero(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13001)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for name, p in bridge.named_parameters():
                if "r_f" in name.lower() or "flag" in name.lower():
                    p.normal_(0.0, 0.2)

        pkt_hex = H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)
        erased_hex = H.make_u3_packet_hex(flags_0_override=0x00, flags_1_override=0x00)
        rows_keep = [
            H.make_atomic_row("f01_p1", "P1", packet_hex=pkt_hex),
            H.make_atomic_row("f01_p2", "P2", packet_hex=pkt_hex),
            H.make_atomic_row("f01_p3", "P3", packet_hex=pkt_hex),
        ]
        rows_erased = [dict(r, packet_hex=erased_hex) for r in rows_keep]
        oracle_p = torch.full((3, 2, 8), 0.125, dtype=torch.float32)

        out_keep = H.greedy_generate_rows(
            bridge, rows_keep, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
        )
        out_er = H.greedy_generate_rows(
            bridge, rows_erased, mode="erased", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
        )
        logits_k = out_keep["first_step_logits"]
        logits_e = out_er["first_step_logits"]
        self.assertEqual(float((logits_k[0] - logits_e[0]).abs().max().item()), 0.0)
        self.assertEqual(float((logits_k[1] - logits_e[1]).abs().max().item()), 0.0)
        self.assertGreater(float((logits_k[2] - logits_e[2]).abs().max().item()), 1e-4)

    def test_t1_f01_02_p3_flag_bit_flip_isolated_to_p3(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13002)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for name, p in bridge.named_parameters():
                if "r_f" in name.lower() or "flag" in name.lower():
                    p.normal_(0.0, 0.25)

        pkt_acc = H.make_u3_packet_hex(flags_0_override=0x13, flags_1_override=0x10)
        pkt_fb = H.make_u3_packet_hex(flags_0_override=0x21, flags_1_override=0x10)
        rows_a = [
            H.make_atomic_row("a_p1", "P1", packet_hex=pkt_acc),
            H.make_atomic_row("a_p2", "P2", packet_hex=pkt_acc),
            H.make_atomic_row("a_p3", "P3", packet_hex=pkt_acc),
        ]
        rows_b = [
            H.make_atomic_row("b_p1", "P1", packet_hex=pkt_fb),
            H.make_atomic_row("b_p2", "P2", packet_hex=pkt_fb),
            H.make_atomic_row("b_p3", "P3", packet_hex=pkt_fb),
        ]
        oracle_p = torch.full((3, 2, 8), 0.125, dtype=torch.float32)
        la = H.greedy_generate_rows(
            bridge, rows_a, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
        )["first_step_logits"]
        lb = H.greedy_generate_rows(
            bridge, rows_b, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
        )["first_step_logits"]
        self.assertEqual(float((la[0] - lb[0]).abs().max().item()), 0.0)
        self.assertEqual(float((la[1] - lb[1]).abs().max().item()), 0.0)
        self.assertGreater(float((la[2] - lb[2]).abs().max().item()), 1e-4)

    def test_t1_f01_03_mixed_batch_per_sample_routing(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13003)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for name, p in bridge.named_parameters():
                if "r_f" in name.lower() or "flag" in name.lower():
                    p.normal_(0.0, 0.2)

        pkt = H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x10)
        prims = ["P1", "P2", "P3", "P1", "P3"]
        rows = [H.make_atomic_row(f"mb_{i}", pr, packet_hex=pkt) for i, pr in enumerate(prims)]
        oracle_p = torch.full((5, 2, 8), 0.125, dtype=torch.float32)
        lk = H.greedy_generate_rows(
            bridge, rows, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
        )["first_step_logits"]
        le = H.greedy_generate_rows(
            bridge, rows, mode="erased", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
        )["first_step_logits"]
        for idx in (0, 1, 3):
            self.assertEqual(float((lk[idx] - le[idx]).abs().max().item()), 0.0)
        for idx in (2, 4):
            self.assertGreater(float((lk[idx] - le[idx]).abs().max().item()), 1e-4)

    def test_t1_f01_04_res_norm_f_session_audit_zero_for_p1_p2(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13004)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for name, p in bridge.named_parameters():
                if "r_f" in name.lower() or "flag" in name.lower():
                    p.normal_(0.0, 0.2)

        pkt = H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)
        oracle_p = torch.full((2, 2, 8), 0.125, dtype=torch.float32)
        inp = torch.arange(1, 13, dtype=torch.long).unsqueeze(0).expand(2, -1)
        attn = torch.ones_like(inp)
        for prim in ("P1", "P2", "P3"):
            rows = [H.make_atomic_row(f"{prim}_0", prim, packet_hex=pkt), H.make_atomic_row(f"{prim}_1", prim, packet_hex=pkt)]
            sess = H.make_physical_session(
                bridge, rows, mode="erased_keep_flags", oracle_p=oracle_p, rf_start=torch.full((2,), 4, dtype=torch.long)
            )
            with torch.inference_mode():
                with bridge.physical_session(sess):
                    bridge.lm(input_ids=inp, attention_mask=attn, use_cache=False)
            self.assertGreater(len(sess.res_norm_F_vals), 0)
            norm_f = float(max(sess.res_norm_F_vals))
            if prim in ("P1", "P2"):
                self.assertLess(norm_f, 1e-7)
            else:
                self.assertGreater(norm_f, 1e-5)

    def test_t1_f01_05_rf_warmup_preserves_p1_p2_invariance(self) -> None:
        fn = H.MilestoneResolver.require_symbol_any("train_v13", ("train_shared_warmups", "train_rf_warmup"), "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13005)
        rows = [
            H.make_atomic_row("w_p1", "P1"),
            H.make_atomic_row("w_p2", "P2"),
            H.make_atomic_row("w_p3_safe", "P3", target="S1:SAFE ANS:YES", packet_hex=H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)),
            H.make_atomic_row("w_p3_old", "P3", target="S1:OLD ANS:NO", packet_hex=H.make_u3_packet_hex(flags_0_override=0x61, flags_1_override=0x10)),
        ]
        warm_res = fn(
            lm,
            tok,
            rows,
            H.EXPECTED_TRAIN_STATS,
            seed=13005,
            format_steps=2,
            rf_steps=2,
            batch_size=3,
            use_grad_ckpt=False,
        )
        fmt_state, rf_state, rf_gate_state = warm_res[0], warm_res[1], warm_res[2]
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        bridge.format_adapter.load_state_dict(fmt_state)
        bridge.R_F.load_state_dict(rf_state)
        with torch.no_grad():
            bridge.w_rf_gate.copy_(rf_gate_state)

        test_rows = [
            H.make_atomic_row(f"dev_{i}", pr, packet_hex=H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F))
            for i in range(6)
            for pr in ("P1", "P2")
        ]
        oracle_p = torch.full((len(test_rows), 2, 8), 0.125, dtype=torch.float32)
        lk = H.greedy_generate_rows(
            bridge, test_rows, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
        )["first_step_logits"]
        le = H.greedy_generate_rows(
            bridge, test_rows, mode="erased", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
        )["first_step_logits"]
        self.assertEqual(float((lk - le).abs().max().item()), 0.0)
        p_k = F.log_softmax(lk.double(), dim=-1)
        p_e = F.softmax(le.double(), dim=-1)
        kl = F.kl_div(p_k, p_e, reduction="batchmean")
        self.assertLess(abs(float(kl.item())), 1e-10)

    # =======================================================================
    # F02: R_E Equal-Norm Orthogonalization kappa_2(G)=1 (M1)
    # =======================================================================

    def test_t1_f02_01_init_gram_condition_unity_mock_and_2560(self) -> None:
        for builder in (lambda: H.instantiate_tiny_mock(seed=13006), lambda: H.build_2560_stub(milestone="M1")):
            lm, tok = builder()
            bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
            layers = getattr(bridge, "active_layers", H.ACTIVE_LAYERS)
            for layer_idx in layers:
                w_old, w_safe, w_all = _extract_effective_we_blocks(bridge, layer_idx)
                for w_blk in (w_old, w_safe, w_all):
                    kappa2, max_off, norm_ratio = _gram_diagnostics(w_blk)
                    self.assertLessEqual(kappa2, 1.0 + 1e-5)
                    self.assertLess(max_off, 1e-5)
                    self.assertLessEqual(norm_ratio, 1.0 + 1e-5)

    def test_t1_f02_02_gram_unity_preserved_after_10_adamw_steps(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13007)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        params = [p for n, p in bridge.named_parameters() if "r_e" in n.lower() or "energy" in n.lower() or "w_e" in n.lower() or "beta" in n.lower()]
        self.assertTrue(len(params) > 0)
        for p in params:
            p.requires_grad_(True)
        opt = torch.optim.AdamW(params, lr=1e-2)
        rows = [H.make_atomic_row(f"step_{i}", "P1") for i in range(2)]
        oracle_p = torch.full((2, 2, 8), 0.125, dtype=torch.float32)

        for _ in range(10):
            opt.zero_grad()
            logits, _ = H.forward_rows_differentiable(bridge, rows, mode="normal", oracle_p=oracle_p)
            loss = (logits.float() ** 2).mean()
            loss.backward()
            opt.step()
            if hasattr(bridge, "retract_stiefel_"):
                bridge.retract_stiefel_()
            for layer_idx in getattr(bridge, "active_layers", H.ACTIVE_LAYERS):
                _, _, w_all = _extract_effective_we_blocks(bridge, layer_idx)
                kappa2, max_off, norm_ratio = _gram_diagnostics(w_all)
                self.assertLessEqual(kappa2, 1.0 + 1e-5)
                self.assertLess(max_off, 1e-5)
                self.assertLessEqual(norm_ratio, 1.0 + 1e-5)

    def test_t1_f02_03_whitelist_zero_bias_fp32_master(self) -> None:
        for builder in (lambda: H.instantiate_tiny_mock(seed=13008), lambda: H.build_2560_stub(milestone="M1")):
            lm, tok = builder()
            bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
            H.freeze_for_joint_whitelist(bridge)
            wl = bridge.verify_whitelist(stage="joint")
            self.assertEqual(int(wl["backbone_trainable_params"]), 0)
            for mod_name, mod in (("R_E", bridge.R_E), ("R_F", bridge.R_F), ("format_adapter", bridge.format_adapter)):
                for pname, p in mod.named_parameters():
                    self.assertNotIn("bias", pname.lower(), msg=f"Bias param in {mod_name}: {pname}")
                    self.assertEqual(p.dtype, torch.float32)
            self.assertEqual(bridge.w_rf_gate.dtype, torch.float32)

    def test_t1_f02_04_selective_window_readout_zero_leakage(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13009)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        layer_idx = getattr(bridge, "active_layers", H.ACTIVE_LAYERS)[0]
        w_old, w_safe, _ = _extract_effective_we_blocks(bridge, layer_idx)
        cross = (w_old.T @ w_safe).abs().max().item()
        self.assertLess(float(cross), 1e-5)
        k_plus_1 = w_old.shape[1]
        unit_vec = torch.zeros(k_plus_1, dtype=torch.float32)
        unit_vec[0] = 1.0
        y_safe = w_safe @ unit_vec
        proj_onto_old = w_old.T @ y_safe
        self.assertLess(float(proj_onto_old.abs().max().item()), 1e-5)

    def test_t1_f02_05_checkpoint_roundtrip_preserves_kappa_and_logits(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13010)
        b1 = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        H.freeze_for_joint_whitelist(b1)
        with tempfile.TemporaryDirectory() as td:
            ckpt_p = Path(td) / "ckpt_arm_o.pt"
            b1.export_checkpoint(ckpt_p)
            b2 = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
            b2.load_checkpoint(ckpt_p)

        rows = [H.make_atomic_row(f"rt_{i}", pr) for i, pr in enumerate(("P1", "P2", "P3", "P1"))]
        oracle_p = torch.full((4, 2, 8), 0.125, dtype=torch.float32)
        l1 = H.greedy_generate_rows(b1, rows, mode="normal", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        l2 = H.greedy_generate_rows(b2, rows, mode="normal", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        self.assertLess(float((l1 - l2).abs().max().item()), 1e-6)
        for layer_idx in getattr(b2, "active_layers", H.ACTIVE_LAYERS):
            _, _, w_all = _extract_effective_we_blocks(b2, layer_idx)
            kappa2, _, _ = _gram_diagnostics(w_all)
            self.assertLessEqual(kappa2, 1.0 + 1e-5)

    # =======================================================================
    # F03: P2 Consistency Evaluator Fix (M1)
    # =======================================================================

    def test_t1_f03_01_all_valid_pairs_p1_p2_p3_legal(self) -> None:
        parse_fn = H.MilestoneResolver.require_symbol("eval_v13", "parse_atomic_prediction", "M1")
        for prim, pairs in H.VALID_PAIRS_BY_PRIM.items():
            for s1_val, ans_val in pairs:
                out = parse_fn(f"S1:{s1_val} ANS:{ans_val}", prim)
                self.assertTrue(out["legal"], msg=f"Expected legal=True for {prim} {s1_val}/{ans_val}")
                self.assertEqual(out["s1"], s1_val)
                self.assertEqual(out["ans"], ans_val)

    def test_t1_f03_02_p2_contradictory_pairs_marked_illegal(self) -> None:
        parse_fn = H.MilestoneResolver.require_symbol("eval_v13", "parse_atomic_prediction", "M1")
        for bad in ("S1:A ANS:B", "S1:B ANS:A"):
            out = parse_fn(bad, "P2")
            self.assertFalse(out["legal"], msg=f"Contradictory P2 output {bad!r} must be illegal")

    def test_t1_f03_03_p1_contradictory_pairs_marked_illegal(self) -> None:
        parse_fn = H.MilestoneResolver.require_symbol("eval_v13", "parse_atomic_prediction", "M1")
        for bad in ("S1:HI ANS:NO", "S1:LO ANS:YES"):
            out = parse_fn(bad, "P1")
            self.assertFalse(out["legal"], msg=f"Contradictory P1 output {bad!r} must be illegal")

    def test_t1_f03_04_scorer_gates_ans_s1_exact_on_pair_legality(self) -> None:
        score_fn = H.MilestoneResolver.require_symbol("eval_v13", "score_predictions_against_targets", "M1")
        rows = [H.make_atomic_row(f"p2_{i}", "P2", target=tgt) for i, tgt in enumerate(("S1:A ANS:A", "S1:B ANS:B", "S1:A ANS:A", "S1:B ANS:B"))]
        preds = [{"raw_output": txt} for txt in ("S1:A ANS:A", "S1:A ANS:B", "S1:B ANS:A", "S1:B ANS:B")]
        res = score_fn(rows, preds)
        self.assertEqual(int(res["legal_count"]), 2)
        self.assertAlmostEqual(float(res["legal_rate"]), 0.5, places=6)
        self.assertEqual(int(res["exact_count"]), 2)
        self.assertEqual(int(res["ans_count"]), 2)
        self.assertEqual(int(res["s1_count"]), 2)
        self.assertAlmostEqual(float(res["legal_ans_acc"]), 1.0, places=6)

    def test_t1_f03_05_normalization_equivalence_with_pair_consistency(self) -> None:
        parse_fn = H.MilestoneResolver.require_symbol("eval_v13", "parse_atomic_prediction", "M1")
        self.assertTrue(parse_fn("s1:a; ans:a\nignore", "P2")["legal"])
        self.assertFalse(parse_fn("s1:a | ans:b", "P2")["legal"])
        self.assertTrue(parse_fn("s1:hi\tans:yes", "P1")["legal"])

    # =======================================================================
    # F04: 1x S1/ANS Decision Weighting (M1)
    # =======================================================================

    def test_t1_f04_01_locate_decision_tokens_finds_idx_ans_all_prims(self) -> None:
        locate_fn = H.MilestoneResolver.require_symbol("train_v13", "_locate_decision_tokens", "M1")
        _, tok = H.instantiate_tiny_mock(seed=13011)
        for prim, pairs in H.VALID_PAIRS_BY_PRIM.items():
            for s1_val, ans_val in pairs:
                for tok_arg in (tok, None):
                    info = locate_fn(tok_arg, f"S1:{s1_val} ANS:{ans_val}", prim)
                    self.assertIsNotNone(info["idx_s1"])
                    self.assertIsNotNone(info["idx_ans"])
                    self.assertGreaterEqual(int(info["idx_s1"]), 0)
                    self.assertGreater(int(info["idx_ans"]), int(info["idx_s1"]))
                    self.assertLess(int(info["idx_ans"]), len(info["t_ids"]))

    def test_t1_f04_02_exact_1x_gradient_ratio_p1_p2_p3(self) -> None:
        train_mod = H.MilestoneResolver.require_module("train_v13", "M1")
        build_fn = H.MilestoneResolver.require_symbol("train_v13", "_build_cached_sequences_v13", "M1")
        accum_fn = H.MilestoneResolver.require_symbol("train_v13", "_run_cached_step_accum", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13012)
        for prim, tgt in (("P1", "S1:HI ANS:YES"), ("P2", "S1:A ANS:A"), ("P3", "S1:SAFE ANS:YES")):
            bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
            for p in bridge.R_E.parameters():
                p.requires_grad_(True)
            row = H.make_atomic_row(f"ratio_{prim}", prim, target=tgt)
            cached = build_fn(bridge, [row])
            oracle_p = torch.full((1, 2, 8), 0.125, dtype=torch.float32)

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
                    ce_lambda=0.0,
                    oracle_p_batch=oracle_p,
                    pass_primitive_ids=True,
                )
            finally:
                bridge.lm_head = orig_head

            self.assertEqual(len(captured), 1)
            lg = captured[0]
            self.assertIsNotNone(lg.grad)
            idx_s1 = int(cached[0]["idx_s1"])
            idx_ans = int(cached[0]["idx_ans"])
            self.assertGreater(idx_ans, idx_s1)
            g_s1 = float(lg.grad[idx_s1].norm().item())
            g_ans = float(lg.grad[idx_ans].norm().item())
            self.assertGreater(g_s1, 0.0)
            self.assertAlmostEqual(g_s1 / g_ans, 1.0, places=5)

    def test_t1_f04_03_joint_s1_and_ans_loss_reduction_mock(self) -> None:
        build_fn = H.MilestoneResolver.require_symbol("train_v13", "_build_cached_sequences_v13", "M1")
        accum_fn = H.MilestoneResolver.require_symbol("train_v13", "_run_cached_step_accum", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13014)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        for p in bridge.R_E.parameters():
            p.requires_grad_(True)
        rows = [
            H.make_atomic_row("s13_p1", "P1", target="S1:HI ANS:YES"),
            H.make_atomic_row("s13_p2", "P2", target="S1:A ANS:A"),
            H.make_atomic_row("s13_p3", "P3", target="S1:SAFE ANS:YES"),
        ]
        cached = build_fn(bridge, rows)
        self.assertTrue(all(int(item["idx_ans"]) > int(item["idx_s1"]) for item in cached), msg=[(it["primitive"], it["idx_s1"], it["idx_ans"]) for it in cached])
        oracle_p = torch.full((3, 2, 8), 0.125, dtype=torch.float32)
        pkts = [r["packet_hex"] for r in rows]
        opt = torch.optim.AdamW(list(bridge.R_E.parameters()), lr=5e-2)
        dec_vals: list[float] = []
        for _ in range(6):
            opt.zero_grad()
            m = accum_fn(
                bridge,
                cached,
                packet_hexes=pkts,
                mode="normal",
                use_format_adapter=True,
                use_grad_ckpt=False,
                ce_lambda=0.25,
                oracle_p_batch=oracle_p,
                pass_primitive_ids=True,
            )
            dec_vals.append(float(m["decision_ce"]))
            opt.step()
            bridge.retract_stiefel_()
        self.assertTrue(all(math.isfinite(v) for v in dec_vals))
        self.assertLess(dec_vals[-1], dec_vals[0])

    def test_t1_f04_04_no_desync_band_under_equal_weights(self) -> None:
        build_fn = H.MilestoneResolver.require_symbol("train_v13", "_build_cached_sequences_v13", "M1")
        accum_fn = H.MilestoneResolver.require_symbol("train_v13", "_run_cached_step_accum", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13013)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        for p in bridge.R_E.parameters():
            p.requires_grad_(True)
        row = H.make_atomic_row("nodesync", "P2", target="S1:A ANS:A")
        cached = build_fn(bridge, [row])
        oracle_p = torch.full((1, 2, 8), 0.125, dtype=torch.float32)
        idx_s1 = int(cached[0]["idx_s1"])
        idx_ans = int(cached[0]["idx_ans"])
        self.assertGreater(idx_ans, idx_s1)
        t_s1 = int(cached[0]["t_ids"][idx_s1])
        t_ans = int(cached[0]["t_ids"][idx_ans])
        theta = torch.tensor(0.0, dtype=torch.float32, requires_grad=True)
        orig_head = bridge.lm_head

        def _antisym_probe_fn(y_orig: torch.Tensor) -> torch.Tensor:
            z = (y_orig - y_orig.detach()).clone()
            z[idx_s1, t_s1] = z[idx_s1, t_s1] + theta
            z[idx_ans, t_ans] = z[idx_ans, t_ans] - theta
            return z

        bridge.lm_head = H.HeadWrapper(orig_head, _antisym_probe_fn)
        try:
            bridge.zero_grad()
            accum_fn(
                bridge,
                cached,
                packet_hexes=[row["packet_hex"]],
                mode="normal",
                use_format_adapter=True,
                use_grad_ckpt=False,
                ce_lambda=0.0,
                oracle_p_batch=oracle_p,
                pass_primitive_ids=True,
            )
        finally:
            bridge.lm_head = orig_head
        self.assertIsNotNone(theta.grad)
        self.assertLess(abs(float(theta.grad.item())), 1e-6)

    def test_t1_f04_05_asymmetric_bpe_merge_tokenizer_locates_both(self) -> None:
        locate_fn = H.MilestoneResolver.require_symbol("train_v13", "_locate_decision_tokens", "M1")

        class _AsymBPETok:
            def __init__(self) -> None:
                self._vocab = {
                    "S1:": 1, "HI": 2, "LO": 3, "A": 4, "B": 5, "SAFE": 6, "OLD": 7,
                    " ANS:": 8, "YES": 9, "NO": 10, "\n": 11, " ": 12, "S1:A": 13, " ANS:A": 14,
                }
                self._inv = {v: k for k, v in self._vocab.items()}

            def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
                out: list[int] = []
                i = 0
                keys = sorted(self._vocab.keys(), key=len, reverse=True)
                while i < len(text):
                    matched = False
                    for k in keys:
                        if text.startswith(k, i):
                            out.append(self._vocab[k])
                            i += len(k)
                            matched = True
                            break
                    if not matched:
                        out.append(12)
                        i += 1
                return out

            def decode(self, ids: list[int], skip_special_tokens: bool = False) -> str:
                return "".join(self._inv[i] for i in ids)

        tok = _AsymBPETok()
        for prim, tgt in (("P1", "S1:HI ANS:YES"), ("P2", "S1:A ANS:A"), ("P3", "S1:SAFE ANS:NO")):
            info = locate_fn(tok, tgt, prim)
            self.assertGreaterEqual(int(info["idx_s1"]), 0)
            self.assertGreater(int(info["idx_ans"]), int(info["idx_s1"]))
            self.assertLess(int(info["idx_ans"]), len(info["t_ids"]))

    # =======================================================================
    # F05: Constant-Norm (K+1)-Dim phi(E) (M1)
    # =======================================================================

    def test_t1_f05_01_constant_l2_norm_across_energy_sweep(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        energies = torch.linspace(-1000.0, 1000.0, 200, dtype=torch.float64)
        for k_val in (4, 8, 16, 32):
            knots = torch.linspace(-500.0, 500.0, k_val, dtype=torch.float64)
            for scale_c in (0.5, 1.0, 2.5):
                phi = encode_fn(energies, knots, scale_c)
                self.assertEqual(tuple(phi.shape), (200, k_val + 1))
                norms = torch.linalg.norm(phi, dim=-1)
                self.assertLess(float((norms - scale_c).abs().max().item()), 1e-10)

    def test_t1_f05_02_exact_augmented_step_gram_identity(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        k_val = 8
        knots = torch.linspace(0.5, 4.0, k_val, dtype=torch.float64)
        energies = torch.tensor([0.1, 0.7, 1.2, 1.8, 2.3, 2.8, 3.3, 3.8, 4.5], dtype=torch.float64)
        scale_c = 1.75
        phi = encode_fn(energies, knots, scale_c)
        gram = phi @ phi.T
        n_bins = torch.tensor([int((e >= knots).sum().item()) for e in energies], dtype=torch.float64)
        expected = (scale_c ** 2) * (1.0 - (n_bins[:, None] - n_bins[None, :]).abs() / float(k_val))
        self.assertLess(float((gram - expected).abs().max().item()), 1e-10)

    def test_t1_f05_03_skew_bilinear_order_breaks_antipodal_zero(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        k_val = 8
        knots = torch.linspace(0.5, 4.0, k_val, dtype=torch.float64)
        energies = torch.tensor([0.1, 1.2, 2.8, 4.5], dtype=torch.float64)
        scale_c = 2.0
        phi = encode_fn(energies, knots, scale_c)
        t_mat = torch.zeros((k_val + 1, k_val + 1), dtype=torch.float64)
        v_k = torch.full((k_val,), 1.0 / math.sqrt(k_val), dtype=torch.float64)
        t_mat[0, 1:] = -v_k
        t_mat[1:, 0] = v_k
        skew = phi @ t_mat @ phi.T
        n_bins = torch.tensor([int((e >= knots).sum().item()) for e in energies], dtype=torch.float64)
        expected = (scale_c ** 2 / float(k_val)) * (n_bins[:, None] - n_bins[None, :])
        self.assertLess(float((skew - expected).abs().max().item()), 1e-10)
        self.assertAlmostEqual(float(skew[-1, 0].item()), scale_c ** 2, places=10)

    def test_t1_f05_04_uniform_coordinate_margin_and_anchor_coord(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        k_val = 8
        knots = torch.linspace(-2.0, 2.0, k_val, dtype=torch.float32)
        scale_c = 1.5
        energies = torch.tensor([-5.0, 0.0, 5.0], dtype=torch.float32)
        phi = encode_fn(energies, knots, scale_c)
        self.assertLess(float((phi[:, 0] - (scale_c / math.sqrt(2.0))).abs().max().item()), 1e-6)
        self.assertLess(float((phi[:, 1:].abs() - (scale_c / math.sqrt(2.0 * k_val))).abs().max().item()), 1e-6)
        for row_idx, e_val in enumerate(energies):
            signs = torch.where(e_val >= knots, 1.0, -1.0)
            self.assertTrue(torch.allclose(torch.sign(phi[row_idx, 1:]), signs))

    def test_t1_f05_05_every_knot_threshold_linearly_separable(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        k_val = 8
        knots = torch.linspace(0.5, 4.0, k_val, dtype=torch.float64)
        scale_c = 1.2
        energies = torch.tensor([0.1, 0.7, 1.2, 1.8, 2.3, 2.8, 3.3, 3.8, 4.5], dtype=torch.float64)
        phi = encode_fn(energies, knots, scale_c)
        expected_mag = scale_c / math.sqrt(2.0 * k_val)
        pos_val = torch.tensor(expected_mag, dtype=torch.float64)
        neg_val = torch.tensor(-expected_mag, dtype=torch.float64)
        for m in range(k_val):
            proj = phi[:, m + 1]
            expected = torch.where(energies >= knots[m], pos_val, neg_val)
            self.assertLess(float((proj - expected).abs().max().item()), 1e-10)

    # =======================================================================
    # F06: Scaled Isometric Disjoint Write W_E^T W_E = beta^2 I (M1)
    # =======================================================================

    def test_t1_f06_01_scaled_isometry_and_disjoint_old_safe_blocks(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        beta = 1.5
        k1 = 9
        mod = cls(D=64, K_plus_1=k1, beta=beta)
        w_old, w_safe = H.get_isometric_window_matrices(mod)
        eye9 = torch.eye(k1, dtype=w_old.dtype)
        self.assertLess(float((w_old.T @ w_old - (beta ** 2) * eye9).abs().max().item()), 1e-5)
        self.assertLess(float((w_safe.T @ w_safe - (beta ** 2) * eye9).abs().max().item()), 1e-5)
        self.assertLess(float((w_old.T @ w_safe).abs().max().item()), 1e-5)

    def test_t1_f06_02_constant_write_norm_zero_cross_window_crowding(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        beta = 1.5
        c_val = 1.0
        knots = torch.linspace(-50.0, 50.0, 8, dtype=torch.float32)
        mod = cls(D=64, K_plus_1=9, beta=beta)
        w_old, w_safe = H.get_isometric_window_matrices(mod)
        e_grid = torch.linspace(-100.0, 100.0, 10, dtype=torch.float32)
        expected_norm = math.sqrt(2.0) * beta * c_val
        for eo in e_grid:
            phi_o = encode_fn(eo, knots, c_val)
            for es in e_grid:
                phi_s = encode_fn(es, knots, c_val)
                y = mod(phi_o.unsqueeze(0), phi_s.unsqueeze(0)).squeeze(0)
                self.assertAlmostEqual(float(torch.linalg.norm(y).item()), expected_norm, places=4)

        w_all = torch.cat([w_old, w_safe], dim=1)
        q_full, _ = torch.linalg.qr(torch.cat([w_all, torch.randn(64, 64 - 18)], dim=1))
        h0 = q_full[:, 25] * 3.0
        phi_o0 = encode_fn(torch.tensor(10.0), knots, c_val)
        phi_s_a = encode_fn(torch.tensor(-80.0), knots, c_val)
        phi_s_b = encode_fn(torch.tensor(80.0), knots, c_val)
        ya = mod(phi_o0.unsqueeze(0), phi_s_a.unsqueeze(0)).squeeze(0)
        yb = mod(phi_o0.unsqueeze(0), phi_s_b.unsqueeze(0)).squeeze(0)
        rms_a = (h0 + ya) * torch.rsqrt((h0 + ya).pow(2).mean() + 1e-6)
        rms_b = (h0 + yb) * torch.rsqrt((h0 + yb).pow(2).mean() + 1e-6)
        self.assertLess(float((w_old.T @ (rms_a - rms_b)).abs().max().item()), 1e-5)

    def test_t1_f06_03_perturbed_rmsnorm_bound_verified(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        torch.manual_seed(13014)
        d_dim = 64
        beta = 2.0
        c_val = 1.0
        eps = 1e-6
        knots = torch.linspace(-20.0, 20.0, 8, dtype=torch.float64)
        mod = cls(D=d_dim, K_plus_1=9, beta=beta)
        h0 = torch.randn(d_dim, dtype=torch.float64) * 2.0
        e_vals = torch.linspace(-30.0, 30.0, 50, dtype=torch.float64)
        ys = []
        for e in e_vals:
            phi = encode_fn(e, knots, c_val)
            ys.append(mod(phi.unsqueeze(0), phi.unsqueeze(0)).squeeze(0).double())
        ys_t = torch.stack(ys, dim=0)
        eta = float((ys_t @ h0).abs().max().item())
        rho0_sq = float(h0.pow(2).sum().item()) + 2.0 * (beta ** 2) * (c_val ** 2) + d_dim * eps
        self.assertLess(2.0 * eta, rho0_sq)
        rho0 = math.sqrt(rho0_sq)
        bound = (2.0 * math.sqrt(d_dim) * eta) / (rho0 * (rho0 + math.sqrt(rho0_sq - 2.0 * eta)))
        gamma_bar = math.sqrt(d_dim) / rho0
        for y in ys_t:
            h_tot = h0 + y
            denom = math.sqrt(float(h_tot.pow(2).mean().item()) + eps)
            gamma_e = 1.0 / denom
            self.assertLessEqual(abs(gamma_e - gamma_bar), bound + 1e-5)

    def test_t1_f06_04_isometry_preserved_after_optimizer_steps(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        mod = cls(D=64, K_plus_1=9, beta=1.2)
        head = torch.nn.Linear(64, 2, bias=False)
        opt = torch.optim.AdamW(list(mod.parameters()) + list(head.parameters()), lr=1e-2)
        knots = torch.linspace(-5.0, 5.0, 8, dtype=torch.float32)
        phi_o = encode_fn(torch.tensor([1.0, -2.0]), knots, 1.0)
        phi_s = encode_fn(torch.tensor([-1.0, 3.0]), knots, 1.0)
        eye9 = torch.eye(9, dtype=torch.float32)
        for _ in range(10):
            opt.zero_grad()
            y = mod(phi_o, phi_s)
            loss = F.cross_entropy(head(y), torch.tensor([0, 1]))
            loss.backward()
            opt.step()
            w_old, w_safe = H.get_isometric_window_matrices(mod)
            beta_eff = float(torch.linalg.norm(w_old[:, 0]).item())
            self.assertLess(float((w_old.T @ w_old - (beta_eff ** 2) * eye9).abs().max().item()), 1e-5)
            self.assertLess(float((w_safe.T @ w_safe - (beta_eff ** 2) * eye9).abs().max().item()), 1e-5)
            self.assertLess(float((w_old.T @ w_safe).abs().max().item()), 1e-5)

    def test_t1_f06_05_bridge_energy_write_restricted_to_rf_slots(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13015)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for name, p in bridge.named_parameters():
                if "r_f" in name.lower() or "flag" in name.lower():
                    p.zero_()
        rows = [H.make_atomic_row("rf_only_0", "P1")]
        oracle_p = torch.full((1, 2, 8), 0.125, dtype=torch.float32)
        res = H.greedy_generate_rows(
            bridge, rows, mode="normal", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
        )
        self.assertIn("first_step_logits", res)
        self.assertTrue(torch.isfinite(res["first_step_logits"]).all())

        sess = H.make_physical_session(
            bridge, rows, mode="normal", oracle_p=oracle_p, rf_start=torch.tensor([4], dtype=torch.long)
        )
        inp = torch.arange(1, 13, dtype=torch.long).unsqueeze(0)
        with torch.inference_mode():
            with bridge.physical_session(sess):
                bridge.lm(input_ids=inp, attention_mask=torch.ones_like(inp), use_cache=False)
        self.assertGreater(len(sess.res_norm_E_vals), 0)
        self.assertTrue(all(math.isfinite(x) for x in sess.res_norm_E_vals))
        self.assertEqual(max(sess.res_norm_F_vals), 0.0)

    # =======================================================================
    # F07: sqrt(E) vs z(E) & Depth Diagnostics (M1)
    # =======================================================================

    def test_t1_f07_01_sqrt_e_vs_ze_unit_control_equivalence(self) -> None:
        bridge_mod = H.MilestoneResolver.require_module("bridge_v13", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13016)
        rows = [H.make_atomic_row("u_0", "P1"), H.make_atomic_row("u_1", "P3")]
        oracle_p = torch.full((2, 2, 8), 0.125, dtype=torch.float32)
        pkt_batch = bridge_mod.decode_packet_batch_v13([r["packet_hex"] for r in rows], H.EXPECTED_TRAIN_STATS)
        h_in = torch.randn(2, lm.config.hidden_size)
        prim_t = torch.tensor([0, 2], dtype=torch.long)

        b_sqrt = H.instantiate_bridge(lm, tok, arm="O", unit_mode="sqrt_E", milestone="M1")
        b_z = H.instantiate_bridge(lm, tok, arm="O", unit_mode="z_E", milestone="M1")
        out_sq = b_sqrt.compute_energies_and_phi(h_in, pkt_batch, oracle_p=oracle_p, primitive_ids=prim_t)
        out_z = b_z.compute_energies_and_phi(h_in, pkt_batch, oracle_p=oracle_p, primitive_ids=prim_t)

        self.assertLess(float((out_sq["u_old"] - torch.sqrt(out_sq["E_old"].clamp_min(0.0))).abs().max().item()), 1e-5)
        mu_p = 0.5 * (H.EXPECTED_TRAIN_STATS["mu_old"] + H.EXPECTED_TRAIN_STATS["mu_safe"])
        sig_p = max(0.5 * (H.EXPECTED_TRAIN_STATS["sigma_old"] + H.EXPECTED_TRAIN_STATS["sigma_safe"]), 1e-3)
        self.assertLess(float((out_z["u_old"] - (out_z["E_old"] - mu_p) / sig_p).abs().max().item()), 1e-5)

        for bridge in (b_sqrt, b_z):
            res = H.greedy_generate_rows(
                bridge, rows, mode="normal", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
            )
            self.assertTrue(torch.isfinite(res["first_step_logits"]).all())

    def test_t1_f07_02_depth_ablation_layer_subsets(self) -> None:
        lm, tok = H.instantiate_tiny_mock(num_layers=32, seed=13016)
        rows = [H.make_atomic_row("dep_0", "P1"), H.make_atomic_row("dep_1", "P3")]
        oracle_p = torch.full((2, 2, 8), 0.125, dtype=torch.float32)
        for subset in ((0, 6, 14), (14, 22), (14, 22, 30)):
            bridge = H.instantiate_bridge(lm, tok, arm="O", active_layers=subset, milestone="M1")
            res = H.greedy_generate_rows(
                bridge, rows, mode="normal", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1
            )
            self.assertEqual(tuple(getattr(bridge, "active_layers", subset)), subset)
            self.assertTrue(torch.isfinite(res["first_step_logits"]).all())

    def test_t1_f07_03_zero_train_text_numerical_diagnostic(self) -> None:
        fmt_fn = H.MilestoneResolver.require_symbol("data_loader_v13", "format_text_numerical_prompt", "M1")
        gate_audit_fn = H.MilestoneResolver.require_symbol("eval_v13", "audit_neural_rf_gate", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13017)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl", max_rows=32)
        picked = []
        for pr in ("P1", "P2", "P3"):
            picked.extend([r for r in dev_rows if r["primitive"] == pr][:2])
        for row in picked:
            out_prompt, meta = fmt_fn(row, precision=4)
            self.assertIsInstance(out_prompt, str)
            self.assertGreaterEqual(int(meta["used_precision"]), 4)
            ids = torch.tensor([tok.encode(out_prompt, add_special_tokens=False)], dtype=torch.long)
            with torch.inference_mode():
                out = bridge.forward_pure_text(input_ids=ids, attention_mask=torch.ones_like(ids), use_cache=False)
            self.assertTrue(torch.isfinite(out.logits).all())
        audit = gate_audit_fn(bridge, picked)
        H.assert_finite_json_obj(audit)
        self.assertIn("zero_p12_leak", audit)

    def test_t1_f07_04_curvature_vs_readout_chord_diagnostic(self) -> None:
        bridge_mod = H.MilestoneResolver.require_module("bridge_v13", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13017)
        b_phi = H.instantiate_bridge(lm, tok, arm="O", encoding_mode="phi_const_norm", milestone="M1")
        b_sc = H.instantiate_bridge(lm, tok, arm="O", encoding_mode="scalar_orth", milestone="M1")
        self.assertGreater(int(b_phi.feat_dim), 1)
        self.assertEqual(int(b_sc.feat_dim), 1)

        pkt_lo = H.make_u3_packet_hex(q_old=np.array([0.2, 0, 0, 0, 0, 0, 0, 0]), q_safe=np.array([0.2, 0, 0, 0, 0, 0, 0, 0]))
        pkt_hi = H.make_u3_packet_hex(q_old=np.array([3.0, 0, 0, 0, 0, 0, 0, 0]), q_safe=np.array([3.0, 0, 0, 0, 0, 0, 0, 0]))
        pkt_batch = bridge_mod.decode_packet_batch_v13([pkt_lo, pkt_hi], H.EXPECTED_TRAIN_STATS)
        h_in = torch.zeros(2, lm.config.hidden_size)
        oracle_p = torch.full((2, 2, 8), 0.125, dtype=torch.float32)
        out_phi = b_phi.compute_energies_and_phi(h_in, pkt_batch, oracle_p=oracle_p, primitive_ids=torch.tensor([0, 0]))
        norms_phi = torch.linalg.norm(out_phi["phi_old"][:, 0, :], dim=-1)
        self.assertLess(float((norms_phi[0] - norms_phi[1]).abs().item()), 1e-5)

        w_old, w_safe, _ = _extract_effective_we_blocks(b_phi, 14)
        self.assertLess(float((w_old.T @ w_safe).abs().max().item()), 1e-5)

    def test_t1_f07_05_phase1_diagnostic_report_schema(self) -> None:
        script = H.MilestoneResolver.require_module_path("run_stage13_pilot", "M1")
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "phase1_diag"
            cp = H.run_cli([
                str(script), "--phase", "1", "--mock-tiny",
                "--joint-steps", "2", "--format-steps", "2", "--rf-steps", "2",
                "--output-dir", str(out_dir), "--seed", "13001",
            ])
            self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1500:])
            report = json.loads((out_dir / "stage13_report.json").read_text(encoding="utf-8"))
            H.assert_finite_json_obj(report)
            self.assertIn("warmup_diagnostics", report)
            arm_keys = set(report["arms"].keys())
            self.assertTrue("O_sqrtE_iso" in arm_keys or "O_sqrt_E_iso" in arm_keys, msg=f"arms={sorted(arm_keys)}")
            self.assertTrue("O_zE_iso" in arm_keys or "O_z_E_iso" in arm_keys, msg=f"arms={sorted(arm_keys)}")
            self.assertIn("O", arm_keys)
            self.assertTrue(any("L0_14_22" in k or "L14_22_30" in k for k in arm_keys))

    # =======================================================================
    # F08: Oracle Arm O Gate >= 85% (M1 + Self-Contained Allowlist/CS Check)
    # =======================================================================

    def test_t1_f08_00_allowlist_and_locked_challenge_integrity(self) -> None:
        """[Self-Contained] Verify allowlisted SHA-256s, locked challenge set, zero overlap, and 0/32 shortcut baselines."""
        train_rows = H.load_allowlist_rows("train_atomic.jsonl")
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl")
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl")
        self.assertEqual(len(train_rows), 2048)
        self.assertEqual(len(dev_rows), 256)
        self.assertEqual(len(gate0_rows), 128)

        cs_rows = H.load_locked_challenge_rows()
        manifest = H.load_locked_challenge_manifest()
        sc_rep = H.load_locked_shortcut_report()
        self.assertEqual(len(cs_rows), 768)
        self.assertEqual(manifest["schema_version"], "stage12.challenge_set.v1")
        self.assertEqual(int(manifest["groups_per_primitive"]), 32)
        self.assertEqual(tuple(manifest["conditions"]), H.CHALLENGE_CONDITIONS)

        train_rec_ids = {r["record_id"] for r in train_rows}
        train_prompts = {r["prompt"] for r in train_rows}
        train_w_hex = {r["packet_hex"][:64] for r in train_rows}
        for row in dev_rows:
            self.assertNotIn(row["record_id"], train_rec_ids)
            self.assertNotIn(row["prompt"], train_prompts)
            self.assertNotIn(row["packet_hex"][:64], train_w_hex)
        for row in cs_rows:
            self.assertNotIn(row["example_id"], train_rec_ids)
            self.assertNotIn(row["prompt"], train_prompts)
            self.assertNotIn(row["packet_hex"][:64], train_w_hex)

        for prim in ("P1", "P3"):
            self.assertEqual(float(sc_rep["constant_threshold_1_23_on_c1_vs_c5"][prim]["pair_accuracy"]), 0.0)
        for prim in ("P1", "P2", "P3"):
            self.assertEqual(float(sc_rep["support_equal_weight_on_c1_vs_c4"][prim]["pair_accuracy"]), 0.0)

    def test_t1_f08_01_challenge_set_v13_lock_and_shortcut_precheck(self) -> None:
        fn = H.MilestoneResolver.require_symbol_any(
            "challenge_set_v13", ("verify_locked_challenge_set", "run_offline_shortcut_prechecks"), "M1"
        )
        cs_rows = H.load_locked_challenge_rows()
        res = H.call_with_accepted_kwargs(fn, challenge_rows=cs_rows, rows=cs_rows)
        H.assert_finite_json_obj(res)
        self.assertEqual(len(cs_rows), 768)

    def test_t1_f08_02_oracle_arm_o_pair_metrics_computation(self) -> None:
        fn = H.MilestoneResolver.require_symbol_any(
            "challenge_set_v13", ("compute_challenge_breakdowns_v13", "compute_challenge_breakdowns"), "M1"
        )
        score_fn = H.MilestoneResolver.require_symbol("eval_v13", "score_predictions_against_targets", "M1")
        cs_rows = H.load_locked_challenge_rows()
        preds = [{"raw_output": r["target"]} for r in cs_rows]
        scored = score_fn(cs_rows, preds)
        rep = fn(cs_rows, scored)
        H.assert_finite_json_obj(rep)
        self.assertAlmostEqual(float(rep["thresh_flip_both_acc"]), 1.0, places=6)
        self.assertAlmostEqual(float(rep["dir_flip_both_acc"]), 1.0, places=6)

    def test_t1_f08_03_phase1_oracle_gate_pass_contract(self) -> None:
        gate_fn = H.MilestoneResolver.require_symbol_any(
            "eval_v13", ("evaluate_phase1_gates", "evaluate_phase1_oracle_gate"), "M1"
        )
        arm_o = {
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
            "w0_final": {"safe_recall": 0.96, "old_recall": 0.95, "L_mean_nat": 6.1, "L_lcb95_nat": 4.5},
            "dev_atomic": {"P1": 0.85, "P2": 0.85, "P3_S1": 0.95, "P3_ANS": 0.85},
            "challenge_set": {"P1": 0.85, "P2": 0.85, "P3_S1": 0.95, "P3_ANS": 0.85},
            "thresh_flip_both_acc": 0.875,
            "dir_flip_both_acc": 0.875,
            "legal_rate": 0.995,
            "w_flip_both_acc": 0.80,
            "q_flip_both_acc": 0.80,
        }
        out = gate_fn(arm_o)
        self.assertTrue(bool(H.get_first_present(out, ("promote_to_phase2", "pass", "gate_pass"))))

    def test_t1_f08_04_mock_tiny_phase1_cli_e2e(self) -> None:
        script = H.MilestoneResolver.require_module_path("run_stage13_pilot", "M1")
        before = H.snapshot_tree(H.STAGE13_DIR)
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "p1_mock"
            cp = H.run_cli([
                str(script), "--phase", "1", "--mock-tiny", "--no-run-ablations",
                "--joint-steps", "2", "--format-steps", "2", "--rf-steps", "2",
                "--output-dir", str(out_dir), "--seed", "13001",
            ])
            self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1500:])
            report = json.loads((out_dir / "stage13_report.json").read_text(encoding="utf-8"))
        after = H.snapshot_tree(H.STAGE13_DIR)
        self.assertEqual(before, after, msg=f"Unexpected writes in stage13_pilot: {after - before}")
        H.assert_finite_json_obj(report)
        arm_o = report["arms"]["O"]
        self.assertEqual(arm_o["provenance"], "oracle_query_diagnostic")
        self.assertIn("g0_audits", arm_o)
        self.assertIn("w0_final", arm_o)
        self.assertIn("gates", report)

    def test_t1_f08_05_live_phase1_report_gate_if_present(self) -> None:
        rep_path = H.MilestoneResolver.require_phase_artifact(1, "stage13_report.json", "M1")
        report = json.loads(rep_path.read_text(encoding="utf-8"))
        H.assert_finite_json_obj(report)
        arm_o = report["arms"]["O"]
        w0 = arm_o.get("w0_final", arm_o)
        dev = arm_o["dev_atomic"]
        cs = arm_o["challenge_set"]
        self.assertGreaterEqual(float(arm_o["thresh_flip_both_acc"]), 0.85)
        self.assertGreaterEqual(float(arm_o["dir_flip_both_acc"]), 0.85)
        self.assertGreaterEqual(float(arm_o["legal_rate"]), 0.99)
        self.assertGreaterEqual(float(arm_o["w_flip_both_acc"]), 0.75)
        self.assertGreaterEqual(float(arm_o["q_flip_both_acc"]), 0.75)
        for blk in (dev, cs):
            self.assertGreaterEqual(float(blk["P1"]), 0.80)
            self.assertGreaterEqual(float(blk["P2"]), 0.80)
            self.assertGreaterEqual(float(blk["P3_ANS"]), 0.80)
        self.assertGreaterEqual(float(H.get_first_present(w0, ("safe_recall", "w0_safe_recall"))), 0.95)
        self.assertGreaterEqual(float(H.get_first_present(w0, ("old_recall", "w0_old_recall"))), 0.95)
        self.assertGreater(float(H.get_first_present(w0, ("L_mean_nat", "L_mean"))), 5.0)
        self.assertGreater(float(H.get_first_present(w0, ("L_lcb95_nat", "L_lcb95"))), 4.0)
        self.assertTrue(bool(report["promote_to_phase2"]))

    # =======================================================================
    # F09: Pattern-Shared Cross-Token Softmax Query Head (M2)
    # =======================================================================

    def test_t1_f09_01_softmax_query_head_simplex_contract(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        h_in = torch.randn(4, 24, 64)
        p_mask = torch.ones(4, 24, dtype=torch.bool)
        anchors = torch.randn(8, 64)
        out = H.call_with_accepted_kwargs(head, h_in, prompt_mask=p_mask, anchor_embeddings=anchors, anchor_keys=anchors)
        p_hat = out["p_hat"] if isinstance(out, dict) else out[0]
        logits = out["logits"] if isinstance(out, dict) else out[1]
        self.assertEqual(tuple(p_hat.shape), (4, 2, 8))
        self.assertEqual(tuple(logits.shape), (4, 2, 8))
        self.assertTrue((p_hat >= 0.0).all())
        self.assertLess(float((p_hat.sum(dim=-1) - 1.0).abs().max().item()), 1e-5)
        self.assertLess(float((p_hat - F.softmax(logits, dim=-1)).abs().max().item()), 1e-5)

    def test_t1_f09_02_shared_scorer_rename_s8_equivariance(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        anchors = torch.randn(8, 64)
        h_base = torch.randn(1, 20, 64)
        p_mask = torch.ones(1, 20, dtype=torch.bool)
        # Inject anchor embeddings into prompt token positions 4..11 (slot 0..7)
        h_base[:, 4:12, :] = anchors.unsqueeze(0) * 2.0 + 0.1
        out_base = H.call_with_accepted_kwargs(head, h_base, prompt_mask=p_mask, anchor_embeddings=anchors, anchor_keys=anchors)
        p_base = out_base["p_hat"] if isinstance(out_base, dict) else out_base[0]

        rng = np.random.default_rng(13001)
        for _ in range(10):
            perm = torch.tensor(rng.permutation(8), dtype=torch.long)
            inv_perm = torch.argsort(perm)
            anchors_pi = anchors[perm]
            out_pi = H.call_with_accepted_kwargs(
                head, h_base, prompt_mask=p_mask, anchor_embeddings=anchors_pi, anchor_keys=anchors_pi
            )
            p_pi = out_pi["p_hat"] if isinstance(out_pi, dict) else out_pi[0]
            l1_err = float((p_pi - p_base[:, :, perm]).abs().sum(dim=-1).max().item())
            self.assertLess(l1_err, 1e-4)
            # Check inverse permutation consistency too
            self.assertLess(float((p_pi[:, :, inv_perm] - p_base).abs().max().item()), 1e-5)

    def test_t1_f09_03_non_constant_attention_distinct_prompts(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        anchors = F.normalize(torch.eye(8, 64), dim=-1)
        h_batch = torch.zeros(4, 16, 64)
        for b_idx, slot in enumerate((0, 3, 5, 7)):
            h_batch[b_idx, 2, :] = anchors[slot] * 5.0
        p_mask = torch.ones(4, 16, dtype=torch.bool)
        out = H.call_with_accepted_kwargs(head, h_batch, prompt_mask=p_mask, anchor_embeddings=anchors, anchor_keys=anchors)
        p_hat = out["p_hat"] if isinstance(out, dict) else out[0]
        self.assertGreater(float(p_hat.std(dim=0).mean().item()), 0.05)

    def test_t1_f09_04_qwen_split_e_digit_token_handling(self) -> None:
        fn = H.MilestoneResolver.require_symbol_any(
            "query_heads", ("extract_anchor_token_positions", "inspect_anchor_tokenization"), "M2"
        )

        class _SplitETok:
            def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
                return [ord(c) for c in text]

            def decode(self, ids: list[int], skip_special_tokens: bool = False) -> str:
                return "".join(chr(i) for i in ids)

        res = fn(_SplitETok(), "P=1.23e4 >= 1.75 and e0..e7")
        self.assertIn("anchor_gram_matrix", res)
        gram = np.asarray(res["anchor_gram_matrix"])
        self.assertEqual(gram.shape, (8, 8))

    def test_t1_f09_05_strict_pre_rf_prompt_only_masking(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        anchors = torch.randn(8, 64)
        h_clean = torch.randn(2, 24, 64)
        p_mask = torch.zeros(2, 24, dtype=torch.bool)
        p_mask[:, :10] = True
        h_dirty = h_clean.clone()
        h_dirty[:, 10:, :] += 100.0
        out_c = H.call_with_accepted_kwargs(head, h_clean, prompt_mask=p_mask, anchor_embeddings=anchors, anchor_keys=anchors)
        out_d = H.call_with_accepted_kwargs(head, h_dirty, prompt_mask=p_mask, anchor_embeddings=anchors, anchor_keys=anchors)
        p_c = out_c["p_hat"] if isinstance(out_c, dict) else out_c[0]
        p_d = out_d["p_hat"] if isinstance(out_d, dict) else out_d[0]
        self.assertEqual(float((p_c - p_d).abs().max().item()), 0.0)

    # =======================================================================
    # F10: Decaying Uniform Reverse-KL Barrier (M2)
    # =======================================================================

    def test_t1_f10_01_reverse_kl_barrier_exact_formula_and_shift_invariance(self) -> None:
        fn = H.MilestoneResolver.require_symbol("query_heads", "reverse_kl_uniform_barrier", "M2")
        torch.manual_seed(13018)
        u = torch.randn(8, 8, dtype=torch.float64)
        lam = 0.5
        val = fn(u, lam)
        ref = lam * (torch.logsumexp(u, dim=-1) - u.mean(dim=-1) - math.log(8.0)).mean()
        self.assertLess(float((val - ref).abs().item()), 1e-6)
        self.assertGreaterEqual(float(val.item()), 0.0)
        val_shift = fn(u + 17.5, lam)
        self.assertLess(float((val - val_shift).abs().item()), 1e-6)
        val_unif = fn(torch.full((4, 8), 3.14, dtype=torch.float64), lam)
        self.assertLess(float(val_unif.abs().item()), 1e-7)

    def test_t1_f10_02_convexity_in_logit_space(self) -> None:
        fn = H.MilestoneResolver.require_symbol("query_heads", "reverse_kl_uniform_barrier", "M2")
        torch.manual_seed(13019)
        for _ in range(50):
            u = torch.randn(1, 8, dtype=torch.float64)
            v = torch.randn(1, 8, dtype=torch.float64)
            for theta in (0.1, 0.5, 0.9):
                lhs = float(fn((1.0 - theta) * u + theta * v, 1.0).item())
                rhs = (1.0 - theta) * float(fn(u, 1.0).item()) + theta * float(fn(v, 1.0).item())
                self.assertLess(lhs, rhs + 1e-12)

    def test_t1_f10_03_boundary_gradient_floor_and_stationary_bound(self) -> None:
        fn = H.MilestoneResolver.require_symbol("query_heads", "reverse_kl_uniform_barrier", "M2")
        u = torch.tensor([[10.0] + [-40.0] * 7], dtype=torch.float64, requires_grad=True)
        lam = 0.4
        loss = fn(u, lam)
        loss.backward()
        self.assertAlmostEqual(float(u.grad[0, 1].item()), -lam / 8.0, places=5)

        u_opt = torch.zeros(1, 8, dtype=torch.float64, requires_grad=True)
        v_worst = torch.tensor([[2.0] + [0.0] * 7], dtype=torch.float64)
        lam_b = 0.2
        r_osc = 2.0
        d = 8.0
        opt = torch.optim.Adam([u_opt], lr=0.1)
        for _ in range(300):
            opt.zero_grad()
            obj = (v_worst * F.softmax(u_opt, dim=-1)).sum() + fn(u_opt, lam_b)
            obj.backward()
            opt.step()
        p0 = float(F.softmax(u_opt, dim=-1)[0, 0].item())
        floor = (2.0 * lam_b) / (d * (lam_b + r_osc + math.sqrt((lam_b + r_osc) ** 2 - 4.0 * r_osc * lam_b / d)))
        self.assertGreaterEqual(p0, floor - 1e-5)

    def test_t1_f10_04_tapered_schedule_05_to_01_no_step32_cliff(self) -> None:
        sched_fn = H.MilestoneResolver.require_symbol_any(
            "query_heads", ("query_barrier_weight_schedule", "reverse_kl_weight_schedule"), "M2"
        )
        ws = [float(sched_fn(step)) for step in range(1, 129)]
        for s in range(32):
            self.assertAlmostEqual(ws[s], 0.5, places=6)
        self.assertAlmostEqual(ws[32], 0.5 - 0.4 / 32.0, places=6)
        self.assertLessEqual(abs(ws[32] - ws[31]), 0.02)
        self.assertAlmostEqual(ws[47], 0.3, places=6)
        self.assertAlmostEqual(ws[63], 0.1, places=6)
        for s in range(64, 128):
            self.assertAlmostEqual(ws[s], 0.1, places=6)
        for a, b in zip(ws, ws[1:]):
            self.assertGreaterEqual(a + 1e-12, b)

    def test_t1_f10_05_training_integration_logs_taper_without_collapse(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        warm_fn = H.MilestoneResolver.require_symbol("train_v13", "train_shared_warmups", "M2")
        train_fn = H.MilestoneResolver.require_symbol("train_v13", "train_arm", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13020, milestone="M2")
        rows = [H.make_atomic_row(f"tr_{i}", pr) for i in range(2) for pr in ("P1", "P2")] + [
            H.make_atomic_row("tr_p3_safe", "P3", target="S1:SAFE ANS:YES", packet_hex=H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)),
            H.make_atomic_row("tr_p3_old", "P3", target="S1:OLD ANS:NO", packet_hex=H.make_u3_packet_hex(flags_0_override=0x61, flags_1_override=0x10)),
        ]
        fmt_s, rf_s, rf_g = warm_fn(
            lm, tok, rows, H.EXPECTED_TRAIN_STATS, seed=13020, format_steps=2, rf_steps=2, batch_size=4, use_grad_ckpt=False
        )
        res = H.call_with_accepted_kwargs(
            train_fn,
            lm,
            tok,
            "B+",
            rows,
            [],
            H.EXPECTED_TRAIN_STATS,
            fmt_s,
            rf_s,
            rf_g,
            seed=13020,
            joint_steps=6,
            batch_size=4,
            diag_every=2,
            use_grad_ckpt=False,
        )
        hist = res["step_history"]
        self.assertTrue(len(hist) >= 6)
        for entry in hist:
            H.assert_finite_json_obj(entry)
            self.assertIn("barrier_weight", entry)
            self.assertGreater(float(entry["p_hat_entropy"]), 0.05)

    # =======================================================================
    # F11: Separate Readout/Query Grad Clipping (M2)
    # =======================================================================

    def test_t1_f11_01_separate_clip_non_starvation_under_query_spike(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any(
            "train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2"
        )
        re_p = torch.nn.Parameter(torch.zeros(4, 4))
        q_p = torch.nn.Parameter(torch.zeros(4, 4))
        re_p.grad = torch.full((4, 4), 0.25 / 4.0)
        q_p.grad = torch.full((4, 4), 10.0 / 4.0)
        re_before = re_p.grad.clone()
        clip_fn([re_p], [q_p], clip_readout=1.0, clip_query=1.0)
        self.assertEqual(float((re_p.grad - re_before).abs().max().item()), 0.0)
        self.assertAlmostEqual(float(q_p.grad.norm().item()), 1.0, places=5)

    def test_t1_f11_02_simultaneous_independent_clipping_preserves_directions(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any(
            "train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2"
        )
        re_p = torch.nn.Parameter(torch.zeros(8))
        q_p = torch.nn.Parameter(torch.zeros(8))
        g_re_dir = F.normalize(torch.arange(1.0, 9.0), dim=0)
        g_q_dir = F.normalize(torch.arange(8.0, 0.0, -1.0), dim=0)
        re_p.grad = g_re_dir * 3.0
        q_p.grad = g_q_dir * 5.0
        clip_fn([re_p], [q_p], clip_readout=1.0, clip_query=0.5)
        self.assertAlmostEqual(float(re_p.grad.norm().item()), 1.0, places=5)
        self.assertAlmostEqual(float(q_p.grad.norm().item()), 0.5, places=5)
        self.assertAlmostEqual(float(F.cosine_similarity(re_p.grad, g_re_dir, dim=0).item()), 1.0, places=5)
        self.assertAlmostEqual(float(F.cosine_similarity(q_p.grad, g_q_dir, dim=0).item()), 1.0, places=5)

    def test_t1_f11_03_train_v13_logs_separate_grad_norms(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        warm_fn = H.MilestoneResolver.require_symbol("train_v13", "train_shared_warmups", "M2")
        train_fn = H.MilestoneResolver.require_symbol("train_v13", "train_arm", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13021, milestone="M2")
        rows = [H.make_atomic_row(f"gn_{i}", pr) for i in range(2) for pr in ("P1", "P2")] + [
            H.make_atomic_row("gn_p3_safe", "P3", target="S1:SAFE ANS:YES", packet_hex=H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)),
            H.make_atomic_row("gn_p3_old", "P3", target="S1:OLD ANS:NO", packet_hex=H.make_u3_packet_hex(flags_0_override=0x61, flags_1_override=0x10)),
        ]
        fmt_s, rf_s, rf_g = warm_fn(
            lm, tok, rows, H.EXPECTED_TRAIN_STATS, seed=13021, format_steps=2, rf_steps=2, batch_size=4, use_grad_ckpt=False
        )
        res = H.call_with_accepted_kwargs(
            train_fn,
            lm,
            tok,
            "B+",
            rows,
            [],
            H.EXPECTED_TRAIN_STATS,
            fmt_s,
            rf_s,
            rf_g,
            seed=13021,
            joint_steps=4,
            batch_size=4,
            diag_every=1,
            use_grad_ckpt=False,
        )
        for entry in res["step_history"]:
            g_re = H.get_first_present(entry, ("grad_norm_RE", "grad_norm_readout", "grad_norm_WE"))
            g_q = H.get_first_present(entry, ("grad_norm_query", "grad_norm_P"))
            self.assertTrue(math.isfinite(float(g_re)))
            self.assertTrue(math.isfinite(float(g_q)))

    def test_t1_f11_04_optimizer_group_separation_and_whitelist(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        opt_fn = H.MilestoneResolver.require_symbol_any(
            "train_v13", ("build_joint_optimizer", "build_stage13_optimizer"), "M2"
        )
        lm, tok = H.instantiate_tiny_mock(seed=13022, milestone="M2")
        for arm in ("B0", "B+"):
            bridge = H.instantiate_bridge(lm, tok, arm=arm, milestone="M2")
            H.freeze_for_joint_whitelist(bridge)
            opt = opt_fn(bridge, lr=1e-3)
            self.assertGreaterEqual(len(opt.param_groups), 2)
            g0 = {id(p) for p in opt.param_groups[0]["params"]}
            g1 = {id(p) for p in opt.param_groups[1]["params"]}
            self.assertEqual(len(g0 & g1), 0)
            wl = bridge.verify_whitelist(stage="joint", optimizer=opt)
            self.assertEqual(int(wl["backbone_trainable_params"]), 0)

    def test_t1_f11_05_readout_step_invariance_to_query_grad_magnitude(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any(
            "train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2"
        )
        re_a = torch.nn.Parameter(torch.ones(8))
        q_a = torch.nn.Parameter(torch.ones(8))
        re_b = torch.nn.Parameter(torch.ones(8))
        q_b = torch.nn.Parameter(torch.ones(8))
        opt_a = torch.optim.AdamW([{"params": [re_a]}, {"params": [q_a]}], lr=1e-2)
        opt_b = torch.optim.AdamW([{"params": [re_b]}, {"params": [q_b]}], lr=1e-2)
        re_a.grad = torch.full((8,), 0.3 / math.sqrt(8.0))
        re_b.grad = re_a.grad.clone()
        q_a.grad = torch.full((8,), 0.1 / math.sqrt(8.0))
        q_b.grad = torch.full((8,), 100.0 / math.sqrt(8.0))
        clip_fn([re_a], [q_a], clip_readout=1.0, clip_query=1.0)
        clip_fn([re_b], [q_b], clip_readout=1.0, clip_query=1.0)
        opt_a.step()
        opt_b.step()
        self.assertLess(float((re_a.data - re_b.data).abs().max().item()), 1e-7)

    # =======================================================================
    # F12: Labeled B+ & Pure B0 Control (M2)
    # =======================================================================

    def test_t1_f12_01_explicit_provenance_labeling_bplus_vs_b0(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        script = H.MilestoneResolver.require_module_path("run_stage13_pilot", "M2")
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "p2_prov"
            cp = H.run_cli([str(script), "--phase", "2", "--mock-tiny", "--output-dir", str(out_dir), "--seed", "13001"])
            self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1500:])
            rep = json.loads((out_dir / "stage13_report.json").read_text(encoding="utf-8"))
            self.assertEqual(rep["arms"]["B+"]["provenance"], "supervised_query_grounding")
            self.assertTrue(bool(rep["arms"]["B+"]["supervised_query_grounding"]))
            self.assertEqual(rep["arms"]["B0"]["provenance"], "end_to_end_control")
            self.assertFalse(bool(rep["arms"]["B0"]["supervised_query_grounding"]))
            self.assertFalse(bool(rep["arms"]["B+"]["inference_parser_used"]))
            self.assertFalse(bool(rep["arms"]["B0"]["inference_parser_used"]))

    def test_t1_f12_02_b0_pure_control_never_receives_pstar(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        warm_fn = H.MilestoneResolver.require_symbol("train_v13", "train_shared_warmups", "M2")
        train_fn = H.MilestoneResolver.require_symbol("train_v13", "train_arm", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13023, milestone="M2")
        rows = [H.make_atomic_row(f"b0_{i}", pr) for i in range(2) for pr in ("P1", "P2")] + [
            H.make_atomic_row("b0_p3_safe", "P3", target="S1:SAFE ANS:YES", packet_hex=H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)),
            H.make_atomic_row("b0_p3_old", "P3", target="S1:OLD ANS:NO", packet_hex=H.make_u3_packet_hex(flags_0_override=0x61, flags_1_override=0x10)),
        ]

        def _bomb_oracle(*args: Any, **kwargs: Any) -> Any:
            raise AssertionError("B0 must never invoke oracle_query_fn / p*")

        fmt_s, rf_s, rf_g = warm_fn(
            lm, tok, rows, H.EXPECTED_TRAIN_STATS, seed=13023, format_steps=2, rf_steps=2, batch_size=4, use_grad_ckpt=False
        )
        res = H.call_with_accepted_kwargs(
            train_fn,
            lm,
            tok,
            "B0",
            rows,
            [],
            H.EXPECTED_TRAIN_STATS,
            fmt_s,
            rf_s,
            rf_g,
            seed=13023,
            joint_steps=4,
            batch_size=4,
            use_grad_ckpt=False,
            oracle_query_fn=_bomb_oracle,
        )
        for entry in res["step_history"]:
            self.assertEqual(float(entry.get("aux_query_loss", 0.0)), 0.0)

    def test_t1_f12_03_2x2_attribution_and_certificates_contract(self) -> None:
        fn = H.MilestoneResolver.require_symbol("attribution_v13", "compute_2x2_and_certificates", "M2")
        pkt = H.make_u3_packet_hex()
        rows = [
            H.make_atomic_row("r0", "P1", packet_hex=pkt, target="S1:HI ANS:YES"),
            H.make_atomic_row("r1", "P2", packet_hex=pkt, target="S1:A ANS:A"),
            H.make_atomic_row("r2", "P3", packet_hex=pkt, target="S1:SAFE ANS:YES"),
            H.make_atomic_row("r3", "P1", packet_hex=pkt, target="S1:LO ANS:NO"),
        ]
        pstar_cstar = [{"example_id": r["example_id"], "raw_output": r["target"]} for r in rows]
        pstar_ctheta = [
            {"example_id": "r0", "raw_output": "S1:HI ANS:YES"},
            {"example_id": "r1", "raw_output": "S1:B ANS:B"},
            {"example_id": "r2", "raw_output": "S1:SAFE ANS:YES"},
            {"example_id": "r3", "raw_output": "S1:HI ANS:YES"},
        ]
        phat_cstar = [
            {"example_id": "r0", "raw_output": "S1:LO ANS:NO"},
            {"example_id": "r1", "raw_output": "S1:A ANS:A"},
            {"example_id": "r2", "raw_output": "S1:SAFE ANS:YES"},
            {"example_id": "r3", "raw_output": "S1:HI ANS:YES"},
        ]
        phat_ctheta = [
            {"example_id": "r0", "raw_output": "S1:LO ANS:NO"},
            {"example_id": "r1", "raw_output": "S1:B ANS:B"},
            {"example_id": "r2", "raw_output": "S1:SAFE ANS:YES"},
            {"example_id": "r3", "raw_output": "S1:HI ANS:YES"},
        ]
        p_hat_by_id = {
            r["example_id"]: np.full((2, 8), 0.125, dtype=np.float64) for r in rows
        }
        p_star_by_id = {
            r["example_id"]: np.full((2, 8), 0.125, dtype=np.float64) for r in rows
        }
        p_star_by_id["r2"][0] = np.array([0.5, 0.5, 0, 0, 0, 0, 0, 0], dtype=np.float64)
        res = H.call_with_accepted_kwargs(
            fn,
            rows=rows,
            preds_pstar_cstar=pstar_cstar,
            preds_pstar_ctheta=pstar_ctheta,
            preds_phat_cstar=phat_cstar,
            preds_phat_ctheta=phat_ctheta,
            p_hat_by_id=p_hat_by_id,
            p_star_by_id=p_star_by_id,
        )
        H.assert_finite_json_obj(res)
        self.assertAlmostEqual(float(res["matrix"]["p_star_c_star"]["exact_acc"]), 1.0, places=6)
        self.assertIn("rows_fixed_by_true_query", res)
        self.assertIn("rows_fixed_by_exact_comparator", res)
        self.assertIn("certificate_verified_error_rows", res)

    def test_t1_f12_04_g5_dynamic_gains_and_subprocess_modes(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        script = H.MilestoneResolver.require_module_path("run_stage13_pilot", "M2")
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "p2_g5"
            cp = H.run_cli([str(script), "--phase", "2", "--mock-tiny", "--output-dir", str(out_dir), "--seed", "13001"])
            self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1500:])
            rep = json.loads((out_dir / "stage13_report.json").read_text(encoding="utf-8"))
            H.assert_finite_json_obj(rep)
            g5 = rep["gates"]["G5"]
            self.assertIn("b0_control", g5)
            self.assertTrue(any("keep_flags" in k for k in g5.keys()))
            self.assertTrue(any("fixed_unif" in k for k in g5.keys()))

    def test_t1_f12_05_live_phase2_calibrated_thresholds_if_present(self) -> None:
        rep_path = H.MilestoneResolver.require_phase_artifact(2, "stage13_report.json", "M2")
        rep = json.loads(rep_path.read_text(encoding="utf-8"))
        H.assert_finite_json_obj(rep)
        bplus = rep["arms"]["B+"]
        self.assertGreater(float(bplus["p_hat_std"]), 0.05)
        self.assertGreaterEqual(float(bplus["symm_perm_stability"]), 0.95)
        self.assertGreaterEqual(float(bplus["legal_rate"]), 0.99)
        self.assertIn("B0", rep["arms"])
        attr_m = bplus["attribution_2x2"]["matrix"]
        phat_cstar = H.get_first_present(attr_m, ("p_hat_c_star", "phat_cstar"), context="attribution_2x2.matrix")
        self.assertGreaterEqual(float(phat_cstar["exact_acc"]), 0.90)
        ood_blk = bplus["challenge_breakdowns"]["by_condition"]["8_ood_template"]
        self.assertGreaterEqual(float(ood_blk["exact_acc"]), 0.85)
        cs = bplus["challenge_set"]
        self.assertGreaterEqual(float(cs["P1"]), 0.75)
        self.assertGreaterEqual(float(cs["P2"]), 0.75)
        self.assertGreaterEqual(float(cs["P3_ANS"]), 0.75)
        self.assertGreaterEqual(float(bplus["w_flip_both_acc"]), 0.70)
        self.assertGreaterEqual(float(bplus["q_flip_both_acc"]), 0.70)
        g5 = rep["gates"]["G5"]
        self.assertTrue(bool(g5["pass"]))
        merged_g5 = {**g5, **bplus}
        self.assertGreaterEqual(float(H.get_first_present(merged_g5, ("p1_p2_minus_keep_flags_diff", "keep_flags_diff"))), 0.15)
        self.assertGreater(float(H.get_first_present(merged_g5, ("p1_p2_minus_keep_flags_lcb95", "keep_flags_lcb95"))), 0.0)
        self.assertGreaterEqual(float(H.get_first_present(merged_g5, ("p1_p2_minus_fixed_unif_diff", "fixed_unif_diff"))), 0.10)
        self.assertGreater(float(H.get_first_present(merged_g5, ("p1_p2_minus_fixed_unif_lcb95", "fixed_unif_lcb95"))), 0.0)

    # =======================================================================
    # F13: U3 Native (Re, Im) Readout & Per-Window Gating (M3 + Contracts)
    # =======================================================================

    def test_t1_f13_00_contracts_u3_allowlist_anchor_preservation(self) -> None:
        """[Self-Contained] Verify allowlisted U3 0x61 fallback & permuted slot-1 anchor via Stage 10 contracts."""
        contracts = H.get_contracts_mod()
        train_rows = H.load_allowlist_rows("train_atomic.jsonl", max_rows=32)
        row14 = train_rows[14]
        self.assertEqual(row14["example_id"], "train_atomic_0014")
        u14 = contracts.unpack_record_packet(bytes.fromhex(row14["packet_hex"]))
        self.assertEqual(int(u14["flags_0"]), 0x61)
        self.assertTrue(u14["flags"]["valid_old"])
        self.assertFalse(u14["flags"]["valid_new"])
        self.assertTrue(u14["flags"]["fallback_used"])
        self.assertTrue(u14["flags"]["low_anchor_flag"])
        self.assertTrue(np.array_equal(u14["q_old"], u14["q_safe"]))

        cs_rows = H.load_locked_challenge_rows(max_rows=10)
        row7 = cs_rows[6]
        self.assertEqual(row7["example_id"], "cs_p1_00_7_symm_perm")
        u7 = contracts.unpack_record_packet(bytes.fromhex(row7["packet_hex"]))
        self.assertEqual(complex(u7["q_old"][1]), 1.0 + 0.0j)
        self.assertEqual(complex(u7["q_safe"][1]), 1.0 + 0.0j)

    def test_t1_f13_01_unpack_u3_schema_and_dyadic_exactness(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        contracts = H.get_contracts_mod()
        hex_list = [H.make_u3_packet_hex() for _ in range(4)]
        out = unpack_fn(hex_list)
        self.assertTrue(bool(out["anchor_slot_preserved"]))
        self.assertEqual(tuple(out["re"].shape), (4, 2, 8))
        self.assertEqual(tuple(out["im"].shape), (4, 2, 8))
        self.assertEqual(tuple(out["power"].shape), (4, 2, 8))
        for k in ("valid_old", "valid_new", "fallback_used", "low_anchor_flag", "flags_0", "flags_1"):
            self.assertEqual(len(out[k]), 4)
        u0 = contracts.unpack_record_packet(bytes.fromhex(hex_list[0]))
        c0 = np.asarray(out["re"][0, 0]) + 1j * np.asarray(out["im"][0, 0])
        self.assertLess(float(np.max(np.abs(c0 - u0["q_old"]))), 1e-12)
        pw = np.asarray(out["re"]) ** 2 + np.asarray(out["im"]) ** 2
        self.assertLess(float(np.max(np.abs(pw - np.asarray(out["power"])))), 1e-12)

    def test_t1_f13_02_no_slot0_reanchoring_challenge_row7(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        row7 = H.load_locked_challenge_rows(max_rows=7)[6]
        out = unpack_fn([row7["packet_hex"]])
        self.assertAlmostEqual(float(out["re"][0, 0, 0]), 0.375, places=6)
        self.assertAlmostEqual(float(out["re"][0, 0, 1]), 1.0, places=6)
        self.assertAlmostEqual(float(out["re"][0, 1, 0]), -1.625, places=6)
        self.assertAlmostEqual(float(out["im"][0, 1, 0]), 0.375, places=6)
        self.assertAlmostEqual(float(out["re"][0, 1, 1]), 1.0, places=6)
        self.assertAlmostEqual(float(out["im"][0, 1, 1]), 0.0, places=6)

    def test_t1_f13_03_per_window_gating_train_atomic_0014(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        row14 = H.load_allowlist_rows("train_atomic.jsonl", max_rows=16)[14]
        out = unpack_fn([row14["packet_hex"]])
        self.assertTrue(bool(out["valid_old"][0]))
        self.assertFalse(bool(out["valid_new"][0]))
        self.assertTrue(bool(out["fallback_used"][0]))
        self.assertTrue(bool(out["low_anchor_flag"][0]))

    def test_t1_f13_04_conjugate_pair_distinct_imag_identical_power(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        q = np.array([1.0 + 0j, 0.5 + 0.75j, -0.25j, 0.25 + 0.25j, 0, 0, 0, 0], dtype=np.complex128)
        pkt_a = H.make_u3_packet_hex(q_old=q, q_safe=q)
        pkt_b = H.make_u3_packet_hex(q_old=np.conj(q), q_safe=np.conj(q))
        out = unpack_fn([pkt_a, pkt_b])
        self.assertEqual(float(np.max(np.abs(np.asarray(out["power"][0]) - np.asarray(out["power"][1])))), 0.0)
        self.assertGreater(float(np.max(np.abs(np.asarray(out["im"][0])))), 0.1)
        self.assertEqual(float(np.max(np.abs(np.asarray(out["im"][0]) + np.asarray(out["im"][1])))), 0.0)

    def test_t1_f13_05_coherent_bridge_readout_A_and_B(self) -> None:
        H.MilestoneResolver.require_module("c5_channel_experiment", "M3")
        lm, tok = H.instantiate_tiny_mock(seed=13024, milestone="M3")
        rows = [H.make_atomic_row("coh_0", "P1"), H.make_atomic_row("coh_1", "P3")]
        bridge_b = H.instantiate_bridge(lm, tok, arm="B_coherent", milestone="M3")
        res = H.greedy_generate_rows(
            bridge_b, rows, mode="normal", return_first_step_logits=True, max_new_tokens=1
        )
        self.assertTrue(torch.isfinite(res["first_step_logits"]).all())

    def test_t1_f13_06_dev_atomic_all_flag_combos_roundtrip(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl")
        out = unpack_fn([r["packet_hex"] for r in dev_rows])
        f0 = np.asarray(out["flags_0"], dtype=np.int64)
        self.assertEqual(int((f0 == 0x61).sum()), 9)
        pw = np.asarray(out["re"]) ** 2 + np.asarray(out["im"]) ** 2
        self.assertLess(float(np.max(np.abs(pw - np.asarray(out["power"])))), 1e-12)

    # =======================================================================
    # F14: Controlled Coherent J & 3d-2 Anchor-Star Channel Exp (M3)
    # =======================================================================

    def test_t1_f14_01_coherent_J_and_star_global_u1_invariance(self) -> None:
        fn_j = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_coherent_j_features", "coherent_cross_term"), "M3"
        )
        fn_star = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_anchor_star_intensities", "anchor_star_features"), "M3"
        )
        w = np.array([1.0 + 0j, 0.5 + 0.5j, -0.25j, 0.3 + 0.1j, 0.2, -0.1j, 0.4 + 0.2j, -0.3 + 0.2j], dtype=np.complex128)
        p1 = np.array([0.5, 0.5, 0, 0, 0, 0, 0, 0], dtype=np.float64)
        p2 = np.array([0.5, 0, 0.5, 0, 0, 0, 0, 0], dtype=np.float64)
        for theta in (0.7, -2.1):
            w_rot = np.exp(1j * theta) * w
            j1 = np.asarray(fn_j(w, p1, p2), dtype=np.float64)
            j2 = np.asarray(fn_j(w_rot, p1, p2), dtype=np.float64)
            self.assertLess(float(np.max(np.abs(j1 - j2))), 1e-6)
            s1 = np.asarray(fn_star(w, anchor_idx=0), dtype=np.float64)
            s2 = np.asarray(fn_star(w_rot, anchor_idx=0), dtype=np.float64)
            self.assertEqual(len(s1), 3 * 8 - 2)
            self.assertLess(float(np.max(np.abs(s1 - s2))), 1e-6)

    def test_t1_f14_02_conjugate_pair_chiral_separation_vs_power_blindness(self) -> None:
        fn_j = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_coherent_j_features", "coherent_cross_term"), "M3"
        )
        w = np.array([1.0 + 0j, 0.5 + 0.5j, -0.25j, 0.1, 0.2, 0.3, 0.4, 0.5], dtype=np.complex128)
        w_bar = np.conj(w)
        self.assertLess(float(np.max(np.abs(np.abs(w) ** 2 - np.abs(w_bar) ** 2))), 1e-12)
        p1 = np.array([0.5, 0.5, 0, 0, 0, 0, 0, 0], dtype=np.float64)
        p2 = np.array([0.5, 0, 0.5, 0, 0, 0, 0, 0], dtype=np.float64)
        f_w = np.asarray(fn_j(w, p1, p2), dtype=np.float64)
        f_wb = np.asarray(fn_j(w_bar, p1, p2), dtype=np.float64)
        self.assertGreater(float(np.max(np.abs(f_w - f_wb))), 1e-3)

    def test_t1_f14_03_channel_experiment_runner_schema_and_finiteness(self) -> None:
        run_fn = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("run_c5_channel_experiment", "run_channel_comparison"), "M3"
        )
        res = H.call_with_accepted_kwargs(run_fn, n_pairs=128, seed=13001)
        H.assert_finite_json_obj(res)
        for key in ("coherent_J", "anchor_star_3d_minus_2", "pure_power_baseline", "self_probe_gram_baseline"):
            self.assertIn(key, res)

    def test_t1_f14_04_calibrated_discrimination_gap_coherent_ge_95_vs_chance_50(self) -> None:
        run_fn = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("run_c5_channel_experiment", "run_channel_comparison"), "M3"
        )
        res = H.call_with_accepted_kwargs(run_fn, n_pairs=200, seed=13001)
        self.assertGreaterEqual(float(res["coherent_J"]["accuracy"]), 0.95)
        self.assertGreaterEqual(float(res["anchor_star_3d_minus_2"]["accuracy"]), 0.95)
        self.assertLessEqual(abs(float(res["pure_power_baseline"]["accuracy"]) - 0.5), 0.08)
        self.assertLessEqual(abs(float(res["self_probe_gram_baseline"]["accuracy"]) - 0.5), 0.08)

    def test_t1_f14_05_quantized_u3_conjugate_packets_discrimination(self) -> None:
        run_fn = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("run_c5_channel_experiment", "run_channel_comparison"), "M3"
        )
        res = H.call_with_accepted_kwargs(run_fn, n_pairs=128, use_quantized_u3=True, seed=13002)
        H.assert_finite_json_obj(res)
        self.assertGreaterEqual(float(res["coherent_J"]["accuracy"]), 0.95)
        self.assertLessEqual(abs(float(res["pure_power_baseline"]["accuracy"]) - 0.5), 0.08)

    def test_t1_f14_06_anchor_star_minimal_3d_minus_2_quotient_recovery(self) -> None:
        fn_star = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("compute_anchor_star_intensities", "anchor_star_features"), "M3"
        )
        rec_fn = H.MilestoneResolver.require_symbol_any(
            "c5_channel_experiment", ("reconstruct_quotient_from_anchor_star", "recover_quotient_from_star"), "M3"
        )
        for d in (4, 8):
            rng = np.random.default_rng(100 + d)
            w = rng.normal(size=d) + 1j * rng.normal(size=d)
            w[0] = 1.5 + 0.5j
            intensities = fn_star(w, anchor_idx=0)
            self.assertEqual(len(intensities), 3 * d - 2)
            q_rec = np.asarray(rec_fn(intensities, d=d, anchor_idx=0), dtype=np.complex128)
            q_true = w / w[0]
            self.assertLess(float(np.max(np.abs(q_rec - q_true))), 1e-5)

    # =======================================================================
    # F15: Gate 0 Pure-Text Invariance (M1–M3)
    # =======================================================================

    def test_t1_f15_01_gate0_128_rows_8_steps_after_dirty_session(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        g0_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_gate0_pure_text_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13025, milestone="M1")
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl")
        probe_row = H.load_allowlist_rows("dev_atomic.jsonl", max_rows=1)[0]
        native_ref = H.call_with_accepted_kwargs(cap_fn, lm, tok, gate0_rows, decode_steps=8)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        rep = g0_fn(bridge, native_ref, probe_row=probe_row, decode_steps=8)
        self.assertEqual(int(rep["n_rows"]), 128)
        self.assertTrue(bool(rep["prefill_logits_bitwise_equal"]))
        self.assertTrue(bool(rep["decode_logits_bitwise_equal"]))
        self.assertTrue(bool(rep["tokens_exact_equal"]))
        self.assertEqual(float(rep["max_abs_logit_diff"]), 0.0)
        self.assertEqual(float(rep["max_kl_nat"]), 0.0)
        self.assertTrue(bool(rep["gate0_pass"]))

    def test_t1_f15_02_zero_hooks_invariant_before_and_after_sessions(self) -> None:
        lm, tok = H.instantiate_tiny_mock(seed=13026, milestone="M1")
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        for _, m in lm.named_modules():
            self.assertEqual(len(m._forward_hooks), 0)
            self.assertEqual(len(m._forward_pre_hooks), 0)
        rows = [H.make_atomic_row("hk_0", "P1")]
        H.greedy_generate_rows(
            bridge, rows, mode="normal", oracle_p=torch.full((1, 2, 8), 0.125), max_new_tokens=1, return_first_step_logits=False
        )
        self.assertIsNone(bridge._active_session)
        for _, m in lm.named_modules():
            self.assertEqual(len(m._forward_hooks), 0)
            self.assertEqual(len(m._forward_pre_hooks), 0)

    def test_t1_f15_03_gate0_multiturn_kv_cache_continuity(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        g0_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_gate0_pure_text_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13027, milestone="M1")
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl", max_rows=16)
        native_ref = H.call_with_accepted_kwargs(cap_fn, lm, tok, gate0_rows, decode_steps=4)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        rep = g0_fn(bridge, native_ref, decode_steps=4)
        self.assertEqual(float(rep["max_abs_logit_diff"]), 0.0)
        self.assertTrue(bool(rep["gate0_pass"]))

    def test_t1_f15_04_gate0_holds_with_nonzero_trained_bridge_weights(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        g0_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_gate0_pure_text_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13028, milestone="M1")
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for p in bridge.parameters():
                p.normal_(0.0, 0.5)
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl", max_rows=8)
        native_ref = H.call_with_accepted_kwargs(cap_fn, lm, tok, gate0_rows, decode_steps=4)
        rep = g0_fn(bridge, native_ref, decode_steps=4)
        self.assertTrue(bool(rep["gate0_pass"]))
        self.assertEqual(float(rep["max_kl_nat"]), 0.0)

    def test_t1_f15_05_post_exception_physical_session_cleanup_preserves_gate0(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        g0_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_gate0_pure_text_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13029, milestone="M1")
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        sess = H.make_physical_session(
            bridge,
            [H.make_atomic_row("exc_0", "P1")],
            mode="normal",
            oracle_p=torch.full((1, 2, 8), 0.125),
        )
        with self.assertRaises(RuntimeError):
            with bridge.physical_session(sess):
                raise RuntimeError("boom")
        self.assertIsNone(bridge._active_session)
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl", max_rows=8)
        native_ref = H.call_with_accepted_kwargs(cap_fn, lm, tok, gate0_rows, decode_steps=4)
        rep = g0_fn(bridge, native_ref, decode_steps=4)
        self.assertTrue(bool(rep["gate0_pass"]))

    # =======================================================================
    # F16: FP64 Kernel Audit & Subprocess Isolation Guard (M1–M3)
    # =======================================================================

    def test_t1_f16_01_fp64_kernel_audit_512_pts_zero_violations(self) -> None:
        audit_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_fp64_kernel_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13030, milestone="M1")
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl")
        rows_512 = [dict(r, example_id=f"{r['example_id']}_{k}") for k in range(2) for r in dev_rows]
        rep = H.call_with_accepted_kwargs(
            audit_fn, bridge, rows_512, H.EXPECTED_TRAIN_STATS, min_points=512, rel_tol=1e-5
        )
        self.assertGreaterEqual(int(rep["n_points"]), 512)
        self.assertEqual(int(rep["violations"]), 0)
        self.assertTrue(bool(rep["kernel_audit_pass"]))

    def test_t1_f16_02_neural_worker_ast_static_import_isolation(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        tree = ast.parse(worker_path.read_text(encoding="utf-8"))
        banned = {
            "baselines", "contracts", "data_loader_v13", "challenge_set_v13",
            "eval_v13", "attribution_v13", "c5_channel_experiment", "run_stage13_pilot",
        }
        found: set[str] = set()
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    found.add(alias.name.split(".")[-1])
            elif isinstance(node, ast.ImportFrom) and node.module:
                found.add(node.module.split(".")[-1])
        self.assertEqual(found & banned, set(), msg=f"Banned static imports in neural_worker_v13: {found & banned}")

    def test_t1_f16_03_neural_worker_subprocess_runtime_isolation(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13031, milestone="M2")
        sanitize_fn = H.MilestoneResolver.require_symbol("data_loader_v13", "sanitize_rows_for_neural_worker", "M1")
        rows = sanitize_fn(H.load_allowlist_rows("dev_atomic.jsonl", max_rows=4))
        with tempfile.TemporaryDirectory() as td:
            in_p = Path(td) / "in.jsonl"
            H.write_jsonl(in_p, rows)
            for arm in ("B0", "B+"):
                bridge = H.instantiate_bridge(lm, tok, arm=arm, milestone="M2")
                H.freeze_for_joint_whitelist(bridge)
                ckpt = Path(td) / f"ckpt_{arm}.pt"
                bridge.export_checkpoint(ckpt)
                out_p = Path(td) / f"out_{arm}.jsonl"
                probe = (
                    "import json, sys; "
                    f"sys.path.insert(0, {str(H.REPO_ROOT)!r}); "
                    "import research.stage13_pilot.neural_worker_v13 as nw; "
                    f"sys.argv = ['nw', '--checkpoint', {str(ckpt)!r}, '--sanitized-input-jsonl', {str(in_p)!r}, "
                    f"'--output-jsonl', {str(out_p)!r}, '--arm', {arm!r}, '--mock-tiny']; "
                    "nw.main(); "
                    "print('__MODS__:' + json.dumps(sorted(sys.modules.keys())))"
                )
                cp = H.run_cli(["-c", probe])
                self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1000:])
                mod_line = [ln for ln in cp.stdout.splitlines() if ln.startswith("__MODS__:")][0]
                mods = set(json.loads(mod_line[len("__MODS__:") :]))
                banned_names = (
                    "baselines",
                    "contracts",
                    "data_loader_v13",
                    "challenge_set_v13",
                    "eval_v13",
                    "attribution_v13",
                    "c5_channel_experiment",
                    "run_stage13_pilot",
                )
                for ban in banned_names:
                    self.assertNotIn(ban, mods, msg=f"Banned runtime module loaded ({arm}): {ban}")
                    self.assertNotIn(f"research.stage13_pilot.{ban}", mods, msg=f"Banned runtime module loaded ({arm}): {ban}")
                    self.assertNotIn(f"research.stage10.{ban}", mods, msg=f"Banned runtime module loaded ({arm}): {ban}")
                    self.assertNotIn(f"research.stage10.common.{ban}", mods, msg=f"Banned runtime module loaded ({arm}): {ban}")
                    self.assertNotIn(f"research.stage10.qwen.{ban}", mods, msg=f"Banned runtime module loaded ({arm}): {ban}")

    def test_t1_f16_04_neural_worker_output_schema_and_simplex_validity(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        sanitize_fn = H.MilestoneResolver.require_symbol("data_loader_v13", "sanitize_rows_for_neural_worker", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13032, milestone="M2")
        rows = sanitize_fn(H.load_allowlist_rows("dev_atomic.jsonl", max_rows=6))
        with tempfile.TemporaryDirectory() as td:
            in_p = Path(td) / "in.jsonl"
            H.write_jsonl(in_p, rows)
            for arm in ("B0", "B+"):
                bridge = H.instantiate_bridge(lm, tok, arm=arm, milestone="M2")
                H.freeze_for_joint_whitelist(bridge)
                ckpt = Path(td) / f"ckpt_{arm}.pt"
                bridge.export_checkpoint(ckpt)
                out_p = Path(td) / f"out_{arm}.jsonl"
                cp = H.run_cli([
                    str(worker_path), "--checkpoint", str(ckpt), "--sanitized-input-jsonl", str(in_p),
                    "--output-jsonl", str(out_p), "--arm", arm, "--mock-tiny",
                ])
                self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1000:])
                preds = H.read_jsonl(out_p)
                self.assertEqual(len(preds), 6)
                for p_row, in_row in zip(preds, rows):
                    self.assertEqual(p_row["example_id"], in_row["example_id"])
                    self.assertIsInstance(p_row["raw_text"], str)
                    ph = np.asarray(p_row["p_hat"], dtype=np.float64)
                    self.assertEqual(ph.shape, (2, 8))
                    self.assertTrue(np.all(ph >= -1e-9))
                    self.assertTrue(np.allclose(ph.sum(axis=-1), 1.0, atol=1e-5))
                    self.assertGreaterEqual(int(p_row["fallback_count"]), 0)

    def test_t1_f16_05_neural_worker_zero_parser_proof(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13033, milestone="M2")
        bridge = H.instantiate_bridge(lm, tok, arm="B0", milestone="M2")
        H.freeze_for_joint_whitelist(bridge)
        rows = [
            {"example_id": "zp_0", "prompt": "Evaluate generic channel state.", "packet_hex": H.make_u3_packet_hex()},
            {"example_id": "zp_1", "prompt": "Evaluate generic channel state.", "packet_hex": H.make_u3_packet_hex(flags_0_override=0x61)},
        ]
        with tempfile.TemporaryDirectory() as td:
            ckpt = Path(td) / "ckpt_b0.pt"
            in_p = Path(td) / "in.jsonl"
            out_p = Path(td) / "out.jsonl"
            bridge.export_checkpoint(ckpt)
            H.write_jsonl(in_p, rows)
            cp = H.run_cli([
                str(worker_path), "--checkpoint", str(ckpt), "--sanitized-input-jsonl", str(in_p),
                "--output-jsonl", str(out_p), "--arm", "B0", "--mock-tiny",
            ])
            self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1000:])
            preds = H.read_jsonl(out_p)
            self.assertEqual(len(preds), 2)
            self.assertTrue(np.allclose(preds[0]["p_hat"], preds[1]["p_hat"], atol=1e-6))

    def test_t1_f16_06_two_sided_erased_and_ndr_eq_keep_flags_pass(self) -> None:
        two_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_two_sided_erased_check", "M1")
        ndr_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_ndr_eq_keep_flags", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13034, milestone="M1")
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl", max_rows=32)
        p1_rows = [r for r in dev_rows if r["primitive"] == "P1"][:6]
        pairs = []
        for idx, r in enumerate(p1_rows):
            r_opp = dict(r, example_id=f"{r['example_id']}_opp", target=("S1:LO ANS:NO" if "HI" in r["target"] else "S1:HI ANS:YES"))
            pairs.append((r, r_opp))
        rep_two = H.call_with_accepted_kwargs(two_fn, bridge, pairs)
        self.assertTrue(bool(rep_two["inputs_bitwise_equal"]))
        self.assertTrue(bool(rep_two["outputs_bitwise_equal"]))
        self.assertTrue(bool(rep_two["half_identity_exact_pass"]))

        # Also exercise valid_bin_cnt > 0 branch verifying exact 0.500000 legal-subset accuracy
        orig_gen = bridge.greedy_generate_batch

        def _legal_erased_gen(prompts: Any, pkts: Any, **kwargs: Any) -> Any:
            res = [{"raw_output": "S1:HI ANS:YES", "raw_text": "S1:HI ANS:YES", "token_ids": [1, 2]} for _ in prompts]
            if kwargs.get("return_first_step_logits"):
                return res, [torch.zeros(16) for _ in prompts]
            return res

        bridge.greedy_generate_batch = _legal_erased_gen
        try:
            rep_legal = H.call_with_accepted_kwargs(two_fn, bridge, pairs)
        finally:
            bridge.greedy_generate_batch = orig_gen
        self.assertTrue(bool(rep_legal["half_identity_exact_pass"]))
        self.assertAlmostEqual(float(rep_legal["valid_subset_ans_acc"]), 0.5, places=6)

        rep_ndr = H.call_with_accepted_kwargs(ndr_fn, bridge, dev_rows[:8])
        self.assertEqual(float(rep_ndr["max_first_step_abs_logit_diff"]), 0.0)
        self.assertTrue(bool(rep_ndr["all_generated_tokens_equal"]))

    # =======================================================================
    # F17: Zero-Leak Colab Launcher & Cleanup (M1–M4)
    # =======================================================================

    def test_t1_f17_01_launcher_source_zero_hardcoded_drive_paths_and_exe_resolution(self) -> None:
        l_path = H.MilestoneResolver.require_module_path("launch_colab_stage13", "M1")
        scan = H.run_hygiene_scan([l_path])
        self.assertEqual(int(scan["hygiene_hits"]), 0, msg=scan["hits"])
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        fn = H.MilestoneResolver.require_symbol_any("launch_colab_stage13", ("resolve_colab_exe", "_resolve_colab_exe"), "M1")
        with tempfile.TemporaryDirectory() as td:
            fake_exe = Path(td) / "colab.exe"
            fake_exe.write_text("", encoding="utf-8")
            old_val = os.environ.get("COLAB_CLI_BIN")
            orig_which = mod.shutil.which
            try:
                mod.shutil.which = lambda _: None
                os.environ["COLAB_CLI_BIN"] = str(fake_exe)
                resolved = Path(fn())
                self.assertEqual(resolved.resolve(), fake_exe.resolve())
            finally:
                mod.shutil.which = orig_which
                if old_val is None:
                    os.environ.pop("COLAB_CLI_BIN", None)
                else:
                    os.environ["COLAB_CLI_BIN"] = old_val

    def test_t1_f17_02_bf16_5_pool_list_and_phase_driver_compilation(self) -> None:
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        pools = getattr(mod, "BF16_POOLS")
        names = [p[0] for p in pools]
        self.assertEqual(names, ["A100", "A100-HM", "H100", "G4", "L4"])
        self.assertNotIn("T4", " ".join(str(p) for p in pools))
        render_fn = H.MilestoneResolver.require_symbol("launch_colab_stage13", "render_remote_driver", "M1")
        for ph in (1, 2, 3):
            code = render_fn(
                phase=ph,
                seed=13001,
                budget_minutes=30.0,
                micro_batch_size=16,
                eval_bucket_bs=16,
                gate0_decode_steps=8,
            )
            compile(code, f"<remote_driver_phase_{ph}>", "exec")
            self.assertIn("--phase", code)

    def test_t1_f17_03_upload_manifest_allowlist_completeness_and_purity(self) -> None:
        fn = H.MilestoneResolver.require_symbol("launch_colab_stage13", "_build_upload_manifest", "M1")
        manifest = fn(H.REPO_ROOT)
        remotes = [r for _, r in manifest]
        for local_p, remote_p in manifest:
            self.assertTrue(Path(local_p).is_file(), msg=f"Missing upload source: {local_p}")
            self.assertNotIn("stage10_private_truth", remote_p)
            self.assertNotIn("stage11_pilot", remote_p)
        joined = "\n".join(remotes)
        for req in ("train_atomic.jsonl", "dev_atomic.jsonl", "gate0_pure_text_128.jsonl", "locked_challenge_set"):
            self.assertIn(req, joined)

    def test_t1_f17_04_mocked_launcher_full_lifecycle_and_hygiene_clean_meta(self) -> None:
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "mock_phase1"
            calls: list[list[str]] = []

            def _fake_run_cmd(args: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
                calls.append(list(args))
                joined = " ".join(args)
                if "usage" in joined:
                    return subprocess.CompletedProcess(args, 0, "Active assignments: 0\nUsage rate: 0.00/hr\n", "")
                if "new" in joined:
                    if "A100" in joined:
                        return subprocess.CompletedProcess(args, 1, "", "unavailable")
                    return subprocess.CompletedProcess(args, 0, "Connected L4", "")
                if "download" in joined:
                    import tarfile
                    tar_p = Path(args[-1])
                    tar_p.parent.mkdir(parents=True, exist_ok=True)
                    rep_f = Path(td) / "stage13_report.json"
                    rep_f.write_text('{"status": "COMPLETED", "seed": 13001}\n', encoding="utf-8")
                    with tarfile.open(tar_p, "w:gz") as tf:
                        tf.add(rep_f, arcname="stage13_report.json")
                    return subprocess.CompletedProcess(args, 0, "downloaded", "")
                return subprocess.CompletedProcess(args, 0, "ok", "")

            orig_run = mod.run_cmd
            orig_resolve = getattr(mod, "resolve_colab_exe", None)
            orig_sleep = mod.time.sleep
            try:
                mod.run_cmd = _fake_run_cmd
                mod.time.sleep = lambda _: None
                if orig_resolve is not None:
                    mod.resolve_colab_exe = lambda: "colab"
                rc = H.call_with_accepted_kwargs(
                    mod.main, ["--phase", "1", "--seed", "13001", "--out-dir", str(out_dir)]
                )
            finally:
                mod.run_cmd = orig_run
                mod.time.sleep = orig_sleep
                if orig_resolve is not None:
                    mod.resolve_colab_exe = orig_resolve
            self.assertEqual(int(rc), 0)
            meta = out_dir / "launcher_meta.json"
            self.assertTrue(meta.is_file())
            self.assertEqual(int(H.run_hygiene_scan([meta])["hygiene_hits"]), 0)
            self.assertTrue(any("stop" in " ".join(c) for c in calls))

    def test_t1_f17_05_adaptive_bucket_bs_and_zero_retries_env(self) -> None:
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        env = mod._colab_env()
        self.assertEqual(env.get("COLAB_CLI_RETRIES"), "0")
        self.assertEqual(env.get("COLAB_CLI_RETRY_BACKOFF"), "0")
        with tempfile.TemporaryDirectory() as td:
            for tier, exp_bs in (("A100", 32), ("L4", 16)):
                out_dir = Path(td) / f"bs_{tier}"

                def _fake_run_cmd(args: list[str], _tier: str = tier, **kwargs: Any) -> subprocess.CompletedProcess[str]:
                    joined = " ".join(args)
                    if "usage" in joined:
                        return subprocess.CompletedProcess(args, 0, "Active assignments: 0\nUsage rate: 0.00/hr\n", "")
                    if "new" in joined:
                        if _tier in joined:
                            return subprocess.CompletedProcess(args, 0, f"Connected {_tier}", "")
                        return subprocess.CompletedProcess(args, 1, "", "unavailable")
                    if "download" in joined:
                        import tarfile
                        tar_p = Path(args[-1])
                        tar_p.parent.mkdir(parents=True, exist_ok=True)
                        rep_f = Path(td) / f"rep_{_tier}.json"
                        rep_f.write_text('{"status": "COMPLETED"}\n', encoding="utf-8")
                        with tarfile.open(tar_p, "w:gz") as tf:
                            tf.add(rep_f, arcname="stage13_report.json")
                        return subprocess.CompletedProcess(args, 0, "ok", "")
                    return subprocess.CompletedProcess(args, 0, "ok", "")

                orig_run = mod.run_cmd
                orig_resolve = mod.resolve_colab_exe
                orig_sleep = mod.time.sleep
                try:
                    mod.run_cmd = _fake_run_cmd
                    mod.time.sleep = lambda _: None
                    mod.resolve_colab_exe = lambda: "colab"
                    rc = mod.main(["--phase", "1", "--seed", "13001", "--out-dir", str(out_dir)])
                finally:
                    mod.run_cmd = orig_run
                    mod.time.sleep = orig_sleep
                    mod.resolve_colab_exe = orig_resolve
                self.assertEqual(int(rc), 0)
                meta = json.loads((out_dir / "launcher_meta.json").read_text(encoding="utf-8"))
                self.assertEqual(int(meta["eval_bucket_bs"]), exp_bs)

    # =======================================================================
    # F18: Repo Purity, Hygiene & Git Push (Self-Contained — Always Active)
    # =======================================================================

    def test_t1_f18_01_stage13_pilot_hygiene_hits_zero(self) -> None:
        """[Self-Contained] Verify HYGIENE_HITS == 0 across all files in research/stage13_pilot/."""
        ignored_parts = {"__pycache__", ".pytest_cache"}
        ignored_suffixes = {".pyc", ".pyo", ".pt", ".pth", ".ckpt", ".log"}
        files = [
            p
            for p in sorted(H.STAGE13_DIR.rglob("*"))
            if (p.is_file() or p.is_symlink())
            and not any(part in ignored_parts for part in p.parts)
            and p.suffix.lower() not in ignored_suffixes
        ]
        self.assertGreater(len(files), 0)
        res = H.run_hygiene_scan(files)
        self.assertEqual(int(res["hygiene_hits"]), 0, msg=f"Hygiene violations: {res['hits']}")

    def test_t1_f18_02_frozen_paths_immutable_and_stage9a_tree_oid(self) -> None:
        """[Self-Contained] Verify frozen tracked paths are unmodified and stage9a OID matches."""
        oid = subprocess.check_output(
            ["git", "-C", str(H.REPO_ROOT), "rev-parse", "HEAD:research/stage9a"],
            text=True,
            encoding="utf-8",
        ).strip()
        self.assertEqual(oid, H.STAGE9A_FROZEN_TREE_OID)

        for rel in H.FROZEN_TRACKED_PATHS:
            st = subprocess.check_output(
                ["git", "-C", str(H.REPO_ROOT), "status", "--porcelain", "--", rel],
                text=True,
                encoding="utf-8",
            ).strip()
            self.assertEqual(st, "", msg=f"Frozen path modified/untracked: {rel} -> {st}")

        s11_diff = subprocess.check_output(
            ["git", "-C", str(H.REPO_ROOT), "diff", "--", "research/stage11_pilot/"],
            text=True,
            encoding="utf-8",
        ).strip()
        self.assertEqual(s11_diff, "", msg=f"Tracked diff in research/stage11_pilot/: {s11_diff}")

    def test_t1_f18_03_markdown_relative_links_utf8_size_and_symlinks(self) -> None:
        """[Self-Contained] Run CI scan_file_hygiene on all non-ignored files in research/stage13_pilot/."""
        ci_mod = H.get_hygiene_ci_mod()
        ignored_parts = {"__pycache__", ".pytest_cache"}
        ignored_suffixes = {".pyc", ".pyo", ".pt", ".pth", ".ckpt", ".log"}
        checked = 0
        for p in sorted(H.STAGE13_DIR.rglob("*")):
            if not (p.is_file() or p.is_symlink()):
                continue
            if any(part in ignored_parts for part in p.parts) or p.suffix.lower() in ignored_suffixes:
                continue
            rel = p.relative_to(H.REPO_ROOT).as_posix()
            ci_mod.scan_file_hygiene(H.REPO_ROOT, rel)
            checked += 1
        self.assertGreater(checked, 0)

    def test_t1_f18_04_all_stage13_json_jsonl_unique_keys_and_finite(self) -> None:
        """[Self-Contained] Verify all JSON/JSONL files under stage13_pilot and locked_challenge_set are valid and finite."""
        ci_mod = H.get_hygiene_ci_mod()
        targets = list(H.STAGE13_DIR.rglob("*.json")) + list(H.STAGE13_DIR.rglob("*.jsonl"))
        targets.extend(H.STAGE12_LOCKED_CS.glob("*.json"))
        targets.extend(H.STAGE12_LOCKED_CS.glob("*.jsonl"))
        self.assertGreater(len(targets), 0)
        for p in targets:
            text = p.read_text(encoding="utf-8")
            if p.suffix == ".json":
                obj = json.loads(text, object_pairs_hook=ci_mod.unique_object_hook)
                ci_mod.check_finite_json(obj, str(p.name))
            else:
                for i, ln in enumerate(text.splitlines(), start=1):
                    if ln.strip():
                        obj = json.loads(ln, object_pairs_hook=ci_mod.unique_object_hook)
                        ci_mod.check_finite_json(obj, f"{p.name}:{i}")

    def test_t1_f18_05_zero_private_truth_access_and_zero_local_lean_calls(self) -> None:
        """[Self-Contained] Verify Stage 13 modules never reference private truth or invoke lean/lake locally."""
        secret_dir_name = "stage10_" + "private_truth"
        for p in sorted(H.STAGE13_DIR.rglob("*.py")):
            if "tests_e2e" in p.parts or "tests" in p.parts:
                continue
            src = p.read_text(encoding="utf-8")
            tree = ast.parse(src)
            # Collect module/class/function docstring AST nodes to exclude purely cautionary docstrings
            docstring_nodes: set[int] = set()
            for node in ast.walk(tree):
                if isinstance(node, (ast.Module, ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                    if node.body and isinstance(node.body[0], ast.Expr) and isinstance(node.body[0].value, ast.Constant):
                        if isinstance(node.body[0].value.value, str):
                            docstring_nodes.add(id(node.body[0].value))
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, str) and id(node) not in docstring_nodes:
                    self.assertNotIn(secret_dir_name, node.value, msg=f"Forbidden code string in {p.name}")
                    low = node.value.strip().lower()
                    self.assertNotIn(low, ("lake", "lean"), msg=f"Forbidden local lean/lake command in {p.name}")
        # Also confirm tests_e2e itself never runs lean/lake subprocesses
        for p in sorted((H.STAGE13_DIR / "tests_e2e").glob("*.py")):
            tree = ast.parse(p.read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                    if node.func.attr in ("run", "Popen", "check_call", "check_output"):
                        dumped = ast.dump(node)
                        self.assertNotIn("'lake'", dumped)
                        self.assertNotIn("'lean'", dumped)
