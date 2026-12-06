"""Tier 3 E2E Tests: Pairwise Cross-Feature Interactions across R1–R6 (21 Tests).

Each test exercises two or more Stage 13 features interacting through shared
state, data flow, or control flow.
"""
from __future__ import annotations

import json
import math
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any

import numpy as np
import torch
import torch.nn.functional as F

from research.stage13_pilot.tests_e2e import harness as H


class TestTier3Interactions(unittest.TestCase):
    """Tier 3 Cross-Feature Pairwise Interaction Tests (21 tests)."""

    def test_t3_01_f01_f03_rf_gating_and_p2_consistency(self) -> None:
        parse_fn = H.MilestoneResolver.require_symbol("eval_v13", "parse_atomic_prediction", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13201)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        with torch.no_grad():
            for name, p in bridge.named_parameters():
                if "r_f" in name.lower() or "flag" in name.lower():
                    p.normal_(0.0, 0.2)
        pkt = H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)
        rows = [H.make_atomic_row("t3_p1", "P1", packet_hex=pkt), H.make_atomic_row("t3_p2", "P2", packet_hex=pkt)]
        oracle_p = torch.full((2, 2, 8), 0.125, dtype=torch.float32)
        lk = H.greedy_generate_rows(bridge, rows, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        le = H.greedy_generate_rows(bridge, rows, mode="erased", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        self.assertEqual(float((lk - le).abs().max().item()), 0.0)
        self.assertFalse(parse_fn("S1:A ANS:B", "P2")["legal"])
        self.assertTrue(parse_fn("S1:A ANS:A", "P2")["legal"])

    def test_t3_02_f01_f04_rf_gating_with_1x_decision_loss(self) -> None:
        build_fn = H.MilestoneResolver.require_symbol("train_v13", "_build_cached_sequences_v13", "M1")
        accum_fn = H.MilestoneResolver.require_symbol("train_v13", "_run_cached_step_accum", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13202)
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        rows = [H.make_atomic_row("t3_02_p2", "P2", target="S1:A ANS:A"), H.make_atomic_row("t3_02_p3", "P3", target="S1:SAFE ANS:YES")]
        oracle_p = torch.full((2, 2, 8), 0.125)
        lk = H.greedy_generate_rows(bridge, rows, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        le = H.greedy_generate_rows(bridge, rows, mode="erased", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
        self.assertEqual(float((lk[0] - le[0]).abs().max().item()), 0.0)

        for p in bridge.R_E.parameters():
            p.requires_grad_(True)
        cached = build_fn(bridge, rows[:1])
        captured: list[torch.Tensor] = []
        orig_head = bridge.lm_head

        def _zero_val_fn(y_orig: torch.Tensor) -> torch.Tensor:
            z = y_orig - y_orig.detach()
            z.retain_grad()
            captured.append(z)
            return z

        bridge.lm_head = H.HeadWrapper(orig_head, _zero_val_fn)
        try:
            bridge.zero_grad()
            accum_fn(
                bridge, cached, packet_hexes=[rows[0]["packet_hex"]], mode="normal",
                use_format_adapter=True, use_grad_ckpt=False, ce_lambda=0.0,
                oracle_p_batch=oracle_p[:1], pass_primitive_ids=True,
            )
        finally:
            bridge.lm_head = orig_head
        lg = captured[0]
        idx_s1 = int(cached[0]["idx_s1"])
        idx_ans = int(cached[0]["idx_ans"])
        self.assertGreater(idx_ans, idx_s1)
        self.assertAlmostEqual(
            float(lg.grad[idx_s1].norm().item() / lg.grad[idx_ans].norm().item()),
            1.0,
            places=5,
        )

    def test_t3_03_f02_f06_re_orthogonalization_and_disjoint_isometry(self) -> None:
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        mod = cls(D=64, K_plus_1=9, beta=1.5)
        w_old, w_safe = H.get_isometric_window_matrices(mod)
        w_all = torch.cat([w_old, w_safe], dim=1).double()
        svals = torch.linalg.svdvals(w_all)
        kappa2 = float(((svals.max() / svals.min()) ** 2).item())
        self.assertLessEqual(kappa2, 1.0 + 1e-5)
        self.assertLess(float((w_old.T @ w_safe).abs().max().item()), 1e-5)

    def test_t3_04_f05_f06_constant_norm_phi_and_isometric_write_rmsnorm(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        cls = H.MilestoneResolver.require_symbol("packet_codec", "IsometricWindowWrite", "M1")
        knots = torch.linspace(-5.0, 5.0, 8)
        mod = cls(D=64, K_plus_1=9, beta=1.2)
        norms = []
        for e in torch.linspace(-10.0, 10.0, 15):
            phi_o = encode_fn(e, knots, 1.0)
            phi_s = encode_fn(-e, knots, 1.0)
            y = mod(phi_o.unsqueeze(0), phi_s.unsqueeze(0)).squeeze(0)
            norms.append(float(torch.linalg.norm(y).item()))
        self.assertLess(max(norms) - min(norms), 1e-4)

    def test_t3_05_f05_f07_phi_knots_calibrated_in_sqrt_e_units(self) -> None:
        encode_fn = H.MilestoneResolver.require_symbol("packet_codec", "encode_phi_constant_norm", "M1")
        bridge_mod = H.MilestoneResolver.require_module("bridge_v13", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13203)
        bridge = H.instantiate_bridge(lm, tok, arm="O", unit_mode="sqrt_E", milestone="M1")
        pkt_a = H.make_u3_packet_hex(q_old=np.ones(8), q_safe=np.ones(8))
        pkt_b = H.make_u3_packet_hex(q_old=np.full(8, 2.0), q_safe=np.full(8, 2.0))
        pkt_batch = bridge_mod.decode_packet_batch_v13([pkt_a, pkt_b], H.EXPECTED_TRAIN_STATS)
        comp = bridge.compute_energies_and_phi(
            torch.zeros(2, lm.config.hidden_size),
            pkt_batch,
            oracle_p=torch.full((2, 2, 8), 0.125),
            primitive_ids=torch.tensor([0, 0]),
        )
        amps = comp["u_old"][:, 0]
        knots = torch.tensor([1.5], dtype=torch.float32)
        phi = encode_fn(amps, knots, 1.0)
        self.assertLess(float(phi[0, 1].item()), 0.0)
        self.assertGreater(float(phi[1, 1].item()), 0.0)

    def test_t3_06_f04_f08_symmetrized_loss_inside_oracle_arm_o(self) -> None:
        warm_fn = H.MilestoneResolver.require_symbol("train_v13", "train_shared_warmups", "M1")
        train_fn = H.MilestoneResolver.require_symbol("train_v13", "train_arm", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13203)
        rows = [H.make_atomic_row(f"o_{i}", pr) for i in range(2) for pr in ("P1", "P2")] + [
            H.make_atomic_row("o_p3_safe", "P3", target="S1:SAFE ANS:YES", packet_hex=H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)),
            H.make_atomic_row("o_p3_old", "P3", target="S1:OLD ANS:NO", packet_hex=H.make_u3_packet_hex(flags_0_override=0x61, flags_1_override=0x10)),
        ]
        fmt_s, rf_s, rf_g = warm_fn(
            lm, tok, rows, H.EXPECTED_TRAIN_STATS, seed=13203, format_steps=2, rf_steps=2, batch_size=3, use_grad_ckpt=False
        )
        res = train_fn(
            lm, tok, "O", rows, [], H.EXPECTED_TRAIN_STATS, fmt_s, rf_s, rf_g,
            seed=13203, joint_steps=4, batch_size=3, use_grad_ckpt=False,
        )
        H.assert_finite_json_obj(res["step_history"])
        self.assertEqual(len(res["step_history"]), 4)

    def test_t3_07_f01_f07_rf_gating_across_depth_ablation_configs(self) -> None:
        lm, tok = H.instantiate_tiny_mock(num_layers=32, seed=13204)
        pkt = H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)
        rows = [H.make_atomic_row("d_p1", "P1", packet_hex=pkt), H.make_atomic_row("d_p3", "P3", packet_hex=pkt)]
        oracle_p = torch.full((2, 2, 8), 0.125)
        for layers in ((14, 22), (14, 22, 30)):
            bridge = H.instantiate_bridge(lm, tok, arm="O", active_layers=layers, milestone="M1")
            with torch.no_grad():
                for name, p in bridge.named_parameters():
                    if "r_f" in name.lower() or "flag" in name.lower():
                        p.normal_(0.0, 0.2)
            lk = H.greedy_generate_rows(bridge, rows, mode="erased_keep_flags", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
            le = H.greedy_generate_rows(bridge, rows, mode="erased", oracle_p=oracle_p, return_first_step_logits=True, max_new_tokens=1)["first_step_logits"]
            self.assertEqual(float((lk[0] - le[0]).abs().max().item()), 0.0)
            self.assertGreater(float((lk[1] - le[1]).abs().max().item()), 1e-4)

    def test_t3_08_f09_f10_softmax_head_and_reverse_kl_barrier_equivariance(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        rkl_fn = H.MilestoneResolver.require_symbol("query_heads", "reverse_kl_uniform_barrier", "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        anchors = torch.randn(8, 64)
        h_in = torch.randn(2, 16, 64)
        h_in[:, 2:10, :] = anchors.unsqueeze(0) * 2.0
        p_mask = torch.ones(2, 16, dtype=torch.bool)
        out1 = H.call_with_accepted_kwargs(head, h_in, prompt_mask=p_mask, anchor_embeddings=anchors, anchor_keys=anchors)
        l1 = out1["logits"] if isinstance(out1, dict) else out1[1]
        perm = torch.tensor([3, 5, 7, 1, 6, 0, 4, 2], dtype=torch.long)
        out2 = H.call_with_accepted_kwargs(head, h_in, prompt_mask=p_mask, anchor_embeddings=anchors[perm], anchor_keys=anchors[perm])
        l2 = out2["logits"] if isinstance(out2, dict) else out2[1]
        self.assertLess(float((rkl_fn(l1, 0.5) - rkl_fn(l2, 0.5)).abs().item()), 1e-4)

    def test_t3_09_f09_f11_query_head_isolated_from_readout_under_separate_clipping(self) -> None:
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any("train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2")
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        re_p = torch.nn.Parameter(torch.zeros(4, 4))
        re_p.grad = torch.full((4, 4), 0.1)
        anchors = torch.randn(8, 64)
        out = H.call_with_accepted_kwargs(head, torch.randn(2, 10, 64), prompt_mask=torch.ones(2, 10, dtype=torch.bool), anchor_embeddings=anchors, anchor_keys=anchors)
        logits = out["logits"] if isinstance(out, dict) else out[1]
        (logits.pow(2).sum() * 100.0).backward()
        q_params = [p for p in head.parameters() if p.grad is not None]
        re_before = re_p.grad.clone()
        clip_fn([re_p], q_params, clip_readout=1.0, clip_query=0.5)
        self.assertEqual(float((re_p.grad - re_before).abs().max().item()), 0.0)

    def test_t3_10_f10_f11_tapered_barrier_and_separate_clip_no_step32_cliff(self) -> None:
        sched_fn = H.MilestoneResolver.require_symbol_any("query_heads", ("query_barrier_weight_schedule", "reverse_kl_weight_schedule"), "M2")
        rkl_fn = H.MilestoneResolver.require_symbol("query_heads", "reverse_kl_uniform_barrier", "M2")
        clip_fn = H.MilestoneResolver.require_symbol_any("train_v13", ("clip_readout_and_query_grads", "separate_clip_grad_norms"), "M2")
        u = torch.zeros(1, 8, requires_grad=True)
        re_p = torch.nn.Parameter(torch.zeros(4))
        opt = torch.optim.SGD([u, re_p], lr=0.1)
        entropies = []
        for step in range(1, 71):
            opt.zero_grad()
            lam = float(sched_fn(step))
            loss = rkl_fn(u, lam) + (u[0, 0] * 0.2)
            loss.backward()
            re_p.grad = torch.full((4,), 0.05)
            clip_fn([re_p], [u], clip_readout=1.0, clip_query=1.0)
            opt.step()
            p = F.softmax(u.detach(), dim=-1)
            ent = float(-(p * p.clamp_min(1e-12).log()).sum().item())
            entropies.append(ent)
        self.assertGreater(min(entropies), 0.1)
        self.assertLess(abs(entropies[32] - entropies[31]), 0.1)

    def test_t3_11_f09_f12_bplus_and_b0_both_non_constant_attention(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        warm_fn = H.MilestoneResolver.require_symbol("train_v13", "train_shared_warmups", "M2")
        train_fn = H.MilestoneResolver.require_symbol("train_v13", "train_arm", "M2")
        rows = [H.make_atomic_row(f"nc_{i}", pr) for i in range(2) for pr in ("P1", "P2")] + [
            H.make_atomic_row("nc_p3_safe", "P3", target="S1:SAFE ANS:YES", packet_hex=H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)),
            H.make_atomic_row("nc_p3_old", "P3", target="S1:OLD ANS:NO", packet_hex=H.make_u3_packet_hex(flags_0_override=0x61, flags_1_override=0x10)),
        ]
        for arm in ("B0", "B+"):
            lm, tok = H.instantiate_tiny_mock(seed=13205, milestone="M2")
            fmt_s, rf_s, rf_g = warm_fn(
                lm, tok, rows, H.EXPECTED_TRAIN_STATS, seed=13205, format_steps=2, rf_steps=2, batch_size=3, use_grad_ckpt=False
            )
            res = H.call_with_accepted_kwargs(
                train_fn, lm, tok, arm, rows, [], H.EXPECTED_TRAIN_STATS, fmt_s, rf_s, rf_g,
                seed=13205, joint_steps=4, batch_size=3, use_grad_ckpt=False,
            )
            self.assertGreater(float(res["step_history"][-1]["p_hat_entropy"]), 0.05)

    def test_t3_12_f09_f13_equivariant_query_composes_with_u3_native_slots(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        cls = H.MilestoneResolver.require_symbol("query_heads", "PatternSharedSoftmaxQueryHead", "M2")
        row7 = H.load_locked_challenge_rows(max_rows=7)[6]
        u7 = unpack_fn([row7["packet_hex"]])
        q_c = (
            u7["re"][0, 0].detach().cpu().numpy().astype(np.float64)
            + 1j * u7["im"][0, 0].detach().cpu().numpy().astype(np.float64)
        )
        head = H.call_with_accepted_kwargs(cls, D=64, n_roles=2, hidden_size=64)
        anchors = torch.randn(8, 64)
        h_in = torch.randn(1, 12, 64)
        h_in[:, 2:10, :] = anchors.unsqueeze(0)
        p_mask = torch.ones(1, 12, dtype=torch.bool)
        p_base = H.call_with_accepted_kwargs(head, h_in, prompt_mask=p_mask, anchor_embeddings=anchors, anchor_keys=anchors)
        p_hat = (p_base["p_hat"] if isinstance(p_base, dict) else p_base[0])[0, 0].detach().cpu().numpy()
        perm = np.array([2, 0, 5, 7, 1, 4, 6, 3])
        perm_t = torch.as_tensor(perm, dtype=torch.long)
        p_pi = H.call_with_accepted_kwargs(head, h_in, prompt_mask=p_mask, anchor_embeddings=anchors[perm_t], anchor_keys=anchors[perm_t])
        p_hat_pi = (p_pi["p_hat"] if isinstance(p_pi, dict) else p_pi[0])[0, 0].detach().cpu().numpy()
        z1 = np.sum(p_hat * q_c)
        z2 = np.sum(p_hat_pi * q_c[perm])
        self.assertLess(abs(z1 - z2), 1e-5)

    def test_t3_13_f12_f16_isolated_worker_feeds_2x2_attribution(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        attr_fn = H.MilestoneResolver.require_symbol("attribution_v13", "compute_2x2_and_certificates", "M2")
        sanitize_fn = H.MilestoneResolver.require_symbol("data_loader_v13", "sanitize_rows_for_neural_worker", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13206, milestone="M2")
        bridge = H.instantiate_bridge(lm, tok, arm="B+", milestone="M2")
        H.freeze_for_joint_whitelist(bridge)
        rows = H.load_allowlist_rows("dev_atomic.jsonl", max_rows=4)
        with tempfile.TemporaryDirectory() as td:
            ckpt = Path(td) / "ckpt.pt"
            in_p = Path(td) / "in.jsonl"
            out_p = Path(td) / "out.jsonl"
            bridge.export_checkpoint(ckpt)
            H.write_jsonl(in_p, sanitize_fn(rows))
            cp = H.run_cli([
                str(worker_path), "--checkpoint", str(ckpt), "--sanitized-input-jsonl", str(in_p),
                "--output-jsonl", str(out_p), "--arm", "B+", "--mock-tiny",
            ])
            self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1000:])
            preds = H.read_jsonl(out_p)
        p_hat_by_id = {p["example_id"]: np.asarray(p["p_hat"], dtype=np.float64) for p in preds}
        p_star_by_id = {r["example_id"]: np.full((2, 8), 0.125, dtype=np.float64) for r in rows}
        oracle_preds = [{"example_id": r["example_id"], "raw_output": r["target"]} for r in rows]
        res = H.call_with_accepted_kwargs(
            attr_fn, rows=rows, preds_pstar_cstar=oracle_preds, preds_pstar_ctheta=preds,
            preds_phat_cstar=oracle_preds, preds_phat_ctheta=preds, p_hat_by_id=p_hat_by_id, p_star_by_id=p_star_by_id,
        )
        self.assertAlmostEqual(float(res["matrix"]["p_star_c_star"]["exact_acc"]), 1.0, places=6)

    def test_t3_14_f13_f14_u3_packets_and_coherent_channel_exp(self) -> None:
        unpack_fn = H.MilestoneResolver.require_symbol("packet_codec", "unpack_u3_packets", "M1")
        run_fn = H.MilestoneResolver.require_symbol_any("c5_channel_experiment", ("run_c5_channel_experiment", "run_channel_comparison"), "M3")
        row14 = H.load_allowlist_rows("train_atomic.jsonl", max_rows=16)[14]
        u14 = unpack_fn([row14["packet_hex"]])
        self.assertTrue(bool(u14["fallback_used"][0]))
        res = H.call_with_accepted_kwargs(run_fn, n_pairs=128, use_quantized_u3=True, seed=13207)
        self.assertGreaterEqual(float(res["coherent_J"]["accuracy"]), 0.95)
        self.assertLessEqual(abs(float(res["pure_power_baseline"]["accuracy"]) - 0.5), 0.08)

    def test_t3_15_f13_f16_u3_0x61_fallback_passes_fp64_kernel_audit(self) -> None:
        audit_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_fp64_kernel_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13208, milestone="M1")
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl")
        train14 = H.load_allowlist_rows("train_atomic.jsonl", max_rows=16)[14]
        rows_512 = [dict(train14, example_id="fb_0x61")] + [dict(r, example_id=f"{r['example_id']}_{k}") for k in range(2) for r in dev_rows]
        rep = H.call_with_accepted_kwargs(audit_fn, bridge, rows_512, H.EXPECTED_TRAIN_STATS, min_points=512, rel_tol=1e-5)
        self.assertTrue(bool(rep["kernel_audit_pass"]))
        self.assertEqual(int(rep["violations"]), 0)

    def test_t3_16_f15_f16_sequential_gate0_and_fp64_erased_audits(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        g0_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_gate0_pure_text_audit", "M1")
        audit_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_fp64_kernel_audit", "M1")
        ndr_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_ndr_eq_keep_flags", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13209, milestone="M1")
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl", max_rows=16)
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl")
        rows_512 = [dict(r, example_id=f"{r['example_id']}_{k}") for k in range(2) for r in dev_rows]
        native_ref = H.call_with_accepted_kwargs(cap_fn, lm, tok, gate0_rows, decode_steps=4)
        self.assertTrue(bool(g0_fn(bridge, native_ref, decode_steps=4)["gate0_pass"]))
        self.assertTrue(bool(H.call_with_accepted_kwargs(audit_fn, bridge, rows_512, H.EXPECTED_TRAIN_STATS, min_points=512, rel_tol=1e-5)["kernel_audit_pass"]))
        self.assertEqual(float(H.call_with_accepted_kwargs(ndr_fn, bridge, dev_rows[:8])["max_first_step_abs_logit_diff"]), 0.0)
        self.assertIsNone(bridge._active_session)

    def test_t3_17_f03_f12_p2_consistency_gates_g5_scores(self) -> None:
        score_fn = H.MilestoneResolver.require_symbol("eval_v13", "score_predictions_against_targets", "M1")
        rows = [H.make_atomic_row(f"g5_{i}", "P2", target="S1:A ANS:A") for i in range(4)]
        preds = [{"raw_output": "S1:A ANS:B"} for _ in range(4)]
        scored = score_fn(rows, preds)
        self.assertEqual(float(scored["legal_rate"]), 0.0)
        self.assertEqual(float(scored["exact_acc"]), 0.0)

    def test_t3_18_f08_f15_arm_o_training_preserves_gate0(self) -> None:
        warm_fn = H.MilestoneResolver.require_symbol("train_v13", "train_shared_warmups", "M1")
        train_fn = H.MilestoneResolver.require_symbol("train_v13", "train_arm", "M1")
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        g0_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_gate0_pure_text_audit", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13210, milestone="M1")
        rows = [H.make_atomic_row(f"o_g0_{i}", pr) for i in range(2) for pr in ("P1", "P2")] + [
            H.make_atomic_row("o_g0_p3s", "P3", target="S1:SAFE ANS:YES", packet_hex=H.make_u3_packet_hex(flags_0_override=0x23, flags_1_override=0x1F)),
            H.make_atomic_row("o_g0_p3o", "P3", target="S1:OLD ANS:NO", packet_hex=H.make_u3_packet_hex(flags_0_override=0x61, flags_1_override=0x10)),
        ]
        fmt_s, rf_s, rf_g = warm_fn(
            lm, tok, rows, H.EXPECTED_TRAIN_STATS, seed=13210, format_steps=2, rf_steps=2, batch_size=3, use_grad_ckpt=False
        )
        res = train_fn(
            lm, tok, "O", rows, [], H.EXPECTED_TRAIN_STATS, fmt_s, rf_s, rf_g,
            seed=13210, joint_steps=3, batch_size=3, use_grad_ckpt=False,
        )
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl", max_rows=8)
        native_ref = H.call_with_accepted_kwargs(cap_fn, lm, tok, gate0_rows, decode_steps=4)
        rep = g0_fn(res["bridge"], native_ref, decode_steps=4)
        self.assertTrue(bool(rep["gate0_pass"]))
        self.assertEqual(float(rep["max_kl_nat"]), 0.0)

    def test_t3_19_f17_f18_launcher_manifest_and_repo_hygiene(self) -> None:
        fn = H.MilestoneResolver.require_symbol("launch_colab_stage13", "_build_upload_manifest", "M1")
        l_path = H.MilestoneResolver.require_module_path("launch_colab_stage13", "M1")
        manifest = fn(H.REPO_ROOT)
        scan = H.run_hygiene_scan([l_path] + [Path(lp) for lp, _ in manifest if Path(lp).suffix in (".py", ".md", ".json")])
        self.assertEqual(int(scan["hygiene_hits"]), 0, msg=scan["hits"])

    def test_t3_20_f02_f16_checkpoint_reload_preserves_kappa2_unity(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        lm, tok = H.instantiate_tiny_mock(seed=13211, milestone="M2")
        b1 = H.instantiate_bridge(lm, tok, arm="B+", milestone="M2")
        H.freeze_for_joint_whitelist(b1)
        with tempfile.TemporaryDirectory() as td:
            ckpt = Path(td) / "ckpt_bplus.pt"
            b1.export_checkpoint(ckpt)
            b2 = H.instantiate_bridge(lm, tok, arm="B+", milestone="M2")
            b2.load_checkpoint(ckpt)
        for layer_idx in getattr(b2, "active_layers", H.ACTIVE_LAYERS):
            re_mod = b2.R_E[f"L{layer_idx}"]
            w_old, w_safe = H.get_isometric_window_matrices(re_mod)
            w_all = torch.cat([w_old, w_safe], dim=1).double()
            svals = torch.linalg.svdvals(w_all)
            self.assertLessEqual(float(((svals.max() / svals.min()) ** 2).item()), 1.0 + 1e-5)

    def test_t3_21_milestone_resolver_distinguishes_absent_from_broken(self) -> None:
        """[Self-Contained] Verify MilestoneResolver skips ONLY absent modules and FAILS on broken existing modules."""
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            pkg_dir = td_p / "tmp_pkg"
            pkg_dir.mkdir(parents=True, exist_ok=True)
            (pkg_dir / "broken_mod.py").write_text("def valid():\n    return 1\nSYNTAX ERROR !!!\n", encoding="utf-8")
            (pkg_dir / "missing_sym_mod.py").write_text("EXISTING_VAR = 42\n", encoding="utf-8")

            import sys
            sys.path.insert(0, str(td_p))
            try:
                class _TmpResolver(H.MilestoneResolver):
                    PACKAGE = "tmp_pkg"
                    STAGE13_DIR = pkg_dir

                with self.assertRaises(unittest.SkipTest):
                    _TmpResolver.require_module("nonexistent_mod", "M9")
                with self.assertRaises(AssertionError):
                    _TmpResolver.require_module("broken_mod", "M9")
                with self.assertRaises(AssertionError):
                    _TmpResolver.require_symbol("missing_sym_mod", "MISSING_FN", "M9")
                self.assertEqual(_TmpResolver.require_symbol("missing_sym_mod", "EXISTING_VAR", "M9"), 42)
            finally:
                sys.path.remove(str(td_p))
                for k in list(sys.modules.keys()):
                    if k.startswith("tmp_pkg"):
                        sys.modules.pop(k, None)
