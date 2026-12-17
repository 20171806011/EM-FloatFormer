"""Comprehensive offline CPU unit & contract tests for Stage 17 Route A vs Route B."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np
import torch
import torch.nn as nn

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.gated_lora import ModalityGateState, modality_gate_context  # noqa: E402
from research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval import load_host_bundle  # noqa: E402
from research.stage17_route_ab.audit_score import (  # noqa: E402
    BONFERRONI_ALPHA,
    compute_bonferroni_thresholds,
    evaluate_absolute_endpoint,
    exact_mcnemar_paired,
)
from research.stage17_route_ab.root_split import derive_seed  # noqa: E402
from research.stage17_route_ab.route_a_targets import (  # noqa: E402
    WhitelistPrefixLatchedLoRALinear,
    build_interleaved_q_only_mask,
    inject_whitelist_full_attn_lora,
)
from research.stage17_route_ab.route_b_operator import (  # noqa: E402
    B_CONT_BRIDGE_PARAMS,
    BContOperatorFrontend,
    SharedRowLocalBridge307,
    encode_operator_state_to_307d_rows,
    evaluate_b0_cpu_precheck,
    extract_prompt_blind_operator_state,
    render_b_struct_table,
)
from research.stage17_route_ab.sealed_reader import (  # noqa: E402
    verify_clean_text_bitwise_bypass,
    verify_fork_vs_uncached_parity,
)
from research.stage17_route_ab.stage17_runner import (  # noqa: E402
    PURE_TEXT_BYPASS_PROMPTS,
    main as stage17_main,
    render_prefix_and_suffix,
    run_cpu_precheck,
    run_route_a_campaign,
    run_route_b_campaign,
)
from research.stage17_route_ab.synthetic_panels import (  # noqa: E402
    Stage17RawFrontend,
    build_a1_panel,
    build_a2_b1_panel,
    build_b2_panel,
    build_b_abst_panel,
    complex_inner_product,
    eval_a1_oracles,
    exact_c4_rotate,
    exact_pointwise_power_equal,
    verify_half_window_pi_jump_star_uniqueness,
    verify_single_slot_conjugation_gauge_dependence,
    verify_whole_vertex_rotation_holonomy_impossibility,
)


class TestStage17PhysicsAndPanels(unittest.TestCase):
    def test_complex_inner_product_sign_reversal_and_u1_invariance(self) -> None:
        rng = np.random.default_rng(17901)
        p = np.exp(1j * rng.uniform(-np.pi, np.pi, size=512)).astype(np.complex64)
        p_pos = exact_c4_rotate(p, 1)  # +i * p
        p_neg = exact_c4_rotate(p, 3)  # -i * p
        g_pos = complex_inner_product(p, p_pos)
        g_neg = complex_inner_product(p, p_neg)
        g_rev = complex_inner_product(p_pos, p)
        self.assertGreater(g_pos.imag, 400.0)
        self.assertLess(g_neg.imag, -400.0)
        self.assertAlmostEqual(g_pos.imag, -g_rev.imag, places=3)

        # Global U(1) phase rotation invariance
        rot = np.exp(1j * 1.23456).astype(np.complex64)
        g_rot = complex_inner_product(p * rot, p_pos * rot)
        self.assertAlmostEqual(g_pos.real, g_rot.real, places=3)
        self.assertAlmostEqual(g_pos.imag, g_rot.imag, places=3)

    def test_algebraic_impossibility_counterexamples_and_star_uniqueness(self) -> None:
        hol = verify_whole_vertex_rotation_holonomy_impossibility()
        self.assertTrue(hol["holonomy_strictly_invariant_under_whole_vertex_rotation"])
        conj = verify_single_slot_conjugation_gauge_dependence()
        self.assertTrue(conj["u1_invariance_broken_by_single_conjugation"])

        b2 = build_b2_panel("blind", 4)
        for r in b2:
            self.assertTrue(r.power_exact_all)
            star = verify_half_window_pi_jump_star_uniqueness(r)
            self.assertTrue(star["unique_star_verified"])

    def test_seed_domain_separation_and_spacing_disjointness(self) -> None:
        seeds = {
            derive_seed(panel, split, idx, "master")
            for panel in ("A1", "A2_B1", "B_ABST", "B2")
            for split in ("fit", "calib", "blind")
            for idx in range(16)
        }
        self.assertEqual(len(seeds), 4 * 3 * 16)

        d3_fit = {d for r in build_a2_b1_panel("fit", 32) for d in r.manifest.pairwise_distances}
        d3_blind = {d for r in build_a2_b1_panel("blind", 32) for d in r.manifest.pairwise_distances}
        self.assertTrue(d3_fit.isdisjoint(d3_blind))

        d4_fit = {d for r in build_b2_panel("fit", 32) for d in r.manifest.pairwise_distances}
        d4_blind = {d for r in build_b2_panel("blind", 32) for d in r.manifest.pairwise_distances}
        self.assertTrue(d4_fit.isdisjoint(d4_blind))

    def test_a1_subfamily_oracle_separation_and_true_power_68_byte_exact(self) -> None:
        a1 = build_a1_panel("blind", 64)
        oracles = eval_a1_oracles(a1)
        self.assertEqual(oracles["full_oracle_strict"], 64)
        self.assertEqual(oracles["by_subfamily"]["tied_pilot"]["single_sample_ok"], 32)
        # Distributed 288/224 split must break single-sample shortcut (< 24/32 strict, expected ~18/32 = 56.25%)
        self.assertLess(oracles["by_subfamily"]["distributed_agg"]["single_sample_ok"], 24)

        fe_pow = Stage17RawFrontend(hidden_size=320, beta_H=0.02, control_mode="power_68")
        fe_null = Stage17RawFrontend(hidden_size=320, beta_H=0.02, control_mode="null_68")
        for r in a1[:16]:
            self.assertTrue(r.power_exact_equal)
            self.assertTrue(exact_pointwise_power_equal(r.page_pos, r.page_neg))
            ep = fe_pow(r.page_pos)
            en = fe_pow(r.page_neg)
            # TRUE POWER_68 must be NON-ZERO on active blocks yet BYTE-IDENTICAL across twins!
            self.assertGreater(float(ep[:, :64, :].abs().max().item()), 0.0)
            self.assertEqual(ep.numpy().tobytes(), en.numpy().tobytes())
            # NULL_68 zeroes all raw blocks and is byte-identical across twins
            np_e = fe_null(r.page_pos)
            nn_e = fe_null(r.page_neg)
            self.assertEqual(float(np_e[:, :64, :].abs().max().item()), 0.0)
            self.assertEqual(np_e.numpy().tobytes(), nn_e.numpy().tobytes())


class TestStage17RouteBOperator(unittest.TestCase):
    def test_b0_blind_detector_rule_program_and_row_local_bridge(self) -> None:
        b1 = build_a2_b1_panel("blind", 16)
        b_abst = build_b_abst_panel("blind", 16)
        b2 = build_b2_panel("blind", 16)
        audit = evaluate_b0_cpu_precheck(b1, b_abst, b2)
        self.assertTrue(audit["all_b0_prechecks_passed"])

        # Verify B-Struct renders no leaked ground-truth answer tags
        st = extract_prompt_blind_operator_state(b2[0].page_clean, mode="full")
        table = render_b_struct_table(st)
        self.assertIn("SYMBOLIC_OPERATOR_INTERFACE", table)
        self.assertNotIn("CLEAN", table)
        self.assertNotIn("NON_ORTHO", table)

        # Verify SharedRowLocalBridge307 exact parameter count and row-local non-mixing invariance
        bridge = SharedRowLocalBridge307()
        self.assertEqual(bridge.param_count(), B_CONT_BRIDGE_PARAMS)
        self.assertEqual(B_CONT_BRIDGE_PARAMS, 4912)
        with torch.no_grad():
            bridge.W_up.normal_(std=0.1)
        rows = encode_operator_state_to_307d_rows(st)
        rows_pert = rows.clone()
        rows_pert[9] += 0.5  # Perturb ONLY last pair row
        fe = BContOperatorFrontend(hidden_size=320, beta_H=0.02)
        e0 = fe.lift_rows(rows, bridge=bridge)
        e1 = fe.lift_rows(rows_pert, bridge=bridge)
        # Rows 0..8 must remain byte-identical!
        self.assertEqual(e0[:, :9, :].detach().numpy().tobytes(), e1[:, :9, :].detach().numpy().tobytes())


class TestStage17RouteALoRAAndCacheIsolation(unittest.TestCase):
    def test_interleaved_q_gate_isolation_mask(self) -> None:
        # Simulate Qwen3_5Attention q_proj: 4 heads, head_dim=8 -> out_features=64 interleaved [Q(8), gate(8)] x 4
        head_dim = 8
        num_heads = 4
        lin = nn.Linear(32, num_heads * head_dim * 2, bias=False)
        mask = build_interleaved_q_only_mask(lin.out_features, head_dim)
        wrapped = WhitelistPrefixLatchedLoRALinear(lin, rank=4, alpha=4.0, output_channel_mask=mask)
        with torch.no_grad():
            wrapped.lora_B.normal_(std=0.5)
        x = torch.randn(2, 5, 32)
        g_on = ModalityGateState(mode="ungated", gate_mask=None, clean_bypass=False)
        with modality_gate_context(g_on):
            y_lora = wrapped(x)
        y_base = lin(x)
        diff = (y_lora - y_base).view(2, 5, num_heads, head_dim * 2)
        q_diff = diff[..., :head_dim].abs().max().item()
        gate_diff = diff[..., head_dim:].abs().max().item()
        self.assertGreater(q_diff, 1e-3)
        self.assertEqual(gate_diff, 0.0)

    def test_bonferroni_24slot_thresholds_and_mcnemar_rule(self) -> None:
        self.assertAlmostEqual(BONFERRONI_ALPHA, 0.05 / 24.0, places=12)
        k_pass, k_fail = compute_bonferroni_thresholds(64, p0=0.80, alpha=BONFERRONI_ALPHA)
        self.assertEqual((k_pass, k_fail), (60, 40))

        self.assertEqual(evaluate_absolute_endpoint("X", [True] * 60 + [False] * 4)["verdict"], "PASS")
        self.assertEqual(evaluate_absolute_endpoint("X", [True] * 59 + [False] * 5)["verdict"], "UNRESOLVED")
        self.assertEqual(evaluate_absolute_endpoint("X", [True] * 40 + [False] * 24)["verdict"], "FAIL")
        self.assertEqual(evaluate_absolute_endpoint("X", None)["p_upper"], 1.0)
        self.assertEqual(evaluate_absolute_endpoint("X", None)["verdict"], "NOT_RUN")

        # 10:0 passes Bonferroni McNemar; 9:0 does NOT
        a10 = [False] * 10 + [True] * 54
        b10 = [True] * 64
        m10 = exact_mcnemar_paired("m10", a10, b10)
        self.assertTrue(m10["bonferroni_significant_and_material"])
        self.assertEqual(m10["superior_arm"], "B")

        a9 = [False] * 9 + [True] * 55
        m9 = exact_mcnemar_paired("m9", a9, b10)
        self.assertFalse(m9["bonferroni_significant_and_material"])
        self.assertIsNone(m9["superior_arm"])

    def test_cpu_precheck_and_mock_route_ab_campaigns(self) -> None:
        pre = run_cpu_precheck(n_blind=16)
        self.assertTrue(pre["all_cpu_prechecks_passed"])

        # Fast mock end-to-end Route B & Route A runs
        rb = run_route_b_campaign(n_fit=4, n_calib=2, n_blind=2, bridge_epochs=1, device="cpu", dtype_str="float32", mock=True)
        self.assertTrue(rb["host_lock"]["weights_byte_unchanged"])
        self.assertTrue(rb["pure_text_bitwise_bypass"]["passed"])
        self.assertGreater(rb["arms"]["b_cont_bridge_training"]["first_step_grad_norm"], 0.0)
        self.assertGreater(rb["arms"]["b_cont_bridge_training"]["param_l2_delta_total"], 0.0)

        ra = run_route_a_campaign(n_fit=4, n_calib=2, n_blind=2, epochs=1, device="cpu", dtype_str="float32", mock=True)
        self.assertTrue(ra["whitelist_audit"]["audit_passed"])
        self.assertTrue(ra["pure_text_bitwise_bypass"]["passed"])
        self.assertGreater(ra["arms"]["a1_full_attn_lora"]["training"]["step1_lora_B_grad_norm"], 0.0)
        self.assertGreater(ra["arms"]["a1_full_attn_lora"]["training"]["step2_lora_A_grad_norm"], 0.0)

        # CLI smoke
        with tempfile.TemporaryDirectory() as td:
            out_p = Path(td) / "pre.json"
            rc = stage17_main(["--mode", "cpu_precheck", "--n-blind", "16", "--out", str(out_p)])
            self.assertEqual(rc, 0)
            loaded = json.loads(out_p.read_text(encoding="utf-8"))
            self.assertTrue(loaded["all_cpu_prechecks_passed"])


if __name__ == "__main__":
    unittest.main()
