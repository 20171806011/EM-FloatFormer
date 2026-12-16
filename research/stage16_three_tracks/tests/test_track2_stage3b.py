"""Offline CPU unit tests for Track 2: Stage 3B Strict Raw-Only Alignment Bridge."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

import numpy as np
import torch

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.iq_frontend import NUM_META_TOKENS, NUM_RAW_TOKENS, PAGE_SAMPLES, RAW_TOKEN_IN_DIM  # noqa: E402
from research.stage16_three_tracks.track2_stage3b_bridge.phase_ring_panel import (  # noqa: E402
    BLIND_PHRASING_TEMPLATES,
    BURST_BLOCKS,
    BURST_LEN,
    MIN_GUARD_SAMPLES,
    TRAIN_PHRASING_TEMPLATES,
    build_abstention_pi_queries,
    build_phase_ring_panels,
    build_phase_ring_root,
    build_root_queries,
    raw_cross_burst_im,
)
from research.stage16_three_tracks.track2_stage3b_bridge.raw_only_frontend import (  # noqa: E402
    RAW_ONLY_TOTAL_TOKENS,
    StrictRawOnlyFrontend,
    audit_non_support_invariance,
    canon_zero_f32,
    stft_support_union_report,
)
from research.stage16_three_tracks.track2_stage3b_bridge.residual_bridge_307 import (  # noqa: E402
    BRIDGE_PARAM_COUNT,
    SOFT_TOKEN_PARAM_COUNT,
    SharedRank32ResidualBridge307,
    StaticSoftTokens307,
    capture_pure_text_snapshots,
    verify_text_bypass_bitwise_exact,
)
from research.stage16_three_tracks.track2_stage3b_bridge.stage3b_trainer_eval import (  # noqa: E402
    MockCausalLM,
    MockTokenizer,
    _param_fingerprint,
    compute_binomial_thresholds,
    main as stage3b_main,
    run_stage3b_for_column,
    summarize_strict_root_records,
)


class TestStrictRawOnlyFrontend(unittest.TestCase):
    def test_68_token_layout_constant_meta_and_nested_isometry(self) -> None:
        fe_small = StrictRawOnlyFrontend(hidden_size=320, beta_H=0.02, ablation_mode="raw_only")
        fe_large = StrictRawOnlyFrontend(hidden_size=896, beta_H=0.02, ablation_mode="raw_only")
        self.assertLess(fe_small.isometry_errors()["max"], 1e-5)
        self.assertLess(fe_large.isometry_errors()["max"], 1e-5)

        rng = np.random.default_rng(1234)
        iq_a = (rng.standard_normal(PAGE_SAMPLES) + 1j * rng.standard_normal(PAGE_SAMPLES)).astype(np.complex64)
        iq_b = np.zeros(PAGE_SAMPLES, dtype=np.complex64)

        raw_a, meta_a = fe_small.encode_features(iq_a)
        raw_b, meta_b = fe_small.encode_features(iq_b)
        self.assertEqual(tuple(raw_a.shape), (1, NUM_RAW_TOKENS, RAW_TOKEN_IN_DIM))
        self.assertEqual(tuple(meta_a.shape), (1, NUM_META_TOKENS, 64))
        self.assertEqual(meta_a.numpy().tobytes(), meta_b.numpy().tobytes())

        emb_a = fe_small(iq_a)
        self.assertEqual(tuple(emb_a.shape), (1, RAW_ONLY_TOTAL_TOKENS, 320))

        rec = fe_small.reconstruct_raw_from_embeddings(emb_a)[0].numpy()
        err = np.max(np.abs(rec - iq_a))
        self.assertLess(float(err), 1e-3)

    def test_power_only_byte_identical_twins(self) -> None:
        root = build_phase_ring_root(split="blind", root_index=0, seed=1673000, snr_db=10.0)
        fe_pow = StrictRawOnlyFrontend(hidden_size=320, beta_H=0.02, ablation_mode="power_only")
        emb_pos = fe_pow(root.page_pos)
        emb_neg = fe_pow(root.page_neg)
        self.assertEqual(float((emb_pos - emb_neg).abs().max().item()), 0.0)
        self.assertEqual(emb_pos.numpy().tobytes(), emb_neg.numpy().tobytes())
        self.assertEqual(float(emb_pos[:, :NUM_RAW_TOKENS, :].abs().max().item()), 0.0)

    def test_non_support_perturbation_invariance(self) -> None:
        root = build_phase_ring_root(split="blind", root_index=1, seed=1673001, snr_db=10.0)
        unq_slot = root.slots_by_role[root.unqueried_role]
        unq_blocks = list(range(unq_slot.block_start, unq_slot.block_start + BURST_BLOCKS))

        fe = StrictRawOnlyFrontend(hidden_size=320, beta_H=0.02, ablation_mode="raw_only")
        audit_no_bridge = audit_non_support_invariance(
            fe,
            root.page_pos,
            root.page_pos_unq_mut,
            perturbed_blocks=unq_blocks,
            bridge=None,
        )
        self.assertTrue(audit_no_bridge["passed"])
        self.assertEqual(audit_no_bridge["raw_307d_max_abs_diff"], 0.0)
        self.assertTrue(audit_no_bridge["raw_307d_bytes_identical"])
        self.assertEqual(audit_no_bridge["lifted_raw_max_abs_diff"], 0.0)
        self.assertTrue(audit_no_bridge["lifted_raw_bytes_identical"])
        self.assertTrue(audit_no_bridge["lifted_meta_bytes_identical"])

        # Even with non-zero random bridge weights, non-support tokens remain byte-identical
        rand_bridge = SharedRank32ResidualBridge307(seed=16499, zero_init_up=False)
        audit_with_bridge = audit_non_support_invariance(
            fe,
            root.page_pos,
            root.page_pos_unq_mut,
            perturbed_blocks=unq_blocks,
            bridge=rand_bridge,
        )
        self.assertTrue(audit_with_bridge["passed"])
        self.assertEqual(audit_with_bridge["lifted_raw_max_abs_diff"], 0.0)
        self.assertTrue(audit_with_bridge["lifted_raw_bytes_identical"])

        # Single-sample perturbation outside block b leaves all other 63 blocks & 4 meta byte-identical
        iq_pert = root.page_pos.copy()
        target_blk = 0 if 0 not in unq_blocks else 5
        iq_pert[target_blk * 128 + 17] += np.complex64(0.5 - 0.25j)
        audit_single = audit_non_support_invariance(
            fe,
            root.page_pos,
            iq_pert,
            perturbed_blocks=[target_blk],
            bridge=rand_bridge,
        )
        self.assertTrue(audit_single["passed"])
        self.assertEqual(audit_single["non_support_raw_blocks_checked"], NUM_RAW_TOKENS - 1)

    def test_stft_support_union_report_non_blocking(self) -> None:
        rep = stft_support_union_report()
        self.assertEqual(len(rep["stft_scales_support_union"]), 3)
        self.assertGreaterEqual(len(rep["global_leakage_sources"]), 2)


class TestPhaseRingPanel(unittest.TestCase):
    def test_3_burst_ring_invariants_and_pi_segregation(self) -> None:
        panels = build_phase_ring_panels(n_fit=384, n_calib=128, n_blind=64, n_diag_fixed=8, snr_db=10.0)
        self.assertEqual(len(panels["fit"]), 384)
        self.assertEqual(len(panels["calib"]), 128)
        self.assertEqual(len(panels["blind"]), 64)
        self.assertEqual(len(panels["diag_fixed"]), 8)

        train_spacings = {d for r in (panels["fit"] + panels["calib"]) for d in r.block_spacings_all_pairs}
        blind_spacings = {d for r in panels["blind"] for d in r.block_spacings_all_pairs}
        self.assertTrue(train_spacings.isdisjoint(blind_spacings))

        for r in panels["blind"]:
            self.assertTrue(r.pointwise_power_exact_equal)
            self.assertTrue(r.unq_mut_power_exact_equal)
            self.assertGreater(r.raw_im_primary_pos, 0.0)
            self.assertLess(r.raw_im_primary_neg, 0.0)
            slots = sorted(r.slots_by_role.values(), key=lambda s: s.block_start)
            self.assertGreaterEqual(slots[1].sample_start - (slots[0].sample_start + BURST_LEN), MIN_GUARD_SAMPLES)
            self.assertGreaterEqual(slots[2].sample_start - (slots[1].sample_start + BURST_LEN), MIN_GUARD_SAMPLES)

        # Verify query reversal and twin sign inversion
        blind_q = build_root_queries(panels["blind"][:4], mode="strict_10")
        self.assertEqual(len(blind_q), 40)
        self.assertTrue(all(q.is_binary_identifiable for q in blind_q))
        self.assertTrue(all(q.u_role != "b_pi" or q.v_role != "b_0" for q in blind_q))
        self.assertTrue(all(q.u_role != "b_0" or q.v_role != "b_pi" for q in blind_q))

        # Check disjoint phrasing templates between fit and blind
        fit_q = build_root_queries(panels["fit"][:8], mode="balanced_single")
        for fq in fit_q:
            self.assertTrue(any(tpl.split("\n")[0].split("{")[0] in fq.user_suffix for tpl in TRAIN_PHRASING_TEMPLATES))
        for bq in blind_q:
            self.assertTrue(any(tpl.split("\n")[0].split("{")[0] in bq.user_suffix for tpl in BLIND_PHRASING_TEMPLATES))

        # Check (u, v) reversal flips truth_sign and raw_im sign
        r0_base = [q for q in blind_q if q.root_id == panels["blind"][0].root_id and q.query_kind == "base" and q.presentation == "order_AB"]
        pos_uv = [q for q in r0_base if q.sign == "pos" and q.direction == "u_to_v"][0]
        pos_vu = [q for q in r0_base if q.sign == "pos" and q.direction == "v_to_u"][0]
        self.assertNotEqual(pos_uv.truth_sign, pos_vu.truth_sign)
        self.assertGreater(pos_uv.raw_im, 0.0)
        self.assertLess(pos_vu.raw_im, 0.0)

        # Check pi-diff segregation
        abstain_q = build_abstention_pi_queries(panels["blind"][:4])
        self.assertEqual(len(abstain_q), 8)
        self.assertTrue(all(not q.is_binary_identifiable for q in abstain_q))
        self.assertTrue(all(q.truth_letter == "ABSTAIN" for q in abstain_q))


class TestResidualBridgeAndBypass(unittest.TestCase):
    def test_bridge_param_count_step0_identity_and_fp32_guard(self) -> None:
        bridge = SharedRank32ResidualBridge307()
        self.assertEqual(bridge.param_count(), BRIDGE_PARAM_COUNT)
        self.assertEqual(BRIDGE_PARAM_COUNT, 19648)

        # Stay FP32 even if cast to bfloat16
        bridge_bf = bridge.to(dtype=torch.bfloat16)
        self.assertEqual(bridge_bf.W_down.dtype, torch.float32)
        self.assertEqual(bridge_bf.W_up.dtype, torch.float32)

        x = torch.randn((2, 64, RAW_TOKEN_IN_DIM), dtype=torch.float32)
        y0 = bridge(x)
        self.assertEqual(float((y0 - x).abs().max().item()), 0.0)

        soft = StaticSoftTokens307()
        self.assertEqual(soft.param_count(), SOFT_TOKEN_PARAM_COUNT)
        self.assertEqual(SOFT_TOKEN_PARAM_COUNT, 2456)
        self.assertLessEqual(soft.param_count(), BRIDGE_PARAM_COUNT)

    def test_text_bypass_bitwise_exact_on_mock(self) -> None:
        model = MockCausalLM(hidden_size=320, num_layers=2)
        tok = MockTokenizer()
        prompts = ["Answer A or B.", "Pure text query check."]
        ref = capture_pure_text_snapshots(model, tok, prompts, device="cpu")
        res = verify_text_bypass_bitwise_exact(model, tok, prompts, device="cpu", reference_snapshots=ref)
        self.assertTrue(res["passed"])
        self.assertEqual(res["max_abs_diff"], 0.0)
        self.assertTrue(res["logits_bytes_identical"])
        self.assertTrue(res["cache_bytes_identical"])


class TestStage3BTrainerAndControls(unittest.TestCase):
    def test_binomial_thresholds_and_power_only_zero_guarantee(self) -> None:
        self.assertEqual(compute_binomial_thresholds(64, 0.80), (57, 45))
        self.assertEqual(compute_binomial_thresholds(32, 0.80), (30, 21))

        # Mathematical guarantee: identical outputs on pos/neg twins yield 0 strict roots
        fake_records = []
        for idx in range(64):
            rid = f"blind_r{idx:03d}"
            # Even if model always predicts 'A' for both pos and neg twins, pos != neg truth!
            for sign, truth in (("pos", "A"), ("neg", "B")):
                fake_records.append(
                    {
                        "root_id": rid,
                        "legal": True,
                        "parsed": "A",
                        "forced_pred": "A",
                        "truth_letter": truth,
                        "thinking_tokens_leaked": 0,
                    }
                )
        summary = summarize_strict_root_records(fake_records)
        self.assertEqual(summary["strict_free_roots"], 0)
        self.assertEqual(summary["binom_verdict"], "FAIL")

    def test_fingerprint_detects_middle_change(self) -> None:
        model = MockCausalLM(hidden_size=320, num_layers=2)
        fp1 = _param_fingerprint(model)
        with torch.no_grad():
            model.embed_tokens.weight[100, 160] += 1e-5
        fp2 = _param_fingerprint(model)
        self.assertNotEqual(fp1, fp2)

    def test_mock_end_to_end_pipeline_and_cli(self) -> None:
        res = run_stage3b_for_column(
            "mock",
            fit_roots_n=8,
            calib_roots_n=4,
            blind_roots_n=4,
            diag_fixed_n=2,
            abstain_n=2,
            epochs=1,
            batch_size=4,
            arm="both",
            device="cpu",
            dtype_str="float32",
            mock=True,
        )
        self.assertTrue(res["host_lock"]["weights_byte_unchanged"])
        self.assertTrue(res["frontend_lock"]["non_support_audit_no_bridge"]["passed"])
        self.assertTrue(res["frontend_lock"]["non_support_audit_with_bridge"]["passed"])
        self.assertEqual(res["controls"]["isolated_nonlocal_oracle"]["strict_roots"], 4)
        self.assertEqual(res["controls"]["power_only_trained"]["blind_eval"]["strict_free_roots"], 0)
        self.assertEqual(res["controls"]["power_only_trained"]["power_only_input_bytes_exact"], [4, 4])
        self.assertTrue(res["controls"]["pure_text_bypass"]["passed"])
        self.assertEqual(res["controls"]["pure_text_bypass"]["max_abs_diff"], 0.0)
        self.assertTrue(res["abstention_pi_diff_split"]["segregated_from_binary_eval"])
        self.assertTrue(res["abstention_pi_diff_split"]["all_non_identifiable_tagged"])

        for arm_name in ("bridge", "soft_tokens"):
            arm_data = res["arms"][arm_name]
            tr = arm_data["training"]
            self.assertGreater(tr["optimizer_steps"], 0)
            self.assertEqual(tr["nonzero_grad_steps"], tr["optimizer_steps"])
            self.assertGreater(tr["first_step_grad_norm"], 0.0)
            self.assertGreater(tr["param_l2_delta_total"], 0.0)
            for pname, delta in tr["param_l2_deltas"].items():
                self.assertGreater(delta, 0.0, f"Parameter {pname} did not move during training")
            self.assertIn("true_causal_swaps", arm_data)
            swaps = arm_data["true_causal_swaps"]
            self.assertIn("unqueried_invariance_rate", swaps["unqueried_3rd_burst_invariance"])
            self.assertIn("dummy_masked_strict_roots", swaps["length_matched_dummy_masking"])
            self.assertIn("source_swap_flip_rate", swaps["source_state_swap"])
            self.assertEqual(swaps["length_matched_dummy_masking"]["dummy_masked_strict_roots"], 0)

    def test_canon_zero_preserves_unit_autograd_at_zero(self) -> None:
        z = torch.tensor([-0.0, 0.0, 1.5, -2.5], dtype=torch.float32, requires_grad=True)
        y = canon_zero_f32(z)
        # -0.0 must canonicalize to +0.0
        self.assertFalse(bool(torch.signbit(y.detach()[0]).item()))
        self.assertFalse(bool(torch.signbit(y.detach()[1]).item()))
        self.assertTrue(bool(torch.signbit(y.detach()[3]).item()))
        # Gradient must be strictly 1.0 everywhere, including exact 0.0 (critical for zero-init soft tokens)
        y.sum().backward()
        assert z.grad is not None
        self.assertEqual(z.grad.tolist(), [1.0, 1.0, 1.0, 1.0])

        with tempfile.TemporaryDirectory() as tmpdir:
            out_json = Path(tmpdir) / "smoke_out.json"
            rc = stage3b_main(
                [
                    "--columns",
                    "mock",
                    "--fit-roots",
                    "4",
                    "--calib-roots",
                    "2",
                    "--blind-roots",
                    "2",
                    "--diag-fixed-roots",
                    "2",
                    "--abstain-roots",
                    "2",
                    "--epochs",
                    "1",
                    "--batch-size",
                    "4",
                    "--arm",
                    "bridge",
                    "--mock",
                    "--out",
                    str(out_json),
                ]
            )
            self.assertEqual(rc, 0)
            self.assertTrue(out_json.is_file())
            parsed = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(parsed["columns"]["mock"]["budget"]["bridge_param_count"], 19648)


if __name__ == "__main__":
    unittest.main()
