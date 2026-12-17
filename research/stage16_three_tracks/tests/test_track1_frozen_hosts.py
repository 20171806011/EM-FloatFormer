"""Fast deterministic offline CPU unit tests for Stage 16 Track 1 (3-Column Frozen Hosts)."""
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

from research.stage14_open_signal.iq_frontend import AcquisitionMetadata, PAGE_SAMPLES, TOTAL_PAGE_TOKENS  # noqa: E402
from research.stage15_track_ca.c5_blind.c5_panel import SEED_BLIND_MAIN as STAGE15_SEED_BLIND_MAIN, raw_cross_burst_im  # noqa: E402
from research.stage16_three_tracks.track1_frozen_hosts import (  # noqa: E402
    HOST_COLUMNS,
    MockCausalHost,
    MockTokenizer,
    NestedOrthogonalLift,
    SEED_NESTED_META,
    SEED_NESTED_RAW,
    SEED_NESTED_SPEC,
    SEED_TRACK1_BLIND_MAIN,
    SEED_TRACK1_ICL_CALIB,
    SEED_TRACK1_TEXT_CALIB,
    assert_no_unclosed_think_boundary,
    assert_zero_thinking_tokens,
    build_chat_segments,
    build_gate0a_items,
    build_gate0c_items,
    build_mock_host_adapter,
    build_nested_generator_matrix,
    build_nested_orthogonal_matrix,
    build_track1_panels,
    compute_binomial_thresholds,
    evaluate_track1_verdict,
    exact_one_sided_95_fail_upper,
    full_tensor_sha256,
    holm_bonferroni,
    paired_contingency_and_mcnemar,
    resolve_choice_token_ids,
    resolve_hidden_size,
    resolve_num_layers,
)
from research.stage16_three_tracks.track1_frozen_hosts.track1_runner import main as track1_main, run_column_evaluation  # noqa: E402


class _AlwaysMergingTokenizer:
    """Pathological tokenizer that always merges 'A' into preceding tokens."""

    def encode(self, text: str, *, add_special_tokens: bool = False) -> list[int]:
        del add_special_tokens
        if text.endswith("A"):
            return [1, 2, 999]
        if text.endswith("B"):
            return [1, 2, 3, 66]
        return [1, 2, 3]


class TestNestedOrthogonalLift(unittest.TestCase):
    def test_orthonormality_nesting_and_left_inverse_across_columns(self) -> None:
        g_max_raw = build_nested_generator_matrix(307, seed=SEED_NESTED_RAW)
        g_max_spec = build_nested_generator_matrix(271, seed=SEED_NESTED_SPEC)
        g_max_meta = build_nested_generator_matrix(64, seed=SEED_NESTED_META)
        self.assertEqual(tuple(g_max_raw.shape), (2560, 307))
        self.assertEqual(tuple(g_max_spec.shape), (2560, 271))
        self.assertEqual(tuple(g_max_meta.shape), (2560, 64))

        panels = build_track1_panels(n_text_calib=2, n_icl_calib=2, n_blind_main=32, snr_db=10.0)
        blind = panels["blind_main"]
        meta = AcquisitionMetadata(sample_rate_hz=8e6, valid_samples=PAGE_SAMPLES, is_calibrated=False)
        pos_pages = np.stack([r.page_pos for r in blind], axis=0)
        neg_pages = np.stack([r.page_neg for r in blind], axis=0)

        prev_q_shapes: list[tuple[int, int]] = []
        emb_pos_by_h: dict[int, torch.Tensor] = {}

        for h in (896, 2048, 2560):
            q_h = build_nested_orthogonal_matrix(h, 307, seed=SEED_NESTED_RAW)
            self.assertEqual(tuple(q_h.shape), (h, 307))
            prev_q_shapes.append(tuple(q_h.shape))
            # Verify G_H is the exact prefix slice of shared G_max
            g_slice = g_max_raw[:h, :]
            self.assertTrue(torch.equal(g_slice, build_nested_generator_matrix(307, seed=SEED_NESTED_RAW)[:h, :]))

            lift = NestedOrthogonalLift(hidden_size=h, beta_h=0.015, beta_scale_mode="native_embed_rms")
            self.assertFalse(lift.learn_beta)
            errs = lift.isometry_error()
            self.assertLess(errs["max"], 1e-5)

            embs_p = lift(pos_pages, meta, ablation_mode="full", out_dtype=torch.float32)
            embs_n = lift(neg_pages, meta, ablation_mode="full", out_dtype=torch.float32)
            self.assertEqual(tuple(embs_p.shape), (32, TOTAL_PAGE_TOKENS, h))
            emb_pos_by_h[h] = embs_p

            # Analytical left-inverse witness 32/32 directly from host-entering embeddings
            rec_p = lift.reconstruct_raw_from_embeddings(embs_p).numpy()
            rec_n = lift.reconstruct_raw_from_embeddings(embs_n).numpy()
            ok_cnt = 0
            for i, r in enumerate(blind):
                if (
                    raw_cross_burst_im(rec_p[i], r.start_a, r.start_b, r.burst_len) > 0.0
                    and raw_cross_burst_im(rec_n[i], r.start_a, r.start_b, r.burst_len) < 0.0
                ):
                    ok_cnt += 1
            self.assertEqual(ok_cnt, 32)

            # Within-column power_only exact byte equality (32 twins x 2 = 64/64)
            pow_p = lift(pos_pages, meta, ablation_mode="power_only", out_dtype=torch.float32)
            pow_n = lift(neg_pages, meta, ablation_mode="power_only", out_dtype=torch.float32)
            for i in range(32):
                self.assertEqual(pow_p[i].numpy().tobytes(), pow_n[i].numpy().tobytes())
            # Also check BF16 within-column power_only byte equality
            pow_p_bf16 = lift(pos_pages, meta, ablation_mode="power_only", out_dtype=torch.bfloat16)
            pow_n_bf16 = lift(neg_pages, meta, ablation_mode="power_only", out_dtype=torch.bfloat16)
            for i in range(32):
                self.assertEqual(
                    pow_p_bf16[i].view(torch.uint8).numpy().tobytes(),
                    pow_n_bf16[i].view(torch.uint8).numpy().tobytes(),
                )

        # Cross-width embeddings are distinct shapes (never claimed byte-equal across columns)
        self.assertEqual(prev_q_shapes, [(896, 307), (2048, 307), (2560, 307)])
        self.assertNotEqual(emb_pos_by_h[896].shape[-1], emb_pos_by_h[2048].shape[-1])
        self.assertNotEqual(emb_pos_by_h[2048].shape[-1], emb_pos_by_h[2560].shape[-1])

    def test_beta_scale_modes_both_reconstruct_cleanly(self) -> None:
        w = torch.randn((128, 896), dtype=torch.float32) * 0.015
        lift_rms = NestedOrthogonalLift.from_embed_weight(w, beta_scale_mode="native_embed_rms")
        lift_l2 = NestedOrthogonalLift.from_embed_weight(w, beta_scale_mode="native_embed_mean_l2_norm")
        self.assertAlmostEqual(lift_l2.beta_h / lift_rms.beta_h, 896.0**0.5, delta=1.5)

        panels = build_track1_panels(n_text_calib=1, n_icl_calib=1, n_blind_main=4, snr_db=10.0)
        r = panels["blind_main"][0]
        meta = AcquisitionMetadata(sample_rate_hz=8e6, valid_samples=PAGE_SAMPLES, is_calibrated=False)
        for lift in (lift_rms, lift_l2):
            ep = lift(r.page_pos, meta)
            en = lift(r.page_neg, meta)
            rp = lift.reconstruct_raw_from_embeddings(ep)[0].numpy()
            rn = lift.reconstruct_raw_from_embeddings(en)[0].numpy()
            self.assertGreater(raw_cross_burst_im(rp, r.start_a, r.start_b, r.burst_len), 0.0)
            self.assertLess(raw_cross_burst_im(rn, r.start_a, r.start_b, r.burst_len), 0.0)


class TestHostAdapterAndGuards(unittest.TestCase):
    def test_locked_column_specs_and_qwen35_loader(self) -> None:
        self.assertEqual(HOST_COLUMNS["A"].repo_id, "Qwen/Qwen2.5-0.5B-Instruct")
        self.assertEqual(HOST_COLUMNS["A"].hidden_size, 896)
        self.assertEqual(HOST_COLUMNS["B"].repo_id, "Qwen/Qwen2.5-3B-Instruct")
        self.assertEqual(HOST_COLUMNS["B"].hidden_size, 2048)
        self.assertEqual(HOST_COLUMNS["C"].repo_id, "Qwen/Qwen3.5-4B")
        self.assertEqual(HOST_COLUMNS["C"].hidden_size, 2560)
        self.assertEqual(HOST_COLUMNS["C"].arch, "Qwen3_5ForConditionalGeneration")
        self.assertEqual(HOST_COLUMNS["C"].loader_kind, "qwen3_5_conditional_generation")

    def test_qwen35_config_text_config_resolution_and_think_guards(self) -> None:
        # Column C mock nests hidden_size & num_hidden_layers inside config.text_config
        mock_c = MockCausalHost(hidden_size=320, num_layers=4, nest_text_config=True)
        self.assertFalse(hasattr(mock_c.config, "hidden_size"))
        self.assertEqual(resolve_hidden_size(mock_c), 320)
        self.assertEqual(resolve_num_layers(mock_c), 4)

        # enable_thinking=False emits pre-closed <think>\n\n</think>\n\n scaffold -> passes boundary check
        tok_c = MockTokenizer(thinking_lock=True)
        chat_ok = build_chat_segments(
            tok_c,
            [{"role": "system", "content": "Answer A or B."}, {"role": "user", "content": "hi\nAnswer:"}],
            enable_thinking=False,
        )
        self.assertIn("<think>\n\n</think>\n\n", chat_ok["rendered"])

        # Unclosed <think> at boundary must fail loudly
        with self.assertRaises(RuntimeError):
            assert_no_unclosed_think_boundary("<|im_start|>assistant\n<think>\n")

        # Raw uncleaned gen_token_ids containing <think> (id=4) must fail even though skip_special_tokens strips it
        self.assertEqual(tok_c.decode([4, 65], skip_special_tokens=True), "A")
        with self.assertRaises(RuntimeError):
            assert_zero_thinking_tokens(tok_c, [4, 65])
        ok_chk = assert_zero_thinking_tokens(tok_c, [65])
        self.assertEqual(ok_chk["thinking_tokens_leaked"], 0)

        # Leaking thinking token during decode raises RuntimeError
        bad_adapter = build_mock_host_adapter("C", leak_thinking_token=True)
        with self.assertRaises(RuntimeError):
            bad_adapter.forward_and_greedy_decode(torch.zeros((1, 4, 320)), 65, 66)

    def test_bpe_choice_token_guard(self) -> None:
        tok = MockTokenizer(thinking_lock=False, simulate_colon_merge=True)
        # Raw "Answer:" merges with "A" -> guard normalizes boundary whitespace to "Answer:\n"
        self.assertNotEqual(tok.encode("Answer:A")[:-1], tok.encode("Answer:"))
        res = resolve_choice_token_ids(tok, "Choose\nAnswer:")
        self.assertTrue(res["prefix_invariant"])
        self.assertTrue(res["boundary_normalized"])
        self.assertEqual(res["token_ids"], {"A": 65, "B": 66})

        # Pathological tokenizer that never preserves prefix must raise rather than falling back to encode("A")[0]
        with self.assertRaises(RuntimeError):
            resolve_choice_token_ids(_AlwaysMergingTokenizer(), "Answer:")

    def test_full_tensor_sha256_detects_middle_param_and_0d_buffer(self) -> None:
        m = MockCausalHost(hidden_size=320, num_layers=2)
        m.register_buffer("scalar_buf", torch.tensor(1.25, dtype=torch.float32))
        m.register_buffer("bf16_buf", torch.ones((16, 16), dtype=torch.bfloat16))
        fp0 = full_tensor_sha256(m)

        with torch.no_grad():
            m.layers[0].proj.weight[160, 160] += 1e-4
        fp1 = full_tensor_sha256(m)
        self.assertNotEqual(fp0, fp1)

        with torch.no_grad():
            m.layers[0].proj.weight[160, 160] -= 1e-4
        self.assertEqual(fp0, full_tensor_sha256(m))

        with torch.no_grad():
            m.scalar_buf.add_(1e-5)
        self.assertNotEqual(fp0, full_tensor_sha256(m))

    def test_blocked_interface_emitted_cleanly(self) -> None:
        panels = build_track1_panels(n_text_calib=2, n_icl_calib=2, n_blind_main=4, snr_db=10.0)
        bad = build_mock_host_adapter("C", break_inputs_embeds=True)
        rep = run_column_evaluation("C", panels=panels, adapter_override=bad)
        self.assertEqual(rep["status"], "BLOCKED_INTERFACE")
        self.assertIn("reject inputs_embeds", rep["blocked_reason"])

    def test_shared_parent_cache_contract_fp32(self) -> None:
        adapter = build_mock_host_adapter("C", hidden_size=320, num_layers=4)
        parent = torch.randn((1, 8, 320), dtype=torch.float32) * 0.02
        qa = torch.randn((1, 5, 320), dtype=torch.float32) * 0.02
        qb = torch.randn((1, 5, 320), dtype=torch.float32) * 0.02
        res = adapter.verify_shared_parent_cache_contract(parent, qa, qb, 65, 66)
        self.assertTrue(res["permutation_invariant"])
        self.assertLessEqual(res["max_abs_logit_diff"], 1e-5)
        self.assertTrue(res["parity_passed"])
        self.assertGreater(res["parent_cache_bytes"]["deltanet_conv_bytes"], 0)
        self.assertGreater(res["parent_cache_bytes"]["deltanet_recurrent_bytes"], 0)
        self.assertGreater(res["parent_cache_bytes"]["kv_cache_bytes"], 0)


class TestPairedStatsAndGates(unittest.TestCase):
    def test_binomial_thresholds_and_fail_upper(self) -> None:
        self.assertEqual(compute_binomial_thresholds(32, 0.80), (30, 21))
        self.assertEqual(compute_binomial_thresholds(64, 0.80), (57, 45))
        self.assertEqual(compute_binomial_thresholds(4, 0.80), (5, 1))
        self.assertEqual(compute_binomial_thresholds(1, 0.80), (2, -1))
        self.assertAlmostEqual(exact_one_sided_95_fail_upper(32, 32), 0.08939, places=4)

    def test_mcnemar_edge_cases(self) -> None:
        # n10 == n01 == 0
        c0 = paired_contingency_and_mcnemar([True] * 10 + [False] * 6, [True] * 10 + [False] * 6)
        self.assertEqual(c0["contingency_2x2"], [10, 0, 0, 6])
        self.assertEqual(c0["mcnemar_p_two_sided"], 1.0)
        self.assertEqual(c0["net_win_b_minus_a"], 0)

        # n10 == n01 == 2
        a = [True] * 10 + [True, True, False, False]
        b = [True] * 10 + [False, False, True, True]
        c_eq = paired_contingency_and_mcnemar(a, b)
        self.assertEqual(c_eq["contingency_2x2"], [10, 2, 2, 0])
        self.assertAlmostEqual(c_eq["mcnemar_p_two_sided"], 1.0, places=12)

        # Asymmetric: n10=0, n01=8 -> 2 * (0.5^8) = 1/128
        a_asym = [False] * 8 + [True] * 24
        b_asym = [True] * 8 + [True] * 24
        c_asym = paired_contingency_and_mcnemar(a_asym, b_asym, target_net_win=4)
        self.assertEqual(c_asym["contingency_2x2"], [24, 0, 8, 0])
        self.assertAlmostEqual(c_asym["mcnemar_p_two_sided"], 1.0 / 128.0, places=12)
        self.assertEqual(c_asym["net_win_b_minus_a"], 8)
        self.assertTrue(c_asym["meets_target_net_win"])

    def test_holm_bonferroni(self) -> None:
        adj = holm_bonferroni({"c1": 0.01, "c2": 0.04, "c3": 0.03})
        self.assertAlmostEqual(adj["c1"], 0.03, places=12)
        self.assertAlmostEqual(adj["c3"], 0.06, places=12)
        self.assertAlmostEqual(adj["c2"], 0.06, places=12)

    def test_admission_verdict_text_contrast_only_when_a_fails_0b(self) -> None:
        reports = {
            "A": {
                "n_roots": 32,
                "gate0a_strict": 32,
                "gate0b_strict": 0,
                "raw_witness_ok": 32,
                "proj_witness_ok": 32,
                "power_clean": True,
                "primary_strict": 0,
                "primary_root_passes": [False] * 32,
                "host_status": "OK",
            },
            "B": {
                "n_roots": 32,
                "gate0a_strict": 32,
                "gate0b_strict": 32,
                "raw_witness_ok": 32,
                "proj_witness_ok": 32,
                "power_clean": True,
                "primary_strict": 10,
                "primary_root_passes": [True] * 10 + [False] * 22,
                "host_status": "OK",
            },
        }
        verdict = evaluate_track1_verdict(reports)
        self.assertEqual(verdict["verdict"], "TEXT_OR_DIAGNOSTIC_CONTRAST_ONLY")

    def test_seed_disjointness_and_gate0_segregation(self) -> None:
        self.assertNotEqual(SEED_TRACK1_BLIND_MAIN, STAGE15_SEED_BLIND_MAIN)
        self.assertEqual(len({SEED_TRACK1_TEXT_CALIB, SEED_TRACK1_ICL_CALIB, SEED_TRACK1_BLIND_MAIN}), 3)
        panels = build_track1_panels(n_text_calib=4, n_icl_calib=4, n_blind_main=32, snr_db=10.0)
        items_0a = build_gate0a_items(panels["blind_main"])
        items_0c = build_gate0c_items(panels["blind_main"])
        self.assertEqual(len(items_0a), 128)
        self.assertEqual(len({it["prompt"] for it in items_0a}), 128)
        self.assertEqual(len(items_0c), 128)
        self.assertEqual(len({it["prompt"] for it in items_0c}), 128)


class TestMockRunnerSmoke(unittest.TestCase):
    def test_mock_three_column_runner_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "track1_smoke.json"
            rc = track1_main(
                [
                    "--columns",
                    "A",
                    "B",
                    "C",
                    "--n-roots",
                    "2",
                    "--snr-db",
                    "10.0",
                    "--include-icl",
                    "--include-beta-sensitivity",
                    "--prefill-mode",
                    "shared_parent_cache",
                    "--mock",
                    "--out",
                    str(out_path),
                ]
            )
            self.assertEqual(rc, 0)
            payload = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(payload["suite"], "stage16_track1_frozen_hosts")
            self.assertEqual(list(payload["columns"].keys()), ["A", "B", "C"])
            for col in ("A", "B", "C"):
                c_rep = payload["columns"][col]
                self.assertEqual(c_rep["status"], "OK")
                self.assertTrue(c_rep["host_lock"]["weights_byte_unchanged"])
                self.assertEqual(c_rep["gate1_raw_and_byte_exact_power"]["power_only_frontend_bytes_exact_equal"], [2, 2])
                self.assertEqual(c_rep["gate1_raw_and_byte_exact_power"]["power_only_full_host_input_bytes_exact_equal"], [4, 4])
                self.assertEqual(c_rep["gate2_projection_witness_and_layer_survival"]["projected_embedding_analytical_inverse_witness"], [2, 2])
                self.assertFalse(c_rep["gate0d_external_readout_bridge"]["is_native_iq_score"])
                self.assertFalse(c_rep["gate0d_external_readout_bridge"]["is_strict_upper_bound"])
                self.assertIsNotNone(c_rep["gate3_frozen_blind"]["separate_2shot_continuous_icl"])
                self.assertIsNotNone(c_rep["beta_sensitivity_diagnostic"])
                self.assertTrue(c_rep["host_lock"]["shared_parent_cache_parity"]["parity_passed"])
                self.assertEqual(c_rep["gate3_frozen_blind"]["primary_zero_shot_full_iq"]["thinking_tokens_leaked_total"], 0)


if __name__ == "__main__":
    unittest.main()
