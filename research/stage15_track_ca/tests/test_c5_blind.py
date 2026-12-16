"""Fast deterministic unit tests for C5 byte-exact panel, frontend collision, and binomial gates."""
from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

import numpy as np
import torch
from torch import nn

REPO_ROOT = Path(__file__).resolve().parents[3]
PKG_ROOT = Path(__file__).resolve().parents[1]
for p in (str(REPO_ROOT), str(PKG_ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

from research.stage14_open_signal.iq_frontend import AcquisitionMetadata, ReversibleIQFrontend  # noqa: E402
from c5_blind.c5_host_runner import (  # noqa: E402
    _param_fingerprint,
    build_gate0a_prompts,
    canon_zero_f32,
    compute_binomial_thresholds,
    evaluate_contract_decision,
    exact_binom_lower_tail,
    exact_binom_upper_tail,
    exact_one_sided_95_fail_upper,
)
from c5_blind.c5_panel import (  # noqa: E402
    PAGE_SAMPLES,
    build_all_panels,
    exact_pointwise_power_equal,
    make_global_phase_rotated_copy,
    raw_cross_burst_im,
)


class TestC5BlindContract(unittest.TestCase):
    def test_panels_disjoint_and_pointwise_power_exact(self) -> None:
        panels = build_all_panels(n_clean_dev=2, n_icl_calib=2, n_blind_main=8, snr_db=10.0)
        for split_name, roots in panels.items():
            for r in roots:
                self.assertTrue(r.pointwise_power_exact_equal, f"{split_name}/{r.root_id}")
                self.assertTrue(exact_pointwise_power_equal(r.page_pos, r.page_neg))
                self.assertGreater(r.raw_im_pos, 0.0)
                self.assertLess(r.raw_im_neg, 0.0)
                rot_p = make_global_phase_rotated_copy(r.page_pos, 1.234)
                rot_n = make_global_phase_rotated_copy(r.page_neg, 1.234)
                self.assertGreater(raw_cross_burst_im(rot_p, r.start_a, r.start_b, r.burst_len), 0.0)
                self.assertLess(raw_cross_burst_im(rot_n, r.start_a, r.start_b, r.burst_len), 0.0)

    def test_power_only_frontend_byte_identical_and_full_inverse_exact(self) -> None:
        panels = build_all_panels(n_clean_dev=1, n_icl_calib=1, n_blind_main=3, snr_db=10.0)
        roots = panels["blind_main"]
        fe_full = ReversibleIQFrontend(hidden_size=896, beta_init=0.5, learn_beta=False, ablation_mode="full", seed=14001).eval()
        fe_pow = ReversibleIQFrontend(hidden_size=896, beta_init=0.5, learn_beta=False, ablation_mode="power_only", seed=14001).eval()
        meta = AcquisitionMetadata(sample_rate_hz=8e6, valid_samples=PAGE_SAMPLES, is_calibrated=False)

        pos_batch = np.stack([r.page_pos for r in roots], axis=0)
        neg_batch = np.stack([r.page_neg for r in roots], axis=0)
        with torch.no_grad():
            ep_p = canon_zero_f32(fe_pow(pos_batch, meta))
            ep_n = canon_zero_f32(fe_pow(neg_batch, meta))
            self.assertEqual(ep_p.numpy().tobytes(), ep_n.numpy().tobytes())

            ef_p = canon_zero_f32(fe_full(pos_batch, meta))
            ef_n = canon_zero_f32(fe_full(neg_batch, meta))
            self.assertNotEqual(ef_p.numpy().tobytes(), ef_n.numpy().tobytes())
            rec_p = fe_full.reconstruct_raw_from_embeddings(ef_p).numpy()
            rec_n = fe_full.reconstruct_raw_from_embeddings(ef_n).numpy()
            for i, r in enumerate(roots):
                self.assertGreater(raw_cross_burst_im(rec_p[i], r.start_a, r.start_b, r.burst_len), 0.0)
                self.assertLess(raw_cross_burst_im(rec_n[i], r.start_a, r.start_b, r.burst_len), 0.0)

    def test_exact_binomial_gates_match_dot_contract(self) -> None:
        self.assertAlmostEqual(exact_binom_upper_tail(30, 32, 0.80), 0.03169, places=4)
        self.assertAlmostEqual(exact_binom_lower_tail(21, 32, 0.80), 0.04109, places=4)
        self.assertAlmostEqual(exact_one_sided_95_fail_upper(32, 32), 0.08939, places=4)
        self.assertEqual(compute_binomial_thresholds(32, 0.80), (30, 21))
        self.assertEqual(compute_binomial_thresholds(64, 0.80), (57, 45))
        self.assertEqual(compute_binomial_thresholds(8, 0.80), (9, 3))
        self.assertEqual(compute_binomial_thresholds(1, 0.80), (2, -1))
        with self.assertRaises(ValueError):
            compute_binomial_thresholds(0, 0.80)
        with self.assertRaises(ValueError):
            compute_binomial_thresholds(True, 0.80)

    def test_param_fingerprint_full_tensor_middle_bit_and_0d_buffer(self) -> None:
        class TinyModule(nn.Module):
            def __init__(self) -> None:
                super().__init__()
                self.w_f32 = nn.Parameter(torch.linspace(-1.0, 1.0, 512, dtype=torch.float32))
                self.w_bf16 = nn.Parameter(torch.linspace(-1.0, 1.0, 512, dtype=torch.bfloat16))
                self.register_buffer("scalar_buf", torch.tensor(1.25, dtype=torch.float32))
                self.register_buffer("scalar_bf16", torch.tensor(-0.5, dtype=torch.bfloat16))

        m = TinyModule()
        fp0 = _param_fingerprint(m)
        self.assertEqual(len(fp0), 64)

        # 1-bit flip strictly in the middle of float32 tensor (index 256, beyond 64 and before -64)
        with torch.no_grad():
            u32 = m.w_f32.view(torch.uint8)
            mid_byte_idx = 256 * 4
            u32[mid_byte_idx] ^= 1
            fp_f32_flipped = _param_fingerprint(m)
            self.assertNotEqual(fp_f32_flipped, fp0)
            u32[mid_byte_idx] ^= 1
            self.assertEqual(_param_fingerprint(m), fp0)

            # 1-bit flip strictly in the middle of bfloat16 tensor (index 256)
            u16 = m.w_bf16.view(torch.uint8)
            mid_bf16_byte = 256 * 2
            u16[mid_bf16_byte] ^= 1
            fp_bf16_flipped = _param_fingerprint(m)
            self.assertNotEqual(fp_bf16_flipped, fp0)
            u16[mid_bf16_byte] ^= 1
            self.assertEqual(_param_fingerprint(m), fp0)

            # 1-bit flip in 0-D scalar buffer
            ubuf = m.scalar_buf.reshape(-1).view(torch.uint8)
            ubuf[0] ^= 1
            fp_buf_flipped = _param_fingerprint(m)
            self.assertNotEqual(fp_buf_flipped, fp0)
            ubuf[0] ^= 1
            self.assertEqual(_param_fingerprint(m), fp0)

    def test_gate0a_128_unique_prompts(self) -> None:
        rows = build_gate0a_prompts(32)
        self.assertEqual(len(rows), 128)
        prompts = [r["prompt"] for r in rows]
        self.assertEqual(len(set(prompts)), 128)
        self.assertEqual(sum(r["sign"] == "pos" for r in rows), 64)
        self.assertEqual(sum(r["sign"] == "neg" for r in rows), 64)
        self.assertEqual(sum(r["presentation"] == "order_AB" for r in rows), 64)
        self.assertEqual(sum(r["presentation"] == "order_BA" for r in rows), 64)
        for r in rows:
            if r["sign"] == "pos":
                self.assertIn("Positive (+pi/2 lead)", r["prompt"])
            else:
                self.assertIn("Negative (-pi/2 lag)", r["prompt"])

    def test_decision_gate_requires_text_numeric_before_4b_recommendation(self) -> None:
        dec_unresolved = evaluate_contract_decision(
            n_roots=32,
            blind_power_clean=True,
            raw_ok_blind=32,
            proj_witness_ok=32,
            gate0a_k=32,
            gate0b_k=0,
            primary_k=0,
            icl_k=0,
        )
        self.assertEqual(dec_unresolved["verdict"], "UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE")
        self.assertEqual(dec_unresolved["pass_threshold_k"], 30)
        self.assertEqual(dec_unresolved["fail_threshold_k"], 21)
        self.assertFalse(dec_unresolved["checks"]["text_numeric_gate"])

        dec_go = evaluate_contract_decision(
            n_roots=32,
            blind_power_clean=True,
            raw_ok_blind=32,
            proj_witness_ok=32,
            gate0a_k=32,
            gate0b_k=31,
            primary_k=0,
            icl_k=0,
        )
        self.assertEqual(dec_go["verdict"], "GO_TO_4B_DIAGNOSTIC_RECOMMENDED")
        self.assertTrue(dec_go["checks"]["text_numeric_gate"])

        dec_64 = evaluate_contract_decision(
            n_roots=64,
            blind_power_clean=True,
            raw_ok_blind=64,
            proj_witness_ok=64,
            gate0a_k=64,
            gate0b_k=0,
            primary_k=0,
            icl_k=0,
        )
        self.assertEqual(dec_64["pass_threshold_k"], 57)
        self.assertEqual(dec_64["fail_threshold_k"], 45)
        self.assertEqual(dec_64["verdict"], "UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE")

    def test_round1_rectified_json_verdict_and_note(self) -> None:
        json_path = PKG_ROOT / "results" / "c5_first_round_0p5b_blind.json"
        data = json.loads(json_path.read_text(encoding="utf-8"))
        cd = data["contract_decision"]
        self.assertEqual(cd["verdict"], "UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE")
        self.assertIn("rectification_note", cd)
        self.assertEqual(data["gate0_text_controls"]["text_direct_physical_relation"]["strict_free_roots"], 32)
        self.assertEqual(data["gate0_text_controls"]["text_numeric_cross_corr_im"]["strict_free_roots"], 0)
        self.assertEqual(data["gate3_frozen_0p5b_blind"]["primary_zero_shot_full_iq"]["strict_free_roots"], 0)


if __name__ == "__main__":
    unittest.main()
