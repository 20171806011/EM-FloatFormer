"""CPU Unit Tests for S5 Pure-Attention Qwen/Qwen2.5-3B Cross-Architecture Control."""
from __future__ import annotations

import json
import math
from pathlib import Path
import tempfile
import unittest

import torch

from research.stage22_crossarch import S5_ALLOWED_CODECS, S5_BANNED_CODECS
from research.stage22_crossarch.s5_qwen25_3b_config import (
    BannedCodecError,
    QWEN25_3B_SPEC,
    QWEN35_4B_ROPE_REF,
    assert_pure_attention_spec,
    build_s5_config,
    compute_cross_arch_rope_comparison,
    compute_optimal_dp_star,
    evaluate_stride_dp,
    validate_s5_codec,
)
from research.stage22_crossarch.s5_runner import (
    BDOrthConstNormProjector,
    apply_per_task_l2_cap,
    build_split_locked_net0_derangements,
    run_s5_crossarch,
)

torch.set_num_threads(1)


class TestS5CrossArch(unittest.TestCase):
    def test_pure_attention_spec_and_exact_param_counts(self) -> None:
        assert_pure_attention_spec(QWEN25_3B_SPEC)
        self.assertEqual(QWEN25_3B_SPEC.num_gdn_layers, 0)
        self.assertEqual(QWEN25_3B_SPEC.num_hidden_layers, 36)
        self.assertEqual(QWEN25_3B_SPEC.num_full_attn_layers, 36)
        self.assertEqual(QWEN25_3B_SPEC.rotary_dim, 128)
        self.assertEqual(QWEN25_3B_SPEC.nope_dim, 0)
        counts = QWEN25_3B_SPEC.exact_param_counts()
        self.assertEqual(counts["non_embedding_params"], 2_774_773_760)
        self.assertAlmostEqual(counts["non_embedding_params"] / 1e9, 2.775, places=3)

    def test_matched_lora_budget_and_rslora_h6_scaling(self) -> None:
        cfg_8 = build_s5_config(codec_name="arrow_colon_209", lora_mode="matched_8l", mock=True)
        b8 = cfg_8.lora_budget_summary()
        self.assertEqual(b8["dead_q_gate_rows"], 0)
        self.assertEqual(b8["num_hooked_layers"], 8)
        self.assertAlmostEqual(b8["rslora_scaling"], 4.0 / math.sqrt(26.0), places=10)
        self.assertLess(abs(b8["delta_pct_vs_qwen35_4b_p0_act"]), 2.0)

        cfg_36 = build_s5_config(codec_name="dense_signed_no_delim_155", lora_mode="all_36l", mock=True)
        b36 = cfg_36.lora_budget_summary()
        self.assertEqual(b36["num_hooked_layers"], 36)
        self.assertAlmostEqual(b36["rslora_scaling"], 4.0 / math.sqrt(6.0), places=10)

    def test_banned_codecs_fail_closed(self) -> None:
        for bad in S5_BANNED_CODECS:
            with self.assertRaises(BannedCodecError):
                validate_s5_codec(bad)
            with self.assertRaises(BannedCodecError):
                build_s5_config(codec_name=bad, mock=True)
        for good in S5_ALLOWED_CODECS:
            self.assertEqual(validate_s5_codec(good), good)

    def test_dp_star_matches_m02_qwen35_ref_and_recomputes_qwen25(self) -> None:
        # Reproduce exact M02/R02 reference values for Qwen3.5-4B (theta=1e7, partial=0.25)
        e6 = evaluate_stride_dp(6, head_dim=256, rope_theta=1e7, partial_rotary_factor=0.25)
        e23 = evaluate_stride_dp(23, head_dim=256, rope_theta=1e7, partial_rotary_factor=0.25)
        e31 = evaluate_stride_dp(31, head_dim=256, rope_theta=1e7, partial_rotary_factor=0.25)
        self.assertAlmostEqual(e6["min_rms_l2_rot"], 0.5447, places=4)
        self.assertAlmostEqual(e23["min_rms_l2_rot"], 0.7353, places=4)
        self.assertAlmostEqual(e31["min_rms_l2_rot"], 0.6038, places=4)

        # Recompute Qwen2.5-3B (theta=1e6, partial=1.0, head_dim=128)
        comp = compute_cross_arch_rope_comparison(dp_min=5, dp_max=40)
        q25 = comp["qwen25_3b_dp_star"]
        self.assertEqual(q25["rotary_dim"], 128)
        self.assertEqual(q25["nope_dim"], 0)
        self.assertEqual(q25["dp_star_max_sep"]["dp"], 34)
        self.assertAlmostEqual(q25["dp_star_max_sep"]["min_rms_l2_full"], q25["dp_star_max_sep"]["min_rms_l2_rot"], places=10)
        self.assertAlmostEqual(comp["full_head_scale_ratio_q25_over_q35"], 2.0, places=10)
        # Ensure dp_star beats alpha63 stride dp=6 clearly
        self.assertGreater(q25["dp_star_max_sep"]["min_rms_l2_rot"], float(q25["reference_strides"]["6"]["min_rms_l2_rot"]) + 0.2)

    def test_bd_orth_constnorm_exact_invariants(self) -> None:
        proj = BDOrthConstNormProjector(hidden_size=128, seed=19201, c_max=2.0, gamma=0.80, embed_c=1.0)
        audit = proj.audit_constnorm_and_linearity()
        self.assertTrue(audit["passed"])
        self.assertAlmostEqual(audit["rmsnorm_ratio_clean_over_null"], 1.0, places=5)
        self.assertAlmostEqual(audit["decoy_gain_ratio_2x_over_1x"], 1.0, places=5)
        self.assertAlmostEqual(audit["decoy_linear_gain"], 1.0, places=5)

    def test_per_task_l2_cap_prevents_b2_jump_hijack(self) -> None:
        # Simulate orthogonal spike: flow 0 norm 26.15 (s201 B2-jump), flow 1 norm 0.40 (B2-comp)
        g_jump = {0: torch.tensor([26.15, 0.0])}
        g_comp = {0: torch.tensor([0.0, 0.40])}
        diag = apply_per_task_l2_cap([g_jump, g_comp], tau_flow=0.50, global_clip=1.0)
        self.assertAlmostEqual(diag["post_task_cap_norms"][0], 0.50, places=6)
        self.assertAlmostEqual(diag["post_task_cap_norms"][1], 0.40, places=6)
        self.assertAlmostEqual(diag["global_clip_scale"], 1.0, places=6)

    def test_split_locked_net0_derangements(self) -> None:
        labels = [0, 1] * 16
        d1 = build_split_locked_net0_derangements(labels, k_derangements=16, seed=22100)
        d2 = build_split_locked_net0_derangements(labels, k_derangements=16, seed=22100)
        self.assertEqual(d1, d2)
        self.assertEqual(len(d1), 16)
        for perm in d1:
            self.assertEqual(sorted(perm), list(range(32)))
            for i, p in enumerate(perm):
                self.assertNotEqual(i, p)

    def test_full_mock_36l_runner_and_finite_lf_receipt(self) -> None:
        cfg = build_s5_config(codec_name="arrow_colon_209", lora_mode="matched_8l", mock=True)
        with tempfile.TemporaryDirectory() as td:
            out_path = Path(td) / "s5_receipt.json"
            res = run_s5_crossarch(cfg, out_path=out_path)
            rec = res.receipt
            self.assertTrue(rec["passed"])
            self.assertEqual(rec["track1a_2seed"]["n_seeds"], 2)
            self.assertTrue(rec["track1a_2seed"]["all_bypass_zero"])
            self.assertTrue(rec["track1a_2seed"]["all_ctrl_zero"])
            self.assertTrue(rec["track1a_2seed"]["all_loss_finite"])
            self.assertTrue(rec["track1c_bcont_q24"]["constnorm_audit"]["passed"])
            self.assertTrue(rec["track1c_bcont_q24"]["sign_saddle_probe"]["exact_zero_slope_on_lora_a"])
            self.assertEqual(rec["track1c_bcont_q24"]["ctrl_violations"], 0)
            self.assertEqual(rec["track1c_bcont_q24"]["split_locked_derangements"]["k"], 16)
            raw = out_path.read_bytes()
            self.assertNotIn(b"\r\n", raw)
            parsed = json.loads(raw.decode("utf-8"))
            self.assertEqual(parsed["host_repo"], "Qwen/Qwen2.5-3B")


if __name__ == "__main__":
    unittest.main()
