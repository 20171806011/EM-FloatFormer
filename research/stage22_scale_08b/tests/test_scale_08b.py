"""Fast CPU unit & mock E2E verification suite for P2-1 Scale Harness (`stage22_scale_08b`).

Sets `torch.set_num_threads(1)` strictly for fast deterministic CPU execution.
Verifies:
1. Exact integer parameter counts (analytical AND zero-RAM full-dim `meta` `nn.Module` injection)
   across Rung 0 (`2,621,440`), Rung 1 (`3,145,728`), Rung 2 (`E3a=2,787,328` vs `E3b=2,785,280`,
   `0.0735% < 0.1%`), Rung 3 (`P2_act=5,509,120`, `8FA_act r=30=4,915,200`, optional q_gate variants),
   4B `B1a == 8FA_qgate r=108 == 21,233,664`, and Rung 4 (`Qwen3.5-0.8B` `B1a=6,389,760` vs
   `6FA=1,081,344` + active-only variants).
2. Locked `rsLoRA` scaling `4.0 / sqrt(r)` (rejects silent `16.0 / sqrt(r)` 4x jump) and Ruling H6
   mutual exclusion (`compact_q_only=True & isolate_q_gate=True`).
3. Hard L4 policy blocks: `B1c-DoRA` / `dora_full_rank` OOM block (`+13.1 GiB`), `Qwen3.5-9B` on L4,
   disqualified codecs (`space_alpha_bijective_63`, `piped_signed_decimal_186`), left-padding, `.expand()`.
4. Fail-closed conditional trigger (`< 60/64` runs, `>= 60/64` skips at `0.0 CU`, secondary gate miss,
   non-zero controls, bad denom / NaN / banned codec rejected) + Rung 1-4 & Stage-23 2-tok pause gates.
5. `PrefixLatchedFP32SwiGLUMLP` non-zero FP32 grad at `|dg|=1e-4` over BF16 `|g0|~1.0` base activations
   (defeating BF16 `+-3.91e-3` half-ULP deadzone), byte-exact `clean_bypass == 0.0`, `g_bool` prefix
   immutability, GDN `alpha_t`/`beta_t` bounded telemetry, and `L0..L2` zero-autograd on `E3a`/`P2_act`.
6. Full `--mock` CPU CLI runs (skipped path + triggered Rungs 1-4 path) emitting pure-LF finite JSON
   receipts with zero CUDA, zero host path/username/email leaks, and exact `frozen_weights_sha256`.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import re
import tempfile
import unittest

import torch
import torch.nn as nn

torch.set_num_threads(1)

from research.stage20_rcg_rnd.lora_cache_s20 import (
    build_causal_gate_mask,
    modality_gate_context,
)
from research.stage22_l4_engine.l4_accel_primitives import compute_rslora_scaling

from .. import (
    B1A_4B_NOMINAL_PARAMS,
    E3A_GDN_4B_ACTIVE_PARAMS,
    E3B_FA18_4B_ACTIVE_PARAMS,
    E3_MAX_REL_PARAM_DIFF,
    FA8_ACT_R30_4B_ACTIVE_PARAMS,
    FA8_QGATE_R108_4B_NOMINAL_PARAMS,
    FA8_QGATE_R30_4B_ACTIVE_PARAMS,
    P0_ACT_4B_ACTIVE_PARAMS,
    P2_ACT_4B_ACTIVE_PARAMS,
    P2_QGATE_ALL_4B_ACTIVE_PARAMS,
    P2_QGATE_EARLY_4B_ACTIVE_PARAMS,
    QWEN08B_B1A_ACT_PARAMS,
    QWEN08B_B1A_NOMINAL_PARAMS,
    QWEN08B_FA6_ACT_PARAMS,
    QWEN08B_FA6_NOMINAL_PARAMS,
    RUNG1_QGATE_4B_ACTIVE_PARAMS,
)
from ..scale_ladder_config import (
    QWEN35_08B_SPEC,
    QWEN35_4B_SPEC,
    QWEN35_9B_SPEC,
    RUNG0_P0_ACT_4B,
    RUNG1_QGATE_UNMASKED_4B,
    RUNG2_E3A_GDN_AB_R4_4B,
    RUNG2_E3B_FA_EARLY_R18_4B,
    RUNG3_FA8_ACT_R30_4B,
    RUNG3_P2_ACT_4B,
    RUNG4_QWEN08B_B1A,
    RUNG4_QWEN08B_FA_ONLY,
    RungArmConfig,
    ScaleLadderPolicyError,
    assert_all_scale_ladder_param_counts,
    assert_method_allowed_on_device,
    build_scale_ladder_catalog,
    compute_pair_param_mismatch,
    evaluate_stage23_pause_trigger,
    validate_scale_ladder_codec,
)
from ..scale_ladder_runner import (
    GDNGateLoRALinear,
    PrefixLatchedFP32SwiGLUMLP,
    _MockSwiGLUMLP,
    compute_gdn_gate_stats,
    evaluate_p2_1_trigger,
    evaluate_rung1_promotion,
    evaluate_rung2_gdn_causality,
    evaluate_rung3_promotion,
    evaluate_rung4_scale_verdict,
    main as runner_main,
    run_scale_ladder,
    verify_live_meta_param_counts,
)

PKG_ROOT = Path(__file__).resolve().parents[1]


class TestStage22Scale08B(unittest.TestCase):
    def test_01_exact_analytical_and_meta_live_param_counts(self) -> None:
        audit = assert_all_scale_ladder_param_counts()
        self.assertTrue(audit["passed"])
        counts = audit["arm_counts"]

        self.assertEqual(counts["p0_act"]["total_active_params"], P0_ACT_4B_ACTIVE_PARAMS)
        self.assertEqual(counts["rung1_qgate_unmasked"]["total_active_params"], RUNG1_QGATE_4B_ACTIVE_PARAMS)
        self.assertEqual(counts["e3a_gdn_ab_r4"]["total_active_params"], E3A_GDN_4B_ACTIVE_PARAMS)
        self.assertEqual(counts["e3b_fa_early_r18"]["total_active_params"], E3B_FA18_4B_ACTIVE_PARAMS)
        self.assertEqual(counts["p2_act"]["total_active_params"], P2_ACT_4B_ACTIVE_PARAMS)
        self.assertEqual(counts["p2_qgate_early"]["total_active_params"], P2_QGATE_EARLY_4B_ACTIVE_PARAMS)
        self.assertEqual(counts["p2_qgate_all"]["total_active_params"], P2_QGATE_ALL_4B_ACTIVE_PARAMS)
        self.assertEqual(counts["fa8_act_r30"]["total_active_params"], FA8_ACT_R30_4B_ACTIVE_PARAMS)
        self.assertEqual(counts["fa8_qgate_r30"]["total_active_params"], FA8_QGATE_R30_4B_ACTIVE_PARAMS)
        self.assertEqual(counts["b1a_4b_ref"]["total_nominal_params"], B1A_4B_NOMINAL_PARAMS)
        self.assertEqual(counts["fa8_qgate_r108_ref"]["total_nominal_params"], FA8_QGATE_R108_4B_NOMINAL_PARAMS)
        self.assertEqual(counts["qwen08b_b1a"]["total_nominal_params"], QWEN08B_B1A_NOMINAL_PARAMS)
        self.assertEqual(counts["qwen08b_fa_only"]["total_nominal_params"], QWEN08B_FA6_NOMINAL_PARAMS)
        self.assertEqual(counts["qwen08b_b1a_act"]["total_active_params"], QWEN08B_B1A_ACT_PARAMS)
        self.assertEqual(counts["qwen08b_fa_only_act"]["total_active_params"], QWEN08B_FA6_ACT_PARAMS)

        # Exact E3a vs E3b duel match: 2,048 / 2,785,280 = 0.0735% <= 0.1%
        e3 = audit["e3a_vs_e3b_match"]
        self.assertEqual(e3["abs_diff"], 2048)
        self.assertLessEqual(e3["rel_diff"], E3_MAX_REL_PARAM_DIFF)
        self.assertAlmostEqual(e3["rel_diff_pct"], 0.07352941, places=5)

        # 0-param tie on 4B B1a vs 8FA_qgate r=108
        self.assertEqual(audit["b1a_vs_fa108_exact_tie"]["abs_diff"], 0)

        # Zero-RAM full-dimension meta nn.Module verification across EVERY registered arm
        live = verify_live_meta_param_counts()
        self.assertTrue(live["passed"])
        self.assertEqual(live["arms"]["e3a_gdn_ab_r4"]["live_trainable_params"], 2_787_328)
        self.assertEqual(live["arms"]["e3b_fa_early_r18"]["live_trainable_params"], 2_785_280)
        self.assertEqual(live["arms"]["p2_act"]["live_trainable_params"], 5_509_120)
        self.assertEqual(live["arms"]["fa8_act_r30"]["live_trainable_params"], 4_915_200)
        self.assertEqual(live["arms"]["qwen08b_b1a"]["live_trainable_params"], 6_389_760)
        self.assertEqual(live["arms"]["qwen08b_fa_only"]["live_trainable_params"], 1_081_344)
        self.assertTrue(live["arms"]["e3a_gdn_ab_r4"]["l0_l2_zero_autograd"])
        self.assertTrue(live["arms"]["p2_act"]["l0_l2_zero_autograd"])
        self.assertFalse(live["arms"]["qwen08b_b1a"]["l0_l2_zero_autograd"])

        # Family alias clarity for Qwen3.5-0.8B 6FA vs blueprint shorthand "8FA"
        self.assertEqual(RUNG4_QWEN08B_FA_ONLY.family_baseline_alias, "8FA")
        self.assertEqual(QWEN35_08B_SPEC.num_full_attn_layers, 6)
        self.assertEqual(QWEN35_08B_SPEC.num_gdn_layers, 18)

        # E3a exact layer set excludes L0..L2 and L14
        self.assertEqual(RUNG2_E3A_GDN_AB_R4_4B.gdn_gate_layers, (4, 5, 6, 8, 9, 10, 12, 13))
        self.assertEqual(len(RUNG2_E3A_GDN_AB_R4_4B.gdn_gate_layers), 8)
        self.assertEqual(
            compute_pair_param_mismatch(RUNG0_P0_ACT_4B, RUNG1_QGATE_UNMASKED_4B, use_active=True)["abs_diff"],
            524_288,
        )

    def test_02_rslora_h6_and_policy_blocks(self) -> None:
        # Locked rsLoRA scaling = 4.0 / sqrt(r)
        self.assertAlmostEqual(compute_rslora_scaling(16), 1.0, places=12)
        self.assertAlmostEqual(compute_rslora_scaling(32), 4.0 / math.sqrt(32.0), places=12)
        self.assertAlmostEqual(compute_rslora_scaling(48), 4.0 / math.sqrt(48.0), places=12)
        self.assertAlmostEqual(compute_rslora_scaling(8), 4.0 / math.sqrt(8.0), places=12)
        self.assertAlmostEqual(compute_rslora_scaling(18), 4.0 / math.sqrt(18.0), places=12)
        self.assertAlmostEqual(compute_rslora_scaling(30), 4.0 / math.sqrt(30.0), places=12)

        # Reject silent 16.0 / sqrt(r) 4x jump
        with self.assertRaises(ValueError):
            RungArmConfig(
                arm_id="bad_rslora",
                rung_id="rungx",
                display_name="bad",
                model_id="qwen35_4b",
                role="test",
                fa_rank_by_layer=RUNG0_P0_ACT_4B.fa_rank_by_layer,
                compact_q_only=True,
                isolate_q_gate=False,
                rslora_numerator=16.0,
            )

        # Ruling H6 mutual exclusion
        with self.assertRaises(ValueError):
            RungArmConfig(
                arm_id="bad_h6",
                rung_id="rungx",
                display_name="bad",
                model_id="qwen35_4b",
                role="test",
                fa_rank_by_layer=RUNG0_P0_ACT_4B.fa_rank_by_layer,
                compact_q_only=True,
                isolate_q_gate=True,
            )

        # Hard block B1c-DoRA on L4 (+13.1 GiB OOM)
        for bad_method in ("B1c-DoRA", "b1c_dora", "dora_full_rank", "custom_dora_test"):
            with self.assertRaises(ScaleLadderPolicyError):
                assert_method_allowed_on_device(bad_method, model_spec=QWEN35_4B_SPEC, target_device="L4")
            with self.assertRaises(ScaleLadderPolicyError):
                RungArmConfig(
                    arm_id="bad_dora",
                    rung_id="rungx",
                    display_name="bad",
                    model_id="qwen35_4b",
                    role="test",
                    fa_rank_by_layer=RUNG0_P0_ACT_4B.fa_rank_by_layer,
                    compact_q_only=True,
                    isolate_q_gate=False,
                    method=bad_method,
                    target_device="L4",
                )

        # Hard block Qwen3.5-9B on L4
        with self.assertRaises(ScaleLadderPolicyError):
            assert_method_allowed_on_device("lora", model_spec=QWEN35_9B_SPEC, target_device="L4")

        # Hard block disqualified codecs
        for bad_codec in ("space_alpha_bijective_63", "alpha63", "compact63", "piped_signed_decimal_186"):
            with self.assertRaises(ScaleLadderPolicyError):
                validate_scale_ladder_codec(bad_codec)
        self.assertEqual(validate_scale_ladder_codec("arrow_colon_209"), "arrow_colon_209")
        self.assertEqual(validate_scale_ladder_codec("dense_signed_no_delim_155"), "dense_signed_no_delim_155")

        # Block left-padding & .expand() & non-FP32 SwiGLU & E3a touching L0..L2 & non-a/b GDN targets
        base_kw = dict(
            arm_id="chk", rung_id="rungx", display_name="chk", model_id="qwen35_4b",
            role="test", fa_rank_by_layer=RUNG0_P0_ACT_4B.fa_rank_by_layer,
            compact_q_only=True, isolate_q_gate=False,
        )
        with self.assertRaises(ScaleLadderPolicyError):
            RungArmConfig(**base_kw, padding_side="left")
        with self.assertRaises(ScaleLadderPolicyError):
            RungArmConfig(**base_kw, use_expand_fork=True)
        with self.assertRaises(ScaleLadderPolicyError):
            RungArmConfig(**base_kw, fa_mlp_rank_by_layer=((3, 8),), fp32_fused_swiglu=False)
        with self.assertRaises(ScaleLadderPolicyError):
            RungArmConfig(**dict(base_kw, arm_id="e3a_bad"), gdn_gate_layers=(0, 4), gdn_gate_targets=("in_proj_a",), gdn_gate_rank=4)
        with self.assertRaises(ScaleLadderPolicyError):
            RungArmConfig(**base_kw, gdn_gate_layers=(4,), gdn_gate_targets=("conv1d",), gdn_gate_rank=4)

        # Block --mock with CUDA
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaises(RuntimeError):
                run_scale_ladder(
                    out_dir=Path(td),
                    p0_receipt={"b2_comp_strict_roots": 50, "b2_n": 64},
                    device="cuda",
                    mock=True,
                )

    def test_03_conditional_trigger_and_rung_promotion_gates(self) -> None:
        # P0_act >= 60/64 and all secondary gates pass -> SKIP (0.0 CU)
        skip = evaluate_p2_1_trigger({
            "codec_name": "arrow_colon_209",
            "b2_comp_strict_roots": 60,
            "b2_n": 64,
            "cf64_strict": 58,
            "nondeg64_strict": 58,
            "t12_strict": 14,
            "power_68_count": 0,
            "null_68_count": 0,
        })
        self.assertFalse(skip["run_ladder"])
        self.assertEqual(skip["status"], "SKIP_TRIGGER_SATISFIED")

        # P0_act < 60/64 -> TRIGGER
        trig = evaluate_p2_1_trigger({
            "codec_name": "dense_signed_no_delim_155",
            "b2_comp_strict_roots": 59,
            "b2_n": 64,
            "power_68_count": 0,
            "null_68_count": 0,
        })
        self.assertTrue(trig["run_ladder"])
        self.assertEqual(trig["status"], "TRIGGER_RUN_P2_1")

        # Secondary gate miss even at 60/64 -> TRIGGER
        sec_miss = evaluate_p2_1_trigger({
            "b2_comp_strict_roots": 60,
            "b2_n": 64,
            "cf64_strict": 57,
            "nondeg64_strict": 58,
            "t12_strict": 14,
            "power_68_count": 0,
            "null_68_count": 0,
        })
        self.assertTrue(sec_miss["run_ladder"])
        self.assertEqual(sec_miss["status"], "TRIGGER_RUN_P2_1_SECONDARY_GATE_MISS")

        # Nested a_s2_v2_receipt shape
        nested = evaluate_p2_1_trigger({
            "dev_gate64_eval": {"B2": {"comp_strict_roots": 52, "n_roots": 64}},
        })
        self.assertTrue(nested["run_ladder"])

        # Non-zero controls -> HOLD_CONTROLS_FAILED
        bad_ctrl = evaluate_p2_1_trigger({
            "b2_comp_strict_roots": 55,
            "b2_n": 64,
            "power_68_count": 1,
            "null_68_count": 0,
        })
        self.assertFalse(bad_ctrl["run_ladder"])
        self.assertEqual(bad_ctrl["status"], "HOLD_CONTROLS_FAILED")

        # Fail-closed on bad denom, NaN, missing field, or banned codec
        with self.assertRaises(ValueError):
            evaluate_p2_1_trigger({"b2_comp_strict_roots": 10, "b2_n": 16})
        with self.assertRaises(ValueError):
            evaluate_p2_1_trigger({"b2_comp_strict_roots": float("nan"), "b2_n": 64})
        with self.assertRaises(ValueError):
            evaluate_p2_1_trigger({})
        with self.assertRaises(ScaleLadderPolicyError):
            evaluate_p2_1_trigger({"codec_name": "alpha63", "b2_comp_strict_roots": 50, "b2_n": 64})

        # Per-rung falsification rules
        self.assertTrue(evaluate_rung1_promotion(err_a_delta_32=-2, nd64_delta_pp=0.0)["promote"])
        self.assertTrue(evaluate_rung1_promotion(err_a_delta_32=0, nd64_delta_pp=4.5)["promote"])
        self.assertFalse(evaluate_rung1_promotion(err_a_delta_32=-1, nd64_delta_pp=3.0)["promote"])

        self.assertTrue(evaluate_rung2_gdn_causality(e3a_nd64_pp_seeds=[84.0, 86.0], e3b_nd64_pp_seeds=[79.0, 81.0])["gdn_decay_causal"])
        self.assertFalse(evaluate_rung2_gdn_causality(e3a_nd64_pp_seeds=[80.0, 81.0], e3b_nd64_pp_seeds=[78.0, 79.0])["gdn_decay_causal"])

        self.assertTrue(evaluate_rung3_promotion(p2_nd64_strict=60, fa30_nd64_strict=57)["promote"])
        self.assertFalse(evaluate_rung3_promotion(p2_nd64_strict=57, fa30_nd64_strict=50)["promote"])
        self.assertFalse(evaluate_rung3_promotion(p2_nd64_strict=60, fa30_nd64_strict=59)["promote"])

        self.assertTrue(evaluate_rung4_scale_verdict(qwen08b_b1a_strict_16=14, qwen4b_shallow_strict_16=13)["depth_mlp_beats_5x_scale"])
        self.assertFalse(evaluate_rung4_scale_verdict(qwen08b_b1a_strict_16=13, qwen4b_shallow_strict_16=10)["depth_mlp_beats_5x_scale"])

        self.assertTrue(evaluate_stage23_pause_trigger(a_exact_rate=0.90, b_given_gold_a_cf_rate=0.99)["trigger_stage23_2tok_pause"])
        self.assertFalse(evaluate_stage23_pause_trigger(a_exact_rate=0.96, b_given_gold_a_cf_rate=0.99)["trigger_stage23_2tok_pause"])

    def test_04_fp32_fused_swiglu_grad_and_gdn_gate_invariants(self) -> None:
        # Verify FP32-fused SwiGLU keeps small |dg|=1e-4 cross-term gradient strictly non-zero in BF16
        torch.manual_seed(22311)
        mlp_base = _MockSwiGLUMLP(16, 32).to(dtype=torch.bfloat16)
        wrap = PrefixLatchedFP32SwiGLUMLP(mlp_base, rank=4, layer_idx=3, use_rslora=True, rslora_numerator=4.0, seed=22311)
        with torch.no_grad():
            wrap.swiglu_lora.lora_B_g.fill_(1e-4)
            wrap.swiglu_lora.lora_B_u.fill_(1e-4)
            wrap.lora_B_d.fill_(1e-4)

        x = torch.randn((2, 8, 16), dtype=torch.bfloat16)
        sig_mask = torch.tensor([[False] * 3 + [True] * 5] * 2, dtype=torch.bool)
        with torch.no_grad():
            base_out = mlp_base(x).clone()

        frozen_state, _ = build_causal_gate_mask("frozen", batch_size=2, seq_len=8, signal_token_mask=sig_mask, device=torch.device("cpu"))
        with torch.no_grad(), modality_gate_context(frozen_state):
            bypass_out = wrap(x)
        self.assertEqual(float((bypass_out - base_out).abs().max().item()), 0.0)

        latched_state, _ = build_causal_gate_mask("prefix_latched", batch_size=2, seq_len=8, signal_token_mask=sig_mask, device=torch.device("cpu"))
        with modality_gate_context(latched_state):
            out = wrap(x)
        self.assertEqual(float((out[:, :3, :] - base_out[:, :3, :]).abs().max().item()), 0.0)
        loss = out[:, 3:, :].float().pow(2).sum()
        loss.backward()
        self.assertIsNotNone(wrap.swiglu_lora.lora_A_g.grad)
        self.assertIsNotNone(wrap.swiglu_lora.lora_B_g.grad)
        self.assertGreater(float(wrap.swiglu_lora.lora_A_g.grad.abs().max().item()), 0.0)
        self.assertGreater(float(wrap.swiglu_lora.lora_B_g.grad.abs().max().item()), 0.0)
        self.assertGreater(float(wrap.lora_A_d.grad.abs().max().item()), 0.0)

        # Verify GDNGateLoRALinear rejects non-a/b projections and emits bounded (0,1] alpha_t/beta_t
        lin = nn.Linear(16, 8, bias=False)
        with self.assertRaises(ScaleLadderPolicyError):
            GDNGateLoRALinear(lin, rank=4, alpha=8.0, proj_name="in_proj_qkv")
        gdn_mod = GDNGateLoRALinear(lin, rank=4, alpha=8.0, layer_idx=4, proj_name="in_proj_a")
        self.assertAlmostEqual(gdn_mod.scaling, 2.0, places=12)
        stats = compute_gdn_gate_stats(torch.randn(2, 6, 8), torch.randn(2, 6, 8))
        self.assertGreaterEqual(stats["min_alpha_t"], 0.0)
        self.assertLessEqual(stats["mean_alpha_t"], 1.0)
        self.assertGreater(stats["mean_beta_t"], 0.0)
        self.assertLess(stats["max_beta_t"], 1.0)

    def test_05_mock_e2e_cli_skip_and_triggered_rungs_1_to_4(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            # 1) describe CLI
            cat_path = td_path / "catalog.json"
            rc = runner_main(["describe", "--out", str(cat_path)])
            self.assertEqual(rc, 0)
            cat = json.loads(cat_path.read_text(encoding="utf-8"))
            self.assertTrue(cat["param_audit"]["passed"])
            self.assertEqual(cat["param_audit"]["e3a_vs_e3b_match"]["abs_diff"], 2048)

            # 2) SKIP path when P0_act >= 60/64
            skip_dir = td_path / "skip_run"
            rc = runner_main([
                "run", "--out-dir", str(skip_dir), "--mock",
                "--p0-b2-comp-strict", "60", "--codec", "arrow_colon_209",
            ])
            self.assertEqual(rc, 0)
            skip_rec = json.loads((skip_dir / "scale_ladder_receipt.json").read_text(encoding="utf-8"))
            self.assertEqual(skip_rec["status"], "SKIP_TRIGGER_SATISFIED")
            self.assertFalse(skip_rec["trigger"]["run_ladder"])
            self.assertEqual(skip_rec["arm_receipts"], {})
            self.assertFalse(skip_rec["b1c_dora_l4_allowed"])

            # 3) TRIGGER path across ALL Rungs 1-4 (< 60/64)
            run_dir = td_path / "trig_run"
            rc = runner_main([
                "run", "--out-dir", str(run_dir), "--mock",
                "--p0-b2-comp-strict", "54", "--codec", "arrow_colon_209",
                "--rungs", "rung1,rung2,rung3,rung4",
            ])
            self.assertEqual(rc, 0)
            rec = json.loads((run_dir / "scale_ladder_receipt.json").read_text(encoding="utf-8"))
            self.assertEqual(rec["status"], "PASS_MOCK_LADDER_EXECUTED")
            self.assertTrue(rec["trigger"]["run_ladder"])
            expected_arms = [
                "rung1_qgate_unmasked",
                "e3a_gdn_ab_r4",
                "e3b_fa_early_r18",
                "p2_act",
                "fa8_act_r30",
                "qwen08b_b1a",
                "qwen08b_fa_only",
            ]
            # write_json_lf_v2 serializes keys canonically with sort_keys=True
            self.assertEqual(list(rec["arm_receipts"].keys()), sorted(expected_arms))
            for aid in expected_arms:
                ar = rec["arm_receipts"][aid]
                self.assertEqual(ar["status"], "PASS")
                self.assertEqual(ar["clean_bypass_max_abs_init"], 0.0)
                self.assertEqual(ar["clean_bypass_max_abs_after"], 0.0)
                self.assertEqual(ar["prefix_non_mutation_max_abs"], 0.0)
                self.assertTrue(ar["frozen_weights_unchanged"])
                self.assertTrue(all(not s["nonfinite_grad"] for s in ar["steps"]))
            self.assertIn("4", rec["arm_receipts"]["e3a_gdn_ab_r4"]["gdn_gate_stats"])
            self.assertEqual(rec["arm_receipts"]["qwen08b_fa_only"]["family_baseline_alias"], "8FA")

            # Verify pure-LF JSON receipts without NaN/Infinity
            for jf in (cat_path, skip_dir / "scale_ladder_receipt.json", run_dir / "scale_ladder_receipt.json"):
                raw = jf.read_bytes()
                self.assertNotIn(b"\r", raw)
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
                txt = raw.decode("utf-8")
                self.assertNotRegex(txt, r"\b(NaN|Infinity|-Infinity)\b")

    def test_06_package_hygiene_lf_nobom_no_host_paths_or_pycache(self) -> None:
        self.assertFalse(any(p.name == "__pycache__" for p in PKG_ROOT.rglob("*")))
        # Build regex patterns dynamically so this file does not trip its own checks
        win_tok = "Users"
        lin_tok = "home"
        mac_tok = "Users"
        user_pat = re.compile(
            r"[A-Za-z]:\\" + win_tok + r"\\|/" + lin_tok + r"/[^/\s]+|/" + mac_tok + r"/[^/\s]+"
        )
        email_pat = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
        for p in sorted(PKG_ROOT.rglob("*")):
            if not p.is_file() or p.name == "SHA256SUMS":
                continue
            raw = p.read_bytes()
            self.assertNotIn(b"\r", raw, f"CRLF detected in {p.relative_to(PKG_ROOT)}")
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM detected in {p.relative_to(PKG_ROOT)}")
            txt = raw.decode("utf-8")
            self.assertIsNone(user_pat.search(txt), f"Host path detected in {p.relative_to(PKG_ROOT)}")
            self.assertIsNone(email_pat.search(txt), f"Email detected in {p.relative_to(PKG_ROOT)}")
            if p.suffix == ".json":
                json.loads(txt, parse_constant=lambda c: (_ for _ in ()).throw(ValueError(c)))


if __name__ == "__main__":
    unittest.main()
