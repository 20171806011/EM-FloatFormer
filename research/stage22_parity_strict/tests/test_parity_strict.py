"""Comprehensive CPU unit tests for `research.stage22_parity_strict`.

Always runs single-threaded (`torch.set_num_threads(1)`) with zero network,
zero GPU, zero Lean, and zero writes outside temporary dirs.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import tempfile
import unittest

import torch

torch.set_num_threads(1)

from research.stage22_parity_strict import (
    W10_FIELD_NAMES,
    assert_finite_json,
    write_finite_json,
)
from research.stage22_parity_strict.batch_gradient_cert import (
    LIVE_HOST_6CRITERION_PARITY_SCHEMA,
    NONZERO_LORA_B_PROBE_SEED,
    NONZERO_LORA_B_PROBE_STD,
    BatchedSequenceMeta,
    BatchParityConfig,
    ExampleSequenceMeta,
    _collect_trainable_grads,
    _collect_trainable_params,
    _compute_masked_seq_ce,
    _greedy_fork_vs_uncached_serial_check,
    build_live_host_parity_config,
    build_synthetic_parity_problem,
    certify_batch_vs_serial,
    certify_factor_ladder_with_fallback,
    certify_live_host_batch_vs_serial_6criterion,
    certify_or_fallback,
    collect_unified_lora_params,
    run_tiny_self_check,
    snapshot_unified_lora_weights,
    strict_bf16_config,
    strict_fp32_config,
)
from research.stage22_parity_strict.per_flow_clip_order import (
    LaggedTrainingOnlyW10EMA,
    PerFlowClipConfig,
    W10AddrEMAConfig,
    _project_box_simplex,
    active_lora_q_rows_summary,
    adamw_beta2_half_life,
    apply_per_flow_clip_order,
    audit_jump_spike_decoupling,
    rslora_scaling,
    wsd_lr_segment_integrals,
)
from research.stage22_parity_strict.swiglu_dtype_exit_bench import (
    DEFAULT_REGIMES,
    bf16_ulp_and_half_ulp,
    run_benchmark,
)


def _make_base_case(batch_size: int = 4, s_sys_len: int = 6):
    model, examples, batched, s_sys_cache, zero_masks = build_synthetic_parity_problem(
        batch_size=batch_size, s_sys_len=s_sys_len, dtype=torch.float32
    )
    params = _collect_trainable_params(model)
    model.zero_grad(set_to_none=True)
    for ex in examples:
        g_ser = ex.attention_mask.to(dtype=torch.bool).clone().unsqueeze(0)
        if s_sys_len > 0:
            g_ser[:, :s_sys_len] = False
        logits = model.forward_logits(ex.input_ids.unsqueeze(0), active_gate_mask=g_ser, s_sys_cache=None)
        loss = _compute_masked_seq_ce(logits, ex.target_ids.unsqueeze(0), ex.loss_mask.unsqueeze(0))
        loss.backward()
    serial_grads = _collect_trainable_grads(model)
    cfg = strict_fp32_config(s_sys_len=s_sys_len)
    return model, examples, batched, s_sys_cache, zero_masks, params, serial_grads, cfg


class TestBatchGradientCert(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_self_check_b4_and_b8_pass_all_six_criteria(self) -> None:
        for bsz in (4, 8):
            res = run_tiny_self_check(batch_size=bsz)
            self.assertTrue(res["all_passed"], msg=f"B={bsz} failed: {res}")
            self.assertEqual(res["selected_mode"], "BATCHED_CACHED")
            self.assertFalse(res["fallback_triggered"])
            self.assertEqual(res["failed_factors"], [])
            assert_finite_json(res)
            for rep in res["factor_reports"]:
                self.assertTrue(rep["passed"])
                for ck in (
                    "1_global_cosine",
                    "2_global_norm_and_rel_l2",
                    "3_per_layer_discrepancy",
                    "4_exact_zero_gradient_rule",
                    "5_target_and_mask_byte_identity",
                    "6_single_step_adamw_delta",
                ):
                    self.assertTrue(rep["criteria"][ck]["passed"], msg=f"{ck} failed in {rep['factor_name']}")
                self.assertEqual(rep["criteria"]["3_per_layer_discrepancy"]["n_layers"], 4)

    def test_cosine_one_but_wrong_norm_ratio_fails(self) -> None:
        _, examples, batched, s_sys_cache, zero_masks, params, serial_grads, cfg = _make_base_case()
        scaled = {k: (v * 1.25 if v is not None else None) for k, v in serial_grads.items()}
        rep = certify_batch_vs_serial(
            factor_name="norm_scale_trap",
            serial_grads=serial_grads,
            cand_grads=scaled,
            params=params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            zero_masks=zero_masks,
            s_sys_before=s_sys_cache,
            s_sys_after=s_sys_cache,
        )
        self.assertFalse(rep["passed"])
        self.assertTrue(rep["criteria"]["1_global_cosine"]["passed"])
        self.assertAlmostEqual(rep["criteria"]["1_global_cosine"]["cos_sim"], 1.0, places=9)
        self.assertFalse(rep["criteria"]["2_global_norm_and_rel_l2"]["passed"])
        self.assertAlmostEqual(rep["criteria"]["2_global_norm_and_rel_l2"]["norm_ratio"], 1.25, places=6)
        self.assertEqual(rep["fallback_mode"], "SERIAL_B1_UNCACHED")

    def test_single_layer_drift_caught_despite_high_global_cosine(self) -> None:
        _, examples, batched, s_sys_cache, zero_masks, params, serial_grads, cfg = _make_base_case()
        # Make layer 3 tiny in reference and rotate only layer 3 in candidate
        ref_mod = {k: v.clone() for k, v in serial_grads.items() if v is not None}
        cand_mod = {k: v.clone() for k, v in ref_mod.items()}
        for k in list(ref_mod.keys()):
            if k.startswith("layers.3."):
                ref_mod[k] = ref_mod[k] * 1e-2
                cand_mod[k] = -ref_mod[k]
        rep = certify_batch_vs_serial(
            factor_name="layer3_masked_flip",
            serial_grads=ref_mod,
            cand_grads=cand_mod,
            params=params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            zero_masks=zero_masks,
        )
        self.assertFalse(rep["passed"])
        self.assertGreater(rep["criteria"]["1_global_cosine"]["cos_sim"], 0.999)
        self.assertFalse(rep["criteria"]["3_per_layer_discrepancy"]["passed"])
        table = {row["layer"]: row for row in rep["criteria"]["3_per_layer_discrepancy"]["table"]}
        self.assertTrue(table["0"]["passed"])
        self.assertFalse(table["3"]["passed"])

    def test_exact_zero_gradient_rule_and_s_sys_immutability(self) -> None:
        _, examples, batched, s_sys_cache, zero_masks, params, serial_grads, cfg = _make_base_case()
        # 1) Masked q_gate row leaks tiny nonzero value
        bad_grads = {k: (v.clone() if v is not None else None) for k, v in serial_grads.items()}
        q_key = "layers.0.proj_q.weight"
        mask0 = zero_masks[q_key]
        bad_grads[q_key][mask0] = 1e-7
        rep = certify_batch_vs_serial(
            factor_name="masked_row_leak",
            serial_grads=serial_grads,
            cand_grads=bad_grads,
            params=params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            zero_masks=zero_masks,
        )
        self.assertFalse(rep["passed"])
        self.assertFalse(rep["criteria"]["4_exact_zero_gradient_rule"]["passed"])

        # 2) must_be_zero param leaks in cand
        z_params = dict(params)
        z_params["frozen_stub"] = torch.zeros(4, 4, dtype=torch.float32)
        z_ref = dict(serial_grads)
        z_ref["frozen_stub"] = None
        z_cand = dict(serial_grads)
        z_cand["frozen_stub"] = torch.full((4, 4), 1e-9, dtype=torch.float32)
        rep2 = certify_batch_vs_serial(
            factor_name="zero_param_leak",
            serial_grads=z_ref,
            cand_grads=z_cand,
            params=z_params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            must_be_zero_params=("frozen_stub",),
        )
        self.assertFalse(rep2["passed"])
        self.assertFalse(rep2["criteria"]["4_exact_zero_gradient_rule"]["passed"])

        # 3a) None vs zeros_like with non-zero weights & wd > 0 MUST fail Criterion #6 (AdamW decays zeros, skips None!)
        rep_none_vs_zero = certify_batch_vs_serial(
            factor_name="none_vs_zeros_wd_trap",
            serial_grads={k: None for k in params},
            cand_grads={k: torch.zeros_like(v) for k, v in params.items()},
            params=params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            zero_masks=zero_masks,
        )
        self.assertFalse(rep_none_vs_zero["passed"])
        self.assertTrue(rep_none_vs_zero["criteria"]["4_exact_zero_gradient_rule"]["passed"])
        self.assertFalse(rep_none_vs_zero["criteria"]["6_single_step_adamw_delta"]["passed"])

        # 3b) Exact None vs None emits JSON-finite null cosine and passes ALL 6 criteria
        rep_all_zero = certify_batch_vs_serial(
            factor_name="both_zero",
            serial_grads={k: None for k in params},
            cand_grads={k: None for k in params},
            params=params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            zero_masks=zero_masks,
        )
        self.assertTrue(rep_all_zero["passed"])
        self.assertIsNone(rep_all_zero["criteria"]["1_global_cosine"]["cos_sim"])
        assert_finite_json(rep_all_zero)

        # 4) Mutated S_sys buffer fails
        mutated_after = {k: v.clone() for k, v in s_sys_cache.items()}
        mutated_after["layers.0.k"][0, 0, 0] += 1e-5
        rep_ssys = certify_batch_vs_serial(
            factor_name="ssys_mutated",
            serial_grads=serial_grads,
            cand_grads=serial_grads,
            params=params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            s_sys_before=s_sys_cache,
            s_sys_after=mutated_after,
        )
        self.assertFalse(rep_ssys["passed"])
        self.assertFalse(rep_ssys["criteria"]["4_exact_zero_gradient_rule"]["passed"])

        # 5) Non-zero S_sys gradient fails
        rep_ssys_grad = certify_batch_vs_serial(
            factor_name="ssys_grad_leak",
            serial_grads=serial_grads,
            cand_grads=serial_grads,
            params=params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            s_sys_before=s_sys_cache,
            s_sys_after=s_sys_cache,
            s_sys_grads={"layers.0.k": torch.full_like(s_sys_cache["layers.0.k"], 1e-8)},
        )
        self.assertFalse(rep_ssys_grad["passed"])
        self.assertFalse(rep_ssys_grad["criteria"]["4_exact_zero_gradient_rule"]["passed"])

    def test_target_mask_byte_identity_and_left_padding_rejected(self) -> None:
        _, examples, batched, _, _, params, serial_grads, cfg = _make_base_case()

        # Flip one target token
        bad_tgt = batched.target_ids.clone()
        pos = int((bad_tgt[0] != -100).nonzero(as_tuple=False)[0].item())
        bad_tgt[0, pos] = (bad_tgt[0, pos] + 1) % 30 + 1
        b_bad_tgt = BatchedSequenceMeta(
            example_ids=batched.example_ids,
            input_ids=batched.input_ids,
            target_ids=bad_tgt,
            loss_mask=batched.loss_mask,
            attention_mask=batched.attention_mask,
            signal_mask=batched.signal_mask,
            target_aligned_to_seq=True,
        )
        rep = certify_batch_vs_serial(
            factor_name="target_flip",
            serial_grads=serial_grads,
            cand_grads=serial_grads,
            params=params,
            serial_examples=examples,
            batched_meta=b_bad_tgt,
            cfg=cfg,
        )
        self.assertFalse(rep["passed"])
        self.assertFalse(rep["criteria"]["5_target_and_mask_byte_identity"]["passed"])

        # Loss mask dtype mismatch (float64 vs float32 same values!) must fail exact bytes
        b_bad_dt = BatchedSequenceMeta(
            example_ids=batched.example_ids,
            input_ids=batched.input_ids,
            target_ids=batched.target_ids,
            loss_mask=batched.loss_mask.to(torch.float64),
            attention_mask=batched.attention_mask,
            signal_mask=batched.signal_mask,
            target_aligned_to_seq=True,
        )
        rep_dt = certify_batch_vs_serial(
            factor_name="mask_dtype_mismatch",
            serial_grads=serial_grads,
            cand_grads=serial_grads,
            params=params,
            serial_examples=examples,
            batched_meta=b_bad_dt,
            cfg=cfg,
        )
        self.assertFalse(rep_dt["passed"])
        self.assertFalse(rep_dt["criteria"]["5_target_and_mask_byte_identity"]["passed"])

        # Signal mask leaks into S_sys prefix
        bad_sig = batched.signal_mask.clone()
        bad_sig[0, 0] = True
        b_bad_sig = BatchedSequenceMeta(
            example_ids=batched.example_ids,
            input_ids=batched.input_ids,
            target_ids=batched.target_ids,
            loss_mask=batched.loss_mask,
            attention_mask=batched.attention_mask,
            signal_mask=bad_sig,
            target_aligned_to_seq=True,
        )
        rep_sig = certify_batch_vs_serial(
            factor_name="sig_leak_ssys",
            serial_grads=serial_grads,
            cand_grads=serial_grads,
            params=params,
            serial_examples=examples,
            batched_meta=b_bad_sig,
            cfg=cfg,
        )
        self.assertFalse(rep_sig["passed"])
        self.assertFalse(rep_sig["criteria"]["5_target_and_mask_byte_identity"]["passed"])

        # Left-padding layout must fail closed
        l_max = batched.input_ids.shape[1]
        ex_short = examples[0]
        l_s = ex_short.input_ids.shape[0]
        self.assertLess(l_s, l_max)
        lp_in = torch.zeros_like(batched.input_ids)
        lp_tgt = torch.full_like(batched.target_ids, -100)
        lp_msk = torch.zeros_like(batched.loss_mask)
        lp_attn = torch.zeros_like(batched.attention_mask)
        lp_sig = torch.zeros_like(batched.signal_mask)
        for i, ex in enumerate(examples):
            li = ex.input_ids.shape[0]
            lp_in[i, l_max - li :] = ex.input_ids
            lp_tgt[i, l_max - li :] = ex.target_ids
            lp_msk[i, l_max - li :] = ex.loss_mask
            lp_attn[i, l_max - li :] = ex.attention_mask
            lp_sig[i, l_max - li :] = ex.signal_mask
        b_left = BatchedSequenceMeta(
            example_ids=batched.example_ids,
            input_ids=lp_in,
            target_ids=lp_tgt,
            loss_mask=lp_msk,
            attention_mask=lp_attn,
            signal_mask=lp_sig,
            target_aligned_to_seq=True,
        )
        rep_lp = certify_batch_vs_serial(
            factor_name="left_padding_forbidden",
            serial_grads=serial_grads,
            cand_grads=serial_grads,
            params=params,
            serial_examples=examples,
            batched_meta=b_left,
            cfg=cfg,
        )
        self.assertFalse(rep_lp["passed"])
        self.assertTrue(any("right-padding-only" in r for r in rep_lp["failure_reasons"]))

    def test_single_step_adamw_delta_catches_sign_flip_despite_tiny_grad_diff(self) -> None:
        # One huge coord dominates grad cosine/norm; tiny coord flips sign near 0 -> AdamW moves by 2*lr!
        p = {"layers.0.w": torch.zeros(16, dtype=torch.float32)}
        g_ref = {"layers.0.w": torch.zeros(16, dtype=torch.float32)}
        g_ref["layers.0.w"][0] = 1.0
        g_ref["layers.0.w"][1] = 1e-6
        g_cand = {"layers.0.w": g_ref["layers.0.w"].clone()}
        g_cand["layers.0.w"][1] = -1e-6

        ex = ExampleSequenceMeta(
            example_id="e0",
            input_ids=torch.tensor([1, 2, 3], dtype=torch.long),
            target_ids=torch.tensor([-100, -100, 2], dtype=torch.long),
            loss_mask=torch.tensor([0.0, 0.0, 1.0], dtype=torch.float32),
            attention_mask=torch.tensor([1, 1, 1], dtype=torch.long),
            signal_mask=torch.tensor([False, True, False], dtype=torch.bool),
        )
        bat = BatchedSequenceMeta(
            example_ids=("e0",),
            input_ids=ex.input_ids.unsqueeze(0),
            target_ids=ex.target_ids.unsqueeze(0),
            loss_mask=ex.loss_mask.unsqueeze(0),
            attention_mask=ex.attention_mask.unsqueeze(0),
            signal_mask=ex.signal_mask.unsqueeze(0),
            target_aligned_to_seq=True,
        )
        cfg = BatchParityConfig(
            adamw_lr=2e-4,
            adamw_eps=1e-8,
            adamw_delta_max_abs=1e-5,
            adamw_delta_rel_l2_max=1e-2,
            adamw_delta_cos_min=0.999,
        )
        rep = certify_batch_vs_serial(
            factor_name="adamw_sign_flip",
            serial_grads=g_ref,
            cand_grads=g_cand,
            params=p,
            serial_examples=[ex],
            batched_meta=bat,
            cfg=cfg,
        )
        self.assertTrue(rep["criteria"]["1_global_cosine"]["passed"])
        self.assertTrue(rep["criteria"]["2_global_norm_and_rel_l2"]["passed"])
        self.assertTrue(rep["criteria"]["3_per_layer_discrepancy"]["passed"])
        self.assertTrue(rep["criteria"]["4_exact_zero_gradient_rule"]["passed"])
        self.assertTrue(rep["criteria"]["5_target_and_mask_byte_identity"]["passed"])
        self.assertFalse(rep["criteria"]["6_single_step_adamw_delta"]["passed"])
        self.assertFalse(rep["passed"])
        self.assertGreater(rep["criteria"]["6_single_step_adamw_delta"]["max_abs_diff"], 3e-4)

    def test_automatic_fail_closed_fallback_to_serial(self) -> None:
        calls: list[str] = []

        def ok_factor():
            return {"passed": True, "factor_name": "ok"}

        def bad_factor():
            return {"passed": False, "factor_name": "bad", "failure_reasons": ["drift"]}

        def crash_factor():
            raise RuntimeError("kernel boom")

        res_bad = certify_factor_ladder_with_fallback(
            [("right_pad", ok_factor), ("s_sys_cache", bad_factor), ("backend", crash_factor)],
            serial_fallback_fn=lambda: calls.append("serial"),
        )
        self.assertFalse(res_bad["all_passed"])
        self.assertEqual(res_bad["selected_mode"], "SERIAL_B1_UNCACHED")
        self.assertTrue(res_bad["fallback_triggered"])
        self.assertTrue(res_bad["fallback_executed"])
        self.assertEqual(res_bad["failed_factors"], ["s_sys_cache", "backend"])
        self.assertEqual(calls, ["serial"])

        mode_fail, out_fail, _ = certify_or_fallback(
            cert_fn=lambda: {"passed": False, "failure_reasons": ["nope"]},
            candidate_fn=lambda: "CANDIDATE",
            serial_fn=lambda: "SERIAL_SAFE",
        )
        self.assertEqual(mode_fail, "SERIAL_B1_UNCACHED")
        self.assertEqual(out_fail, "SERIAL_SAFE")

        mode_ok, out_ok, _ = certify_or_fallback(
            cert_fn=lambda: {"passed": True},
            candidate_fn=lambda: "CANDIDATE",
            serial_fn=lambda: "SERIAL_SAFE",
        )
        self.assertEqual(mode_ok, "BATCHED_CACHED")
        self.assertEqual(out_ok, "CANDIDATE")

        bf16_cfg = strict_bf16_config(s_sys_len=187)
        self.assertEqual(bf16_cfg.cos_min, 0.9999)
        self.assertEqual(bf16_cfg.s_sys_len, 187)


class TestPerFlowClipOrderAndEMA(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_jump_spike_decoupling_and_smuggled_weight_detection(self) -> None:
        audit = audit_jump_spike_decoupling(jump_mean_norm=26.15, smuggled_jump_weight=4.0)
        assert_finite_json(audit)
        for k, v in audit["assertions"].items():
            self.assertTrue(v, msg=f"Assertion {k} failed: {audit}")

        # Verify downward-only clip does not boost small B1=0.10
        dec = audit["dot58_decoupled_equal_weights"]["spike"]
        self.assertEqual(dec["first_stage_scale_by_task"]["B1"], 1.0)
        self.assertAlmostEqual(dec["post_task_clip_norm_by_task"]["B2-jump"], 0.50, places=12)
        self.assertAlmostEqual(dec["effective_post_all_norm_by_task"]["B2-comp"], 0.50, places=12)
        self.assertEqual(dec["second_global_clip_scale"], 1.0)
        self.assertAlmostEqual(dec["orthogonal_budget_ratio_to_global"], 1.0, places=12)

        # Verify smuggled jump weight fires global clip and crushes B2-comp
        smug = audit["smuggled_jump_weight_amplification"]["spike"]
        self.assertTrue(smug["second_global_clip_fired"])
        self.assertLess(smug["second_global_clip_scale"], 0.55)
        self.assertLess(smug["effective_post_all_norm_by_task"]["B2-comp"], 0.30)
        self.assertTrue(smug["jump_crushed_comp_via_global_clip"])
        self.assertFalse(smug["is_strictly_decoupled"])

    def test_collinear_tasks_log_second_global_clip(self) -> None:
        # 4 collinear clipped vectors -> merged norm = 2.0 > 1.0 -> second global clip scale = 0.50
        v = torch.tensor([1.0, 0.0], dtype=torch.float64)
        grads = {
            "B1": [[v * 2.0]],
            "B2-comp": [[v * 2.0]],
            "B2-jump": [[v * 2.0]],
            "B_ABST": [[v * 2.0]],
        }
        merged, rep = apply_per_flow_clip_order(grads, cfg=PerFlowClipConfig())
        self.assertTrue(rep["second_global_clip_fired"])
        self.assertAlmostEqual(rep["merged_norm_pre_global_clip"], 2.0, places=12)
        self.assertAlmostEqual(rep["second_global_clip_scale"], 0.5, places=12)
        self.assertAlmostEqual(float(torch.linalg.vector_norm(merged[0]).item()), 1.0, places=12)
        self.assertFalse(rep["is_strictly_decoupled"])
        self.assertIsNotNone(rep["decoupling_warning"])

    def test_per_task_mean_denominators(self) -> None:
        # Task B1 has 2 samples ([1,0], [3,0]) -> mean [2,0] clipped to [0.5,0]
        # With per_task_weight_sum [1, 3] -> mean [2.5,0] clipped to [0.5,0]; verify logged denom
        cfg_cnt = PerFlowClipConfig(denominator_mode="per_task_view_count")
        _, rep_cnt = apply_per_flow_clip_order(
            {"B1": [[torch.tensor([0.1, 0.0])], [torch.tensor([0.3, 0.0])]]},
            cfg=cfg_cnt,
        )
        self.assertAlmostEqual(rep_cnt["denominator_by_task"]["B1"], 2.0, places=12)
        self.assertAlmostEqual(rep_cnt["mean_norm_by_task"]["B1"], 0.2, places=6)

        cfg_w = PerFlowClipConfig(denominator_mode="per_task_weight_sum")
        _, rep_w = apply_per_flow_clip_order(
            {"B1": [[torch.tensor([0.1, 0.0])], [torch.tensor([0.3, 0.0])]]},
            cfg=cfg_w,
            task_sample_weights={"B1": [1.0, 3.0]},
        )
        self.assertAlmostEqual(rep_w["denominator_by_task"]["B1"], 4.0, places=12)
        self.assertAlmostEqual(rep_w["mean_norm_by_task"]["B1"], 0.25, places=6)

    def test_lagged_training_only_w10_ema_full_contract(self) -> None:
        cfg = W10AddrEMAConfig()
        self.assertAlmostEqual(cfg.decay, 0.9, places=12)
        sched = LaggedTrainingOnlyW10EMA(cfg)

        # 1) Training-only guards
        zero_cnts = {f: 1 for f in W10_FIELD_NAMES}
        zero_losses = {f: 0.0 for f in W10_FIELD_NAMES}
        for bad_split in ("dev", "val", "a_s2_val64", "confirm128", "blind64", "pub128", "eval"):
            with self.assertRaises(PermissionError):
                sched.update_after_train_step(zero_losses, zero_cnts, split=bad_split)
        with self.assertRaises(PermissionError):
            sched.update_after_train_step(zero_losses, zero_cnts, split="train", is_eval=True)

        # 2) Initial weights == Phase 0 normalized and sum to 1.0
        w0 = sched.current_weights()
        self.assertEqual(sched.phase, 0)
        self.assertAlmostEqual(sum(w0), 1.0, places=12)
        self.assertAlmostEqual(w0[0], 4.0 / 24.0, places=12)

        # 3) Lagged 1-step transition: step 1 sees small losses, still uses Phase-0 weights
        ev = None
        for _ in range(40):
            w_before = sched.current_weights()
            ev = sched.update_after_train_step(zero_losses, zero_cnts, split="a_s2_fit")
            self.assertEqual(list(w_before), ev["lagged_weights_used_this_step"])
            self.assertAlmostEqual(sum(ev["next_step_weights"]), 1.0, places=12)
            for wk in ev["next_step_weights"]:
                self.assertGreaterEqual(wk, cfg.weight_min - 1e-15)
                self.assertLessEqual(wk, cfg.weight_max + 1e-15)
            if ev["prev_phase"] == 0 and ev["next_phase"] == 1:
                # Transition step MUST have used Phase 0 weights on current step, Phase 1 on NEXT step!
                self.assertAlmostEqual(w_before[0], 4.0 / 24.0, places=12)
                self.assertAlmostEqual(ev["next_step_weights"][0], 1.0 / 2.25, places=12)
                break
        assert ev is not None
        self.assertEqual(sched.phase, 1)
        w1 = sched.current_weights()
        self.assertAlmostEqual(w1[0], 1.0 / 2.25, places=12)  # a = 44.44%
        self.assertAlmostEqual(w1[2], 1.0 / 2.25, places=12)  # b = 44.44%
        self.assertAlmostEqual(sum(w1) - w1[0] - w1[2], 0.25 / 2.25, places=12)  # rest = 11.11%

        # 4) Zero-target handling: skip_freeze leaves EMA untouched even when loss is None
        ema_before_zero = sched.ema_losses
        ev_z = sched.update_after_train_step(
            {f: None for f in W10_FIELD_NAMES},
            {f: 0 for f in W10_FIELD_NAMES},
            split="train",
        )
        self.assertTrue(ev_z["all_zero_target_step"])
        self.assertEqual(sched.ema_losses, ema_before_zero)
        self.assertEqual(sched.phase, 1)

        # 5) Loss clamp bounds + auto-rebound to Phase 0 on spike
        spike_losses = {f: 0.0 for f in W10_FIELD_NAMES}
        spike_losses["pipe_0"] = 999.0  # clamped to 50.0 -> EMA spikes > 0.05 -> rebound!
        ev_sp = sched.update_after_train_step(spike_losses, zero_cnts, split="train")
        self.assertIn("pipe_0", ev_sp["clamped_fields"])
        self.assertAlmostEqual(ev_sp["ema_losses_after"]["pipe_0"], 0.9 * ema_before_zero["pipe_0"] + 0.1 * 50.0, places=9)
        self.assertTrue(ev_sp["rebounded"])
        self.assertEqual(sched.phase, 0)

        # 6) Exact restart (`resume_exact`) and config-mismatch fail-closed
        saved = sched.state_dict()
        assert_finite_json(saved)
        sched2 = LaggedTrainingOnlyW10EMA(cfg)
        sched2.handle_restart(saved)
        self.assertEqual(sched2.phase, sched.phase)
        self.assertEqual(sched2.step_count, sched.step_count)
        self.assertEqual(sched2.ema_losses, sched.ema_losses)
        self.assertEqual(sched2.current_weights(), sched.current_weights())

        cfg_diff = W10AddrEMAConfig(half_life_steps=10.0)
        with self.assertRaises(ValueError):
            LaggedTrainingOnlyW10EMA(cfg_diff).handle_restart(saved)

        # 7) Explicit reset_to_init policy
        cfg_reset = W10AddrEMAConfig(restart_policy="reset_to_init")
        sched_r = LaggedTrainingOnlyW10EMA(cfg_reset)
        sched_r.update_after_train_step(zero_losses, zero_cnts, split="train")
        sched_r.handle_restart()
        self.assertEqual(sched_r.phase, 0)
        self.assertEqual(sched_r.ema_losses["a"], cfg_reset.init_ema_loss)

        # 8) Box-simplex extreme projection preserves bounds and exact sum
        proj = _project_box_simplex([100.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], low=0.02, high=0.50)
        self.assertAlmostEqual(sum(proj), 1.0, places=12)
        self.assertTrue(all(0.02 - 1e-12 <= x <= 0.50 + 1e-12 for x in proj))

    def test_dot58_optimization_diagnostics(self) -> None:
        b98 = adamw_beta2_half_life(0.98)
        b999 = adamw_beta2_half_life(0.999)
        self.assertTrue(b98["diagnostic_only_not_causal_evidence"])
        self.assertAlmostEqual(b98["half_life_steps"], 34.309618, places=4)
        self.assertAlmostEqual(b999["half_life_steps"], 692.800506, places=4)

        wsd = wsd_lr_segment_integrals(512)
        self.assertEqual(wsd["plateau_end_step"], 410)
        self.assertAlmostEqual(wsd["total_lr_integral"], wsd["warmup_lr_integral"] + wsd["plateau_lr_integral"] + wsd["cooldown_lr_integral"], places=12)

        self.assertAlmostEqual(rslora_scaling(16), 1.0, places=12)
        self.assertAlmostEqual(rslora_scaling(32), 4.0 / math.sqrt(32.0), places=12)

        rows = active_lora_q_rows_summary(rank=16, gate_isolated=True)
        self.assertEqual(rows["nominal_params"], 3_145_728)
        self.assertEqual(rows["dead_q_gate_b_params"], 524_288)
        self.assertEqual(rows["active_params"], 2_621_440)


class TestSwiGLUDtypeExitBench(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_bf16_half_ulp_scales_with_magnitude(self) -> None:
        for mag, exp_half in ((0.125, 2.0 ** -11), (1.0, 2.0 ** -8), (4.0, 2.0 ** -6), (16.0, 2.0 ** -4)):
            info = bf16_ulp_and_half_ulp(mag)
            self.assertAlmostEqual(info["bf16_half_ulp_analytic"], exp_half, places=12)
            self.assertAlmostEqual(info["bf16_half_ulp_torch_nextafter"], exp_half, places=12)

    def test_matched_exit_dtype_benchmark_cross_terms_and_json(self) -> None:
        report = run_benchmark(DEFAULT_REGIMES, n_rows=64, d_ff=32, d_out=8, seed=20261219)
        assert_finite_json(report)
        by_name = {e["regime"]["name"]: e for e in report["regimes"]}

        # Early LoRA unit-base deadzone: pure BF16 kills cross-term & grads; FP32-fused-BF16-exit retains!
        early = by_name["early_lora_unit_base"]["arms"]
        pure = early["pure_bf16"]
        fused_bf16 = early["fp32_fused_bf16_exit"]
        fused_bf16in = early["fp32_fused_bf16_exit_bf16in"]
        fp32_exit = early["fp32_exit"]

        self.assertEqual(pure["exit_dtype"], "torch.bfloat16")
        self.assertEqual(fused_bf16["exit_dtype"], "torch.bfloat16")
        self.assertEqual(fused_bf16in["exit_dtype"], "torch.bfloat16")
        self.assertEqual(fp32_exit["exit_dtype"], "torch.float32")

        self.assertGreater(pure["cross_term_factored_vs_fp64"]["exact_zero_rate"], 0.99)
        # Forward rounding (g0+dg == g0) zeroes dL/ddu identically via (SiLU(g0+dg)-SiLU(g0)),
        # while dL/ddg uses silu'(g0+dg) ~ silu'(g0) directly and stays nonzero at a stale point.
        self.assertGreater(pure["grad_cross_factored_du_vs_fp64"]["exact_zero_rate"], 0.99)
        # Factored FP32-fused-then-BF16-exit retains cross-terms & grads at the SAME BF16 exit dtype!
        self.assertLess(fused_bf16["cross_term_factored_vs_fp64"]["exact_zero_rate"], 0.05)
        self.assertLess(fused_bf16["cross_term_factored_vs_fp64"]["rel_l2_err"], 0.05)
        self.assertLess(fused_bf16["grad_cross_factored_du_vs_fp64"]["exact_zero_rate"], 0.01)
        self.assertLess(fused_bf16["grad_cross_factored_dg_vs_fp64"]["exact_zero_rate"], 0.01)
        self.assertLess(fused_bf16in["cross_term_factored_vs_fp64"]["exact_zero_rate"], 0.05)
        self.assertLess(
            fused_bf16["down_proj_cross_factored_vs_fp64"]["rel_l2_err"],
            0.05 * pure["down_proj_cross_factored_vs_fp64"]["rel_l2_err"],
        )
        # Naive 4-point mixed difference hits FP32's own ~6e-8 half-ULP at |g0|~1.0, |dg|=1e-4
        self.assertGreater(fp32_exit["cross_term_4pt_vs_fp64"]["rel_l2_err"], 1.0)
        self.assertGreater(fused_bf16["cross_term_4pt_vs_fp64"]["exact_zero_rate"], 0.50)
        # Contrasts re-centered down_proj exit vs additive large-base BF16 exit
        self.assertGreater(fused_bf16["additive_exit_diff_vs_base"]["exact_zero_rate"], 0.99)

        # Well above half-ULP: pure BF16 mostly survives (~18% zero from Gaussian tails & negative-g0 slope),
        # while FP32-fused-then-BF16-exit retains >99% and achieves >10x lower relative L2 error.
        sup = by_name["super_ulp_unit_base"]["arms"]
        self.assertLess(sup["pure_bf16"]["cross_term_factored_vs_fp64"]["exact_zero_rate"], 0.25)
        self.assertLess(sup["fp32_fused_bf16_exit"]["cross_term_factored_vs_fp64"]["exact_zero_rate"], 0.01)
        self.assertLess(sup["pure_bf16"]["cross_term_factored_vs_fp64"]["rel_l2_err"], 0.25)
        self.assertLess(
            sup["fp32_fused_bf16_exit"]["cross_term_factored_vs_fp64"]["rel_l2_err"],
            0.1 * sup["pure_bf16"]["cross_term_factored_vs_fp64"]["rel_l2_err"],
        )

        # Verify pure-LF finite JSON persistence roundtrip
        with tempfile.TemporaryDirectory() as td:
            out_path = Path(td) / "bench.json"
            write_finite_json(out_path, report)
            raw = out_path.read_bytes()
            self.assertNotIn(b"\r", raw)
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
            loaded = json.loads(raw.decode("utf-8"))
            assert_finite_json(loaded)


class TestLiveHostBatchVsSerial6Criterion(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    @staticmethod
    def _make_mock_bundle_with_lora(
        *,
        dtype: torch.dtype = torch.float32,
        nonzero_lora_b: bool = True,
        seed: int = 20261219,
    ):
        from research.stage20_rcg_rnd.lora_cache_s20 import (
            build_mock_host_bundle,
            collect_s20_lora_params,
            inject_s20_lora,
        )

        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=dtype, seed=seed)
        inject_s20_lora(bundle.model, init_seed=seed + 11, rank=4, alpha=8.0, isolate_q_gate=True)
        if nonzero_lora_b:
            gen = torch.Generator(device="cpu").manual_seed(seed + 29)
            with torch.no_grad():
                for name, p in collect_s20_lora_params(bundle.model):
                    if name.endswith(".lora_B"):
                        p.copy_(torch.randn(p.shape, generator=gen, dtype=torch.float32) * 0.02)
        return bundle

    @staticmethod
    def _make_mixed_len_views(tokenizer):
        from research.stage20_rcg_rnd.lora_cache_s20 import render_s20_chat_segments
        from research.stage22_host_1a.train_eval_s22a import S22ATFViewSpec

        specs = [
            ("v0_sum", "SUM", "SIG_BLOCK_A_001", "Bindings: Cedar=S0 Maple=S1\nTask: SUM\nReply:", "1|2|3|0|A", (10,)),
            ("v1_sign", "SIGN", "SIG_BLOCK_B_00002", "Bindings: Cedar=S0\nTask: SIGN\nReply:", "A", (2,)),
            ("v2_sum", "SUM", "SIG_BLOCK_C_0000003", "Bindings: Birch=S0 Aspen=S1 Pine=S2\nTask: SUM\nReply:", "0|3|3|1|B", (10,)),
            ("v3_jump", "JUMP", "SIG_D", "Bindings: Oak=S0\nTask: JUMP\nA=CLEAN\nReply:", "B", (2,)),
        ]
        views = []
        eos_id = int(tokenizer.eos_token_id)
        for qid, task, sig_txt, suf_txt, truth, _ in specs:
            p_ids, sig_ids, s_ids = render_s20_chat_segments(tokenizer, user_suffix=suf_txt, signal_text=sig_txt)
            assert sig_ids is not None
            t_ids = tuple([int(x) for x in tokenizer.encode(truth, add_special_tokens=False)] + [eos_id])
            w_val = 1.0 / float(len(t_ids))
            views.append(
                S22ATFViewSpec(
                    p_ids=tuple(p_ids),
                    sig_ids=tuple(sig_ids),
                    s_ids=tuple(s_ids),
                    target_ids=t_ids,
                    gold_prefix_ids=t_ids[:-1],
                    weights=tuple(w_val for _ in t_ids),
                    task_type=task,
                    flow_name=task,
                    query_id=qid,
                    state_sha256="deadbeef" * 8,
                )
            )
        return views

    def test_live_host_6criterion_fp32_mock_passes_and_restores_weights(self) -> None:
        from research.stage20_rcg_rnd.lora_cache_s20 import (
            collect_s20_lora_params,
            hash_lora_snapshot,
            snapshot_s20_lora_weights,
        )

        for nonzero_b in (False, True):
            bundle = self._make_mock_bundle_with_lora(dtype=torch.float32, nonzero_lora_b=nonzero_b)
            # Attach sentinel gradient on first LoRA param to verify exact grad restoration too
            named_lora = collect_s20_lora_params(bundle.model)
            sentinel_grad = torch.full_like(named_lora[0][1], 0.12345)
            named_lora[0][1].grad = sentinel_grad.clone()
            sha_before = hash_lora_snapshot(snapshot_s20_lora_weights(bundle.model))
            views = self._make_mixed_len_views(bundle.tokenizer)

            res = certify_live_host_batch_vs_serial_6criterion(
                bundle,
                views,
                batch_size=4,
                gate_mode="prefix_latched",
                verify_prefix_cache=True,
            )
            assert_finite_json(res)
            self.assertFalse(res["is_synthetic_toy"])
            self.assertTrue(res["host_model_verified"])
            self.assertEqual(res["device"], "cpu")
            self.assertEqual(res["compute_dtype"], "torch.float32")
            self.assertEqual(res["batch_size"], 4)
            self.assertEqual(
                res["serial_reference_mode"],
                {"micro_batch_size": 1, "use_prefix_cache": False, "use_batched_kernel": False},
            )
            self.assertTrue(res["all_passed"], msg=f"nonzero_b={nonzero_b} failed: {res['failure_reasons']}")
            self.assertEqual(res["recommended_mode"], "BATCHED_CACHED")
            self.assertTrue(res["lora_weights_restored_exact"])
            self.assertEqual(res["failure_reasons"], [])
            for ck in (
                "1_target_and_mask_byte_identity",
                "2_answer_logit_max_abs_diff",
                "3_loss_scalar_abs_diff",
                "4_lora_gradient_parity",
                "5_single_step_adamw_delta",
                "6_prefix_cache_immutability_and_decode_parity",
            ):
                self.assertTrue(res["criteria"][ck]["passed"], msg=f"{ck} failed: {res['criteria'][ck]}")
            self.assertGreaterEqual(res["criteria"]["4_lora_gradient_parity"]["cos_sim"], 0.9999)
            self.assertTrue(res["criteria"]["6_prefix_cache_immutability_and_decode_parity"]["parent_cache_intact"])
            self.assertTrue(res["criteria"]["6_prefix_cache_immutability_and_decode_parity"]["argmax_exact_match"])

            sha_after = hash_lora_snapshot(snapshot_s20_lora_weights(bundle.model))
            self.assertEqual(sha_after, sha_before)
            self.assertTrue(torch.equal(named_lora[0][1].grad, sentinel_grad))
            self.assertIsNone(named_lora[1][1].grad)

    def test_live_host_6criterion_bf16_mock_and_fail_closed_fallback(self) -> None:
        from research.stage20_rcg_rnd.lora_cache_s20 import hash_lora_snapshot, snapshot_s20_lora_weights

        bf16_cfg, bf16_logit_tol, bf16_loss_tol = build_live_host_parity_config(torch.bfloat16)
        self.assertEqual(bf16_cfg.cos_min, 0.999)
        self.assertEqual(bf16_logit_tol, 0.25)
        self.assertEqual(bf16_loss_tol, 0.05)

        bundle = self._make_mock_bundle_with_lora(dtype=torch.bfloat16, nonzero_lora_b=True)
        sha_before = hash_lora_snapshot(snapshot_s20_lora_weights(bundle.model))
        views = self._make_mixed_len_views(bundle.tokenizer)
        res = certify_live_host_batch_vs_serial_6criterion(
            bundle,
            views,
            batch_size=4,
            gate_mode="prefix_latched",
            verify_prefix_cache=True,
        )
        assert_finite_json(res)
        self.assertFalse(res["is_synthetic_toy"])
        self.assertTrue(res["host_model_verified"])
        self.assertEqual(res["compute_dtype"], "torch.bfloat16")
        self.assertEqual(
            res["recommended_mode"],
            "BATCHED_CACHED" if res["all_passed"] else "SERIAL_B1_UNCACHED",
        )
        self.assertTrue(res["lora_weights_restored_exact"])
        self.assertEqual(hash_lora_snapshot(snapshot_s20_lora_weights(bundle.model)), sha_before)

        # Fail-closed check: impossible logit tolerance must force SERIAL_B1_UNCACHED & restore weights
        bundle_fp32 = self._make_mock_bundle_with_lora(dtype=torch.float32, nonzero_lora_b=True)
        sha_fp_before = hash_lora_snapshot(snapshot_s20_lora_weights(bundle_fp32.model))
        views_fp = self._make_mixed_len_views(bundle_fp32.tokenizer)
        res_fail = certify_live_host_batch_vs_serial_6criterion(
            bundle_fp32,
            views_fp,
            batch_size=4,
            gate_mode="prefix_latched",
            verify_prefix_cache=True,
            logit_max_abs_tol=-1.0,
        )
        assert_finite_json(res_fail)
        self.assertFalse(res_fail["all_passed"])
        self.assertEqual(res_fail["recommended_mode"], "SERIAL_B1_UNCACHED")
        self.assertFalse(res_fail["criteria"]["2_answer_logit_max_abs_diff"]["passed"])
        self.assertFalse(res_fail["criteria"]["6_prefix_cache_immutability_and_decode_parity"]["passed"])
        self.assertTrue(res_fail["lora_weights_restored_exact"])
        self.assertEqual(hash_lora_snapshot(snapshot_s20_lora_weights(bundle_fp32.model)), sha_fp_before)

    def test_live_host_6criterion_frozen_gate_skip_cache_and_validation(self) -> None:
        from research.stage20_rcg_rnd.lora_cache_s20 import build_mock_host_bundle

        bundle_no_lora = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        views = self._make_mixed_len_views(bundle_no_lora.tokenizer)
        with self.assertRaises(ValueError):
            certify_live_host_batch_vs_serial_6criterion(bundle_no_lora, views, batch_size=4)

        bundle = self._make_mock_bundle_with_lora(dtype=torch.float32, nonzero_lora_b=True)
        with self.assertRaises(ValueError):
            certify_live_host_batch_vs_serial_6criterion(bundle, views[:2], batch_size=4)

        res_frozen = certify_live_host_batch_vs_serial_6criterion(
            bundle,
            views,
            batch_size=4,
            gate_mode="frozen",
            verify_prefix_cache=False,
        )
        assert_finite_json(res_frozen)
        self.assertTrue(res_frozen["all_passed"], msg=f"frozen failed: {res_frozen['failure_reasons']}")
        self.assertFalse(res_frozen["prefix_cache_verified"])
        self.assertTrue(res_frozen["criteria"]["6_prefix_cache_immutability_and_decode_parity"]["skipped"])
        self.assertEqual(res_frozen["recommended_mode"], "BATCHED_CACHED")

    def test_f1_unified_collector_p0_act_and_active_only_qproj_nonzero_lora_b_and_restore(self) -> None:
        from research.stage20_rcg_rnd.lora_cache_s20 import build_mock_host_bundle, hash_lora_snapshot
        from research.stage22_host_1a_v2.train_eval_s22a_v2 import inject_s22a_v2_lora
        from research.stage22_l4_engine.l4_accel_primitives import (
            ActiveOnlyQProjLoRA,
            ActiveOnlyQProjLoRALinear,
            inject_l4_lora,
        )

        self.assertIs(ActiveOnlyQProjLoRALinear, ActiveOnlyQProjLoRA)

        # (1) P0ActLoRALinear (q_proj) + S20PrefixLatchedLoRALinear (k/v/o) on 8-layer host -> exact 64 tensors!
        bundle_8l = build_mock_host_bundle(hidden_size=32, num_layers=8, dtype=torch.float32, seed=22141)
        inject_s22a_v2_lora(bundle_8l.model, init_seed=22100, rank=4, p0_act_active_q_only=True, isolate_q_gate=True)
        unified_8l = collect_unified_lora_params(bundle_8l.model)
        self.assertEqual(len(unified_8l), 64)
        q_names_8l = [n for n, _ in unified_8l if ".q_proj." in n]
        self.assertEqual(len(q_names_8l), 16)
        # Confirm fresh-init lora_B == 0.0 before cert
        for n, p in unified_8l:
            if n.endswith(".lora_B"):
                self.assertEqual(float(p.detach().abs().max().item()), 0.0)

        sha_before_8l = hash_lora_snapshot(snapshot_unified_lora_weights(bundle_8l.model))
        views_8l = self._make_mixed_len_views(bundle_8l.tokenizer)
        res_8l = certify_live_host_batch_vs_serial_6criterion(
            bundle_8l,
            views_8l,
            batch_size=4,
            gate_mode="prefix_latched",
            verify_prefix_cache=True,
        )
        assert_finite_json(res_8l)
        self.assertTrue(res_8l["all_passed"], msg=f"8L P0_act failed: {res_8l['failure_reasons']}")
        self.assertTrue(res_8l["c1_to_c5_passed"])
        self.assertTrue(res_8l["c6_passed"])
        self.assertEqual(res_8l["recommended_execution_mode"], "BATCHED_CACHED")
        self.assertEqual(res_8l["n_lora_params_certified"], 64)
        self.assertTrue(res_8l["nonzero_lora_b_probe"])
        self.assertTrue(res_8l["nonzero_lora_b_perturbation_applied"])
        self.assertEqual(res_8l["nonzero_lora_b_probe_seed"], NONZERO_LORA_B_PROBE_SEED)
        self.assertAlmostEqual(res_8l["nonzero_lora_b_probe_std"], NONZERO_LORA_B_PROBE_STD, places=12)
        self.assertEqual(res_8l["criteria"]["4_lora_gradient_parity"]["n_nonzero_grad_params"], 64)
        self.assertTrue(res_8l["lora_weights_restored_exact"])
        self.assertEqual(res_8l["lora_weights_sha256_before"], sha_before_8l)
        self.assertEqual(res_8l["lora_weights_sha256_after"], sha_before_8l)
        # Q1 -> Q6 4-field bridge (verified against live Q6 consumer schema contract)
        self.assertEqual(res_8l["schema"], LIVE_HOST_6CRITERION_PARITY_SCHEMA)
        self.assertIs(res_8l["is_mock"], True)
        self.assertIs(res_8l["synthetic_cpu_only"], False)
        self.assertIsInstance(res_8l["backend_tuple"], dict)
        with tempfile.TemporaryDirectory() as td:
            p_rec = Path(td) / "live_parity.json"
            write_finite_json(p_rec, res_8l)
            from research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline import verify_live_q14_parity_receipt
            from research.stage22_l4_engine.l4_accel_primitives import lock_backend_tuple

            q6_check = verify_live_q14_parity_receipt(
                p_rec,
                expected_backend_tuple=lock_backend_tuple("cpu"),
                mock=True,
            )
            self.assertTrue(q6_check["live_host_6criterion_certified"])
            self.assertEqual(q6_check["selected_mode"], "BATCHED_CACHED")
        # Verify lora_B is bit-exact 0.0 again after exit
        for n, p in collect_unified_lora_params(bundle_8l.model):
            if n.endswith(".lora_B"):
                self.assertEqual(float(p.detach().abs().max().item()), 0.0)

        # (2) ActiveOnlyQProjLoRALinear + RSLaRAS20LoRALinear on 2-layer host -> all 16 tensors certified
        bundle_l4 = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32, seed=22142)
        inject_l4_lora(bundle_l4.model, init_seed=22100, rank=4, q_gate_mode="p0_act_compact")
        unified_l4 = collect_unified_lora_params(bundle_l4.model)
        self.assertEqual(len(unified_l4), 16)
        self.assertEqual(len([n for n, _ in unified_l4 if ".q_proj." in n]), 4)
        sha_before_l4 = hash_lora_snapshot(snapshot_unified_lora_weights(bundle_l4.model))
        views_l4 = self._make_mixed_len_views(bundle_l4.tokenizer)
        res_l4 = certify_live_host_batch_vs_serial_6criterion(
            bundle_l4,
            views_l4,
            batch_size=4,
            gate_mode="prefix_latched",
            verify_prefix_cache=True,
        )
        assert_finite_json(res_l4)
        self.assertTrue(res_l4["all_passed"], msg=f"L4 ActiveOnlyQProj failed: {res_l4['failure_reasons']}")
        self.assertEqual(res_l4["n_lora_params_certified"], 16)
        self.assertTrue(res_l4["nonzero_lora_b_probe"])
        self.assertEqual(res_l4["criteria"]["4_lora_gradient_parity"]["n_nonzero_grad_params"], 16)
        self.assertTrue(res_l4["lora_weights_restored_exact"])
        self.assertEqual(hash_lora_snapshot(snapshot_unified_lora_weights(bundle_l4.model)), sha_before_l4)

        # (3) Full-dim gate-isolated legacy_masked builds exact zero_masks
        bundle_mask = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32, seed=22143)
        inject_l4_lora(bundle_mask.model, init_seed=22100, rank=4, q_gate_mode="legacy_masked")
        res_mask = certify_live_host_batch_vs_serial_6criterion(
            bundle_mask,
            self._make_mixed_len_views(bundle_mask.tokenizer),
            batch_size=4,
            gate_mode="prefix_latched",
            verify_prefix_cache=False,
        )
        self.assertTrue(res_mask["all_passed"], msg=f"legacy_masked failed: {res_mask['failure_reasons']}")
        self.assertEqual(len(res_mask["criteria"]["4_lora_gradient_parity"]["zero_mask_keys"]), 2)

    def test_f3_c6_only_failure_emits_batched_b4_uncached_and_bf16_margin_tie_filter(self) -> None:
        from types import SimpleNamespace
        from unittest import mock as umock

        from research.stage20_rcg_rnd.lora_cache_s20 import build_mock_host_bundle
        from research.stage22_host_1a_v2.train_eval_s22a_v2 import inject_s22a_v2_lora

        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32, seed=22144)
        inject_s22a_v2_lora(bundle.model, init_seed=22100, rank=4, p0_act_active_q_only=True, isolate_q_gate=True)
        views = self._make_mixed_len_views(bundle.tokenizer)

        fake_c6_fail = {
            "checked": True,
            "skipped": False,
            "passed": False,
            "query_id": views[0].query_id,
            "parent_cache_sha256": "0" * 64,
            "parent_cache_intact": True,
            "cached_gen_ids": [1, 2],
            "uncached_argmax_ids": [1, 3],
            "argmax_exact_match": False,
            "argmax_margin_aware_passed": False,
            "margin_tie_flips": [],
            "n_margin_tie_flips": 0,
            "bf16_margin_tie_tol": 2e-4,
            "max_step_logit_abs_diff": 0.5,
            "min_top1_top2_margin": 1.2,
            "tol": 1e-4,
            "reasons": ["decode_argmax_mismatch: cached=[1, 2] vs uncached=[1, 3]"],
        }
        with umock.patch(
            "research.stage22_parity_strict.batch_gradient_cert._greedy_fork_vs_uncached_serial_check",
            return_value=fake_c6_fail,
        ):
            res_b4 = certify_live_host_batch_vs_serial_6criterion(
                bundle,
                views,
                batch_size=4,
                gate_mode="prefix_latched",
                verify_prefix_cache=True,
            )
        assert_finite_json(res_b4)
        self.assertTrue(res_b4["c1_to_c5_passed"])
        self.assertFalse(res_b4["c6_passed"])
        self.assertFalse(res_b4["all_passed"])
        self.assertEqual(res_b4["recommended_execution_mode"], "BATCHED_B4_UNCACHED")
        self.assertEqual(res_b4["recommended_mode"], "BATCHED_B4_UNCACHED")
        self.assertEqual(res_b4["selected_mode"], "BATCHED_B4_UNCACHED")
        self.assertTrue(res_b4["lora_weights_restored_exact"])

        # certify_or_fallback routes to BATCHED_B4_UNCACHED when uncached_batched_fn is supplied
        mode_3, val_3, _ = certify_or_fallback(
            cert_fn=lambda: res_b4,
            candidate_fn=lambda: "CACHED",
            uncached_batched_fn=lambda: "B4_UNCACHED",
            serial_fn=lambda: "SERIAL",
        )
        self.assertEqual(mode_3, "BATCHED_B4_UNCACHED")
        self.assertEqual(val_3, "B4_UNCACHED")

        # BF16 margin-aware C6 tie filter:
        # (a) Exact tie with margin <= 2*tol (0.04 <= 0.50) and diff <= tol (0.05 <= 0.25) -> PASSES and logs flip
        # (b) Mismatch with margin > 2*tol (1.0 > 0.50) -> FAILS CLOSED!
        for case_name, margin_val, shift_val, expect_pass in (
            ("bf16_near_tie_allowed", 0.04, 0.06, True),
            ("bf16_large_margin_fails_closed", 1.0, 1.1, False),
        ):
            b_bf16 = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.bfloat16, seed=22145)
            inject_s22a_v2_lora(b_bf16.model, init_seed=22100, rank=4, p0_act_active_q_only=True, isolate_q_gate=True)
            v_bf16 = self._make_mixed_len_views(b_bf16.tokenizer)[1]  # 2-token SIGN view
            orig_fwd = b_bf16.model.forward

            def _wrapped_fwd(*args, _orig=orig_fwd, _m=margin_val, _s=shift_val, **kwargs):
                out = _orig(*args, **kwargs)
                # Force deterministic top-2 logits on last position: token 10 vs token 11
                logits = out.logits.clone()
                logits[:, -1, :] = -10.0
                if kwargs.get("use_cache", False) and (
                    kwargs.get("past_key_values") is not None or kwargs.get("cache") is not None
                ):
                    logits[:, -1, 10] = 5.0
                    logits[:, -1, 11] = 5.0 - _m + _s  # cached picks token 11
                else:
                    logits[:, -1, 10] = 5.0
                    logits[:, -1, 11] = 5.0 - _m  # uncached picks token 10 (margin = _m)
                return SimpleNamespace(
                    logits=logits,
                    past_key_values=getattr(out, "past_key_values", None),
                    cache=getattr(out, "cache", None),
                )

            with umock.patch.object(b_bf16.model, "forward", side_effect=_wrapped_fwd):
                c6_rep = _greedy_fork_vs_uncached_serial_check(
                    b_bf16,
                    v_bf16,
                    gate_mode="prefix_latched",
                    max_logit_tol=0.25,
                )
            assert_finite_json(c6_rep)
            self.assertEqual(c6_rep["passed"], expect_pass, msg=f"{case_name} unexpected result: {c6_rep}")
            self.assertFalse(c6_rep["argmax_exact_match"])
            if expect_pass:
                self.assertTrue(c6_rep["argmax_margin_aware_passed"])
                self.assertGreaterEqual(c6_rep["n_margin_tie_flips"], 1)
            else:
                self.assertFalse(c6_rep["argmax_margin_aware_passed"])


if __name__ == "__main__":
    unittest.main()
