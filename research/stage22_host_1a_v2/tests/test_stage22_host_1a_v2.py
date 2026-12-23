"""Fast CPU unit & mock E2E test suite for Track 1A Stack v2 (`stage22_host_1a_v2`).

Uses `torch.set_num_threads(1)` for fast deterministic CPU execution.
Verifies:
1. Balanced `1:1:1 {T1, T2, T12}` counterfactuals, random-Z4 `page_a` (`H = ln 4 = 1.3863` nats),
   forced `b == 2` stratum, disjoint `a_s2_val64`, and signed-decimal-only multi-SNR `g=0` guard.
2. Per-task L2 cap `tau_flow=0.50` protects `post_C` under a `26.15` orthogonal `B2-jump` spike
   (no upward boosting on converged `B1`), followed by post-sum global clip `1.0`.
3. Dynamic EMA `W_10^addr` (`a=b=44.44%`, rest `11.11%`) Phase-0->Phase-1 transition + rebound
   when any field `ema > 0.05`, plus `W_2` stage rule (`(0.95,0.05)` in `a_s1`, `(0.5,0.5)` in `a_d0r`/`a_s2`).
4. `WSD-512` post-s150 LR mass > `10x` Cosine-256 (`12.77x`), `PlatCos` fallback trigger when
   `ema['a']` variance > `0.35`, and blind `a_s2_val64`-only branch selection.
5. Fixed `rsLoRA` scaling (`4.0 / sqrt(16) == 1.0`, NEVER `4.0`), `P0_act` active-only
   `lora_B_q[active_out, r]` equivalence to masked `S20PrefixLatchedLoRALinear`, exact `0.0` bypass,
   and mutual exclusivity with `isolate_q_gate=False`.
6. Fail-closed gates:
   - live `c63_a_s1` (`1/40`, `drop=-0.025`, `gold_logit_delta=-0.0015625`) -> `FORMAT_INIT_ONLY` + `VACUOUS_SIGNAL_BLIND`,
   - grounded `A-S1` -> `PASS_SIGNAL_GROUNDED`,
   - `(9/16, 25/32)` -> `STOP_ADDRESS`,
   - `CLEAN`-only memorizer -> `STOP_MEMORIZER_TRAP`,
   - exposure-bias divergence -> `STOP_EXPOSURE_BIAS`,
   - 3-seed `A-D0R` and `A-S2` gates.
7. Right-padded `B=4` micro-batch parity vs serial `B=1` (`cos_sim >= 0.9999`), `cos(g_a, g_b)`
   telemetry, 5-replay diagnostic clamp (incl. recomputed `truth_cf` on `legal_wrong_A`), and
   `--ckpt-every` / `--resume` roundtrip + strict `A-D0R -> A-S2` isolation veto.
8. Mock E2E `A-S1 -> A-D0R -> A-S2` finishing cleanly with `0` errors + package hygiene checks.
"""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import numpy as np
import torch
import torch.nn.functional as F

torch.set_num_threads(1)

from research.stage20_rcg_rnd.lora_cache_s20 import (
    build_causal_gate_mask,
    build_mock_host_bundle,
    collect_s20_lora_params,
    inject_s20_lora,
    modality_gate_context,
    resolve_primary_eos_id,
    verify_deceptive_text_native_bypass_s20,
)
from research.stage20_rcg_rnd.losses_rollin_s20 import W_10_SUM_FRAME
from research.stage22_host_1a.data_s22a import derive_s22a_digest

from .. import (
    S22A_V2_1_DOMAIN_PREFIX,
    S22A_V2_DOMAIN_PREFIX,
    S22A_V2_OFFICIAL_ROOT_GATE_METRIC,
    S22A_V2_P0_ACT_PARAM_COUNT_4B,
    S22A_V2_W10_ADDR_RAW,
)
from ..data_s22a_v2 import (
    audit_s22a_v2_b2_comp_entropy,
    audit_s22a_v2_isolation,
    audit_s22a_v2_s2_balance,
    build_a_s2_v2_1_dev_manifest,
    build_s22a_v2_1_multisnr_offaxis_pools,
    build_s22a_v2_1_val64_stress,
    build_s22a_v2_d0r_manifest,
    build_s22a_v2_dev_gate64,
    build_s22a_v2_four_flow_step_batches,
    build_s22a_v2_multisnr_g0_pools,
    build_s22a_v2_s2_pools,
    build_s22a_v2_s2_val64,
    compute_snr_coupled_offaxis_max_deg,
    derive_s22a_v2_digest,
    resample_b2_comp_pair_page_a_z4,
    validate_multisnr_codec,
)
from ..train_eval_s22a_v2 import (
    DynamicEMAFieldWeighter,
    P0ActLoRALinear,
    S22AV2TrainConfig,
    WSDController,
    build_s22a_v2_tf_view,
    cap_and_sum_flow_grads,
    classify_a_d0r_stop_status_v2,
    cmd_preflight_v2,
    cmd_run_a_d0r_v2,
    cmd_run_a_s1_v2,
    cmd_run_a_s2_v2,
    collect_s22a_v2_lora_params,
    compare_wsd_vs_cosine256_lr_mass,
    evaluate_a_d0r_3seed_gate,
    evaluate_a_s1_gate_v2,
    evaluate_a_s2_gate_v2,
    evaluate_s22a_v2_1_val64_stress,
    evaluate_s22a_v2_5replay_clamp,
    evaluate_s22a_v2_independent_t12,
    evaluate_s22a_v2_per_view_ce,
    forward_s22a_v2_tf_logits_batched,
    get_w2_for_stage,
    inject_s22a_v2_lora,
    load_verified_v2_checkpoint,
    normalized_w10_addr_weights,
    platcos_lr_schedule,
    resolve_q_gate_mode,
    rslora_scaling_v2,
    select_wsd_branch_blind,
    validate_q_gate_flags,
    wsd_lr_schedule,
)

PKG_ROOT = Path(__file__).resolve().parents[1]


class TestStage22Host1AV2(unittest.TestCase):
    def test_01_data_111_balance_random_z4_forced_b2_val64_and_multisnr(self) -> None:
        # Domain disjointness vs V1
        self.assertEqual(S22A_V2_DOMAIN_PREFIX, "EMFF_STAGE22_HOST_1A_V2")
        self.assertNotEqual(
            derive_s22a_v2_digest("preflight", "B1", 0, "master"),
            derive_s22a_digest("preflight", "B1", 0, "master"),
        )

        # A-D0R v2: exact 1:1:1 {T1, T2, T12} + exact Z4 entropy ln(4) + forced b==2 stratum
        d0r = build_s22a_v2_d0r_manifest("a_d0r_fit", n_roots=16, random_z4_page_a=True, verify_oracles=True)
        ent = d0r["b2_comp_entropy_audit"]
        self.assertTrue(ent["passed"])
        self.assertTrue(ent["op_exact_111"])
        self.assertEqual(ent["op_counts"], {"T1": 32, "T2": 32, "T12": 32})
        self.assertTrue(ent["t12_all_flip_both"])
        self.assertAlmostEqual(ent["page_a_H_a_nats"], math.log(4.0), places=3)
        self.assertAlmostEqual(ent["page_a_H_b_nats"], math.log(4.0), places=3)
        self.assertGreater(ent["page_a_H_b_given_a_nats"], 1.30)
        self.assertGreater(ent["b_eq_2_count_page_a"], 0)
        self.assertGreater(ent["b_eq_2_count_page_b"], 0)

        # 4-view eval + forced b==2 stratum
        v4_ops = [it.view_op for it in d0r["eval_4view_sum_items"]]
        self.assertEqual({op: v4_ops.count(op) for op in ("CLEAN", "T1", "T2", "T12")}, {"CLEAN": 32, "T1": 32, "T2": 32, "T12": 32})
        self.assertTrue(all(it.is_b_eq_2 and int(it.query.truth_fields["b"]) == 2 for it in d0r["forced_b2_sum_items"]))
        fb2_ops = [it.view_op for it in d0r["forced_b2_sum_items"]]
        self.assertEqual({op: fb2_ops.count(op) for op in ("CLEAN", "T1", "T2", "T12")}, {"CLEAN": 32, "T1": 32, "T2": 32, "T12": 32})

        # Verify per-epoch random-Z4 resampling passes dual oracles
        rs = resample_b2_comp_pair_page_a_z4(
            d0r["train_pools"]["B2-comp"][0], epoch=1, split="a_d0r_fit", da_override=2, db_override=3, verify_oracles=True
        )
        self.assertEqual(
            (int(rs.query_a.truth_fields["a"]) - int(d0r["train_pools"]["B2-comp"][0].query_a.truth_fields["a"])) % 4,
            2,
        )
        self.assertEqual(
            (int(rs.query_a.truth_fields["b"]) - int(d0r["train_pools"]["B2-comp"][0].query_a.truth_fields["b"])) % 4,
            3,
        )

        # A-S2 v2: 192 roots (divisible by 64, 3, and 16) -> exact 64-combo Fin-4 + exact 1:1:1 + exact H=ln(4)
        s2_pools_64 = build_s22a_v2_s2_pools("a_s2_fit", n_per_flow=64, random_z4_page_a=True, verify_oracles=True)
        bal_64 = audit_s22a_v2_s2_balance(s2_pools_64)
        self.assertTrue(bal_64["b2_comp_exact_64_balanced"])
        self.assertEqual(bal_64["b2_comp_combos_present"], 64)
        self.assertEqual(bal_64["b2_comp_deltas_present"], [0, 1, 2, 3])
        s2_pools = build_s22a_v2_s2_pools("a_s2_fit", n_per_flow=192, random_z4_page_a=True, verify_oracles=False)
        bal = audit_s22a_v2_s2_balance(s2_pools)
        self.assertTrue(bal["passed"])
        self.assertTrue(bal["b2_comp_exact_64_balanced"])
        self.assertEqual(bal["b2_comp_deltas_present"], [0, 1, 2, 3])
        self.assertEqual(bal["b2_comp_op_counts"], {"T1": 64, "T2": 64, "T12": 64})
        self.assertAlmostEqual(bal["b2_comp_entropy_audit"]["page_a_H_a_nats"], math.log(4.0), places=6)
        self.assertAlmostEqual(bal["b2_comp_entropy_audit"]["page_a_H_b_nats"], math.log(4.0), places=6)
        self.assertAlmostEqual(bal["b2_comp_entropy_audit"]["page_a_H_b_given_a_nats"], math.log(4.0), places=6)

        # Disjoint a_s2_val64 vs dev_gate64
        val4 = build_s22a_v2_s2_val64("a_s2_val64", n_roots=4, verify_oracles=True)
        dev4 = build_s22a_v2_dev_gate64("dev_gate64", n_roots=4, verify_oracles=True)
        iso = audit_s22a_v2_isolation({
            "val_B1": val4["B1"], "val_AB": val4["B_ABST"], "val_B2": val4["B2"],
            "dev_B1": dev4["B1"], "dev_AB": dev4["B_ABST"], "dev_B2": dev4["B2"],
        })
        self.assertTrue(iso["passed"])
        with self.assertRaises(ValueError):
            build_s22a_v2_s2_val64("dev_gate64", n_roots=4)

        # Multi-SNR g=0 codec gate: allow signed decimal, HARD-BAN alpha63!
        for banned in ("space_alpha_bijective_63", "alpha63", "compact63", "unknown_cipher"):
            with self.assertRaises(ValueError):
                validate_multisnr_codec(banned)
            with self.assertRaises(ValueError):
                build_s22a_v2_multisnr_g0_pools(codec_name=banned, n_per_flow=6)

        ms_pools = build_s22a_v2_multisnr_g0_pools(
            codec_name="arrow_colon_209", split="a_s2_fit", n_per_flow=6,
            snr_range_db=(0.0, 20.0), amp_range=(0.7, 2.2), verify_oracles=True,
        )
        for fl_roots in ms_pools.values():
            for r in fl_roots:
                self.assertGreaterEqual(r.snr_db, 0.0)
                self.assertLessEqual(r.snr_db, 20.0)
                self.assertGreaterEqual(float(r.meta["amp_scale"]), 0.7)
                self.assertLessEqual(float(r.meta["amp_scale"]), 2.2)

    def test_02_tau_flow_cap_protects_post_c_under_26p15_b2_jump_spike(self) -> None:
        # 4 strictly orthogonal unit vectors placed in 4 disjoint parameter slots
        def _basis(slot: int, scale: float) -> list[torch.Tensor | None]:
            out: list[torch.Tensor | None] = [torch.zeros(4) for _ in range(4)]
            out[slot] = torch.tensor([scale, 0.0, 0.0, 0.0], dtype=torch.float32)
            return out

        # Recreate Helium-16 s201 orthogonal spike: B2-jump=26.15, B2-comp=0.50, B1=0.0023 (converged!), B_ABST=0.30
        flow_grads = {
            "B1": _basis(0, 0.0023),
            "B_ABST": _basis(1, 0.30),
            "B2-jump": _basis(2, 26.15),
            "B2-comp": _basis(3, 0.50),
        }
        accum, stats = cap_and_sum_flow_grads(flow_grads, num_params=4, tau_flow=0.50, global_max_norm=1.0)

        # B2-jump capped downward to 0.500; B2-comp UNSCALED at 0.500 (9.09x vs legacy s201 post_C=0.055!)
        self.assertAlmostEqual(stats["grad_norm_by_task_precap"]["B2-jump"], 26.15, places=4)
        self.assertAlmostEqual(stats["grad_norm_by_task_postcap"]["B2-jump"], 0.50, places=5)
        self.assertAlmostEqual(stats["grad_norm_by_task_postcap"]["B2-comp"], 0.50, places=5)
        self.assertGreater(stats["grad_norm_by_task_postcap"]["B2-comp"] / 0.055, 9.0)
        # B1 MUST NOT be boosted upward! (still 0.0023, NOT scaled to 0.50)
        self.assertAlmostEqual(stats["grad_norm_by_task_postcap"]["B1"], 0.0023, places=6)
        self.assertAlmostEqual(stats["grad_cap_factors"]["B1"], 1.0, places=6)
        # Global clip 1.0 does NOT fire (sqrt(0.5^2 + 0.5^2 + 0.3^2 + 0.0023^2) = 0.7681 < 1.0)
        self.assertFalse(stats["global_clipped"])
        self.assertLessEqual(stats["grad_norm_postclip"], 1.0 + 1e-6)
        self.assertAlmostEqual(float(accum[3][0].item()), 0.50, places=5)

    def test_03_dynamic_ema_w10_addr_rebound_and_w2_stage_rule(self) -> None:
        # Check exact W_10^addr shares: a = b = 44.4444%, rest = 11.1111%
        w10 = normalized_w10_addr_weights()
        self.assertAlmostEqual(sum(w10), 1.0, places=12)
        self.assertAlmostEqual(w10[0], 1.0 / 2.25, places=12)
        self.assertAlmostEqual(w10[2], 1.0 / 2.25, places=12)
        self.assertAlmostEqual(w10[0], 4.0 / 9.0, places=12)
        self.assertAlmostEqual(sum(w10[i] for i in (1, 3, 4, 5, 6, 7, 8, 9)), 1.0 / 9.0, places=12)

        # W_2 stage rule
        self.assertEqual(get_w2_for_stage("a_s1"), (0.95, 0.05))
        self.assertEqual(get_w2_for_stage("a_d0r"), (0.5, 0.5))
        self.assertEqual(get_w2_for_stage("a_s2"), (0.5, 0.5))

        # Phase-0 -> Phase-1 -> automatic rebound on ema['s'] > 0.05
        weighter = DynamicEMAFieldWeighter(decay=0.5, rebound_thresh=0.05)
        weighter.update({"a": 0.9, "b": 0.9, "s": 0.01, "r": 0.01, "L": 0.50, "pipes": 0.20, "eos": 0.01}, step_1based=1)
        self.assertEqual(weighter.current_w10(), W_10_SUM_FRAME)
        self.assertEqual(weighter.last_phase, "phase0_frame")

        for st in range(2, 12):
            weighter.update({"a": 0.8, "b": 0.8, "s": 0.01, "r": 0.01, "L": 0.01, "pipes": 0.01, "eos": 0.01}, step_1based=st)
        w_p1 = weighter.current_w10()
        self.assertEqual(weighter.last_phase, "phase1_addr")
        self.assertAlmostEqual(w_p1[0], 4.0 / 9.0, places=10)
        self.assertAlmostEqual(w_p1[2], 4.0 / 9.0, places=10)

        # Spike 's' and 'pipes' above 0.05 -> automatic rebound!
        weighter.update({"a": 0.5, "b": 0.5, "s": 0.40, "r": 0.01, "L": 0.01, "pipes": 0.30, "eos": 0.01}, step_1based=12)
        w_rb = weighter.current_w10()
        self.assertEqual(weighter.last_phase, "phase1_rebound")
        self.assertIn("s", weighter.last_rebounded)
        self.assertIn("pipes", weighter.last_rebounded)
        self.assertAlmostEqual(sum(w_rb), 1.0, places=12)
        self.assertGreater(w_rb[4], w_p1[4] * 3.0)
        self.assertGreater(w_rb[1], w_p1[1] * 3.0)

    def test_04_wsd512_lr_mass_platcos_trigger_and_blind_val64_selection(self) -> None:
        mass = compare_wsd_vs_cosine256_lr_mass(after_step=150)
        self.assertGreater(mass["ratio"], 10.0)
        self.assertAlmostEqual(mass["ratio"], 12.75, delta=0.5)

        self.assertAlmostEqual(wsd_lr_schedule(1), 2e-4 / 16.0, places=12)
        self.assertAlmostEqual(wsd_lr_schedule(16), 2e-4, places=12)
        self.assertAlmostEqual(wsd_lr_schedule(410), 2e-4, places=12)
        self.assertAlmostEqual(wsd_lr_schedule(512), 2e-5, places=12)
        self.assertAlmostEqual(platcos_lr_schedule(410), 1e-4, places=12)
        self.assertAlmostEqual(platcos_lr_schedule(512), 2e-5, places=12)

        # PlatCos auto-trigger when ema['a'] variance > 0.35 after step 250
        cfg = S22AV2TrainConfig(stage_name="a_s2", platcos_var_trigger=0.35, platcos_min_step=250)
        wsd = WSDController(cfg)
        w = DynamicEMAFieldWeighter(decay=0.0)
        for st in range(250, 260):
            w.update({"a": 2.0 if st % 2 == 0 else 0.0}, step_1based=st)
        self.assertGreater(w.ema_a_variance(min_step=250), 0.35)
        lr_post = wsd.lr_at(260, weighter=w)
        self.assertTrue(wsd.platcos_triggered)
        self.assertLess(lr_post, 2e-4)

        # Blind branch selection strictly forbids dev_gate64 / blind64
        with self.assertRaises(ValueError):
            select_wsd_branch_blind([{"eval_split": "dev_gate64", "s_end": 410, "total_steps": 512, S22A_V2_OFFICIAL_ROOT_GATE_METRIC: 60}])
        with self.assertRaises(ValueError):
            select_wsd_branch_blind([{"eval_split": "blind64", "s_end": 410, "total_steps": 512, S22A_V2_OFFICIAL_ROOT_GATE_METRIC: 62}])
        sel = select_wsd_branch_blind([
            {"eval_split": "a_s2_val64", "s_end": 204, "total_steps": 256, S22A_V2_OFFICIAL_ROOT_GATE_METRIC: 55},
            {"eval_split": "a_s2_val64", "s_end": 307, "total_steps": 384, S22A_V2_OFFICIAL_ROOT_GATE_METRIC: 61},
            {"eval_split": "a_s2_val64", "s_end": 410, "total_steps": 512, S22A_V2_OFFICIAL_ROOT_GATE_METRIC: 59},
        ])
        self.assertEqual(sel["selected_s_end"], 307)
        self.assertEqual(sel["selected_total_steps"], 384)
        self.assertEqual(sel["selection_mode"], "MULTI_BRANCH_BLIND_VAL64_SELECTION")
        self.assertEqual(sel["n_candidates"], 3)
        self.assertTrue(sel["validated_multi_branch_selection"])

        # Single WSD candidate must be labeled honestly as fixed single branch
        sel_one = select_wsd_branch_blind([
            {"eval_split": "a_s2_val64", "s_end": 410, "total_steps": 512, S22A_V2_OFFICIAL_ROOT_GATE_METRIC: 59},
        ])
        self.assertEqual(sel_one["selection_mode"], "FIXED_SINGLE_BRANCH_NOT_MULTI_BRANCH_SELECTION")
        self.assertEqual(sel_one["n_candidates"], 1)
        self.assertFalse(sel_one["validated_multi_branch_selection"])

    def test_05_rslora_scaling_p0_act_equivalence_and_mutual_exclusivity(self) -> None:
        # Exact rsLoRA formula 4.0 / sqrt(r), NEVER 16.0 / sqrt(r)
        self.assertEqual(rslora_scaling_v2(16), 1.0)
        self.assertAlmostEqual(rslora_scaling_v2(32), 4.0 / math.sqrt(32.0), places=12)
        self.assertAlmostEqual(rslora_scaling_v2(48), 4.0 / math.sqrt(48.0), places=12)
        self.assertAlmostEqual(rslora_scaling_v2(8), 4.0 / math.sqrt(8.0), places=12)

        # Mutual exclusivity
        with self.assertRaises(ValueError):
            validate_q_gate_flags(p0_act_active_q_only=True, isolate_q_gate=False)
        with self.assertRaises(ValueError):
            S22AV2TrainConfig(p0_act_active_q_only=True, isolate_q_gate=False)
        with self.assertRaises(ValueError):
            S22AV2TrainConfig(d0r_weights_migrated=True)

        # Qwen3.5-4B exact P0_act param count check (2,621,440 = 8 * (16*(2560+4096)*2 + 16*(2560+1024)*2))
        q_act = 16 * (2560 + 4096)
        k_p = 16 * (2560 + 1024)
        v_p = 16 * (2560 + 1024)
        o_p = 16 * (4096 + 2560)
        self.assertEqual(8 * (q_act + k_p + v_p + o_p), S22A_V2_P0_ACT_PARAM_COUNT_4B)

        # Bit-equivalence between P0ActLoRALinear and masked S20PrefixLatchedLoRALinear + exact 0.0 bypass
        b_p0 = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        b_s20 = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        ref_b = verify_deceptive_text_native_bypass_s20(b_p0.model, b_p0.tokenizer, device=b_p0.device)

        aud_p0 = inject_s22a_v2_lora(b_p0.model, init_seed=22100, rank=16, use_rslora=True, p0_act_active_q_only=True, isolate_q_gate=True)
        inject_s20_lora(b_s20.model, init_seed=22100, rank=16, alpha=16.0, isolate_q_gate=True)

        # Verify P0_act q_proj lora_B has half rows (64, 16) vs masked (128, 16)
        p0_q = b_p0.model.layers[0].self_attn.q_proj
        self.assertIsInstance(p0_q, P0ActLoRALinear)
        self.assertEqual(tuple(p0_q.lora_B.shape), (64, 16))
        self.assertEqual(p0_q.scaling, 1.0)
        self.assertTrue(aud_p0["audit_passed"])

        # Copy identical random non-zero B onto active interleaved rows of S20 mask
        gen = torch.Generator(device="cpu").manual_seed(99)
        with torch.no_grad():
            for (n_p0, p_p0), (n_s20, p_s20) in zip(collect_s22a_v2_lora_params(b_p0.model), collect_s20_lora_params(b_s20.model)):
                if n_p0.endswith(".q_proj.lora_B"):
                    val = torch.randn(p_p0.shape, generator=gen) * 0.05
                    p_p0.copy_(val)
                    # Interleave into half 0 of [num_heads=4, 2, head_dim=16]
                    full_b = torch.zeros((4, 2, 16, 16), dtype=torch.float32)
                    full_b[:, 0, :, :] = val.view(4, 16, 16)
                    p_s20.copy_(full_b.reshape(128, 16))
                elif n_p0.endswith(".lora_B"):
                    val = torch.randn(p_p0.shape, generator=gen) * 0.05
                    p_p0.copy_(val)
                    p_s20.copy_(val)

        x_ids = torch.tensor([[5, 20, 21, 22, 23, 24]], dtype=torch.long)
        sig_mask = torch.tensor([[False, False, True, True, False, False]], dtype=torch.bool)
        gs, _ = build_causal_gate_mask("prefix_latched", batch_size=1, seq_len=6, signal_token_mask=sig_mask)
        with torch.no_grad(), modality_gate_context(gs):
            lg_p0 = b_p0.model(input_ids=x_ids).logits
            lg_s20 = b_s20.model(input_ids=x_ids).logits
        self.assertLess(float((lg_p0 - lg_s20).abs().max().item()), 1e-5)

        bypass_res = verify_deceptive_text_native_bypass_s20(b_p0.model, b_p0.tokenizer, device=b_p0.device, ref_snapshots=ref_b["snapshots"])
        self.assertTrue(bypass_res["passed"])
        self.assertEqual(bypass_res["max_abs_diff"], 0.0)

    def test_06_fail_closed_gates_c63_stop_address_memorizer_exposure_bias(self) -> None:
        # 1. Live c63_a_s1 (1/40, drop=-0.025, gold_logit_delta=-0.0015625, tail16=1.0816) -> FORMAT_INIT_ONLY!
        c63_audit = {
            "deceptive_text_bypass": {"passed": True, "max_abs_diff": 0.0},
            "cache_intact_all": True,
            "POWER_68": {"strict_pair_count": 0, "ctrl_twin_identical_all": True},
            "NULL_68": {"strict_pair_count": 0, "ctrl_twin_identical_all": True},
            "matched_signal_shuffle": {"signal_causal_drop": -0.025, "same_pred_despite_shuffle_rate": 0.925},
            "gold_logit_delta": -0.0015625,
            "tail16_single_ans": 1.0816,
            "full_pair_metrics": {"strict_pair_count": 1, "n_pairs": 40, "by_flow": {"PHASE": {"strict_pair": 0, "n": 8}}},
        }
        v_c63 = evaluate_a_s1_gate_v2(c63_audit)
        self.assertFalse(v_c63["passed"])
        self.assertEqual(v_c63["status"], "FORMAT_INIT_ONLY")
        self.assertEqual(v_c63["equivariance_status"], "VACUOUS_SIGNAL_BLIND")

        # Grounded A-S1 passes strict union
        good_s1 = {
            "deceptive_text_bypass": {"passed": True, "max_abs_diff": 0.0},
            "cache_intact_all": True,
            "POWER_68": {"strict_pair_count": 0, "ctrl_twin_identical_all": True},
            "NULL_68": {"strict_pair_count": 0, "ctrl_twin_identical_all": True},
            "matched_signal_shuffle": {"signal_causal_drop": 0.45, "same_pred_despite_shuffle_rate": 0.20},
            "gold_logit_delta": 1.8,
            "tail16_single_ans": 0.32,
            "full_pair_metrics": {"strict_pair_count": 18, "n_pairs": 40, "by_flow": {"PHASE": {"strict_pair": 6, "n": 8}}},
        }
        v_good = evaluate_a_s1_gate_v2(good_s1)
        self.assertTrue(v_good["passed"])
        self.assertEqual(v_good["status"], "PASS_SIGNAL_GROUNDED")

        # 2. (9/16, 25/32) -> STOP_ADDRESS with official_root_gate_metric == B2_comp_strict_roots
        v_addr = classify_a_d0r_stop_status_v2(
            b1_strict=16, b1_n=16, b1_legal_rate=1.0,
            ab_strict=16, ab_n=16, ab_legal_rate=1.0,
            b2_strict=9, b2_jump_strict=14, b2_comp_strict=9, b2_n=16, b2_jump_legal_rate=1.0,
            field_diag={
                "FORMAT_exact": 1.0, "FREE_10ID_exact": 25.0 / 32.0,
                "A_exact": 25.0 / 32.0, "B_exact_given_gold_A": 1.0,
                "S_exact_given_gold_AB": 1.0, "R_exact_given_gold_prefix": 1.0,
                "L_exact_given_gold_prefix": 1.0, "PIPES_exact_given_gold_prefix": 1.0, "EOS_exact_given_gold_prefix": 1.0,
            },
            impl_checks={"nonfinite_grad_count": 0, "cache_intact_all": True, "bypass_passed": True, "power_68_count": 0, "null_68_count": 0},
        )
        self.assertFalse(v_addr["passed"])
        self.assertEqual(v_addr["status"], "STOP_ADDRESS")
        self.assertEqual(v_addr["official_root_gate_metric"], S22A_V2_OFFICIAL_ROOT_GATE_METRIC)

        # 3. CLEAN-only memorizer (CLEAN CE=0.289, flip CE=1.732) -> STOP_MEMORIZER_TRAP even if B2_comp=16/16!
        v_mem = classify_a_d0r_stop_status_v2(
            b1_strict=16, b1_n=16, b1_legal_rate=1.0,
            ab_strict=16, ab_n=16, ab_legal_rate=1.0,
            b2_strict=16, b2_jump_strict=16, b2_comp_strict=16, b2_n=16, b2_jump_legal_rate=1.0,
            field_diag={"FORMAT_exact": 1.0, "FREE_10ID_exact": 1.0, "A_exact": 1.0, "B_exact_given_gold_A": 1.0, "S_exact_given_gold_AB": 1.0, "R_exact_given_gold_prefix": 1.0, "L_exact_given_gold_prefix": 1.0},
            impl_checks={"nonfinite_grad_count": 0, "cache_intact_all": True, "bypass_passed": True, "power_68_count": 0, "null_68_count": 0},
            per_view_diag={
                "abs_flip_minus_clean_ce": 1.443,
                "per_view_b_ce": {"CLEAN": 0.289, "T1": 0.30, "T2": 1.732, "T12": 1.730},
                "per_view_b_given_gold_a_acc": {"CLEAN": 1.0, "T1": 1.0, "T2": 0.25, "T12": 0.25},
                "b_eq_2_exact_rate": 0.50,
            },
        )
        self.assertFalse(v_mem["passed"])
        self.assertEqual(v_mem["status"], "STOP_MEMORIZER_TRAP")

        # 4. Exposure bias: strong TF stages (>=0.95) yet collapsed free-run -> STOP_EXPOSURE_BIAS
        v_eb = classify_a_d0r_stop_status_v2(
            b1_strict=16, b1_n=16, b1_legal_rate=1.0,
            ab_strict=16, ab_n=16, ab_legal_rate=1.0,
            b2_strict=10, b2_jump_strict=16, b2_comp_strict=10, b2_n=16, b2_jump_legal_rate=1.0,
            field_diag={"FORMAT_exact": 1.0, "FREE_10ID_exact": 0.65, "A_exact": 0.97, "B_exact_given_gold_A": 0.97, "S_exact_given_gold_AB": 0.97, "R_exact_given_gold_prefix": 0.97, "L_exact_given_gold_prefix": 0.97},
            impl_checks={"nonfinite_grad_count": 0, "cache_intact_all": True, "bypass_passed": True, "power_68_count": 0, "null_68_count": 0},
            clamp_5replay={"delta_eb_b": 0.25, "legal_wrong_A_follow_rate": 1.0},
        )
        self.assertFalse(v_eb["passed"])
        self.assertEqual(v_eb["status"], "STOP_EXPOSURE_BIAS")

        # 5. 3-seed A-D0R & A-S2 gates
        g3 = evaluate_a_d0r_3seed_gate([
            {"b2_comp_strict_roots": 15, "b_given_gold_a_T1": 1.0, "b_given_gold_a_T2": 1.0, "b_given_gold_a_T12": 15.0 / 16.0, "abs_flip_minus_clean_ce": 0.10, "power_68_count": 0, "null_68_count": 0},
            {"b2_comp_strict_roots": 14, "b_given_gold_a_T1": 1.0, "b_given_gold_a_T2": 15.0 / 16.0, "b_given_gold_a_T12": 1.0, "abs_flip_minus_clean_ce": 0.12, "power_68_count": 0, "null_68_count": 0},
            {"b2_comp_strict_roots": 15, "b_given_gold_a_T1": 1.0, "b_given_gold_a_T2": 1.0, "b_given_gold_a_T12": 1.0, "abs_flip_minus_clean_ce": 0.08, "power_68_count": 0, "null_68_count": 0},
        ])
        self.assertTrue(g3["passed"])
        self.assertEqual(g3["pooled_b2_comp"], "44/48")
        gs2 = evaluate_a_s2_gate_v2(b2_comp_strict=60, cf64_strict=58, nondeg64_strict=58, t12_strict=14, power_68_count=0, null_68_count=0)
        self.assertTrue(gs2["passed"])
        gs2_bad = evaluate_a_s2_gate_v2(b2_comp_strict=60, cf64_strict=58, nondeg64_strict=58, t12_strict=13, power_68_count=0, null_68_count=0)
        self.assertFalse(gs2_bad["passed"])

    def test_07_right_padded_b4_parity_and_5replay_clamp(self) -> None:
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        inject_s22a_v2_lora(bundle.model, init_seed=22100, rank=16, p0_act_active_q_only=True, isolate_q_gate=True)
        eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
        s2_sm = build_s22a_v2_s2_pools("smoke", n_per_flow=4, verify_oracles=True)
        # Mix variable-length suffix tasks (SIGN, AXIS, JUMP, SUM) to test genuine right-padding!
        views = [
            build_s22a_v2_tf_view(bundle.tokenizer, page=s2_sm[fl][0].page_a, query=s2_sm[fl][0].query_a, flow_name=fl, eos_id=eos_id, stage_name="a_s2", w10_weights=W_10_SUM_FRAME)
            for fl in ("B1", "B_ABST", "B2-jump", "B2-comp")
        ]
        # Verify mixed lengths
        lens = [len(v.p_ids) + len(v.sig_ids) + len(v.s_ids) + len(v.gold_prefix_ids) for v in views]
        self.assertGreater(len(set(lens)), 1)

        with torch.no_grad():
            batched = forward_s22a_v2_tf_logits_batched(bundle, views, micro_batch_size=4)
            serial = [forward_s22a_v2_tf_logits_batched(bundle, [v], micro_batch_size=1)[0] for v in views]
        for lb, ls in zip(batched, serial):
            cos = float(F.cosine_similarity(lb.reshape(1, -1), ls.reshape(1, -1)).item())
            self.assertGreaterEqual(cos, 0.99999)
            self.assertLess(float((lb - ls).abs().max().item()), 1e-4)

        # 5-replay clamp + per-view CE
        d0r = build_s22a_v2_d0r_manifest("smoke", n_roots=2, verify_oracles=True)
        sum_items = [(r.pages_by_tag["CLEAN"], r.queries_by_page["CLEAN"][1]) for r in d0r["eval_panels"]["B2"]]
        c5 = evaluate_s22a_v2_5replay_clamp(bundle, sum_items)
        self.assertTrue(c5["cache_intact_all"])
        self.assertEqual(c5["n_queries"], 2)
        self.assertEqual(len(c5["records"]), 2)
        for rec in c5["records"]:
            self.assertEqual(len(rec["truth_cf"].split("|")), 5)
        pv = evaluate_s22a_v2_per_view_ce(bundle, d0r["eval_4view_sum_items"] + d0r["forced_b2_sum_items"])
        self.assertEqual(set(pv["per_view_ce"].keys()), {"CLEAN", "T1", "T2", "T12"})
        # Raw per-root x view binary records and strict 4view vs forced b==2 separation
        self.assertEqual(len(pv["records"]), len(d0r["eval_4view_sum_items"]) + len(d0r["forced_b2_sum_items"]))
        req_keys = {
            "root_id", "query_id", "view_op", "is_b_eq_2", "is_forced_b2_stratum",
            "u_gt_v", "a_exact", "b_exact_given_gold_a", "full_exact", "ce",
        }
        for rec in pv["records"]:
            self.assertTrue(req_keys.issubset(rec.keys()))
            self.assertIn(rec["a_exact"], (0, 1))
            self.assertIn(rec["b_exact_given_gold_a"], (0, 1))
            self.assertIn(rec["full_exact"], (0, 1))
            self.assertIsInstance(rec["ce"], float)
            self.assertTrue(rec["u_gt_v"] in (True, False, None))
        for vop in ("CLEAN", "T1", "T2", "T12"):
            b_4v = pv["b_given_gold_a_binary_by_view_4view"][vop]
            self.assertEqual(pv["b_given_gold_a_binary_by_view"][vop], b_4v)
            self.assertEqual(len(b_4v), 4)  # 2 roots x 2 comps, excluding forced b==2 duplicates
            self.assertTrue(all(type(x) is int and x in (0, 1) for x in b_4v))
            b_root = pv["b_given_gold_a_root_binary_by_view_4view"][vop]
            self.assertEqual(len(b_root), 2)  # exact n_roots per view
            self.assertEqual(len(pv["root_ids_4view_by_view"][vop]), 2)
            self.assertTrue(all(type(x) is int and x in (0, 1) for x in b_root))
        self.assertEqual(len(pv["forced_b2_binary"]), len(d0r["forced_b2_sum_items"]))
        self.assertAlmostEqual(
            pv["a_exact_overall"],
            sum(r["a_exact"] for r in pv["records"]) / float(len(pv["records"])),
            places=12,
        )
        ugv_recs = [r for r in pv["records"] if r["u_gt_v"] is True]
        self.assertEqual(pv["u_gt_v_n"], len(ugv_recs))
        if ugv_recs:
            exp_err_a = 1.0 - (sum(r["a_exact"] for r in ugv_recs) / float(len(ugv_recs)))
            self.assertAlmostEqual(pv["u_gt_v_err_a"], exp_err_a, places=12)
        else:
            self.assertIsNone(pv["u_gt_v_err_a"])

    def test_08_mock_e2e_a_s1_d0r_s2_resume_and_isolation_guard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            pre = cmd_preflight_v2(out_dir=out, mock=True)
            self.assertEqual(pre["status"], "PASS")

            s1 = cmd_run_a_s1_v2(out_dir=out, mock=True, ckpt_every=2)
            self.assertIn(s1["status"], ("PASS_SIGNAL_GROUNDED", "FORMAT_INIT_ONLY"))
            self.assertTrue(s1["frozen_weights_unchanged"])
            self.assertTrue((out / "checkpoints" / "a_s1_step0002.pt").is_file())
            self.assertTrue((out / "checkpoints" / "a_s1_final.pt").is_file())
            # Verify telemetry fields logged (cos_ga_gb absent on S1 single-ID, present on D0R/S2!)
            self.assertIn("grad_norm_by_task_postcap", s1["history"][0])

            d0r = cmd_run_a_d0r_v2(out_dir=out, mock=True, ckpt_every=2)
            self.assertFalse(d0r["d0r_weights_migrated"])
            self.assertIn("cos_ga_gb", d0r["history"][0])
            self.assertIsNotNone(d0r["history"][0]["cos_ga_gb"])
            self.assertIn("per_view_ce", d0r)
            self.assertIn("clamp_5replay", d0r)

            # Strict A-D0R -> A-S2 isolation guard MUST reject loading a_d0r checkpoint for a_s2!
            with self.assertRaises(RuntimeError):
                load_verified_v2_checkpoint(
                    out / "checkpoints" / "a_d0r_final.pt",
                    expected_stage="a_s1",
                    expect_mock=True,
                    forbid_stage="a_d0r",
                )
            with self.assertRaises(RuntimeError):
                cmd_run_a_s2_v2(out_dir=out, mock=True, source_ckpt=out / "checkpoints" / "a_d0r_final.pt")

            # Clean A-S2 run resuming strictly from A-S1 final checkpoint
            s2 = cmd_run_a_s2_v2(out_dir=out, mock=True, ckpt_every=2)
            self.assertEqual(s2["status"], "PASS")
            self.assertFalse(s2["d0r_weights_migrated"])
            self.assertEqual(s2["source_a_s1_lora_sha256"], s1["checkpoint_lora_sha256"])

            # Verify Dot #59 Blocker #2/#3 fields in a_s2_v2_receipt.json
            t12_ev = s2["t12_independent_eval"]
            self.assertEqual(t12_ev["n_items"], 4)
            self.assertEqual(len(t12_ev["records"]), 4)
            self.assertTrue(t12_ev["independent_of_cf64_evaluator"])
            self.assertEqual(t12_ev["strict_source"], "build_4view_sum_items_from_b2_roots:view_op==T12")
            self.assertEqual(t12_ev["strict_exact"], sum(r["strict_exact"] for r in t12_ev["records"]))
            self.assertTrue(all(r["view_op"] == "T12" for r in t12_ev["records"]))
            self.assertTrue(t12_ev["cache_intact_all"])

            p68_ev = s2["power_68_eval"]
            n68_ev = s2["null_68_eval"]
            self.assertEqual(p68_ev["mode"], "power_68")
            self.assertEqual(n68_ev["mode"], "null_68")
            self.assertEqual(
                s2["power_68_count"],
                p68_ev["b1_strict_roots"] + p68_ev["b_abst_strict_roots"] + p68_ev["b2_comp_strict_roots"],
            )
            self.assertEqual(
                s2["null_68_count"],
                n68_ev["b1_strict_roots"] + n68_ev["b_abst_strict_roots"] + n68_ev["b2_comp_strict_roots"],
            )
            self.assertTrue(p68_ev["ctrl_twin_identical_all"])
            self.assertTrue(n68_ev["ctrl_twin_identical_all"])
            self.assertFalse(p68_ev["panel_eval"]["CF64"]["included"])
            self.assertFalse(n68_ev["panel_eval"]["CF64"]["included"])

            fd = s2["a_s2_val64_eval"]["b2_comp_field_diagnostics_only"]
            self.assertAlmostEqual(s2["a_exact"], fd["A_exact"], places=12)
            self.assertEqual(s2["u_gt_v_n"], fd["u_gt_v_n"])
            self.assertEqual(s2["u_gt_v_err_a"], fd["u_gt_v_err_a"])
            ugv_fd = [r for r in fd["records"] if r["u_gt_v"] is True]
            self.assertEqual(fd["u_gt_v_n"], len(ugv_fd))
            if ugv_fd:
                self.assertAlmostEqual(
                    s2["u_gt_v_err_a"],
                    1.0 - (sum(r["a_exact"] for r in ugv_fd) / float(len(ugv_fd))),
                    places=12,
                )
            else:
                self.assertIsNone(s2["u_gt_v_err_a"])

            exp_gate = evaluate_a_s2_gate_v2(
                b2_comp_strict=s2["a_s2_val64_eval"]["B2"]["comp_strict_roots"],
                cf64_strict=s2["a_s2_val64_eval"]["CF64"]["strict_roots"],
                nondeg64_strict=s2["b2_nondeg64_eval"]["strict_roots_both_queries"],
                t12_strict=t12_ev["strict_exact"],
                power_68_count=s2["power_68_count"],
                null_68_count=s2["null_68_count"],
                b2_n=s2["a_s2_val64_eval"]["B2"]["n_roots"],
                t12_n=t12_ev["n_items"],
                nondeg64_n=s2["b2_nondeg64_eval"]["n_roots"],
            )
            self.assertEqual(s2["a_s2_gate_verdict"], exp_gate)

            # Verify saved receipt JSON is pure LF and matches returned dict
            s2_json_path = out / "a_s2_v2_receipt.json"
            self.assertNotIn(b"\r\n", s2_json_path.read_bytes())
            self.assertEqual(json.loads(s2_json_path.read_text(encoding="utf-8"))["t12_independent_eval"]["n_items"], 4)

            # Verify --resume roundtrip from step 2 -> final (step 4) works cleanly
            s2_resumed = cmd_run_a_s2_v2(
                out_dir=out, mock=True, ckpt_every=2, resume=out / "checkpoints" / "a_s2_step0002.pt"
            )
            self.assertEqual(s2_resumed["status"], "PASS")
            self.assertEqual(len(s2_resumed["history"]), 4)

    def test_09_package_hygiene_lf_utf8_no_host_paths(self) -> None:
        banned_substrings = (
            "C:" + chr(92) + "Users",
            "/" + "Users" + "/",
            "@gmail" + ".com",
            "@outlook" + ".com",
            "__" + "pycache" + "__",
        )
        repo_root = PKG_ROOT.parents[1]

        def _reject_nonfinite(tok: str) -> None:
            raise ValueError(f"Non-finite JSON constant: {tok}")

        def _git_index_blob(repo_rel: str) -> bytes | None:
            try:
                proc = subprocess.run(
                    ["git", "-C", str(repo_root), "show", f":{repo_rel}"],
                    capture_output=True,
                    check=False,
                )
                return proc.stdout if proc.returncode == 0 else None
            except FileNotFoundError:
                return None

        def _git_eol_is_crlf(repo_rel: str) -> bool:
            try:
                proc = subprocess.run(
                    ["git", "-C", str(repo_root), "check-attr", "eol", "--", repo_rel],
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )
                return proc.returncode == 0 and proc.stdout.strip().endswith(": crlf")
            except FileNotFoundError:
                return False

        for p in sorted(PKG_ROOT.rglob("*")):
            if p.is_dir() or ("__" + "pycache" + "__") in p.parts:
                continue
            raw = p.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM found in {p.name}")

            repo_rel = p.relative_to(repo_root).as_posix()
            idx_raw = _git_index_blob(repo_rel)
            if idx_raw is not None:
                self.assertNotIn(b"\r\n", idx_raw, f"CRLF found in git index for {repo_rel}")
            skip_wt_crlf = (
                os.name == "nt"
                and p.suffix != ".json"
                and idx_raw is not None
                and _git_eol_is_crlf(repo_rel)
            )
            if not skip_wt_crlf:
                self.assertNotIn(b"\r\n", raw, f"CRLF found in {p.name}")

            text = raw.decode("utf-8")
            for bad in banned_substrings:
                self.assertNotIn(bad, text, f"Banned token {bad!r} in {p.name}")
            if p.suffix == ".json":
                obj = json.loads(text, parse_constant=_reject_nonfinite)
                self.assertIsNotNone(obj)

    def test_10_independent_t12_one_per_root_and_missing_u_gt_v_returns_none(self) -> None:
        from dataclasses import replace

        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        inject_s22a_v2_lora(bundle.model, init_seed=22100, rank=16, p0_act_active_q_only=True, isolate_q_gate=True)
        val4 = build_s22a_v2_s2_val64("a_s2_val64", n_roots=4, verify_oracles=True)
        t12 = evaluate_s22a_v2_independent_t12(bundle, val4["B2"], split="a_s2_val64", max_items=4, one_per_root=True)
        self.assertEqual(t12["n_items"], 4)
        self.assertEqual(t12["n_unique_roots"], 4)
        comps = [r["comp_name"] for r in t12["records"]]
        self.assertEqual(comps.count("comp1"), 2)
        self.assertEqual(comps.count("comp2"), 2)

        # When e1 / u,v metadata are absent, u_gt_v must be None (never guessed)
        d0r = build_s22a_v2_d0r_manifest("smoke", n_roots=1, verify_oracles=True)
        it0 = d0r["eval_4view_sum_items"][0]
        q_stripped = replace(
            it0.query,
            expr_spec={k: v for k, v in it0.query.expr_spec.items() if k not in ("e1", "u", "v")},
            meta={k: v for k, v in it0.query.meta.items() if k not in ("e1", "u", "v")},
            truth_fields={k: v for k, v in it0.query.truth_fields.items() if k not in ("u", "v")},
        )
        it_stripped = replace(it0, query=q_stripped)
        pv_none = evaluate_s22a_v2_per_view_ce(bundle, [it_stripped])
        self.assertIsNone(pv_none["records"][0]["u_gt_v"])
        self.assertEqual(pv_none["u_gt_v_n"], 0)
        self.assertIsNone(pv_none["u_gt_v_err_a"])

    def test_11_microbatch_accumulation_and_logits_to_keep_exact_parity(self) -> None:
        from research.stage22_host_1a_v2.train_eval_s22a_v2 import (
            DynamicEMAFieldWeighter,
            S22AV2TrainConfig,
            WSDController,
            build_s22a_v2_s2_pools,
            create_s22a_v2_optimizer,
            forward_s22a_v2_tf_logits_batched,
            run_s22a_v2_tf_train_step,
            snapshot_s22a_v2_lora_weights,
        )
        from research.stage20_rcg_rnd.lora_cache_s20 import resolve_primary_eos_id

        s2_sm = build_s22a_v2_s2_pools("smoke", n_per_flow=4, verify_oracles=True)
        pick = list(s2_sm["B2-comp"][:2])

        # Verify micro_batch_size=1 vs micro_batch_size=4 produces matching loss, cos_ga_gb & updated weights
        results = []
        for mb in (1, 4):
            b = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
            inject_s22a_v2_lora(b.model, init_seed=22100, rank=16, p0_act_active_q_only=True, isolate_q_gate=True)
            eos_id = resolve_primary_eos_id(b.model, b.tokenizer)
            cfg = S22AV2TrainConfig(
                stage_name="a_s1",
                warmup_steps=2,
                wsd_total_steps=4,
                wsd_s_end=4,
                ckpt_every=4,
                cos_ab_every=1,
                micro_batch_size=mb,
            )
            opt = create_s22a_v2_optimizer(b.model, cfg, device_type="cpu")
            rec = run_s22a_v2_tf_train_step(
                b, pick, optimizer=opt, cfg=cfg, weighter=DynamicEMAFieldWeighter(),
                wsd=WSDController(cfg, total_steps=4), step_1based=1, eos_id=eos_id,
            )
            snap = snapshot_s22a_v2_lora_weights(b.model)
            results.append((rec, snap))

        rec1, snap1 = results[0]
        rec4, snap4 = results[1]
        self.assertAlmostEqual(float(rec1["loss"]), float(rec4["loss"]), places=5)
        self.assertAlmostEqual(float(rec1["cos_ga_gb"]["cos_ga_gb"]), float(rec4["cos_ga_gb"]["cos_ga_gb"]), places=4)
        self.assertAlmostEqual(float(rec1["cos_ga_gb"]["norm_g_a"]), float(rec4["cos_ga_gb"]["norm_g_a"]), places=4)
        self.assertAlmostEqual(float(rec1["cos_ga_gb"]["norm_g_b"]), float(rec4["cos_ga_gb"]["norm_g_b"]), places=4)
        for k in snap1:
            max_diff = float((snap1[k] - snap4[k]).abs().max().item())
            self.assertLessEqual(max_diff, 1e-5, f"Weight drift for {k}: {max_diff}")

        # Verify logits_to_keep slicing path when model accepts logits_to_keep kwarg
        b_ltk = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        orig_fwd = b_ltk.model.forward
        seen_ltk: list[int] = []

        def _wrapped_fwd(
            input_ids=None, attention_mask=None, position_ids=None, past_key_values=None,
            inputs_embeds=None, use_cache=False, return_dict=True, logits_to_keep: int = 0, **kwargs,
        ):
            out = orig_fwd(
                input_ids=input_ids, attention_mask=attention_mask, position_ids=position_ids,
                past_key_values=past_key_values, inputs_embeds=inputs_embeds, use_cache=use_cache,
                return_dict=return_dict, **kwargs,
            )
            if int(logits_to_keep) > 0:
                seen_ltk.append(int(logits_to_keep))
                out.logits = out.logits[:, -int(logits_to_keep) :, :]
            return out

        from research.stage22_host_1a_v2.train_eval_s22a_v2 import build_s22a_v2_tf_view, W_10_SUM_FRAME
        eos_id = resolve_primary_eos_id(b_ltk.model, b_ltk.tokenizer)
        views = [
            build_s22a_v2_tf_view(
                b_ltk.tokenizer, page=pick[0].page_a, query=pick[0].query_a, flow_name="SUM",
                eos_id=eos_id, stage_name="a_s1", w10_weights=W_10_SUM_FRAME, mode="full",
            ),
            build_s22a_v2_tf_view(
                b_ltk.tokenizer, page=pick[0].page_b, query=pick[0].query_b, flow_name="SUM",
                eos_id=eos_id, stage_name="a_s1", w10_weights=W_10_SUM_FRAME, mode="full",
            ),
        ]
        ref_out = forward_s22a_v2_tf_logits_batched(b_ltk, views, micro_batch_size=2)
        b_ltk.model.forward = _wrapped_fwd  # type: ignore[assignment]
        ltk_out = forward_s22a_v2_tf_logits_batched(b_ltk, views, micro_batch_size=2)
        self.assertEqual(len(seen_ltk), 1)
        self.assertLess(seen_ltk[0], 64)
        for a, c in zip(ref_out, ltk_out):
            self.assertLessEqual(float((a - c).abs().max().item()), 1e-5)

    def test_12_fin4_as2_v21_curriculum_canon_v1_and_qgate_mode(self) -> None:
        from collections import Counter
        from research.stage22_codecs_v2 import S22V2_SUFFIX_CANON_SPEC_ID, S22V2_SUFFIX_V1_SPEC_ID
        from research.stage22_r2_audit.verify_splits_v2 import verify_external_roots_disjoint_from_registry_v2

        # 1. Exact 35/35/30 curriculum proportions on 20-root block + dual-oracle verified off-axis & jitter
        p20 = build_s22a_v2_1_multisnr_offaxis_pools(
            codec_name="dense_signed_no_delim_155", n_per_flow=20, verify_oracles=True
        )
        for fl, roots in p20.items():
            strata = Counter(r.meta["curriculum_stratum"] for r in roots)
            clean_cnt = strata["clean_exact"] + strata["clean_jitter"]
            self.assertEqual(clean_cnt, 7, fl)
            self.assertEqual(strata["multisnr_onaxis"], 7, fl)
            self.assertEqual(strata["dipolar_offaxis"], 6, fl)
            self.assertGreater(strata["clean_jitter"], 0, fl)
            self.assertTrue(all(r.meta["domain_prefix"] == S22A_V2_1_DOMAIN_PREFIX for r in roots))
            self.assertTrue(any(abs(float(r.meta["off_axis_deg"])) >= 5.0 for r in roots), fl)

        # Verify SNR-coupled quadrant-safe off-axis envelope bounds
        self.assertLess(compute_snr_coupled_offaxis_max_deg(0.0), 26.0)
        self.assertGreater(compute_snr_coupled_offaxis_max_deg(0.0), 23.0)
        self.assertGreater(compute_snr_coupled_offaxis_max_deg(10.0), 34.0)
        self.assertLessEqual(compute_snr_coupled_offaxis_max_deg(10.0), 35.0)
        self.assertEqual(compute_snr_coupled_offaxis_max_deg(20.0), 35.0)

        # 2. Full 64-combo Fin-4 coverage on A-S2-v2.1 + zero overlap with eval splits & SPLIT_REGISTRY_V2
        p64 = build_s22a_v2_1_multisnr_offaxis_pools(
            codec_name="arrow_colon_209", n_per_flow=64, verify_oracles=True
        )
        bal64 = audit_s22a_v2_s2_balance(p64)
        self.assertTrue(bal64["b2_comp_exact_64_balanced"])
        self.assertEqual(bal64["b2_comp_combos_present"], 64)
        self.assertEqual(bal64["b2_comp_deltas_present"], [0, 1, 2, 3])
        stress8 = build_s22a_v2_1_val64_stress(n_roots=8, verify_oracles=True)
        self.assertEqual(
            stress8["slice_counts"],
            {"hol_a_10db_33p54deg_hetero": 2, "snr_0db": 2, "snr_20db": 2, "snr_5db": 2},
        )
        val4 = build_s22a_v2_s2_val64("a_s2_val64", n_roots=4, verify_oracles=True)
        dev4 = build_s22a_v2_dev_gate64("dev_gate64", n_roots=4, verify_oracles=True)
        iso = audit_s22a_v2_isolation({
            **{f"v21_{k}": v for k, v in p64.items()},
            "stress": stress8["B2"],
            "val_B2": val4["B2"],
            "dev_B2": dev4["B2"],
        })
        self.assertTrue(iso["passed"])
        reg_disj = verify_external_roots_disjoint_from_registry_v2({
            "a_s2_v2_1_fit": [r.root_id for fl in p64.values() for r in fl],
            "a_s2_val64_stress": [r.root_id for r in stress8["B2"]],
        })
        self.assertTrue(reg_disj["passed"])
        self.assertFalse(reg_disj["blind128_v2_minted"])

        # 3. Canonical QGateMode reconciliation (Finding #9)
        self.assertEqual(resolve_q_gate_mode(q_gate_mode="p0_act_compact"), ("p0_act_compact", True, True))
        self.assertEqual(resolve_q_gate_mode(q_gate_mode="legacy_masked"), ("legacy_masked", False, True))
        self.assertEqual(resolve_q_gate_mode(q_gate_mode="c_qgate_unmasked"), ("c_qgate_unmasked", False, False))
        self.assertEqual(resolve_q_gate_mode(q_gate_mode="no_gate_pure_attn"), ("no_gate_pure_attn", False, False))
        self.assertEqual(validate_q_gate_flags(p0_act_active_q_only=True, isolate_q_gate=True), "p0_act_compact")
        with self.assertRaises(ValueError):
            resolve_q_gate_mode(q_gate_mode="p0_act_compact", isolate_q_gate=False)
        with self.assertRaises(ValueError):
            resolve_q_gate_mode(q_gate_mode="c_qgate_unmasked", p0_act_active_q_only=True)

        # 4. Mock E2E A-S1 -> A-S2-v2.1 with compact codec + auto CANON-v1 suffix & dev manifest emission
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            s1 = cmd_run_a_s1_v2(
                out_dir=out, mock=True, ckpt_every=2, codec_name="dense_signed_no_delim_155"
            )
            self.assertEqual(s1["codec_name"], "dense_signed_no_delim_155")
            self.assertEqual(s1["suffix_version"], S22V2_SUFFIX_CANON_SPEC_ID)
            self.assertEqual(s1["q_gate_mode"], "p0_act_compact")

            s2 = cmd_run_a_s2_v2(
                out_dir=out,
                mock=True,
                ckpt_every=2,
                codec_name="dense_signed_no_delim_155",
                curriculum_mode="v2_1_multisnr_offaxis",
                delta_domain="fin4",
            )
            self.assertEqual(s2["status"], "PASS")
            self.assertEqual(s2["codec_name"], "dense_signed_no_delim_155")
            self.assertEqual(s2["suffix_version"], S22V2_SUFFIX_CANON_SPEC_ID)
            self.assertEqual(s2["curriculum_mode"], "v2_1_multisnr_offaxis")
            self.assertEqual(s2["delta_domain"], "fin4")
            self.assertEqual(s2["dev_manifest_relpath"], "a_s2_v2_1_dev_manifest.json")
            self.assertTrue((out / "a_s2_v2_1_dev_manifest.json").is_file())
            self.assertIsNotNone(s2["a_s2_val64_stress_eval"])
            self.assertEqual(s2["a_s2_val64_stress_eval"]["n_roots"], 4)
            self.assertTrue(s2["a_s2_val64_stress_eval"]["cache_intact_all"])

            # Verify base352 alias defaults cleanly to SUFFIX-V1
            out_b = Path(tmp) / "base"
            s1_b = cmd_run_a_s1_v2(out_dir=out_b, mock=True, ckpt_every=2, codec_name="table_352")
            self.assertEqual(s1_b["codec_name"], "base352")
            self.assertEqual(s1_b["suffix_version"], S22V2_SUFFIX_V1_SPEC_ID)


if __name__ == "__main__":
    unittest.main()
