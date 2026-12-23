"""Comprehensive CPU unit & E2E test suite for Stage 22A (`stage22_host_1a`).

Covers:
1. P0 forensic roll-in autograd graph audit (signal-prefix gradient flow via `token_only`,
   wrong `(r_0, r_2)` semantic contradiction rates on Stage 20 `d0_fit`, and exact 6-pool `D0` audit).
2. Domain disjointness (`EMFF_STAGE22_HOST_1A_V1` vs Stage 20) & `A-S1` exact `160` steps with full
   4-slot (`S0..S3`) support across ALL 5 tasks, balanced `u<v`/`u>v`, and `24/24` `S_4` alias perms.
3. `A-D0R` (`256` steps) & `A-S2` (`256` steps) exact 32-combo `(k1, k2, d)` balance (`8` roots/combo)
   and `classify_sum_edge_structure` (`degenerate`, `shared_node`, `four_distinct`).
4. `B2_NONDEG64` exhaustive `64/64` canonical `Z4^4/Z4` states (`p_0 = 0`), 4 distinct slots,
   100% `four_distinct` Case D, `24/24` `S_4` perms, exact `(k1, k2, d)` balance, zero composite fields.
5. Locked 100% TF config guards, LR schedule, TF inductive exact-match equivalence to free-run argmax,
   rich per-step telemetry, and grouped-by-task gradient bit-equivalence.
6. Strictly separated field-level `B2-comp` diagnostics (`A_exact..L_exact`, `FORMAT_exact`,
   `FREE_10ID_exact`) and all 6 structured `A-D0R` stop classifications (never bare `STOP_D0`).
7. Enhanced anti-shortcut & equivariance audit (`strict_pair_acc`, `side0/1`, `first_id_flip_rate`,
   `gold_logit_delta`, `matched_signal_shuffle`, `alias_equivariance`, `option_remap_equivariance`,
   `prefix_hash_invariance`, `POWER_68`, `NULL_68`, deceptive pure-text `bypass == 0.0`).
8. Verified `results/compact_bpe_certificate.json` on real `Qwen/Qwen3.5-4B @ 851bf6e8` tokenizer.
9. Full `--mock` CLI E2E (`preflight -> smoke -> run_a_s1 -> run_a_d0r -> run_a_s2 -> eval_public`)
   + strict `A-S2` resume-from-`A-S1` (never `A-D0R`) guard.
10. Strict repository hygiene (pure LF, UTF-8 without BOM, zero host paths/usernames, zero NaN/Inf).
"""
from __future__ import annotations

from contextlib import redirect_stdout
import io
import json
import math
from pathlib import Path
import subprocess
import tempfile
import unittest

import torch

from research.stage20_rcg_rnd.data_s20 import (
    build_s20_ab_panel,
    build_s20_at_panel,
    build_s20_b1_panel,
    build_s20_b2_panel,
    build_s20_sel_eng_panel,
    derive_s20_digest,
    extract_s20_operator_state,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    build_mock_host_bundle,
    collect_s20_lora_params,
    fork_and_generate_s20_strict,
    inject_s20_lora,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    resolve_primary_eos_id,
    verify_deceptive_text_native_bypass_s20,
)
from research.stage20_rcg_rnd.losses_rollin_s20 import (
    build_s20_at_pair_queues,
    build_s20_composite_pair_pools,
    build_s20_train_view,
    build_s2_step_batches,
    forward_s20_view_logits,
    generate_detached_self_rollin_prefix,
    weighted_view_ce,
)

from .. import (
    S22A_DOMAIN_PREFIX,
    S22A_S1_TOTAL_STEPS,
    S22A_S2_TOTAL_STEPS,
    S22A_D0R_TOTAL_STEPS,
    S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1,
    S22A_STRUCTURED_STOP_CODES,
)
from ..compact_bpe_audit import (
    build_dense_offset_digit_131_codec,
    build_space_alpha_bijective_63_codec,
    discover_zero_merge_space_alpha_alphabet,
    load_real_qwen35_tokenizer,
)
from ..data_s22a import (
    audit_b2_nondeg64_invariants,
    audit_s22a_isolation,
    audit_s22a_s1_coverage,
    audit_s22a_s2_balance,
    build_s22a_b2_nondeg64_panel,
    build_s22a_d0r_manifest,
    build_s22a_four_flow_step_batches,
    build_s22a_s1_pools,
    build_s22a_s1_step_batches,
    build_s22a_s2_pools,
    classify_sum_edge_structure,
    derive_s22a_digest,
)
from ..stage22a_runner import (
    load_verified_lora_checkpoint,
    main as s22a_main,
)
from ..train_eval_s22a import (
    S22ATrainConfig,
    build_s22a_tf_view,
    classify_a_d0r_stop_status,
    compute_tf_weighted_ce_and_fields,
    create_s22a_optimizer,
    evaluate_s22a_sum_field_diagnostics,
    forward_s22a_tf_logits,
    run_s22a_anti_shortcut_and_equivariance_audit,
    run_s22a_tf_train_step,
    s22a_lr_schedule,
)

PKG_ROOT = Path(__file__).resolve().parents[1]


class TestStage22Host1A(unittest.TestCase):
    def test_01_p0_rollin_autograd_graph_and_wrong_prefix_audit(self) -> None:
        """P0 Audit: verify signal-prefix gradient flow intact, wrong (r0,r2) contradiction rate, and D0 6 pools."""
        bundle = build_mock_host_bundle(hidden_size=128, num_layers=2, dtype=torch.float32)
        inject_s20_lora(bundle.model, init_seed=20200)
        with torch.no_grad():
            for name, p in collect_s20_lora_params(bundle.model):
                if name.endswith(".lora_B"):
                    p.fill_(0.02)
        eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
        lora_params = collect_s20_lora_params(bundle.model)

        # (a1) Verify signal-prefix gradient flow is NOT severed by detached roll-in cache
        d0_b2 = build_s20_b2_panel("d0_fit", 16)
        v0 = build_s20_train_view(
            bundle.tokenizer,
            interface="b_struct",
            page=d0_b2[0].pages_by_tag["CLEAN"],
            query=d0_b2[0].queries_by_page["CLEAN"][1],
            mode="full",
            eos_id=eos_id,
        )
        rp0 = generate_detached_self_rollin_prefix(bundle, v0, frontend=None)
        assert isinstance(rp0, list)

        # token_only activates LoRA STRICTLY on signal prefix tokens -> proves grad flows THROUGH signal prefix!
        for _, p in lora_params:
            p.grad = None
        logits_tok = forward_s20_view_logits(bundle, v0, rp0, frontend=None, gate_mode="token_only")
        weighted_view_ce(logits_tok, v0).backward()
        tok_only_grad_norm = math.sqrt(
            sum(float(p.grad.detach().pow(2).sum().item()) for _, p in lora_params if p.grad is not None)
        )
        self.assertGreater(tok_only_grad_norm, 0.0)
        # Under token_only, ALL layer-0 LoRA params (q,k,v,o) and final-layer k_proj/v_proj MUST have >0 grad!
        for pname, p in lora_params:
            if ".layers.0." in pname or ".k_proj." in pname or ".v_proj." in pname:
                self.assertIsNotNone(p.grad, f"Missing signal-prefix grad on {pname}")
                assert p.grad is not None
                self.assertGreater(float(p.grad.abs().max().item()), 0.0, f"Zero signal-prefix grad on {pname}")

        for _, p in lora_params:
            p.grad = None
        logits_pl = forward_s20_view_logits(bundle, v0, rp0, frontend=None, gate_mode="prefix_latched")
        weighted_view_ce(logits_pl, v0).backward()
        pl_grad_norm = math.sqrt(
            sum(float(p.grad.detach().pow(2).sum().item()) for _, p in lora_params if p.grad is not None)
        )
        self.assertGreater(pl_grad_norm, tok_only_grad_norm)
        # Under production prefix_latched gate, ALL LoRA parameters across every layer & proj receive >0 grad!
        self.assertTrue(all(p.grad is not None and float(p.grad.abs().max().item()) > 0.0 for _, p in lora_params))

        # (a2) Quantify wrong (r_0, r_2) prefix semantic contradiction across all 32 SUM queries in Stage 20 d0_fit
        ab_wrong = s_contradict = r_contradict = l_contradict = 0
        for r in d0_b2:
            for ci in (1, 2):
                q = r.queries_by_page["CLEAN"][ci]
                v = build_s20_train_view(
                    bundle.tokenizer, interface="b_struct", page=r.pages_by_tag["CLEAN"], query=q, mode="full", eos_id=eos_id
                )
                rp = generate_detached_self_rollin_prefix(bundle, v, frontend=None)
                assert isinstance(rp, list)
                pa = int(bundle.tokenizer.decode([rp[0]]))
                pb = int(bundle.tokenizer.decode([rp[2]]))
                ps = int(bundle.tokenizer.decode([rp[4]]))
                pr = int(bundle.tokenizer.decode([rp[6]]))
                tf = q.truth_fields
                v2l = {val: ltr for ltr, val in q.option_map}
                if pa != int(tf["a"]) or pb != int(tf["b"]):
                    ab_wrong += 1
                if (pa + pb) % 4 != int(tf["s"]):
                    s_contradict += 1
                if (ps + int(q.expr_spec["delta"])) % 4 != int(tf["r"]):
                    r_contradict += 1
                if v2l[str(pr)] != str(tf["L"]):
                    l_contradict += 1

        self.assertGreaterEqual(ab_wrong, 24)
        self.assertGreaterEqual(s_contradict, 18)
        self.assertGreaterEqual(r_contradict, 16)
        self.assertGreaterEqual(l_contradict, 16)

        # Verify analytical pretrained arithmetic-prior amplification factor (~60x downstream CE inflation)
        p_arith = 0.95
        ce_tf_srl = (10.0 / 24.0) * (-math.log(p_arith))
        ce_rollin_srl = (10.0 / 24.0) * (0.75 * (-math.log((1.0 - p_arith) / 3.0)) + 0.25 * (-math.log(p_arith)))
        self.assertGreater(ce_rollin_srl / ce_tf_srl, 50.0)

        # (b) Verify exact Stage 20 D0 6-pool composition (AT, B1, AB, jump, comp, SEL -> 400 pairs, 16/step)
        d0_b1 = build_s20_b1_panel("d0_fit", 16, verify_oracles=False)
        d0_ab = build_s20_ab_panel("d0_fit", 16, verify_oracles=False)
        d0_at = build_s20_at_panel("d0_atom", 4, verify_oracles=False)
        d0_sel = build_s20_sel_eng_panel("d0_sel", "SEL", 4, verify_oracles=False)
        at_qs = build_s20_at_pair_queues(bundle.tokenizer, d0_at, interface="b_struct", mode="full", eos_id=eos_id)
        comp_pools = build_s20_composite_pair_pools(
            bundle.tokenizer, interface="b_struct", b1_roots=d0_b1, ab_roots=d0_ab, b2_roots=d0_b2,
            sel_roots=d0_sel, mode="full", eos_id=eos_id,
        )
        self.assertEqual(set(comp_pools.keys()), {"B1", "AB", "jump", "comp", "SEL"})
        self.assertEqual(sum(len(v) for v in at_qs.values()), 16)
        self.assertEqual(len(comp_pools["B1"]), 96)
        self.assertEqual(len(comp_pools["AB"]), 96)
        self.assertEqual(len(comp_pools["jump"]), 64)
        self.assertEqual(len(comp_pools["comp"]), 64)
        self.assertEqual(len(comp_pools["SEL"]), 64)
        s2_b = build_s2_step_batches(
            at_qs, comp_pools, at_pool_split="d0_atom", main_pool_split="d0_fit", sel_pool_split="d0_sel", total_steps=4
        )
        self.assertEqual(len(s2_b[0]), 16)
        # Verify exact 6-pool counts per step: 4 AT + 3 B1 + 3 AB + 2 jump + 2 comp + 2 SEL
        qnames = [pr.queue_name for pr in s2_b[0]]
        self.assertEqual(sum(1 for q in qnames if q.startswith("AT_")), 4)
        self.assertEqual(qnames.count("B1"), 3)
        self.assertEqual(qnames.count("AB"), 3)
        self.assertEqual(qnames.count("jump"), 2)
        self.assertEqual(qnames.count("comp"), 2)
        self.assertEqual(qnames.count("SEL"), 2)

    def test_02_domain_disjointness_and_a_s1_160_step_4slot_coverage(self) -> None:
        self.assertEqual(S22A_DOMAIN_PREFIX, "EMFF_STAGE22_HOST_1A_V1")
        self.assertNotEqual(
            derive_s22a_digest("preflight", "B1", 0, "master"),
            derive_s20_digest("fixture_cpu", "B1", 0, "master"),
        )

        s1_pools = build_s22a_s1_pools("a_s1_fit", n_per_task=128, verify_oracles=True)
        cov = audit_s22a_s1_coverage(s1_pools)
        self.assertTrue(cov["passed"])
        self.assertTrue(cov["all_tasks_have_s0_to_s3_support"])
        self.assertTrue(cov["all_directed_have_both_dirs"])
        for task, info in cov["tasks"].items():
            self.assertEqual(info["n_roots"], 128)
            for s_k in ("S0", "S1", "S2", "S3"):
                self.assertGreater(info["queried_slot_counts"][s_k], 0, f"{task} missing {s_k} support!")
            self.assertEqual(info["s4_alias_perms_covered"], 24, f"{task} missing S4 alias coverage!")
            self.assertGreater(info["non_monotonic_alias_fraction"], 0.85)
            if task != "PHASE":
                self.assertGreaterEqual(info["unique_option_maps"], 2)

        s1_batches = build_s22a_s1_step_batches(s1_pools, split="a_s1_fit", epochs=2, pairs_per_step=8)
        self.assertEqual(len(s1_batches), S22A_S1_TOTAL_STEPS)
        self.assertEqual(len(s1_batches), 160)
        self.assertTrue(all(len(b) == 8 for b in s1_batches))
        # Every single step includes all 5 tasks; every single root is seen EXACTLY 2 times!
        seen_counts: dict[str, int] = {}
        for b in s1_batches:
            self.assertEqual({pr.flow_name for pr in b}, {"SIGN", "AXIS", "JUMP", "PHASE", "SEL"})
            for pr in b:
                seen_counts[pr.root_id] = seen_counts.get(pr.root_id, 0) + 1
        self.assertEqual(len(seen_counts), 640)
        self.assertEqual(set(seen_counts.values()), {2})

    def test_03_a_d0r_256_steps_and_a_s2_256_steps_exact_32_combo_balance(self) -> None:
        # Structural class unit checks
        self.assertEqual(classify_sum_edge_structure((0, 1), (2, 3)), "four_distinct")
        self.assertEqual(classify_sum_edge_structure((0, 2), (3, 2)), "shared_node")
        self.assertEqual(classify_sum_edge_structure((0, 1), (0, 2)), "shared_node")
        self.assertEqual(classify_sum_edge_structure((0, 1), (1, 2)), "degenerate")  # telescoping chain
        self.assertEqual(classify_sum_edge_structure((0, 1), (1, 0)), "degenerate")  # opposite pair
        self.assertEqual(classify_sum_edge_structure((0, 1), (0, 1)), "degenerate")  # identical pair

        d0r = build_s22a_d0r_manifest("a_d0r_fit", n_roots=16, verify_oracles=True)
        d0r_b = build_s22a_four_flow_step_batches(
            d0r["train_pools"], split="a_d0r_fit", stage_tag="D0R", total_steps=S22A_D0R_TOTAL_STEPS
        )
        self.assertEqual(len(d0r_b), 256)
        self.assertTrue(all(len(b) == 8 for b in d0r_b))

        s2_pools = build_s22a_s2_pools("a_s2_fit", n_per_flow=256, verify_oracles=True)
        bal = audit_s22a_s2_balance(s2_pools)
        self.assertTrue(bal["passed"])
        self.assertEqual(bal["b2_comp_combos_present"], 32)
        self.assertEqual(bal["b2_comp_combo_min_count"], 8)
        self.assertEqual(bal["b2_comp_combo_max_count"], 8)
        self.assertEqual(bal["b2_comp_structural_classes"], {"four_distinct": 128, "shared_node": 128})
        self.assertEqual(bal["b2_comp_op_counts"], {"T1": 128, "T2": 128})

        s2_b = build_s22a_four_flow_step_batches(
            s2_pools, split="a_s2_fit", stage_tag="S2", total_steps=S22A_S2_TOTAL_STEPS, pairs_per_flow_per_step=2
        )
        self.assertEqual(len(s2_b), 256)
        self.assertTrue(all(len(b) == 8 for b in s2_b))
        for b in s2_b:
            flows = [pr.flow_name for pr in b]
            self.assertEqual(flows.count("B1"), 2)
            self.assertEqual(flows.count("B_ABST"), 2)
            self.assertEqual(flows.count("B2-jump"), 2)
            self.assertEqual(flows.count("B2-comp"), 2)

        # Verify all 1,024 A-S2 roots are strictly independent (zero cross-flow reuse!)
        iso = audit_s22a_isolation({f"s2_{k}": v for k, v in s2_pools.items()})
        self.assertTrue(iso["passed"])
        self.assertEqual(iso["total_roots"], 1024)

    def test_04_b2_nondeg64_exhaustive_64_states_and_4_distinct_invariants(self) -> None:
        roots = build_s22a_b2_nondeg64_panel("b2_nondeg64", n_roots=64, verify_oracles=True)
        aud = audit_b2_nondeg64_invariants(roots)
        self.assertTrue(aud["passed"], f"B2_NONDEG64 audit failed: {aud}")
        self.assertEqual(aud["n_roots"], 64)
        self.assertEqual(aud["n_queries"], 128)
        self.assertEqual(aud["unique_canonical_states"], 64)
        self.assertTrue(aud["all_64_canonical_states_exhausted"])
        self.assertTrue(aud["p0_all_zero"])
        self.assertTrue(aud["all_4_distinct_physical_slots"])
        self.assertTrue(aud["all_queries_four_distinct_case_d"])
        self.assertTrue(aud["zero_composite_result_fields_in_signal_table"])
        self.assertEqual(aud["unique_s4_edge_perms"], 24)
        self.assertTrue(aud["q1_exact_32_combo_balanced_2x"])
        self.assertTrue(aud["q2_exact_32_combo_balanced_2x"])

    def test_05_locked_tf_config_guards_inductive_equivalence_and_telemetry(self) -> None:
        # Strict locked rules MUST fail closed if violated
        with self.assertRaises(ValueError):
            S22ATrainConfig(teacher_forcing=False)
        with self.assertRaises(ValueError):
            S22ATrainConfig(self_roll_in=True)
        with self.assertRaises(ValueError):
            S22ATrainConfig(scheduled_sampling=True)
        with self.assertRaises(ValueError):
            S22ATrainConfig(margin_loss=True)
        with self.assertRaises(ValueError):
            S22ATrainConfig(enable_thinking=True)

        self.assertAlmostEqual(s22a_lr_schedule(1, 256), 2e-4 / 16.0, places=12)
        self.assertAlmostEqual(s22a_lr_schedule(16, 256), 2e-4, places=12)
        self.assertAlmostEqual(s22a_lr_schedule(256, 256), 2e-5, places=12)

        # TF Inductive Exact-Match Equivalence: if argmax(TF logits) == gold at every t=0..9,
        # free-run full-vocab native argmax MUST produce the exact same 10 raw token IDs!
        bundle = build_mock_host_bundle(hidden_size=128, num_layers=2, dtype=torch.float32)
        inject_s20_lora(bundle.model, init_seed=22200)
        eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
        nd_root = build_s22a_b2_nondeg64_panel("smoke", n_roots=1, verify_oracles=True)[0]
        q_sum = nd_root.queries[0]
        tf_view = build_s22a_tf_view(
            bundle.tokenizer, page=nd_root.page, query=q_sum, flow_name="B2-comp", eos_id=eos_id
        )

        # Overfit single SUM view with 100% TF until all 10 TF positions match argmax == gold
        opt = torch.optim.AdamW([p for _, p in collect_s20_lora_params(bundle.model)], lr=5e-3)
        tf_all_match = False
        for _ in range(120):
            opt.zero_grad(set_to_none=True)
            logits_tf = forward_s22a_tf_logits(bundle, tf_view, gate_mode="prefix_latched")
            preds_tf = [int(x) for x in torch.argmax(logits_tf.detach(), dim=-1).tolist()]
            if preds_tf == list(tf_view.target_ids):
                tf_all_match = True
                break
            loss, _ = compute_tf_weighted_ce_and_fields(logits_tf, tf_view)
            loss.backward()
            opt.step()
        self.assertTrue(tf_all_match, "Expected single-view TF memorization to hit 10/10 exact argmax on MockHost")

        # Now run FREE-RUN full-vocab native argmax from prefilled parent cache -> MUST equal all 10 gold IDs!
        parent = prefill_parent_page_s20(
            bundle.model,
            prefix_ids=tf_view.p_ids,
            signal_embeds=None,
            signal_text_ids=tf_view.sig_ids,
            page_sha256="inductive_test",
            state_sha256=tf_view.state_sha256,
            device=bundle.device,
            dtype=bundle.dtype,
            gate_mode="prefix_latched",
        )
        fr = fork_and_generate_s20_strict(
            bundle.model, bundle.tokenizer, parent, query=q_sum, suffix_ids=tf_view.s_ids,
            device=bundle.device, dtype=bundle.dtype, verify_parent_immutable=True,
        )
        self.assertTrue(fr["strict_correct"])
        self.assertEqual(fr["raw_gen_ids"], list(tf_view.target_ids))

        # Verify rich per-step telemetry & grouped-by-task gradient equivalence
        bundle2 = build_mock_host_bundle(hidden_size=128, num_layers=2, dtype=torch.float32)
        inject_s20_lora(bundle2.model, init_seed=22200)
        s2_sm = build_s22a_s2_pools("smoke", n_per_flow=2, verify_oracles=True)
        batch = [s2_sm["B1"][0], s2_sm["B_ABST"][0], s2_sm["B2-jump"][0], s2_sm["B2-comp"][0]]
        cfg = S22ATrainConfig(warmup_steps=4)
        opt2 = create_s22a_optimizer(bundle2.model, cfg)
        rec = run_s22a_tf_train_step(
            bundle2, batch, optimizer=opt2, cfg=cfg, step_1based=1, total_steps=4, eos_id=eos_id
        )
        self.assertGreater(rec["grad_norm_preclip"], 0.0)
        self.assertLessEqual(rec["grad_norm_postclip"], cfg.max_grad_norm + 1e-6)
        self.assertEqual(set(rec["grad_norm_by_layer"].keys()), {"0", "1"})
        self.assertEqual(set(rec["grad_norm_by_task"].keys()), {"B1", "B_ABST", "B2-jump", "B2-comp"})
        self.assertGreater(rec["optimizer_update_norm"], 0.0)
        self.assertEqual(rec["nonfinite_grad_count"], 0)
        for fk in ("a", "b", "s", "r", "L", "pipes", "eos"):
            self.assertIsNotNone(rec["loss_by_output_field"][fk])
            self.assertTrue(math.isfinite(rec["loss_by_output_field"][fk]))

        # Verify grouped-by-task gradient accumulation matches flat single-pass accumulation (`maxabs <= 1e-6`)
        bundle_a = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        bundle_b = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        inject_s20_lora(bundle_a.model, init_seed=22200)
        inject_s20_lora(bundle_b.model, init_seed=22200)
        with torch.no_grad():
            for (_, pa), (_, pb) in zip(collect_s20_lora_params(bundle_a.model), collect_s20_lora_params(bundle_b.model)):
                pa.add_(0.01)
                pb.copy_(pa)
        # Path A: grouped via run_s22a_tf_train_step (compare post-step weights with lr=1e-3 SGD-like step via AdamW)
        opt_a = create_s22a_optimizer(bundle_a.model, cfg)
        run_s22a_tf_train_step(bundle_a, batch, optimizer=opt_a, cfg=cfg, step_1based=1, total_steps=4, eos_id=eos_id)
        # Path B: flat accumulation over all 8 views -> identical clip -> identical AdamW step
        opt_b = create_s22a_optimizer(bundle_b.model, cfg)
        for pg in opt_b.param_groups:
            pg["lr"] = s22a_lr_schedule(1, 4, warmup_steps=cfg.warmup_steps)
        opt_b.zero_grad(set_to_none=True)
        n_views = 2 * len(batch)
        for pr in batch:
            for pg_i, q_i in ((pr.page_a, pr.query_a), (pr.page_b, pr.query_b)):
                vv = build_s22a_tf_view(bundle_b.tokenizer, page=pg_i, query=q_i, flow_name=pr.flow_name, eos_id=eos_id)
                lg = forward_s22a_tf_logits(bundle_b, vv, gate_mode="prefix_latched")
                ce, _ = compute_tf_weighted_ce_and_fields(lg, vv)
                (ce / float(n_views)).backward()
        torch.nn.utils.clip_grad_norm_([p for _, p in collect_s20_lora_params(bundle_b.model)], max_norm=cfg.max_grad_norm)
        opt_b.step()
        max_w_diff = max(
            float((pa.detach() - pb.detach()).abs().max().item())
            for (_, pa), (_, pb) in zip(collect_s20_lora_params(bundle_a.model), collect_s20_lora_params(bundle_b.model))
        )
        self.assertLessEqual(max_w_diff, 1e-6)

    def test_06_field_level_sum_diagnostics_and_structured_stop_classifier(self) -> None:
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        inject_s20_lora(bundle.model, init_seed=22200)
        nd_roots = build_s22a_b2_nondeg64_panel("smoke", n_roots=2, verify_oracles=True)
        items = [(r.page, q) for r in nd_roots for q in r.queries]
        diag = evaluate_s22a_sum_field_diagnostics(bundle, items, gate_mode="prefix_latched")
        self.assertNotIn("official_gate_metric", diag)
        self.assertEqual(diag["official_root_gate_metric"], "comp_strict_roots")
        self.assertEqual(diag["official_free_field_metric"], "FREE_10ID_exact")
        self.assertTrue(diag["field_diagnostics_are_diagnostic_only"])
        for k in (
            "FREE_10ID_exact", "FORMAT_exact", "A_exact", "B_exact_given_gold_A",
            "S_exact_given_gold_AB", "R_exact_given_gold_prefix", "L_exact_given_gold_prefix",
        ):
            self.assertIn(k, diag)
            self.assertGreaterEqual(diag[k], 0.0)
            self.assertLessEqual(diag[k], 1.0)

        # Verify ALL 6 structured A-D0R verdicts (and NEVER bare STOP_D0!)
        good_impl = {"nonfinite_grad_count": 0, "cache_intact_all": True, "bypass_passed": True, "any_nonfinite_loss": False, "max_grad_norm_seen": 0.5}
        good_fd = {"FORMAT_exact": 1.0, "A_exact": 1.0, "B_exact_given_gold_A": 1.0, "S_exact_given_gold_AB": 1.0, "R_exact_given_gold_prefix": 1.0, "L_exact_given_gold_prefix": 1.0, "PIPES_exact_given_gold_prefix": 1.0, "EOS_exact_given_gold_prefix": 1.0, "FREE_10ID_exact": 1.0}

        # 1. PASS
        v_pass = classify_a_d0r_stop_status(
            b1_strict=16, b1_n=16, b1_legal_rate=1.0, ab_strict=16, ab_n=16, ab_legal_rate=1.0,
            b2_strict=15, b2_jump_strict=16, b2_comp_strict=15, b2_n=16, b2_jump_legal_rate=1.0,
            field_diag=good_fd, impl_checks=good_impl, pass_thresh=15,
        )
        self.assertTrue(v_pass["passed"] and v_pass["status"] == "PASS")

        # 2. STOP_IMPLEMENTATION
        v_impl = classify_a_d0r_stop_status(
            b1_strict=16, b1_n=16, b1_legal_rate=1.0, ab_strict=16, ab_n=16, ab_legal_rate=1.0,
            b2_strict=16, b2_jump_strict=16, b2_comp_strict=16, b2_n=16, b2_jump_legal_rate=1.0,
            field_diag=good_fd, impl_checks={**good_impl, "bypass_passed": False}, pass_thresh=15,
        )
        self.assertEqual(v_impl["status"], "STOP_IMPLEMENTATION")

        # 3. STOP_FORMAT
        v_fmt = classify_a_d0r_stop_status(
            b1_strict=16, b1_n=16, b1_legal_rate=1.0, ab_strict=16, ab_n=16, ab_legal_rate=1.0,
            b2_strict=0, b2_jump_strict=16, b2_comp_strict=0, b2_n=16, b2_jump_legal_rate=1.0,
            field_diag={**good_fd, "FORMAT_exact": 0.4, "FREE_10ID_exact": 0.0}, impl_checks=good_impl, pass_thresh=15,
        )
        self.assertEqual(v_fmt["status"], "STOP_FORMAT")

        # 4. STOP_ADDRESS
        v_addr = classify_a_d0r_stop_status(
            b1_strict=16, b1_n=16, b1_legal_rate=1.0, ab_strict=16, ab_n=16, ab_legal_rate=1.0,
            b2_strict=4, b2_jump_strict=16, b2_comp_strict=4, b2_n=16, b2_jump_legal_rate=1.0,
            field_diag={**good_fd, "A_exact": 0.5, "B_exact_given_gold_A": 0.5, "FREE_10ID_exact": 0.25},
            impl_checks=good_impl, pass_thresh=15,
        )
        self.assertEqual(v_addr["status"], "STOP_ADDRESS")

        # 5. STOP_ARITHMETIC
        v_arith = classify_a_d0r_stop_status(
            b1_strict=16, b1_n=16, b1_legal_rate=1.0, ab_strict=16, ab_n=16, ab_legal_rate=1.0,
            b2_strict=6, b2_jump_strict=16, b2_comp_strict=6, b2_n=16, b2_jump_legal_rate=1.0,
            field_diag={**good_fd, "S_exact_given_gold_AB": 0.55, "FREE_10ID_exact": 0.4},
            impl_checks=good_impl, pass_thresh=15,
        )
        self.assertEqual(v_arith["status"], "STOP_ARITHMETIC")

        # 6. STOP_OPTION_MAP
        v_opt = classify_a_d0r_stop_status(
            b1_strict=16, b1_n=16, b1_legal_rate=1.0, ab_strict=16, ab_n=16, ab_legal_rate=1.0,
            b2_strict=6, b2_jump_strict=16, b2_comp_strict=6, b2_n=16, b2_jump_legal_rate=1.0,
            field_diag={**good_fd, "L_exact_given_gold_prefix": 0.5, "FREE_10ID_exact": 0.4},
            impl_checks=good_impl, pass_thresh=15,
        )
        self.assertEqual(v_opt["status"], "STOP_OPTION_MAP")
        for v in (v_impl, v_fmt, v_addr, v_arith, v_opt):
            self.assertIn(v["status"], S22A_STRUCTURED_STOP_CODES)
            self.assertNotEqual(v["status"], "STOP_D0")

    def test_06b_phase1_strict9_free25_negative_control_stop_address(self) -> None:
        """Negative control matching Phase-1 Colab BF16 A-D0R (strict=9/16, free=25/32) -> STOP_ADDRESS."""
        impl_ok = {
            "nonfinite_grad_count": 0,
            "cache_intact_all": True,
            "bypass_passed": True,
            "any_nonfinite_loss": False,
            "max_grad_norm_seen": 6.9236,
        }
        phase1_field_diag = {
            "official_root_gate_metric": "comp_strict_roots",
            "official_free_field_metric": "FREE_10ID_exact",
            "field_diagnostics_are_diagnostic_only": True,
            "FORMAT_exact": 1.0,
            "FREE_10ID_exact": 25.0 / 32.0,
            "A_exact": 25.0 / 32.0,
            "B_exact_given_gold_A": 1.0,
            "S_exact_given_gold_AB": 1.0,
            "R_exact_given_gold_prefix": 1.0,
            "L_exact_given_gold_prefix": 1.0,
            "PIPES_exact_given_gold_prefix": 1.0,
            "EOS_exact_given_gold_prefix": 1.0,
        }
        verdict = classify_a_d0r_stop_status(
            b1_strict=16,
            b1_n=16,
            b1_legal_rate=1.0,
            ab_strict=16,
            ab_n=16,
            ab_legal_rate=1.0,
            b2_strict=9,
            b2_jump_strict=14,
            b2_comp_strict=9,
            b2_n=16,
            b2_jump_legal_rate=1.0,
            field_diag=phase1_field_diag,
            impl_checks=impl_ok,
            pass_thresh=15,
        )
        self.assertIs(verdict["passed"], False)
        self.assertEqual(verdict["status"], "STOP_ADDRESS")

    def test_07_anti_shortcut_matched_signal_shuffle_equivariance_and_controls(self) -> None:
        bundle = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        ref_byp = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
        inject_s20_lora(bundle.model, init_seed=22200)
        with torch.no_grad():
            for _, p in collect_s20_lora_params(bundle.model):
                p.add_(0.05)

        pools = build_s22a_s1_pools("a_s1_val", n_per_task=2, verify_oracles=True)
        pairs = [r for k in sorted(pools.keys()) for r in pools[k]]
        aud = run_s22a_anti_shortcut_and_equivariance_audit(
            bundle, pairs, ref_bypass_snapshots=ref_byp["snapshots"], gate_mode="prefix_latched"
        )
        for k in ("strict_pair_acc", "side0_acc", "side1_acc", "first_id_flip_rate", "gold_logit_delta"):
            self.assertIn(k, aud)
        self.assertTrue(aud["matched_signal_shuffle"]["all_swaps_matched_template_slot_snr"])
        self.assertGreater(aud["matched_signal_shuffle"]["n_checked"], 0)
        self.assertGreater(aud["alias_equivariance"]["n_checked"], 0)
        self.assertGreater(aud["option_remap_equivariance"]["n_checked"], 0)
        self.assertTrue(aud["prefix_hash_invariance"]["passed"])
        self.assertEqual(aud["POWER_68"]["strict_pair_count"], 0)
        self.assertTrue(aud["POWER_68"]["ctrl_twin_identical_all"])
        self.assertEqual(aud["NULL_68"]["strict_pair_count"], 0)
        self.assertTrue(aud["NULL_68"]["ctrl_twin_identical_all"])
        self.assertTrue(aud["deceptive_text_bypass"]["passed"])
        self.assertEqual(aud["deceptive_text_bypass"]["max_abs_diff"], 0.0)
        self.assertTrue(aud["cache_intact_all"])

    def test_08_compact_bpe_certificate_verified_on_real_qwen35_4b(self) -> None:
        cert_path = PKG_ROOT / "results" / "compact_bpe_certificate.json"
        self.assertTrue(cert_path.is_file(), "Missing results/compact_bpe_certificate.json")
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        self.assertEqual(cert["status"], "PASS")
        self.assertTrue(cert["certified_future_ablation_only"])
        self.assertEqual(cert["round1_gpu_locked_table_tokens"], S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1)
        for req_key in (
            "tokenizer_revision",
            "chat_template_hash",
            "field_value_count",
            "field_token_width",
            "roundtrip_exact",
            "boundary_merge_failures",
            "signal_token_count_min",
            "signal_token_count_max",
            "baseline_352_token_len",
            "compression_ratio",
            "counterfactual_length_mismatches",
            "question_boundary_mismatches",
        ):
            self.assertIn(req_key, cert)
        self.assertTrue(cert["roundtrip_exact"])
        self.assertEqual(cert["boundary_merge_failures"], 0)
        self.assertEqual(cert["signal_token_count_min"], cert["signal_token_count_max"])
        self.assertLess(cert["signal_token_count_max"], 150)
        self.assertEqual(cert["baseline_352_token_len"], 352)
        self.assertGreater(cert["compression_ratio"], 2.5)
        self.assertEqual(cert["counterfactual_length_mismatches"], 0)
        self.assertEqual(cert["question_boundary_mismatches"], 0)

        # Live spot-verify both space_alpha_bijective_63 and dense_offset_digit_131 on real tokenizer
        tok, _ = load_real_qwen35_tokenizer()
        alpha_255, pair_fails = discover_zero_merge_space_alpha_alphabet(tok, required_size=255)
        self.assertEqual(pair_fails, 0)
        c63 = build_space_alpha_bijective_63_codec(alpha_255, pairwise_merge_failures=pair_fails)
        c131 = build_dense_offset_digit_131_codec()
        nd = build_s22a_b2_nondeg64_panel("smoke", n_roots=1, verify_oracles=True)[0]
        st = extract_s20_operator_state(nd.page, mode="full")
        for codec, exp_len in ((c63, 63), (c131, 131)):
            s_enc = codec.encode_state(st)
            self.assertEqual(codec.decode_state(s_enc), (st.slot_rows, st.pair_rows))
            self.assertEqual(len(tok.encode(s_enc, add_special_tokens=False)), exp_len)

    def test_09_full_mock_e2e_pipeline_and_d0r_isolation_guard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "s22a_mock_out"
            buf = io.StringIO()
            with redirect_stdout(buf):
                self.assertEqual(s22a_main(["preflight", "--out-dir", str(out_dir), "--mock"]), 0)
                self.assertEqual(
                    s22a_main(["smoke", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]), 0
                )
                self.assertEqual(
                    s22a_main(["run_a_s1", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]), 0
                )
                self.assertEqual(
                    s22a_main(["run_a_d0r", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]), 0
                )
                self.assertEqual(
                    s22a_main(["run_a_s2", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]), 0
                )
                self.assertEqual(
                    s22a_main(["eval_public", "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]), 0
                )

            pre = json.loads((out_dir / "stage22a_cpu_preflight.json").read_text(encoding="utf-8"))
            sm = json.loads((out_dir / "smoke_receipt.json").read_text(encoding="utf-8"))
            s1 = json.loads((out_dir / "a_s1_receipt.json").read_text(encoding="utf-8"))
            d0r = json.loads((out_dir / "a_d0r_receipt.json").read_text(encoding="utf-8"))
            s2 = json.loads((out_dir / "a_s2_receipt.json").read_text(encoding="utf-8"))
            ev = json.loads((out_dir / "eval_public_receipt.json").read_text(encoding="utf-8"))

            for rec in (pre, sm, s1, d0r, s2, ev):
                self.assertEqual(rec["status"], "PASS")
                self.assertTrue(rec["is_mock"])

            # Verify A-S2 strictly resumed from A-S1 checkpoint (NEVER from overfitted A-D0R!)
            self.assertFalse(d0r["d0r_weights_migrated"])
            self.assertEqual(d0r["source_a_s1_lora_sha256"], s1["checkpoint_lora_sha256"])
            self.assertEqual(s2["source_a_s1_lora_sha256"], s1["checkpoint_lora_sha256"])
            self.assertFalse(s2["resumed_from_a_d0r"])
            self.assertEqual(s2["resumed_from_checkpoint"], "checkpoints/a_s1_final.pt")
            # Checkpoint stage guard rejects loading an a_s2 checkpoint as a_s1!
            with self.assertRaises(RuntimeError):
                load_verified_lora_checkpoint(
                    out_dir / "checkpoints" / "a_s2_final.pt", expected_stage="a_s1", expect_mock=True
                )

            # Verify ENG-8 explicitly tagged as regression stress set (NOT unseen blind)
            self.assertEqual(ev["eng_8_regression_stress"]["panel_role"], "REGRESSION_STRESS_SET_NOT_UNSEEN_BLIND")
            self.assertFalse(ev["eng_8_regression_stress"]["is_unseen_blind"])
            self.assertTrue(ev["hard_controls_and_invariance_ok"])

    def test_10_repo_hygiene_lf_utf8_no_bom_no_host_paths_no_nan(self) -> None:
        bs = chr(92)
        forbidden_substrings = (
            "C" + ":" + bs + "Use" + "rs" + bs,
            "c" + ":" + bs + "use" + "rs" + bs,
            "/" + "Use" + "rs/",
            "/" + "ho" + "me/",
            bs + ".ge" + "mini" + bs,
        )
        text_exts = {".py", ".md", ".json"}
        repo_root = PKG_ROOT.parents[1]
        for path in sorted(PKG_ROOT.rglob("*")):
            if path.is_dir():
                self.assertNotEqual(path.name, "__pycache__", f"Forbidden __pycache__ dir: {path}")
                continue
            self.assertNotEqual(path.suffix, ".pyc", f"Forbidden .pyc file: {path}")
            if path.suffix in text_exts or path.name == "SHA256SUMS":
                raw = path.read_bytes()
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM detected in {path.name}")
                if b"\r\n" in raw:
                    rel_repo = path.relative_to(repo_root).as_posix()
                    st = subprocess.run(
                        ["git", "-C", str(repo_root), "status", "--porcelain", "--", rel_repo],
                        capture_output=True, text=True, check=False,
                    )
                    eol = subprocess.run(
                        ["git", "-C", str(repo_root), "ls-files", "--eol", "--", rel_repo],
                        capture_output=True, text=True, check=False,
                    )
                    blob = subprocess.run(
                        ["git", "-C", str(repo_root), "show", f":{rel_repo}"],
                        capture_output=True, check=False,
                    )
                    is_clean_git_lf_checkout = (
                        st.returncode == 0 and st.stdout.strip() == ""
                        and eol.returncode == 0 and "i/lf" in eol.stdout and "eol=crlf" in eol.stdout
                        and blob.returncode == 0 and b"\r\n" not in blob.stdout
                    )
                    self.assertTrue(is_clean_git_lf_checkout, f"CRLF detected in {path.name}")
                txt = raw.decode("utf-8")
                if path.name != "test_stage22_host_1a.py":
                    for bad in forbidden_substrings:
                        self.assertNotIn(bad, txt, f"Host path leak {bad!r} in {path.name}")
                if path.suffix == ".json":
                    # Strict finite JSON check (reject NaN/Infinity!)
                    parsed = json.loads(
                        txt,
                        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"Non-finite JSON constant: {c}")),
                    )
                    self.assertIsInstance(parsed, dict)


if __name__ == "__main__":
    unittest.main(verbosity=2)
