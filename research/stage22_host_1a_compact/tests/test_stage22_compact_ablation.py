"""Comprehensive CPU unit & E2E verification suite for Stage 22 Compact BPE Ablation (`stage22_host_1a_compact`).

Covers:
1. Strict matched Round-1 contract (exact same `EMFF_STAGE22_HOST_1A_V1` roots, step orders,
   LoRA init seeds & initial snapshot SHA-256, `100% Teacher-Forcing` locked config, `160`/`256`/`256` steps).
2. Live REAL `Qwen/Qwen3.5-4B @ 851bf6e8` certification of `space_alpha_bijective_63` (`63` tokens)
   and `dense_offset_digit_131` (`131` tokens): exact alphabet SHA-256, 0 pairwise merges, 1,024 SUM frames.
3. Scoped `compact_signal_serializer_context`: verifies ONLY signal tokens swap (`352 -> 63` or `131`) while
   `p_ids`, `s_ids`, `target_ids`, `gold_prefix_ids`, `weights`, and `state_sha256` remain bit-identical,
   plus exception-safe restoration of `train_eval_s22a.render_s20_struct_table`.
4. All-panel real-tokenizer audit (`A-S1`, `A-D0R`, `A-S2`, `dev_gate64`, `CF64`, `B2_NONDEG64`, `ENG-8`,
   `POWER_68`, `NULL_68`): 100% exact bijective roundtrip, exact constant token count, 0 boundary merges,
   and 100% `POWER_68`/`NULL_68` twin byte-identity.
5. Compact 100% TF inductive exact-match equivalence to free-run native argmax + anti-shortcut
   (`matched_signal_shuffle`, 24 `S_4` perms, `POWER_68`, `NULL_68`, deceptive pure-text `bypass == 0.0`).
6. Full CLI `--mock` E2E (`preflight -> smoke -> run_a_s1 -> run_a_d0r -> run_a_s2 -> eval_public`) for
   BOTH `space_alpha_bijective_63` and `dense_offset_digit_131` + codec/stage/A-D0R isolation guards.
7. Committed `results/compact63_cpu_preflight.json` receipt & 5-task token-speedup benchmark verification.
8. Strict package hygiene (pure LF, UTF-8 without BOM, zero host paths/usernames, finite JSON, `SHA256SUMS`).
"""
from __future__ import annotations

from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest

import torch

from research.stage20_rcg_rnd import data_s20 as _s20_data
from research.stage20_rcg_rnd.data_s20 import render_s20_struct_table
from research.stage20_rcg_rnd.lora_cache_s20 import (
    build_mock_host_bundle,
    collect_s20_lora_params,
    fork_and_generate_s20_strict,
    hash_lora_snapshot,
    inject_s20_lora,
    prefill_parent_page_s20,
    resolve_primary_eos_id,
    snapshot_s20_lora_weights,
    verify_deceptive_text_native_bypass_s20,
)
from research.stage22_host_1a import (
    S22A_D0R_TOTAL_STEPS,
    S22A_DOMAIN_PREFIX,
    S22A_INIT_SEEDS,
    S22A_LR_END,
    S22A_LR_PEAK,
    S22A_MAX_GRAD_NORM,
    S22A_S1_TOTAL_STEPS,
    S22A_S2_TOTAL_STEPS,
    S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1,
    train_eval_s22a as _s22a_te,
)
from research.stage22_host_1a.compact_bpe_audit import load_real_qwen35_tokenizer
from research.stage22_host_1a.data_s22a import (
    build_s22a_b2_nondeg64_panel,
    build_s22a_d0r_manifest,
    build_s22a_dev_gate64,
    build_s22a_eng8_regression,
    build_s22a_four_flow_step_batches,
    build_s22a_s1_pools,
    build_s22a_s1_step_batches,
    build_s22a_s2_pools,
)
from research.stage22_host_1a.train_eval_s22a import (
    S22ATrainConfig,
    build_s22a_tf_view,
    compute_tf_weighted_ce_and_fields,
    forward_s22a_tf_logits,
    run_s22a_anti_shortcut_and_equivariance_audit,
)

from .. import (
    S22C_BASELINE_TABLE_TOKENS,
    S22C_CERTIFIED_SPACE_ALPHA_255_SHA256,
    S22C_DOMAIN_PREFIX,
    S22C_SPEC_ID,
)
from ..compact_ablation_runner import (
    load_verified_compact_lora_checkpoint,
    main as compact_main,
    preflight_filename_for_codec,
)
from ..compact_codec_s22c import (
    audit_compact_codec_across_all_datasets,
    compact_signal_serializer_context,
    load_certified_compact_codec,
    verify_compact_tokenizer_contract,
)

PKG_ROOT = Path(__file__).resolve().parents[1]


class TestStage22CompactAblation(unittest.TestCase):
    _real_tok_cache = None

    @classmethod
    def _get_real_tok(cls):
        if cls._real_tok_cache is None:
            cls._real_tok_cache = load_real_qwen35_tokenizer()
        return cls._real_tok_cache

    def test_01_matched_round1_contract_roots_step_orders_lora_init_and_tf_cfg(self) -> None:
        self.assertEqual(S22C_DOMAIN_PREFIX, S22A_DOMAIN_PREFIX)
        self.assertEqual(S22C_DOMAIN_PREFIX, "EMFF_STAGE22_HOST_1A_V1")
        self.assertEqual(S22C_BASELINE_TABLE_TOKENS, S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1)
        self.assertEqual(S22A_S1_TOTAL_STEPS, 160)
        self.assertEqual(S22A_D0R_TOTAL_STEPS, 256)
        self.assertEqual(S22A_S2_TOTAL_STEPS, 256)
        self.assertAlmostEqual(S22A_LR_PEAK, 2e-4, places=12)
        self.assertAlmostEqual(S22A_LR_END, 2e-5, places=12)
        self.assertAlmostEqual(S22A_MAX_GRAD_NORM, 1.0, places=12)

        # Locked 100% TF config must fail closed identically to Round 1
        cfg = S22ATrainConfig()
        self.assertTrue(cfg.teacher_forcing)
        self.assertFalse(cfg.self_roll_in)
        self.assertFalse(cfg.scheduled_sampling)
        self.assertFalse(cfg.margin_loss)
        self.assertFalse(cfg.enable_thinking)
        with self.assertRaises(ValueError):
            S22ATrainConfig(teacher_forcing=False)
        with self.assertRaises(ValueError):
            S22ATrainConfig(self_roll_in=True)
        with self.assertRaises(ValueError):
            S22ATrainConfig(enable_thinking=True)

        # Bit-identical LoRA init snapshot with Round-1 seed
        b1 = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        b2 = build_mock_host_bundle(hidden_size=64, num_layers=2, dtype=torch.float32)
        inject_s20_lora(b1.model, init_seed=S22A_INIT_SEEDS["a_s1"])
        inject_s20_lora(b2.model, init_seed=S22A_INIT_SEEDS["a_s1"])
        self.assertEqual(
            hash_lora_snapshot(snapshot_s20_lora_weights(b1.model)),
            hash_lora_snapshot(snapshot_s20_lora_weights(b2.model)),
        )

        # Deterministic step-order parity
        s1_a = build_s22a_s1_step_batches(build_s22a_s1_pools("a_s1_fit", n_per_task=4, verify_oracles=False), split="a_s1_fit", epochs=2, pairs_per_step=8)
        s1_b = build_s22a_s1_step_batches(build_s22a_s1_pools("a_s1_fit", n_per_task=4, verify_oracles=False), split="a_s1_fit", epochs=2, pairs_per_step=8)
        self.assertEqual(
            [[r.root_id for r in b] for b in s1_a],
            [[r.root_id for r in b] for b in s1_b],
        )

    def test_02_certified_codecs_live_qwen35_bijective_constant_width_zero_merges(self) -> None:
        qtok, _ = self._get_real_tok()
        c63 = load_certified_compact_codec("space_alpha_bijective_63", tokenizer=qtok, require_real_tokenizer=True)
        self.assertTrue(c63.verified_on_real_tokenizer)
        self.assertEqual(c63.expected_signal_tokens, 63)
        self.assertEqual(c63.pairwise_merge_failures, 0)
        self.assertEqual(c63.alphabet_sha256, S22C_CERTIFIED_SPACE_ALPHA_255_SHA256)
        self.assertAlmostEqual(c63.signal_compression_ratio, 352.0 / 63.0, places=5)

        c131 = load_certified_compact_codec("dense_offset_digit_131", tokenizer=qtok, require_real_tokenizer=True)
        self.assertTrue(c131.verified_on_real_tokenizer)
        self.assertEqual(c131.expected_signal_tokens, 131)
        self.assertEqual(c131.pairwise_merge_failures, 0)
        self.assertAlmostEqual(c131.signal_compression_ratio, 352.0 / 131.0, places=5)

        for cb in (c63, c131):
            aud = verify_compact_tokenizer_contract(qtok, cb, expect_real_qwen=True)
            self.assertTrue(aud["passed"])
            self.assertEqual(aud["sum_1024_bad_count"], 0)
            self.assertEqual(aud["observed_signal_token_min"], cb.expected_signal_tokens)
            self.assertEqual(aud["observed_signal_token_max"], cb.expected_signal_tokens)
            self.assertTrue(aud["splice_verified_all_5_tasks_and_5_modes"])

        with self.assertRaises(ValueError):
            load_certified_compact_codec("nonexistent_codec")

    def test_03_scoped_serializer_swap_exact_isolation_and_exception_restoration(self) -> None:
        qtok, _ = self._get_real_tok()
        eos_id = resolve_primary_eos_id(None, qtok)
        nd = build_s22a_b2_nondeg64_panel("smoke", n_roots=1, verify_oracles=True)[0]
        q_sum = nd.queries[0]

        # Baseline 352-token view outside context
        v_base = build_s22a_tf_view(qtok, page=nd.page, query=q_sum, flow_name="B2-comp", eos_id=eos_id)
        self.assertEqual(len(v_base.sig_ids), 352)

        for cname, exp_len in (("space_alpha_bijective_63", 63), ("dense_offset_digit_131", 131)):
            cb = load_certified_compact_codec(cname, tokenizer=qtok, require_real_tokenizer=True)
            ser_stats: dict[str, int] = {}
            with compact_signal_serializer_context(cb, tokenizer=qtok, enforce_exact_token_len=True, stats=ser_stats):
                # data_s20.render_s20_struct_table MUST remain untouched!
                self.assertIs(_s20_data.render_s20_struct_table, render_s20_struct_table)
                v_comp = build_s22a_tf_view(qtok, page=nd.page, query=q_sum, flow_name="B2-comp", eos_id=eos_id)

            # Strictly restored after exiting context!
            self.assertIs(_s22a_te.render_s20_struct_table, render_s20_struct_table)
            self.assertEqual(ser_stats["encode_calls"], 1)
            self.assertEqual(ser_stats["roundtrip_verified"], 1)
            self.assertEqual(ser_stats["token_len_checked"], 1)

            # ONLY sig_ids changes; EVERY other component is 100% bit-identical!
            self.assertEqual(len(v_comp.sig_ids), exp_len)
            self.assertEqual(v_comp.p_ids, v_base.p_ids)
            self.assertEqual(v_comp.s_ids, v_base.s_ids)
            self.assertEqual(v_comp.target_ids, v_base.target_ids)
            self.assertEqual(v_comp.gold_prefix_ids, v_base.gold_prefix_ids)
            self.assertEqual(v_comp.weights, v_base.weights)
            self.assertEqual(v_comp.state_sha256, v_base.state_sha256)
            self.assertEqual(v_comp.query_id, v_base.query_id)

        # Verify exception safety restores original serializer cleanly
        cb63 = load_certified_compact_codec("space_alpha_bijective_63", tokenizer=qtok, require_real_tokenizer=True)
        with self.assertRaises(RuntimeError):
            with compact_signal_serializer_context(cb63, tokenizer=qtok, enforce_exact_token_len=True):
                raise RuntimeError("intentional_restore_probe")
        self.assertIs(_s22a_te.render_s20_struct_table, render_s20_struct_table)

    def test_04_all_panels_real_qwen35_bijective_roundtrip_constant_tokens_and_twins(self) -> None:
        qtok, _ = self._get_real_tok()
        c63 = load_certified_compact_codec("space_alpha_bijective_63", tokenizer=qtok, require_real_tokenizer=True)
        c131 = load_certified_compact_codec("dense_offset_digit_131", tokenizer=qtok, require_real_tokenizer=True)

        s1 = build_s22a_s1_pools("preflight", n_per_task=4, verify_oracles=True)
        d0r = build_s22a_d0r_manifest("preflight", n_roots=2, verify_oracles=True)
        s2 = build_s22a_s2_pools("preflight", n_per_flow=4, verify_oracles=True)
        dev = build_s22a_dev_gate64("preflight", n_roots=2, verify_oracles=True)
        nd = build_s22a_b2_nondeg64_panel("preflight", n_roots=4, verify_oracles=True)
        eng = build_s22a_eng8_regression("preflight", n_roots=1, verify_oracles=True)

        groups = {
            **{f"s1_{k}": v for k, v in s1.items()},
            **{f"s2_{k}": v for k, v in s2.items()},
            "d0r_B1": d0r["eval_panels"]["B1"],
            "d0r_AB": d0r["eval_panels"]["B_ABST"],
            "d0r_B2": d0r["eval_panels"]["B2"],
            "d0r_train_B2_comp": d0r["train_pools"]["B2-comp"],
            "dev_B1": dev["B1"],
            "dev_AB": dev["B_ABST"],
            "dev_B2": dev["B2"],
            "b2_nondeg64": nd,
            "eng_8_reg": eng,
        }
        res = audit_compact_codec_across_all_datasets(qtok, c63, root_groups=groups, compare_codecs=[c131])
        self.assertTrue(res["all_passed"])
        for cname, exp_len in (("space_alpha_bijective_63", 63), ("dense_offset_digit_131", 131)):
            aud = res["all_codec_audits"][cname]
            self.assertTrue(aud["passed"])
            self.assertTrue(aud["roundtrip_exact"])
            self.assertEqual(aud["roundtrip_failures"], 0)
            self.assertEqual(aud["forbidden_keyword_hits"], 0)
            self.assertEqual(aud["signal_token_count_min"], exp_len)
            self.assertEqual(aud["signal_token_count_max"], exp_len)
            self.assertEqual(aud["token_len_mismatches"], 0)
            self.assertEqual(aud["inter_row_merge_failures"], 0)
            self.assertEqual(aud["splice_boundary_mismatches"], 0)
            self.assertTrue(aud["power_68_twin_audit"]["all_twins_byte_identical"])
            self.assertTrue(aud["null_68_twin_audit"]["all_twins_byte_identical"])

            spd = res["token_speedup_benchmark"][cname]
            self.assertEqual(spd["signal_tokens_baseline"], 352)
            self.assertEqual(spd["signal_tokens_compact"], exp_len)
            self.assertEqual(spd["signal_tokens_saved"], 352 - exp_len)
            self.assertEqual(set(spd["by_task_5"].keys()), {"SIGN", "AXIS", "JUMP", "PHASE", "SUM"})
            for tt, tinfo in spd["by_task_5"].items():
                self.assertEqual(tinfo["prompt_tokens_saved"], 352 - exp_len, f"Wrong token delta on {tt}")
                self.assertGreater(tinfo["prompt_seq_reduction_ratio"], 1.3)

    def test_05_compact_tf_inductive_exact_match_and_bypass_zero(self) -> None:
        for cname in ("space_alpha_bijective_63", "dense_offset_digit_131"):
            bundle = build_mock_host_bundle(hidden_size=128, num_layers=2, dtype=torch.float32)
            ref_byp = verify_deceptive_text_native_bypass_s20(bundle.model, bundle.tokenizer, device=bundle.device)
            inject_s20_lora(bundle.model, init_seed=S22A_INIT_SEEDS["a_s1"])
            eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
            cb = load_certified_compact_codec(cname, tokenizer=bundle.tokenizer, require_real_tokenizer=False)
            enforce_len = cname == "dense_offset_digit_131"

            nd_root = build_s22a_b2_nondeg64_panel("smoke", n_roots=1, verify_oracles=True)[0]
            q_sum = nd_root.queries[0]

            with compact_signal_serializer_context(cb, tokenizer=bundle.tokenizer, enforce_exact_token_len=enforce_len):
                tf_view = build_s22a_tf_view(
                    bundle.tokenizer, page=nd_root.page, query=q_sum, flow_name="B2-comp", eos_id=eos_id
                )
                if enforce_len:
                    self.assertEqual(len(tf_view.sig_ids), 131)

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
                self.assertTrue(tf_all_match, f"Compact {cname} TF memorization did not reach 10/10 on MockHost")

                parent = prefill_parent_page_s20(
                    bundle.model,
                    prefix_ids=tf_view.p_ids,
                    signal_embeds=None,
                    signal_text_ids=tf_view.sig_ids,
                    page_sha256="compact_inductive_test",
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

                # Anti-shortcut + equivariance + POWER_68/NULL_68 + 24 S4 perms + bypass == 0.0
                pools = build_s22a_s1_pools("a_s1_val", n_per_task=2, verify_oracles=True)
                pairs = [r for k in sorted(pools.keys()) for r in pools[k]]
                aud = run_s22a_anti_shortcut_and_equivariance_audit(
                    bundle, pairs, ref_bypass_snapshots=ref_byp["snapshots"], gate_mode="prefix_latched"
                )
                self.assertTrue(aud["matched_signal_shuffle"]["all_swaps_matched_template_slot_snr"])
                self.assertTrue(aud["prefix_hash_invariance"]["passed"])
                self.assertEqual(aud["POWER_68"]["strict_pair_count"], 0)
                self.assertTrue(aud["POWER_68"]["ctrl_twin_identical_all"])
                self.assertEqual(aud["NULL_68"]["strict_pair_count"], 0)
                self.assertTrue(aud["NULL_68"]["ctrl_twin_identical_all"])
                self.assertTrue(aud["deceptive_text_bypass"]["passed"])
                self.assertEqual(aud["deceptive_text_bypass"]["max_abs_diff"], 0.0)
                self.assertTrue(aud["cache_intact_all"])

    def test_06_full_mock_e2e_63_and_131_plus_codec_and_d0r_isolation_guards(self) -> None:
        for cname in ("space_alpha_bijective_63", "dense_offset_digit_131"):
            with tempfile.TemporaryDirectory() as tmp:
                out_dir = Path(tmp) / f"s22c_mock_{cname}"
                buf = io.StringIO()
                with redirect_stdout(buf):
                    self.assertEqual(compact_main(["preflight", "--codec", cname, "--out-dir", str(out_dir), "--mock"]), 0)
                    self.assertEqual(
                        compact_main(["smoke", "--codec", cname, "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]),
                        0,
                    )
                    self.assertEqual(
                        compact_main(["run_a_s1", "--codec", cname, "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]),
                        0,
                    )
                    self.assertEqual(
                        compact_main(["run_a_d0r", "--codec", cname, "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]),
                        0,
                    )
                    self.assertEqual(
                        compact_main(["run_a_s2", "--codec", cname, "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]),
                        0,
                    )
                    self.assertEqual(
                        compact_main(["eval_public", "--codec", cname, "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]),
                        0,
                    )

                pre = json.loads((out_dir / preflight_filename_for_codec(cname)).read_text(encoding="utf-8"))
                sm = json.loads((out_dir / "smoke_receipt.json").read_text(encoding="utf-8"))
                s1 = json.loads((out_dir / "a_s1_receipt.json").read_text(encoding="utf-8"))
                d0r = json.loads((out_dir / "a_d0r_receipt.json").read_text(encoding="utf-8"))
                s2 = json.loads((out_dir / "a_s2_receipt.json").read_text(encoding="utf-8"))
                ev = json.loads((out_dir / "eval_public_receipt.json").read_text(encoding="utf-8"))

                for rec in (pre, sm, s1, d0r, s2, ev):
                    self.assertEqual(rec["spec_id"], S22C_SPEC_ID)
                    self.assertEqual(rec["codec_name"], cname)
                    self.assertEqual(rec["status"], "PASS")
                    self.assertTrue(rec["is_mock"])

                self.assertFalse(d0r["d0r_weights_migrated"])
                self.assertEqual(d0r["source_a_s1_lora_sha256"], s1["checkpoint_lora_sha256"])
                self.assertEqual(s2["source_a_s1_lora_sha256"], s1["checkpoint_lora_sha256"])
                self.assertFalse(s2["resumed_from_a_d0r"])
                self.assertTrue(ev["hard_controls_and_invariance_ok"])
                self.assertEqual(ev["eng_8_regression_stress"]["panel_role"], "REGRESSION_STRESS_SET_NOT_UNSEEN_BLIND")
                self.assertFalse(ev["eng_8_regression_stress"]["is_unseen_blind"])

                # Fail-closed checkpoint guards: wrong codec AND wrong stage MUST raise!
                other_codec = "dense_offset_digit_131" if cname == "space_alpha_bijective_63" else "space_alpha_bijective_63"
                with self.assertRaises(RuntimeError):
                    load_verified_compact_lora_checkpoint(
                        out_dir / "checkpoints" / "a_s1_final.pt",
                        expected_stage="a_s1",
                        expected_codec=other_codec,
                        expect_mock=True,
                    )
                with self.assertRaises(RuntimeError):
                    load_verified_compact_lora_checkpoint(
                        out_dir / "checkpoints" / "a_s2_final.pt",
                        expected_stage="a_s1",
                        expected_codec=cname,
                        expect_mock=True,
                    )
                # Fail-closed receipt codec guard
                with self.assertRaises((FileNotFoundError, RuntimeError)):
                    with redirect_stdout(io.StringIO()):
                        compact_main(
                            ["run_a_s1", "--codec", other_codec, "--out-dir", str(out_dir), "--device", "cpu", "--dtype", "float32", "--mock"]
                        )

    def test_07_committed_compact63_cpu_preflight_receipt_and_speedup_benchmark(self) -> None:
        receipt_path = PKG_ROOT / "results" / "compact63_cpu_preflight.json"
        self.assertTrue(receipt_path.is_file(), "Missing results/compact63_cpu_preflight.json")
        rec = json.loads(receipt_path.read_text(encoding="utf-8"))
        self.assertEqual(rec["spec_id"], S22C_SPEC_ID)
        self.assertEqual(rec["status"], "PASS")
        self.assertFalse(rec["is_mock"])
        self.assertEqual(rec["codec_name"], "space_alpha_bijective_63")
        self.assertEqual(rec["expected_signal_tokens"], 63)
        self.assertEqual(rec["baseline_signal_tokens"], 352)
        self.assertAlmostEqual(rec["signal_compression_ratio"], 352.0 / 63.0, places=5)
        self.assertEqual(rec["a_s1_schedule"]["total_steps"], 160)
        self.assertEqual(rec["a_d0r_schedule"]["total_steps"], 256)
        self.assertEqual(rec["a_s2_schedule"]["total_steps"], 256)
        self.assertEqual(rec["dev_gate64_roots_audited"], 64)
        self.assertTrue(rec["b2_nondeg64_audit"]["passed"])
        self.assertEqual(rec["b2_nondeg64_audit"]["unique_canonical_states"], 64)
        self.assertTrue(rec["isolation_audit"]["passed"])
        self.assertTrue(rec["cpu_deceptive_text_bypass"]["passed"])
        self.assertEqual(rec["cpu_deceptive_text_bypass"]["max_abs_diff"], 0.0)

        # Full ALL-pages compact audit on real Qwen3.5-4B
        ap = rec["all_pages_compact_audit"]
        self.assertTrue(ap["passed"])
        self.assertTrue(ap["roundtrip_exact"])
        self.assertEqual(ap["roundtrip_failures"], 0)
        self.assertEqual(ap["signal_token_count_min"], 63)
        self.assertEqual(ap["signal_token_count_max"], 63)
        self.assertEqual(ap["token_len_mismatches"], 0)
        self.assertEqual(ap["inter_row_merge_failures"], 0)
        self.assertEqual(ap["splice_boundary_mismatches"], 0)
        self.assertTrue(ap["power_68_twin_audit"]["all_twins_byte_identical"])
        self.assertTrue(ap["null_68_twin_audit"]["all_twins_byte_identical"])
        self.assertGreaterEqual(ap["unique_physical_pages_audited"], 4000)

        # Also verified 131-token pure-numeric codec across all pages
        ap131 = rec["all_codecs_compact_audit"]["dense_offset_digit_131"]
        self.assertTrue(ap131["passed"])
        self.assertEqual(ap131["signal_token_count_min"], 131)
        self.assertEqual(ap131["signal_token_count_max"], 131)

        # Token-speedup benchmark across all 5 tasks
        bench63 = rec["token_speedup_benchmark"]["space_alpha_bijective_63"]
        self.assertEqual(bench63["signal_tokens_saved"], 289)
        self.assertEqual(set(bench63["by_task_5"].keys()), {"SIGN", "AXIS", "JUMP", "PHASE", "SUM"})
        for tt, info in bench63["by_task_5"].items():
            self.assertEqual(info["prompt_tokens_saved"], 289, f"Task {tt} saved != 289")
            self.assertGreater(info["prompt_seq_reduction_ratio"], 1.5, f"Task {tt} prompt ratio too small")

        # Embedded --mock E2E verification receipt
        me2e = rec["mock_e2e_verification"]
        self.assertTrue(me2e["passed"])
        for req_stage in ("preflight", "smoke", "run_a_s1", "run_a_d0r"):
            self.assertIn(req_stage, me2e["stages_run"])
        self.assertFalse(me2e["a_d0r_weights_migrated"])
        self.assertEqual(me2e["a_s1_bypass_max_abs_diff"], 0.0)
        self.assertEqual(me2e["a_d0r_bypass_max_abs_diff"], 0.0)

    def test_08_package_hygiene_lf_utf8_no_bom_no_host_paths_finite_json_and_sha256sums(self) -> None:
        bs = chr(92)
        forbidden_substrings = (
            "C" + ":" + bs + "Use" + "rs" + bs,
            "c" + ":" + bs + "use" + "rs" + bs,
            "/" + "Use" + "rs/",
            "/" + "ho" + "me/",
            bs + ".ge" + "mini" + bs,
        )
        text_exts = {".py", ".md", ".json"}
        for path in sorted(PKG_ROOT.rglob("*")):
            if path.is_dir():
                self.assertNotEqual(path.name, "__pycache__", f"Forbidden __pycache__ dir: {path}")
                continue
            self.assertNotEqual(path.suffix, ".pyc", f"Forbidden .pyc file: {path}")
            if path.suffix in text_exts or path.name == "SHA256SUMS":
                raw = path.read_bytes()
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM detected in {path.name}")
                self.assertNotIn(b"\r\n", raw, f"CRLF detected in {path.name}")
                txt = raw.decode("utf-8")
                if path.name != "test_stage22_compact_ablation.py":
                    for bad in forbidden_substrings:
                        self.assertNotIn(bad, txt, f"Host path leak {bad!r} in {path.name}")
                if path.suffix == ".json":
                    parsed = json.loads(
                        txt,
                        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"Non-finite JSON constant: {c}")),
                    )
                    self.assertIsInstance(parsed, dict)

        sha_path = PKG_ROOT / "SHA256SUMS"
        if sha_path.is_file():
            expected: dict[str, str] = {}
            for line in sha_path.read_text(encoding="utf-8").splitlines():
                if not line.strip():
                    continue
                digest, rel = line.split("  ", 1)
                expected[rel] = digest
            actual_rels = {
                p.relative_to(PKG_ROOT).as_posix()
                for p in PKG_ROOT.rglob("*")
                if p.is_file() and p.name != "SHA256SUMS"
            }
            self.assertEqual(actual_rels, set(expected.keys()))
            for rel, exp_sha in expected.items():
                got_sha = hashlib.sha256((PKG_ROOT / rel).read_bytes()).hexdigest()
                self.assertEqual(got_sha, exp_sha, f"SHA256SUMS mismatch for {rel}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
