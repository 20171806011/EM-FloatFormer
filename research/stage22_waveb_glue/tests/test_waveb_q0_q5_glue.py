"""Single-thread CPU E2E & fail-closed contract tests for `stage22_waveb_glue`."""
from __future__ import annotations

import json
import math
from pathlib import Path
import tempfile
import unittest
from unittest import mock as umock

import torch

torch.set_num_threads(1)

from research.stage20_rcg_rnd.lora_cache_s20 import S20MockTokenizer
from research.stage22_codecs_v2 import S22V2_DISQUALIFICATION_TAG_ALPHA63
from research.stage22_codecs_v2.codecs_signed_s22r2 import MockQwen35CodecTokenizer
from research.stage22_host_1a_v2 import S22A_V2_DOMAIN_PREFIX, S22A_V2_SPEC_ID
from research.stage22_host_1a_v2.train_eval_s22a_v2 import hash_lora_snapshot
from research.stage22_l4_engine.l4_accel_primitives import lock_backend_tuple
from research.stage22_phys_1b_v2 import (
    COPRIMARY_FRONTENDS_V2,
    DEPLOYABLE_FRONTENDS_V2,
    STAGE22_1B_V2_Q4_CALIB_SPLIT,
    STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
)
from research.stage22_phys_1b_v2.panels_1bt_hol import ALL_PANELS_1BT_V2
from research.stage22_waveb_glue import (
    Q3_AD0R_SEEDS,
    Q4_BANNED_CODEC_ALIASES,
    Q5_BLIND64_STATUS,
    Q5_DELTA_MIN_DEGRADED,
    Q5_DELTA_NI_PUB128,
    Q5_EXPECTED_CONTROL_MODES,
    WAVEB_GLUE_SCHEMA_VERSION,
    WAVEB_GLUE_SPEC_ID,
    assert_finite_json,
    read_json,
    write_finite_json_lf,
)
from research.stage22_waveb_glue.waveb_q0_q5_pipeline import (
    _extract_tokenizer_binding_metadata,
    check_ruling_h6_flag_mapping,
    evaluate_as1_strict_6_intersection,
    evaluate_dual_t_oracle_gate,
    guard_no_d0r_to_s2_leak,
    main,
    run_stage_q0,
    run_stage_q1,
    run_stage_q2,
    run_stage_q3,
    run_stage_q4,
    run_stage_q5,
    run_waveb_pipeline,
    select_q4_winning_codec,
    validate_q4_codec_allowlist,
)


def _passing_as1_audit() -> dict:
    return {
        "deceptive_text_bypass": {"passed": True, "max_abs_diff": 0.0},
        "cache_intact_all": True,
        "POWER_68": {"strict_pair_count": 0, "ctrl_twin_identical_all": True},
        "NULL_68": {"strict_pair_count": 0, "ctrl_twin_identical_all": True},
        "matched_signal_shuffle": {
            "signal_causal_drop": 0.40,
            "same_pred_despite_shuffle_rate": 0.25,
        },
        "gold_logit_delta": 1.50,
        "tail16_single_ans": 0.35,
        "full_pair_metrics": {
            "strict_pair_count": 15,
            "n_pairs": 40,
            "by_flow": {"PHASE": {"strict_pair": 6, "n": 8}},
        },
    }


def _write_live_ckpt(
    path: Path,
    *,
    stage: str,
    source_sha: str | None = None,
    val: float = 0.25,
    codec_name: str = "dense_signed_no_delim_155",
) -> str:
    lora_state = {"layers.0.q_proj.lora_A": torch.full((2, 2), float(val), dtype=torch.float32)}
    sha = hash_lora_snapshot(lora_state)
    payload = {
        "spec_id": S22A_V2_SPEC_ID,
        "domain_prefix": S22A_V2_DOMAIN_PREFIX,
        "stage": stage,
        "codec_name": codec_name,
        "step": 4,
        "total_steps": 4,
        "is_mock": False,
        "init_seed": 22100,
        "config_fingerprint": "cfg_fp_test",
        "config": {},
        "lora_state": lora_state,
        "lora_sha256": sha,
        "source_checkpoint_sha256": source_sha,
    }
    path.parent.mkdir(parents=True, exist_ok=True)
    torch.save(payload, path)
    return sha


def _make_fake_live_tokenizer(*, tok_sha: str = "tok_sha_test", eos_id: int = 6):
    tok = S20MockTokenizer()
    tok.eos_token_id = int(eos_id)
    tok.tokenizer_json_sha256 = tok_sha  # type: ignore[attr-defined]
    meta = {
        "available": True,
        "is_real_qwen_tokenizer": True,
        "repo_id": "Qwen/Qwen3.5-4B",
        "revision": "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
        "tokenizer_json_sha256": tok_sha,
        "vocab_size": int(tok.vocab_size),
        "eos_token_id": int(eos_id),
    }
    return tok, meta


def _fake_hol_bundle(tok_obj: object):
    class _FakeHolBundle:
        tokenizer = tok_obj
    return _FakeHolBundle()


def _write_valid_live_q1(out_dir: Path, bt: dict, bt_sha: str) -> None:
    write_finite_json_lf(
        out_dir / "q1" / "q1_receipt.json",
        {
            "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
            "spec_id": WAVEB_GLUE_SPEC_ID,
            "stage": "q1",
            "is_mock": False,
            "is_synthetic_toy": False,
            "host_model_verified": True,
            "compute_dtype": "torch.float32",
            "serial_reference_verified_uncached_unbatched": True,
            "backend_tuple": bt,
            "backend_tuple_sha256": bt_sha,
            "q14_strict_6criterion_cert": {
                "passed": True,
                "is_synthetic_toy": False,
                "host_model_verified": True,
                "serial_reference_verified_uncached_unbatched": True,
            },
            "execution_mode_locked": "BATCHED_CACHED",
            "downstream_ticket_issued": True,
            "verdict": "PASS",
            "passed": True,
        },
    )


def _write_valid_live_q4(
    out_dir: Path,
    bt: dict,
    bt_sha: str,
    *,
    winning_codec: str,
    winning_ckpt_relpath: str,
    a_s1_sha: str,
    a_s2_sha: str,
    tok_meta: dict | None = None,
    tok_obj: object | None = None,
    q4_calib_split: str = STAGE22_1B_V2_Q4_CALIB_SPLIT,
    q4_calib_n_roots: int = 16,
) -> dict:
    if tok_obj is None or tok_meta is None:
        tok_obj, tok_meta = _make_fake_live_tokenizer()
    tok_bind = _extract_tokenizer_binding_metadata(tok_obj, tok_meta, winning_codec)
    payload = {
        "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
        "spec_id": WAVEB_GLUE_SPEC_ID,
        "stage": "q4",
        "is_mock": False,
        "backend_tuple": bt,
        "backend_tuple_sha256": bt_sha,
        "winning_codec": winning_codec,
        "winning_ckpt_relpath": winning_ckpt_relpath,
        "champion_selection_ticket": {
            "winning_codec": winning_codec,
            "winning_ckpt_relpath": winning_ckpt_relpath,
            "a_s1_lora_sha256": a_s1_sha,
            "a_s2_lora_sha256": a_s2_sha,
            "tokenizer_json_sha256": tok_bind["tokenizer_json_sha256"],
            "tokenizer_vocab_size": tok_bind["tokenizer_vocab_size"],
            "tokenizer_eos_token_id": tok_bind["tokenizer_eos_token_id"],
            "codec_splice_sha256": tok_bind["codec_splice_sha256"],
            "q4_calibration_split": q4_calib_split,
            "q4_calibration_n_roots": int(q4_calib_n_roots),
            "q4_calibration_panels": ["B2_NONDEG64"],
            "q4_calibration_root_ids": [],
            "backend_tuple_sha256": bt_sha,
            "dual_t_oracle_passed": True,
            "is_mock": False,
            "downstream_ticket_issued": True,
        },
        "downstream_ticket_issued": True,
        "verdict": "PASS",
        "passed": True,
    }
    write_finite_json_lf(out_dir / "q4" / "q4_receipt.json", payload)
    return payload


def _build_complete_raw_controls(
    *,
    panels: tuple[str, ...],
    ctrl_n: int,
    k_events: int = 0,
) -> dict:
    out: dict = {}
    for panel in panels:
        by_mode: dict = {}
        for cm in Q5_EXPECTED_CONTROL_MODES:
            by_arm: dict = {}
            for fn in DEPLOYABLE_FRONTENDS_V2:
                revs = {
                    f"{STAGE22_1B_V2_Q5_CONFIRM_SPLIT}|ctrl_r{i:06d}": {
                        "any_event": bool(panel == panels[0] and cm == Q5_EXPECTED_CONTROL_MODES[0] and fn == "T_EM2" and i < k_events),
                        "any_query_hit": bool(panel == panels[0] and cm == Q5_EXPECTED_CONTROL_MODES[0] and fn == "T_EM2" and i < k_events),
                        "strict_whole_root": False,
                        "twin_mismatch": False,
                        "cache_mutated": False,
                    }
                    for i in range(ctrl_n)
                }
                by_arm[fn] = {
                    "n_roots_checked": ctrl_n,
                    "any_false_admission_or_leak_roots": (
                        k_events if (panel == panels[0] and cm == Q5_EXPECTED_CONTROL_MODES[0] and fn == "T_EM2") else 0
                    ),
                    "root_events": revs,
                    "passed": not (
                        panel == panels[0] and cm == Q5_EXPECTED_CONTROL_MODES[0] and fn == "T_EM2" and k_events > 0
                    ),
                }
            by_mode[cm] = by_arm
        out[panel] = {"controls": by_mode, "all_controls_passed": (k_events == 0)}
    return out


def _fake_q5_eval_res(
    *,
    n_roots: int = 16,
    ctrl_n_indep: int = 128,
    ctrl_k_events: int = 0,
    controls_passed: bool = True,
    base_split: str = STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
) -> dict:
    deg_em2 = [True] * n_roots
    deg_b0 = [False] * n_roots
    cln_em2 = [True] * n_roots
    cln_b0 = [True] * n_roots
    panel_fe = {
        "T_EM2": {
            "is_deployable": True,
            "rule_host_row0_strict_acc": 1.0,
            "rule_host_row0_mean_ms": 0.1,
            "root_strict_acc": 1.0,
            "coupling_loss_rule_minus_llm": 0.0,
            "n_roots": n_roots,
        },
        "T_B0_PHYS": {
            "is_deployable": True,
            "rule_host_row0_strict_acc": 1.0,
            "rule_host_row0_mean_ms": 0.1,
            "root_strict_acc": 0.0,
            "coupling_loss_rule_minus_llm": 1.0,
            "n_roots": n_roots,
        },
    }
    eval_panels = ALL_PANELS_1BT_V2
    clean_panels = {
        pn: {
            "frontends": panel_fe,
            "root_strict_vectors": {"T_EM2": cln_em2, "T_B0_PHYS": cln_b0},
        }
        for pn in eval_panels
    }
    deg_panels = {
        pn: {
            "frontends": panel_fe,
            "root_strict_vectors": {"T_EM2": deg_em2, "T_B0_PHYS": deg_b0},
        }
        for pn in eval_panels
    }
    return {
        "base_split": base_split,
        "n_roots_per_panel": n_roots,
        "ctrl_n_requested": ctrl_n_indep,
        "panels": list(eval_panels),
        "frontends": list(COPRIMARY_FRONTENDS_V2),
        "execution_mode_locked": "BATCHED_CACHED",
        "execution_mode_executed": "BATCHED_CACHED",
        "used_cached_batched_path": True,
        "used_serial_no_cache_path": False,
        "q1_execution_mode_honored": True,
        "runtime_tokenizer_binding_audit": {"checked": True, "verified": True},
        "controls_passed": controls_passed,
        "integrity_passed": True,
        "c3_triangle_cut_audit": {"passed": True},
        "holm_k2_summary": {},
        "verdict": "PASS",
        "passed": True,
        "clean": {
            "controls": _build_complete_raw_controls(
                panels=eval_panels, ctrl_n=ctrl_n_indep, k_events=ctrl_k_events
            ),
            "panels": clean_panels,
        },
        "degraded": {
            "controls": _build_complete_raw_controls(
                panels=eval_panels, ctrl_n=ctrl_n_indep, k_events=0
            ),
            "panels": deg_panels,
        },
        "independent_control_event_summary": {
            "alpha_1s": 0.05,
            "deduplication_key": "canonical_physical_root_id_core",
            "overall_unique_root_union": {
                "n_independent_roots": ctrl_n_indep,
                "k_any_false_admission_or_leak_events": ctrl_k_events,
                "root_id_cores_count": ctrl_n_indep,
            },
        },
    }


def _fake_hol_host_eval(
    *,
    host_evaluated: bool = True,
    full_suite_passed: bool = True,
    full_coverage_verified: bool = True,
    exec_mode: str = "BATCHED_CACHED",
    q1_mode_honored: bool = True,
    em2_ok: list[int] | None = None,
    edge_ok: list[int] | None = None,
    b0_ok: list[int] | None = None,
) -> dict:
    a_em2 = em2_ok if em2_ok is not None else [1] * 8
    a_edge = edge_ok if edge_ok is not None else [0] * 8
    a_b0 = b0_ok if b0_ok is not None else [0] * 8
    b_em2 = em2_ok if em2_ok is not None else [1] * 8
    b_edge = edge_ok if edge_ok is not None else [0] * 8
    b_b0 = b0_ok if b0_ok is not None else [0] * 8
    return {
        "host_evaluated": host_evaluated,
        "execution_mode_locked": exec_mode,
        "execution_mode_executed": exec_mode,
        "used_cached_batched_path": (exec_mode == "BATCHED_CACHED"),
        "used_serial_no_cache_path": (exec_mode == "SERIAL_NO_CACHE"),
        "q1_execution_mode_honored": q1_mode_honored,
        "full_coverage_verified": full_coverage_verified,
        "full_suite_passed": full_suite_passed,
        "common_physical_root_ids": {
            "subpanel_a": [f"HOL_A|r{i:06d}" for i in range(len(a_em2))],
            "subpanel_b": [f"HOL_B|r{i:06d}" for i in range(len(b_em2))],
        },
        "integrity_passed": True,
        "all_seals_verified": True,
        "all_parent_caches_intact": True,
        "nyquist_rejection_passed": True,
        "root_binary_vectors": {
            "subpanel_a": {
                "em2_host_ok": a_em2,
                "edge_host_ok": a_edge,
                "b0_host_ok": a_b0,
            },
            "subpanel_b": {
                "em2_host_ok": b_em2,
                "edge_host_ok": b_edge,
                "b0_host_ok": b_b0,
            },
        },
    }


def _fake_d0r_receipt(*, seed: int, t2_root_vec: list[int], sha_val: float) -> dict:
    n_roots = len(t2_root_vec)
    all_ok = [1] * n_roots
    t1_item = [1] * (2 * n_roots)
    t2_item = [x for x in t2_root_vec for _ in (0, 1)]
    t12_item = [1] * (2 * n_roots)
    records = []
    for r_i in range(n_roots):
        for vop, rvec in (("T1", all_ok), ("T2", t2_root_vec), ("T12", all_ok)):
            records.append(
                {
                    "root_id": f"d0r_r{r_i:02d}",
                    "query_id": f"d0r_r{r_i:02d}_{vop}_c1",
                    "comp_name": "comp1",
                    "view_op": vop,
                    "is_forced_b2_stratum": False,
                    "b_exact_given_gold_a": int(rvec[r_i]),
                    "a_exact": 1,
                    "full_exact": int(rvec[r_i]),
                    "ce": 0.05,
                }
            )
    return {
        "status": "PASS",
        "checkpoint_lora_sha256": f"d0r_sha_{seed}_{sha_val}",
        "eval_full": {
            "B2": {"comp_strict_roots": n_roots, "n_roots": n_roots},
            "cache_intact_all": True,
        },
        "per_view_ce": {
            "per_view_b_given_gold_a_acc": {"T1": 1.0, "T2": sum(t2_root_vec) / float(n_roots), "T12": 1.0},
            "b_given_gold_a_binary_by_view_4view": {"T1": t1_item, "T2": t2_item, "T12": t12_item},
            "b_given_gold_a_root_binary_by_view_4view": {"T1": all_ok, "T2": list(t2_root_vec), "T12": all_ok},
            "abs_flip_minus_clean_ce": 0.05,
            "records": records,
        },
        "clamp_5replay": {"cache_intact_all": True},
        "deceptive_text_bypass": {"passed": True, "max_abs_diff": 0.0},
        "verdict": {"status": "PASS", "diagnostic_evidence": {}},
        "history": [{"nonfinite_grad_count": 0}],
    }


def _fake_passing_as1_receipt(*, ckpt_path: Path, s1_sha: str) -> dict:
    return {
        "status": "PASS_SIGNAL_GROUNDED",
        "is_mock": False,
        "codec_name": "base352",
        "checkpoint_lora_sha256": s1_sha,
        "val_audit": _passing_as1_audit(),
    }


class TestWaveBQ0Q5GlueContracts(unittest.TestCase):
    def setUp(self) -> None:
        torch.set_num_threads(1)

    def test_ruling_h6_cross_package_flag_mapping(self) -> None:
        info = check_ruling_h6_flag_mapping()
        self.assertTrue(info["verified"])
        self.assertEqual(info["host_1a_v2_p0_act_flags"], {"p0_act_active_q_only": True, "isolate_q_gate": True})
        self.assertEqual(info["l4_engine_p0_act_flags"], {"compact_q_only": True, "isolate_q_gate": False})
        self.assertAlmostEqual(info["rslora_scaling_r16_host_v2"], 1.0, places=12)
        self.assertAlmostEqual(info["rslora_scaling_r16_parity_strict"], 1.0, places=12)

    def test_mock_with_cuda_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaises(RuntimeError):
                main(["--stage", "q0", "--mock", "--device", "cuda", "--dtype", "bfloat16", "--out-dir", td])

    def test_q3_as1_strict_6_condition_intersection(self) -> None:
        ok_res = evaluate_as1_strict_6_intersection(_passing_as1_audit())
        self.assertTrue(ok_res["passed"])
        self.assertEqual(ok_res["status"], "PASS_SIGNAL_GROUNDED")
        self.assertTrue(ok_res["downstream_ticket_issued"])

        # Each individual failure must block downstream ticket issuance
        mutators = [
            lambda a: a["matched_signal_shuffle"].__setitem__("signal_causal_drop", 0.29),
            lambda a: a.__setitem__("gold_logit_delta", 0.99),
            lambda a: a["matched_signal_shuffle"].__setitem__("same_pred_despite_shuffle_rate", 0.50),
            lambda a: a["full_pair_metrics"]["by_flow"]["PHASE"].__setitem__("strict_pair", 4),
            lambda a: a["full_pair_metrics"].__setitem__("strict_pair_count", 9),
            lambda a: a.__setitem__("tail16_single_ans", 0.46),
            lambda a: a["POWER_68"].__setitem__("strict_pair_count", 1),
            lambda a: a["deceptive_text_bypass"].__setitem__("max_abs_diff", 1e-6),
        ]
        for idx, mut in enumerate(mutators):
            bad = _passing_as1_audit()
            mut(bad)
            res = evaluate_as1_strict_6_intersection(bad)
            with self.subTest(mutator_idx=idx):
                self.assertFalse(res["passed"])
                self.assertEqual(res["status"], "FORMAT_INIT_ONLY")
                self.assertEqual(res["equivariance_status"], "VACUOUS_SIGNAL_BLIND")
                self.assertFalse(res["downstream_ticket_issued"])

    def test_q4_alpha63_hard_ban_and_dual_t_oracle_gate(self) -> None:
        # Allowed 3-arm signed-decimal matrix passes
        res = validate_q4_codec_allowlist(("base352", "dense_signed_no_delim_155", "arrow_colon_209"), target="1B-T")
        self.assertEqual(len(res), 3)

        # Every alpha63 alias is hard-banned on 1B-T and blind64
        for bad_codec in sorted(Q4_BANNED_CODEC_ALIASES):
            with self.subTest(banned=bad_codec):
                with self.assertRaises(ValueError):
                    validate_q4_codec_allowlist((bad_codec,), target="1B-T")
                with self.assertRaises(ValueError):
                    validate_q4_codec_allowlist((bad_codec,), target="blind64")

        # Dot #58 dual T_ORACLE gate: TWO DISTINCT conditions!
        g_pass_61 = evaluate_dual_t_oracle_gate(hits_0db=61, hits_5db=61, hits_10db=64, n_roots=64)
        self.assertTrue(g_pass_61["passed"])
        self.assertTrue(g_pass_61["two_conditions_distinct"])

        # Fails relative drop (64 - 60 = 4 > 3) even though abs 60 >= 58!
        g_fail_drop = evaluate_dual_t_oracle_gate(hits_0db=60, hits_5db=64, hits_10db=64, n_roots=64)
        self.assertFalse(g_fail_drop["passed"])
        self.assertTrue(g_fail_drop["abs_floor_passed"])
        self.assertFalse(g_fail_drop["rel_drop_passed"])
        self.assertEqual(g_fail_drop["effective_min_hits_0db"], 61)

        # Fails absolute floor (57 < 58) even though drop = 0 <= 3!
        g_fail_abs = evaluate_dual_t_oracle_gate(hits_0db=57, hits_5db=57, hits_10db=57, n_roots=64)
        self.assertFalse(g_fail_abs["passed"])
        self.assertFalse(g_fail_abs["abs_floor_passed"])
        self.assertTrue(g_fail_abs["rel_drop_passed"])

        # Promotion rule: tie keeps dense155; +3 pp promotes arrow_colon_209
        tie = select_q4_winning_codec(
            {
                "base352": {"dual_t_oracle_gate": {"passed": True}, "a_exact": 0.94, "u_gt_v_err_a": 0.06},
                "dense_signed_no_delim_155": {"dual_t_oracle_gate": {"passed": True}, "a_exact": 0.95, "u_gt_v_err_a": 0.05},
                "arrow_colon_209": {"dual_t_oracle_gate": {"passed": True}, "a_exact": 0.96, "u_gt_v_err_a": 0.04},
            }
        )
        self.assertEqual(tie["winner"], "dense_signed_no_delim_155")
        promo = select_q4_winning_codec(
            {
                "dense_signed_no_delim_155": {"dual_t_oracle_gate": {"passed": True}, "a_exact": 0.90, "u_gt_v_err_a": 0.10},
                "arrow_colon_209": {"dual_t_oracle_gate": {"passed": True}, "a_exact": 0.935, "u_gt_v_err_a": 0.065},
            }
        )
        self.assertEqual(promo["winner"], "arrow_colon_209")
        # Missing a_exact / u_gt_v_err_a MUST NOT promote arrow_colon_209
        missing_fields = select_q4_winning_codec(
            {
                "dense_signed_no_delim_155": {"dual_t_oracle_gate": {"passed": True}, "a_exact": None, "u_gt_v_err_a": None},
                "arrow_colon_209": {"dual_t_oracle_gate": {"passed": True}, "a_exact": None, "u_gt_v_err_a": None},
            }
        )
        self.assertEqual(missing_fields["winner"], "dense_signed_no_delim_155")
        none_pass = select_q4_winning_codec(
            {"dense_signed_no_delim_155": {"dual_t_oracle_gate": {"passed": False}}}
        )
        self.assertIsNone(none_pass["winner"])

    def test_q1_parity_failure_triggers_serial_fallback_to_q2(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            q1 = run_stage_q1(
                out_dir=out_dir,
                device="cpu",
                dtype_str="float32",
                mock=True,
                simulate_q1_parity_failure=True,
            )
            self.assertTrue(q1["passed"])
            self.assertEqual(q1["verdict"], "PASS_FALLBACK_SERIAL")
            self.assertEqual(q1["execution_mode_locked"], "SERIAL_B1_UNCACHED")
            self.assertTrue(q1["fallback_to_serial_triggered"])
            self.assertEqual(q1["execution_mode_params"]["selected_micro_batch_size"], 1)

            q2 = run_stage_q2(
                out_dir=out_dir,
                device="cpu",
                dtype_str="float32",
                mock=True,
                q2_steps=2,
            )
            self.assertTrue(q2["passed"])
            self.assertEqual(q2["execution_mode_used"], "SERIAL_B1_UNCACHED")
            self.assertEqual(q2["micro_batch_size_used"], 1)

    def test_full_e2e_mock_q0_to_q5_pipeline_cli(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "waveb_e2e_mock"
            rc = main(["--stage", "all", "--mock", "--out-dir", str(out_dir)])
            self.assertEqual(rc, 0)

            summary_p = out_dir / "waveb_q0_q5_summary.json"
            self.assertTrue(summary_p.is_file())
            summary = read_json(summary_p)
            self.assertEqual(summary["spec_id"], WAVEB_GLUE_SPEC_ID)
            self.assertEqual(summary["stages_executed"], ["q0", "q1", "q2", "q3", "q4", "q5"])
            self.assertTrue(summary["all_passed"])
            self.assertEqual(summary["blind64_status"], Q5_BLIND64_STATUS)
            self.assertEqual(
                set(summary["wired_packages"].keys()),
                {
                    "stage22_host_1a_v2",
                    "stage22_codecs_v2",
                    "stage22_phys_1b_v2",
                    "stage22_l4_engine",
                    "stage22_stats_v2",
                    "stage22_parity_strict",
                },
            )

            # Verify every JSON artifact is pure LF, no BOM, finite
            json_files = sorted(out_dir.rglob("*.json"))
            self.assertGreaterEqual(len(json_files), 8)
            for jf in json_files:
                raw = jf.read_bytes()
                self.assertNotIn(b"\r\n", raw, f"CRLF detected in {jf.name}")
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM detected in {jf.name}")
                assert_finite_json(json.loads(raw.decode("utf-8")), jf.name)

            # Q0 checks
            q0 = read_json(out_dir / "q0" / "q0_receipt.json")
            self.assertIn("legal_wrong_A_follow_rate", q0["clamp_5replay"])
            self.assertEqual(q0["sign_orientation_probe_16step"]["probe_steps"], 16)
            self.assertIn("paired", q0["sign_orientation_probe_16step"]["arms"])
            self.assertIn("pos_only", q0["sign_orientation_probe_16step"]["arms"])
            self.assertEqual(q0["deceptive_text_bypass"]["max_abs_diff"], 0.0)
            self.assertTrue(q0["is_diagnostic_only"])
            self.assertTrue(q0["diagnostic_ok"])
            self.assertFalse(q0["authorized_to_advance"])
            self.assertFalse(q0["production_eligible"])
            self.assertFalse(q0["full_q0_qualification_proven"])
            self.assertFalse(q0["downstream_ticket_issued"])

            # Q1 checks
            q1 = read_json(out_dir / "q1" / "q1_receipt.json")
            self.assertTrue(q1["m14_phase0_parity"]["passed"])
            self.assertTrue(q1["q14_strict_6criterion_cert"]["passed"])
            self.assertFalse(q1["is_synthetic_toy"])
            self.assertTrue(q1["host_model_verified"])
            self.assertFalse(q1["q14_strict_6criterion_cert"]["is_synthetic_toy"])
            self.assertTrue(q1["q14_strict_6criterion_cert"]["host_model_verified"])
            self.assertTrue(q1["serial_reference_verified_uncached_unbatched"])
            self.assertTrue(q1["downstream_ticket_issued"])
            self.assertTrue(q1["wave_b_manifest_validation"]["passed"])
            self.assertEqual(q1["execution_mode_locked"], "BATCHED_CACHED")
            self.assertFalse(q1["fallback_to_serial_triggered"])
            self.assertTrue(all(q1["per_flow_jump_spike_audit"]["assertions"].values()))

            # Q2 checks
            q2 = read_json(out_dir / "q2" / "q2_receipt.json")
            self.assertEqual(q2["codec_name"], "base352")
            self.assertEqual(q2["micro_batch_size_used"], 4)
            self.assertTrue(q2["backend_lock_check"]["backend_matched"])
            self.assertTrue(q2["frozen_weights_immutable"])
            self.assertEqual(q2["nonfinite_grad_count"], 0)

            # Q3 checks + zero A-D0R -> A-S2 leak guard
            q3 = read_json(out_dir / "q3" / "q3_receipt.json")
            self.assertEqual(q3["a_d0r_3seed"]["seeds"], [22100, 22101, 22102])
            self.assertTrue(q3["a_d0r_3seed"]["never_claim_48_independent_confirmation_roots"])
            q97_row = next(r for r in q3["a_d0r_3seed"]["q12_binomial_calibration"]["rows"] if math.isclose(r["q"], 0.97))
            self.assertAlmostEqual(q97_row["old_gate_pass"], 0.774162, places=5)
            self.assertAlmostEqual(q97_row["new_gate_pass_root_count_only"], 0.984577, places=5)
            self.assertEqual(
                q3["a_s2_wsd512"]["selection_mode"],
                "FIXED_SINGLE_BRANCH_NOT_MULTI_BRANCH_SELECTION",
            )
            self.assertIn("raw_root_seed_view_records", q3["a_d0r_3seed"])
            self.assertGreater(len(q3["a_d0r_3seed"]["raw_root_seed_view_records"]), 0)
            self.assertIn("t12_independent_eval", q3["a_s2_wsd512"])
            self.assertIn("power_68_eval", q3["a_s2_wsd512"])
            self.assertIn("null_68_eval", q3["a_s2_wsd512"])
            self.assertFalse(q3["a_s2_wsd512"]["d0r_weights_migrated"])
            self.assertTrue(q3["a_s2_wsd512"]["zero_d0r_to_s2_leak_verified"])
            # Random mock A-S1 MUST remain FORMAT_INIT_ONLY with no downstream ticket
            self.assertEqual(q3["a_s1_v2_receipt_summary"]["strict_6_intersection"]["status"], "FORMAT_INIT_ONLY")
            self.assertFalse(q3["downstream_ticket_issued"])

            # Adversarial check: guard_no_d0r_to_s2_leak MUST reject A-D0R checkpoint and accept A-S1
            s1_ckpt = out_dir / "q3" / "a_s1" / "checkpoints" / "a_s1_final.pt"
            d0r_ckpt = out_dir / "q3" / "a_d0r" / "seed_22100" / "checkpoints" / "a_d0r_final.pt"
            ck_ok = guard_no_d0r_to_s2_leak(s1_ckpt, expect_mock=True)
            self.assertEqual(ck_ok["stage"], "a_s1")
            with self.assertRaises(RuntimeError):
                guard_no_d0r_to_s2_leak(d0r_ckpt, expect_mock=True)

            # Q4 checks
            q4 = read_json(out_dir / "q4" / "q4_receipt.json")
            self.assertEqual(q4["validated_codecs"], ["base352", "dense_signed_no_delim_155", "arrow_colon_209"])
            self.assertTrue(q4["banned_alpha63_verified_disqualified"])
            self.assertEqual(
                q4["snr_shift_audit_alpha63_negctrl"]["codecs"]["space_alpha_bijective_63_archived_negctrl"]["disqualification_verdict"],
                S22V2_DISQUALIFICATION_TAG_ALPHA63,
            )
            shas = {v["canonical_table_sha256"] for v in q4["hook_checks"].values()}
            self.assertEqual(len(shas), 1)
            self.assertIn(q4["winning_codec"], {"base352", "dense_signed_no_delim_155", "arrow_colon_209"})
            self.assertNotIn(q4["winning_codec"], Q4_BANNED_CODEC_ALIASES)
            self.assertEqual(
                q4["champion_selection_ticket"]["q4_calibration_split"],
                STAGE22_1B_V2_Q4_CALIB_SPLIT,
            )
            self.assertGreater(len(q4["champion_selection_ticket"]["q4_calibration_root_ids"]), 0)

            # Q5 checks
            q5 = read_json(out_dir / "q5" / "q5_receipt.json")
            self.assertEqual(q5["blind64_status"], Q5_BLIND64_STATUS)
            self.assertFalse(q5["blind64_auto_unseal_allowed"])
            self.assertTrue(q5["q4_q5_root_disjoint_audit"]["disjoint_verified"])
            self.assertEqual(q5["q5_scientific_scope"], "PUBLIC_CONFIRM_DISJOINT_ROOTS")
            self.assertEqual(q5["eval_1bt_pub128_summary"]["base_split"], STAGE22_1B_V2_Q5_CONFIRM_SPLIT)
            self.assertFalse(q5["hol_frontend_synthetic_fixtures"]["is_host_evidence"])
            self.assertIn("hol_preregistered_ticket", q5)
            self.assertTrue(q5["q12_outward_rounding_cert_audit"]["ok"])
            self.assertTrue(q5["independent_control_event_audit"]["formal_control_gate_eligible"])
            self.assertNotIn("hol_1bt_suite_a_to_d", q5)
            self.assertTrue(q5["hol_frontend_synthetic_fixtures"]["passed"])
            self.assertTrue(q5["hol_frozen_host_eval"]["host_evaluated"])
            self.assertEqual(
                q5["q12_hol_mechanism_family"]["input_mode"],
                "ROOT_LEVEL_PAIRED_BINARY_VECTORS",
            )
            self.assertFalse(q5["q12_hol_mechanism_family"]["bool_to_p_conversion_used"])
            self.assertTrue(q5["q12_bnb_global_supremum_certified"])
            self.assertTrue(q5["independent_control_event_audit"]["evaluate_independent_control_events"]["controls_passed"])
            self.assertTrue((out_dir / "q5" / "per_root_predictions.jsonl").is_file())
            self.assertFalse(q5["q12_nonzero_margin_k2_inference"]["zero_diff_mcnemar_used"])
            self.assertTrue(q5["q12_nonzero_margin_k2_inference"]["backend_tuple_verified_equal"])
            contrasts = q5["q12_nonzero_margin_k2_inference"]["contrasts"]
            self.assertAlmostEqual(
                contrasts["B2_NONDEG64_g4_5dB_EM2_minus_B0"]["margin"], Q5_DELTA_MIN_DEGRADED, places=12
            )
            self.assertAlmostEqual(
                contrasts["B2_NONDEG64_g0_10dB_NI_EM2_minus_B0"]["margin"], Q5_DELTA_NI_PUB128, places=12
            )
            decs = q5["q12_nonzero_margin_k2_inference"]["decision_frameworks"]
            self.assertEqual(set(decs.keys()), {"iut_simultaneous", "holm_stepdown_k2", "bonferroni_k2"})
            row0_entries = [r for r in q5["results_table_with_row0_rulehost"] if r["row_index"] == 0]
            self.assertGreaterEqual(len(row0_entries), 4)
            self.assertTrue(all(r["arm"] == "solve_sealed_table_rule_host" for r in row0_entries))

    # ------------------------------------------------------------------
    # 6 Zero-GPU Negative-Control Tests (assert next paid call_count == 0)
    # ------------------------------------------------------------------

    def test_negctrl_01_missing_failed_or_mock_q1_blocks_downstream_zero_paid_calls(self) -> None:
        bt_obj = lock_backend_tuple("cpu")
        bt = bt_obj.to_dict()
        bt_sha = bt_obj.digest_sha256()

        cases: list[tuple[str, dict | None]] = [
            ("missing_q1", None),
            (
                "failed_q1",
                {
                    "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
                    "spec_id": WAVEB_GLUE_SPEC_ID,
                    "stage": "q1",
                    "is_mock": False,
                    "is_synthetic_toy": False,
                    "host_model_verified": True,
                    "serial_reference_verified_uncached_unbatched": True,
                    "backend_tuple": bt,
                    "backend_tuple_sha256": bt_sha,
                    "q14_strict_6criterion_cert": {"passed": False, "is_synthetic_toy": False, "host_model_verified": True},
                    "execution_mode_locked": "BATCHED_CACHED",
                    "downstream_ticket_issued": False,
                    "verdict": "FAIL_Q1_PARITY",
                    "passed": False,
                },
            ),
            (
                "mock_q1",
                {
                    "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
                    "spec_id": WAVEB_GLUE_SPEC_ID,
                    "stage": "q1",
                    "is_mock": True,
                    "is_synthetic_toy": False,
                    "host_model_verified": True,
                    "serial_reference_verified_uncached_unbatched": True,
                    "backend_tuple": bt,
                    "backend_tuple_sha256": bt_sha,
                    "q14_strict_6criterion_cert": {"passed": True, "is_synthetic_toy": False, "host_model_verified": True},
                    "execution_mode_locked": "BATCHED_CACHED",
                    "downstream_ticket_issued": True,
                    "verdict": "PASS",
                    "passed": True,
                },
            ),
        ]

        mod = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"
        for label, q1_payload in cases:
            with tempfile.TemporaryDirectory() as td:
                out_dir = Path(td)
                if q1_payload is not None:
                    write_finite_json_lf(out_dir / "q1" / "q1_receipt.json", q1_payload)
                with (
                    umock.patch(f"{mod}.load_s20_host_bundle") as spy_load,
                    umock.patch(f"{mod}.cmd_run_a_s1_v2") as spy_s1,
                    umock.patch(f"{mod}.run_frozen_host_paired_eval_v2") as spy_eval,
                ):
                    for fn in (
                        lambda: run_stage_q2(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False),
                        lambda: run_stage_q3(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False),
                        lambda: run_stage_q4(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False),
                        lambda: run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False),
                        lambda: run_waveb_pipeline(stage="q2", out_dir=out_dir, device="cpu", dtype_str="float32", mock=False),
                        lambda: run_waveb_pipeline(stage="q5", out_dir=out_dir, device="cpu", dtype_str="float32", mock=False),
                    ):
                        with self.subTest(case=label):
                            with self.assertRaises(RuntimeError):
                                fn()
                    self.assertEqual(spy_load.call_count, 0)
                    self.assertEqual(spy_s1.call_count, 0)
                    self.assertEqual(spy_eval.call_count, 0)

    def test_negctrl_02_wrong_codec_or_missing_champion_ckpt_blocks_q5_zero_paid_calls(self) -> None:
        bt_obj = lock_backend_tuple("cpu")
        bt = bt_obj.to_dict()
        bt_sha = bt_obj.digest_sha256()
        mod = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            _write_valid_live_q1(out_dir, bt, bt_sha)
            # Decoy Q3 base352 checkpoint on disk MUST NEVER be substituted for missing dense155 champion!
            decoy_s1_sha = _write_live_ckpt(out_dir / "q3" / "a_s1" / "checkpoints" / "a_s1_final.pt", stage="a_s1", val=0.1)
            decoy_s2_sha = _write_live_ckpt(
                out_dir / "q3" / "a_s2" / "checkpoints" / "a_s2_final.pt",
                stage="a_s2",
                source_sha=decoy_s1_sha,
                val=0.2,
            )
            missing_rel = "q4/arms/dense_signed_no_delim_155/a_s2/checkpoints/a_s2_final.pt"
            _write_valid_live_q4(
                out_dir,
                bt,
                bt_sha,
                winning_codec="dense_signed_no_delim_155",
                winning_ckpt_relpath=missing_rel,
                a_s1_sha=decoy_s1_sha,
                a_s2_sha=decoy_s2_sha,
            )
            with (
                umock.patch(f"{mod}.run_frozen_host_paired_eval_v2") as spy_eval,
                umock.patch(f"{mod}._load_frozen_host_for_eval") as spy_load,
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q5(
                        out_dir=out_dir,
                        device="cpu",
                        dtype_str="float32",
                        mock=False,
                        winning_codec="base352",
                    )
                with self.assertRaises(RuntimeError):
                    run_stage_q5(
                        out_dir=out_dir,
                        device="cpu",
                        dtype_str="float32",
                        mock=False,
                    )
                self.assertEqual(spy_eval.call_count, 0)
                self.assertEqual(spy_load.call_count, 0)

    def test_negctrl_03_q3_b_condition_failure_blocks_as2_zero_paid_calls(self) -> None:
        bt_obj = lock_backend_tuple("cpu")
        bt = bt_obj.to_dict()
        bt_sha = bt_obj.digest_sha256()
        mod = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            _write_valid_live_q1(out_dir, bt, bt_sha)
            s1_ckpt = out_dir / "q3" / "a_s1" / "checkpoints" / "a_s1_final.pt"
            s1_sha = _write_live_ckpt(s1_ckpt, stage="a_s1", val=0.3)

            def _fake_s1(**_kw):
                return _fake_passing_as1_receipt(ckpt_path=s1_ckpt, s1_sha=s1_sha)

            def _fake_d0r(**kw):
                seed = int(kw["run_seed"])
                # Seed 22101 fails B|gold_A(T2): 14/16 < 15/16 despite 16/16 B2-comp strict!
                t2_vec = ([1] * 14 + [0] * 2) if seed == 22101 else ([1] * 16)
                return _fake_d0r_receipt(seed=seed, t2_root_vec=t2_vec, sha_val=float(seed))

            with (
                umock.patch(f"{mod}.cmd_run_a_s1_v2", side_effect=_fake_s1),
                umock.patch(f"{mod}.cmd_run_a_d0r_v2", side_effect=_fake_d0r),
                umock.patch(f"{mod}.cmd_run_a_s2_v2") as spy_s2,
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q3(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False)
                self.assertEqual(spy_s2.call_count, 0)

            q3_rec = read_json(out_dir / "q3" / "q3_receipt.json")
            self.assertEqual(q3_rec["verdict"], "BLOCKED_AD0R_GATE_BEFORE_AS2")
            self.assertFalse(q3_rec["a_s2_launched"])
            self.assertFalse(q3_rec["downstream_ticket_issued"])
            self.assertFalse(q3_rec["a_d0r_3seed"]["b_condition_passed"])
            self.assertEqual(
                len(q3_rec["a_d0r_3seed"]["raw_root_seed_view_records"]),
                len(Q3_AD0R_SEEDS) * 16 * 3,
            )

    def test_negctrl_04_q3_missing_independent_t12_or_nonzero_ctrl_blocks_q4_zero_paid_calls(self) -> None:
        bt_obj = lock_backend_tuple("cpu")
        bt = bt_obj.to_dict()
        bt_sha = bt_obj.digest_sha256()
        mod = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"

        for subcase in ("missing_t12_independent_eval", "nonzero_power_68"):
            with tempfile.TemporaryDirectory() as td:
                out_dir = Path(td)
                _write_valid_live_q1(out_dir, bt, bt_sha)
                s1_ckpt = out_dir / "q3" / "a_s1" / "checkpoints" / "a_s1_final.pt"
                s1_sha = _write_live_ckpt(s1_ckpt, stage="a_s1", val=0.4)

                def _fake_s1(**_kw):
                    return _fake_passing_as1_receipt(ckpt_path=s1_ckpt, s1_sha=s1_sha)

                def _fake_d0r(**kw):
                    seed = int(kw["run_seed"])
                    return _fake_d0r_receipt(seed=seed, t2_root_vec=[1] * 16, sha_val=float(seed))

                def _fake_s2(**_kw):
                    rec = {
                        "source_a_s1_lora_sha256": s1_sha,
                        "checkpoint_lora_sha256": "s2_sha_fake",
                        "d0r_weights_migrated": False,
                        "deceptive_text_bypass": {"passed": True, "max_abs_diff": 0.0},
                        "a_s2_val64_eval": {
                            "B2": {"comp_strict_roots": 64, "n_roots": 64},
                            "CF64": {"strict_roots": 64, "n_roots": 64},
                            "cache_intact_all": True,
                        },
                        "b2_nondeg64_eval": {
                            "strict_roots_both_queries": 64,
                            "n_roots": 64,
                            "cache_intact_all": True,
                        },
                        "power_68_eval": {
                            "power_68_count": (1 if subcase == "nonzero_power_68" else 0),
                            "cache_intact_all": True,
                            "ctrl_twin_identical_all": True,
                        },
                        "null_68_eval": {
                            "null_68_count": 0,
                            "cache_intact_all": True,
                            "ctrl_twin_identical_all": True,
                        },
                        "a_s2_gate_verdict": {"passed": (subcase != "nonzero_power_68")},
                    }
                    if subcase != "missing_t12_independent_eval":
                        rec["t12_independent_eval"] = {
                            "strict_exact": 16,
                            "n_items": 16,
                            "independent_of_cf64_evaluator": True,
                            "cache_intact_all": True,
                        }
                    return rec

                with (
                    umock.patch(f"{mod}.cmd_run_a_s1_v2", side_effect=_fake_s1),
                    umock.patch(f"{mod}.cmd_run_a_d0r_v2", side_effect=_fake_d0r),
                    umock.patch(f"{mod}.cmd_run_a_s2_v2", side_effect=_fake_s2),
                ):
                    with self.subTest(subcase=subcase):
                        with self.assertRaises(RuntimeError):
                            run_stage_q3(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False)
                        q3_rec = read_json(out_dir / "q3" / "q3_receipt.json")
                        self.assertFalse(q3_rec["downstream_ticket_issued"])

                with (
                    umock.patch(f"{mod}.cmd_run_a_s1_v2") as spy_q4_s1,
                    umock.patch(f"{mod}.cmd_run_a_s2_v2") as spy_q4_s2,
                    umock.patch(f"{mod}.load_s20_host_bundle") as spy_q4_load,
                ):
                    with self.subTest(subcase=subcase):
                        with self.assertRaises(RuntimeError):
                            run_stage_q4(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False)
                    self.assertEqual(spy_q4_s1.call_count, 0)
                    self.assertEqual(spy_q4_s2.call_count, 0)
                    self.assertEqual(spy_q4_load.call_count, 0)

    def test_negctrl_05_q5_nonzero_negative_control_fails_closed_with_real_cp(self) -> None:
        bt_obj = lock_backend_tuple("cpu")
        bt = bt_obj.to_dict()
        bt_sha = bt_obj.digest_sha256()
        mod = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            _write_valid_live_q1(out_dir, bt, bt_sha)
            s1_sha = _write_live_ckpt(out_dir / "q3" / "a_s1" / "checkpoints" / "a_s1_final.pt", stage="a_s1", val=0.5)
            rel_s2 = "q4/arms/dense_signed_no_delim_155/a_s2/checkpoints/a_s2_final.pt"
            s2_sha = _write_live_ckpt(out_dir / rel_s2, stage="a_s2", source_sha=s1_sha, val=0.6)
            tok_obj, tok_meta = _make_fake_live_tokenizer()
            _write_valid_live_q4(
                out_dir,
                bt,
                bt_sha,
                winning_codec="dense_signed_no_delim_155",
                winning_ckpt_relpath=rel_s2,
                a_s1_sha=s1_sha,
                a_s2_sha=s2_sha,
                tok_obj=tok_obj,
                tok_meta=tok_meta,
            )
            fake_eval = _fake_q5_eval_res(n_roots=128, ctrl_n_indep=128, ctrl_k_events=1, controls_passed=True)
            with (
                umock.patch(f"{mod}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                umock.patch(f"{mod}.run_frozen_host_paired_eval_v2", return_value=fake_eval),
                umock.patch(f"{mod}._load_frozen_host_for_eval", return_value=(_fake_hol_bundle(tok_obj), {})),
                umock.patch(f"{mod}.evaluate_1bt_hol_on_frozen_host_v2", return_value=_fake_hol_host_eval(host_evaluated=True)),
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, n_roots=128, ctrl_n=128)

            q5_rec = read_json(out_dir / "q5" / "q5_receipt.json")
            self.assertEqual(q5_rec["verdict"], "FAIL_CONTROLS")
            self.assertFalse(q5_rec["e1_signoff_ready"])
            self.assertIsNone(q5_rec["control_zero_event_clopper_pearson_1s95"])
            cp = q5_rec["control_event_clopper_pearson_1s95"]
            self.assertEqual(cp["k"], 1)
            self.assertEqual(cp["n"], 128)
            self.assertGreater(cp["one_sided_upper"], 0.03)

    def test_negctrl_06_q5_missing_hol_host_eval_fails_closed(self) -> None:
        bt_obj = lock_backend_tuple("cpu")
        bt = bt_obj.to_dict()
        bt_sha = bt_obj.digest_sha256()
        mod = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"

        for hol_ret in ({"host_evaluated": False}, None):
            with tempfile.TemporaryDirectory() as td:
                out_dir = Path(td)
                _write_valid_live_q1(out_dir, bt, bt_sha)
                s1_sha = _write_live_ckpt(out_dir / "q3" / "a_s1" / "checkpoints" / "a_s1_final.pt", stage="a_s1", val=0.7)
                rel_s2 = "q4/arms/dense_signed_no_delim_155/a_s2/checkpoints/a_s2_final.pt"
                s2_sha = _write_live_ckpt(out_dir / rel_s2, stage="a_s2", source_sha=s1_sha, val=0.8)
                tok_obj, tok_meta = _make_fake_live_tokenizer()
                _write_valid_live_q4(
                    out_dir,
                    bt,
                    bt_sha,
                    winning_codec="dense_signed_no_delim_155",
                    winning_ckpt_relpath=rel_s2,
                    a_s1_sha=s1_sha,
                    a_s2_sha=s2_sha,
                    tok_obj=tok_obj,
                    tok_meta=tok_meta,
                )
                fake_eval = _fake_q5_eval_res(n_roots=128, ctrl_n_indep=128, ctrl_k_events=0, controls_passed=True)
                with (
                    umock.patch(f"{mod}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                    umock.patch(f"{mod}.run_frozen_host_paired_eval_v2", return_value=fake_eval),
                    umock.patch(f"{mod}._load_frozen_host_for_eval", return_value=(_fake_hol_bundle(tok_obj), {})),
                    umock.patch(f"{mod}.evaluate_1bt_hol_on_frozen_host_v2", return_value=hol_ret),
                ):
                    with self.subTest(hol_ret=hol_ret):
                        with self.assertRaises(RuntimeError):
                            run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, n_roots=128, ctrl_n=128)
                q5_rec = read_json(out_dir / "q5" / "q5_receipt.json")
                self.assertEqual(q5_rec["verdict"], "FAIL_MISSING_HOL_HOST_EVAL")
                self.assertFalse(q5_rec["e1_signoff_ready"])
                self.assertFalse(q5_rec["passed"])

    def test_q0_live_no_archived_ckpt_is_diagnostic_only_no_ticket(self) -> None:
        mod = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"
        bt_obj = lock_backend_tuple("cpu")

        class _FakeBundle:
            model = object()
            tokenizer = object()
            device = torch.device("cpu")

        fake_clamp = {
            "rescue_fraction_clamp_a": 0.0,
            "legal_wrong_A_follow_rate": 0.0,
            "cache_intact_all": True,
        }
        fake_pv = {"per_view_b_given_gold_a_acc": {"T2": 1.0}}
        fake_sign_probe = {
            "probe_steps": 16,
            "arms": {
                "paired": {
                    "initial_loss": 6.0,
                    "final_loss": 5.5,
                    "median_sign_grad_norm": 0.25,
                    "hidden_diff_ratio_post": {"0": 0.1},
                },
                "pos_only": {
                    "initial_loss": 6.0,
                    "final_loss": 5.6,
                    "median_sign_grad_norm": 0.20,
                    "hidden_diff_ratio_post": {"0": 0.08},
                },
            },
        }
        fake_bypass = {"passed": True, "max_abs_diff": 0.0, "snapshots": {}}
        fake_man = {"eval_panels": {"B2": []}, "eval_4view_sum_items": [], "forced_b2_sum_items": []}
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            with (
                umock.patch(f"{mod}.load_s20_host_bundle", return_value=_FakeBundle()),
                umock.patch(f"{mod}.lock_backend_tuple", return_value=bt_obj),
                umock.patch(f"{mod}.verify_deceptive_text_native_bypass_s20", return_value=fake_bypass),
                umock.patch(f"{mod}._base_frozen_weights_sha256_v2", return_value="fw_sha"),
                umock.patch(f"{mod}.inject_s22a_v2_lora", return_value={}),
                umock.patch(f"{mod}.build_s22a_v2_d0r_manifest", return_value=fake_man),
                umock.patch(f"{mod}.evaluate_s22a_v2_5replay_clamp", return_value=fake_clamp),
                umock.patch(f"{mod}.evaluate_s22a_v2_per_view_ce", return_value=fake_pv),
                umock.patch(f"{mod}._run_sign_orientation_probe", return_value=fake_sign_probe),
            ):
                q0 = run_stage_q0(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, q0_ckpt=None)
            self.assertTrue(q0["passed"])
            self.assertEqual(q0["verdict"], "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT")
            self.assertTrue(q0["is_diagnostic_only"])
            self.assertTrue(q0["diagnostic_ok"])
            self.assertFalse(q0["authorized_to_advance"])
            self.assertFalse(q0["production_eligible"])
            self.assertFalse(q0["full_q0_qualification_proven"])
            self.assertFalse(q0["downstream_ticket_issued"])

            # Bad SIGN probe (zero median grad norm) must fail closed even with intact integrity!
            bad_probe = json.loads(json.dumps(fake_sign_probe))
            bad_probe["arms"]["paired"]["median_sign_grad_norm"] = 0.0
            with (
                umock.patch(f"{mod}.load_s20_host_bundle", return_value=_FakeBundle()),
                umock.patch(f"{mod}.lock_backend_tuple", return_value=bt_obj),
                umock.patch(f"{mod}.verify_deceptive_text_native_bypass_s20", return_value=fake_bypass),
                umock.patch(f"{mod}._base_frozen_weights_sha256_v2", return_value="fw_sha"),
                umock.patch(f"{mod}.inject_s22a_v2_lora", return_value={}),
                umock.patch(f"{mod}.build_s22a_v2_d0r_manifest", return_value=fake_man),
                umock.patch(f"{mod}.evaluate_s22a_v2_5replay_clamp", return_value=fake_clamp),
                umock.patch(f"{mod}.evaluate_s22a_v2_per_view_ce", return_value=fake_pv),
                umock.patch(f"{mod}._run_sign_orientation_probe", return_value=bad_probe),
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q0(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, q0_ckpt=None)
            q0_bad = read_json(out_dir / "q0" / "q0_receipt.json")
            self.assertEqual(q0_bad["verdict"], "FAIL_SIGN_PROBE_DIAGNOSTIC")
            self.assertFalse(q0_bad["passed"])
            self.assertFalse(q0_bad["downstream_ticket_issued"])

    def test_q4_blocks_existing_pt_without_verified_receipt_and_nulls_unmeasured(self) -> None:
        bt_obj = lock_backend_tuple("cpu")
        bt = bt_obj.to_dict()
        bt_sha = bt_obj.digest_sha256()
        mod = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            _write_valid_live_q1(out_dir, bt, bt_sha)
            write_finite_json_lf(
                out_dir / "q3" / "q3_receipt.json",
                {
                    "schema_version": WAVEB_GLUE_SCHEMA_VERSION,
                    "spec_id": WAVEB_GLUE_SPEC_ID,
                    "stage": "q3",
                    "is_mock": False,
                    "backend_tuple": bt,
                    "backend_tuple_sha256": bt_sha,
                    "a_d0r_3seed": {
                        "seeds": list(Q3_AD0R_SEEDS),
                        "seed_records": [
                            {"seed": s, "b2_n_roots": 16, "power_68_count": 0, "null_68_count": 0}
                            for s in Q3_AD0R_SEEDS
                        ],
                    },
                    "a_s2_wsd512": {
                        "d0r_weights_migrated": False,
                        "t12_independent_eval": {"n_items": 16, "strict_exact": 16},
                        "power_68_eval": {"power_68_count": 0, "panel_eval": {"B2": {"n_roots": 64}}},
                        "null_68_eval": {"null_68_count": 0, "panel_eval": {"B2": {"n_roots": 64}}},
                        "a_s2_gate": {"passed": True, "b2_n": 64, "t12_n": 16, "nondeg64_n": 64},
                    },
                    "downstream_ticket_issued": True,
                    "verdict": "PASS",
                    "passed": True,
                },
            )
            # Plant bare .pt for base352 WITHOUT a_s1/a_s2 receipts: Q4 MUST block it and write null metrics!
            _write_live_ckpt(out_dir / "q3" / "a_s2" / "checkpoints" / "a_s2_final.pt", stage="a_s2", val=0.9)
            with (
                umock.patch(f"{mod}.cmd_run_a_s1_v2") as spy_s1,
                umock.patch(f"{mod}.cmd_run_a_s2_v2") as spy_s2,
                umock.patch(f"{mod}._load_frozen_host_for_eval") as spy_eval,
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q4(
                        out_dir=out_dir,
                        device="cpu",
                        dtype_str="float32",
                        mock=False,
                        codecs=("base352",),
                    )
                self.assertEqual(spy_s1.call_count, 0)
                self.assertEqual(spy_s2.call_count, 0)
                self.assertEqual(spy_eval.call_count, 0)
            q4_rec = read_json(out_dir / "q4" / "q4_receipt.json")
            self.assertFalse(q4_rec["passed"])
            self.assertFalse(q4_rec["champion_selection_ticket"]["downstream_ticket_issued"])
            m_b = q4_rec["arm_metrics"]["base352"]
            self.assertFalse(m_b["qualified"])
            self.assertIsNone(m_b["rule_host_hits_by_snr"])
            self.assertIsNone(m_b["t_oracle_hits_by_snr"])
            self.assertIsNone(m_b["a_exact"])
            self.assertIsNone(m_b["u_gt_v_err_a"])
            self.assertIsNone(m_b["layer2_serializer_and_rulehost"]["rule_host_hits_by_snr"])
            self.assertIsNone(m_b["layer3_frozen_host_free_run"]["a_exact"])

    def test_q0_measure_layer_hidden_diff_supports_nested_model_language_model_layers(self) -> None:
        from types import SimpleNamespace
        import torch.nn as nn
        from research.stage20_rcg_rnd.lora_cache_s20 import load_s20_host_bundle
        from research.stage22_host_1a_v2.data_s22a_v2 import build_s22a_v2_s1_pools
        from research.stage22_waveb_glue.waveb_q0_q5_pipeline import _measure_layer_hidden_diff_ratio

        base_bundle = load_s20_host_bundle(device="cpu", dtype_str="float32", mock=True)
        base_model = base_bundle.model

        class _NestedVLMWrapper(nn.Module):
            """Mimics Qwen3_5ForConditionalGeneration hierarchy: model.language_model.layers."""

            def __init__(self, inner: nn.Module) -> None:
                super().__init__()
                self.model = nn.Module()
                self.model.language_model = nn.Module()
                self.model.language_model.layers = inner.layers
                self._inner = inner

            def get_input_embeddings(self) -> nn.Module:
                return self._inner.get_input_embeddings()

            def forward(self, **kwargs: Any) -> Any:
                return self._inner(**kwargs)

        wrapped_bundle = SimpleNamespace(
            model=_NestedVLMWrapper(base_model),
            tokenizer=base_bundle.tokenizer,
            device=base_bundle.device,
            dtype=base_bundle.dtype,
        )
        s1_pools = build_s22a_v2_s1_pools("a_s1_fit", n_per_task=4, verify_oracles=True)
        ratios = _measure_layer_hidden_diff_ratio(
            wrapped_bundle,
            s1_pools["SIGN"][0],
            eos_id=int(base_bundle.tokenizer.eos_token_id),
            state_cache={},
        )
        self.assertEqual(len(ratios), len(base_model.layers))
        self.assertTrue(all(v > 0.0 for v in ratios.values()), msg=f"unexpected ratios={ratios}")

    def test_dot70_q5_production_iut_holds_on_128_65_24_nonmonotone_island(self) -> None:
        """Dot #70 Q12 production lock: (128, 65, 24, margin=0.200) + passing clean contrast MUST HOLD at Q5!"""
        bt_obj = lock_backend_tuple("cpu")
        bt = bt_obj.to_dict()
        bt_sha = bt_obj.digest_sha256()
        mod = "research.stage22_waveb_glue.waveb_q0_q5_pipeline"

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td)
            _write_valid_live_q1(out_dir, bt, bt_sha)
            s1_sha = _write_live_ckpt(out_dir / "q3" / "a_s1" / "checkpoints" / "a_s1_final.pt", stage="a_s1", val=0.5)
            rel_s2 = "q4/arms/dense_signed_no_delim_155/a_s2/checkpoints/a_s2_final.pt"
            s2_sha = _write_live_ckpt(out_dir / rel_s2, stage="a_s2", source_sha=s1_sha, val=0.6)
            tok_obj, tok_meta = _make_fake_live_tokenizer()
            _write_valid_live_q4(
                out_dir,
                bt,
                bt_sha,
                winning_codec="dense_signed_no_delim_155",
                winning_ckpt_relpath=rel_s2,
                a_s1_sha=s1_sha,
                a_s2_sha=s2_sha,
                tok_obj=tok_obj,
                tok_meta=tok_meta,
            )
            fake_eval = _fake_q5_eval_res(n_roots=128, ctrl_n_indep=128, ctrl_k_events=0, controls_passed=True)
            # Inject exact (n=128, n10=65, n01=24) degraded contrast (point p=0.049698 < 0.05, lb_hull=0.19497 < 0.20)
            # alongside a strongly passing clean contrast (n=128, n10=40, n01=0, margin=-0.05).
            fake_eval["degraded"]["panels"]["B2_NONDEG64"]["root_strict_vectors"]["T_EM2"] = [1] * 20 + [1] * 65 + [0] * 24 + [0] * 19
            fake_eval["degraded"]["panels"]["B2_NONDEG64"]["root_strict_vectors"]["T_B0_PHYS"] = [1] * 20 + [0] * 65 + [1] * 24 + [0] * 19
            fake_eval["clean"]["panels"]["B2_NONDEG64"]["root_strict_vectors"]["T_EM2"] = [1] * 80 + [1] * 40 + [0] * 8
            fake_eval["clean"]["panels"]["B2_NONDEG64"]["root_strict_vectors"]["T_B0_PHYS"] = [1] * 80 + [0] * 40 + [0] * 8

            with (
                umock.patch(f"{mod}.try_load_local_qwen35_tokenizer", return_value=(tok_obj, tok_meta)),
                umock.patch(f"{mod}.run_frozen_host_paired_eval_v2", return_value=fake_eval),
                umock.patch(f"{mod}._load_frozen_host_for_eval", return_value=(_fake_hol_bundle(tok_obj), {})),
                umock.patch(f"{mod}.evaluate_1bt_hol_on_frozen_host_v2", return_value=_fake_hol_host_eval(host_evaluated=True)),
            ):
                with self.assertRaises(RuntimeError):
                    run_stage_q5(out_dir=out_dir, device="cpu", dtype_str="float32", mock=False, n_roots=128, ctrl_n=128)

            q5_rec = read_json(out_dir / "q5" / "q5_receipt.json")
            self.assertEqual(q5_rec["verdict"], "FAIL_Q5_GATE")
            self.assertFalse(q5_rec["e1_signoff_ready"])
            self.assertFalse(q5_rec["downstream_ticket_issued"])
            self.assertFalse(q5_rec["q12_nonzero_margin_iut_verdict"]["iut_all_components_pass"])
            self.assertTrue(q5_rec["q12_bnb_global_supremum_certified"])
            iut = q5_rec["q12_nonzero_margin_k2_inference"]["decision_frameworks"]["iut_simultaneous"]
            self.assertTrue(iut["point_all_components_pass"])
            self.assertFalse(iut["composite_all_components_pass"])
            self.assertFalse(iut["all_components_pass"])
            self.assertTrue(iut["composite_exclusion_verified"])
            deg_eu = q5_rec["q12_nonzero_margin_k2_inference"]["contrasts"]["B2_NONDEG64_g4_5dB_EM2_minus_B0"]["methods"]["exact_unconditional"]
            self.assertTrue(deg_eu["reject_point_null"])
            self.assertFalse(deg_eu["reject_composite_null"])
            self.assertLess(deg_eu["one_sided_lower"], 0.20)
            self.assertLess(deg_eu["coverage_safe_hull_ci"]["details"]["one_sided_lower"]["bound"], 0.20)


if __name__ == "__main__":
    unittest.main()
