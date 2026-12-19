"""Single-thread CPU E2E & fail-closed contract tests for `stage22_waveb_glue`."""
from __future__ import annotations

import json
import math
from pathlib import Path
import tempfile
import unittest

import torch

torch.set_num_threads(1)

from research.stage22_codecs_v2 import S22V2_DISQUALIFICATION_TAG_ALPHA63
from research.stage22_waveb_glue import (
    Q4_BANNED_CODEC_ALIASES,
    Q5_BLIND64_STATUS,
    Q5_DELTA_MIN_DEGRADED,
    Q5_DELTA_NI_PUB128,
    WAVEB_GLUE_SPEC_ID,
    assert_finite_json,
    read_json,
)
from research.stage22_waveb_glue.waveb_q0_q5_pipeline import (
    check_ruling_h6_flag_mapping,
    evaluate_as1_strict_6_intersection,
    evaluate_dual_t_oracle_gate,
    guard_no_d0r_to_s2_leak,
    main,
    run_stage_q1,
    run_stage_q2,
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

            # Q1 checks
            q1 = read_json(out_dir / "q1" / "q1_receipt.json")
            self.assertTrue(q1["m14_phase0_parity"]["passed"])
            self.assertTrue(q1["q14_strict_6criterion_cert"]["passed"])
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

            # Q5 checks
            q5 = read_json(out_dir / "q5" / "q5_receipt.json")
            self.assertEqual(q5["blind64_status"], Q5_BLIND64_STATUS)
            self.assertFalse(q5["blind64_auto_unseal_allowed"])
            self.assertTrue(q5["hol_1bt_suite_a_to_d"]["passed"])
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


if __name__ == "__main__":
    unittest.main()
