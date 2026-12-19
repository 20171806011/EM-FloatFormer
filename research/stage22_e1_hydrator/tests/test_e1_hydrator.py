"""Fail-closed unit tests for Checkpoint E1 Six-Package Hydrator & Dry-Run Harness."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage22_e1_hydrator import (
    BLIND64_STATUS_LOCKED,
    CERTIFIED_BNB_METHOD,
    PB_V2_HONEST_TAG,
    Q3_PREREG_SEEDS,
    VERDICT_HOLD,
    VERDICT_READY,
    sha256_bytes,
    write_json_lf_atomic,
)
from research.stage22_e1_hydrator.hydrate_e1_sixpack import (
    DEFAULT_FORMAL_REL,
    DEFAULT_PBV2_AUDIT_REL,
    DEFAULT_SPLIT_REL,
    hydrate_e1_sixpack,
)
from research.stage22_e1_hydrator.one_shot_blind_dryrun import (
    DEFAULT_MOCK_SPLIT_ID,
    build_mock_sealed_bundle,
    run_oneshot_blind_dryrun,
    score_mock_blind_once,
)
from scripts.ci.verify_manifests_and_hygiene import scan_file_hygiene

_BT_SHA = sha256_bytes(b"locked-l4-backend-tuple-tf32-false")
_S1_SHA = sha256_bytes(b"live-a-s1-lora-sha")
_S2_SHA = sha256_bytes(b"live-a-s2-lora-sha")
_D0R_SHAS = [sha256_bytes(f"live-d0r-{s}".encode("utf-8")) for s in Q3_PREREG_SEEDS]
_TOK_SHA = sha256_bytes(b"pinned-qwen35-tokenizer-sha")


def _make_raw_d0r_records() -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for seed in Q3_PREREG_SEEDS:
        for view in ("CLEAN", "T1", "T2", "T12"):
            rows.append(
                {
                    "root_id": f"d0r_root_{seed}_00",
                    "seed": seed,
                    "view_op": view,
                    "a_exact": 1,
                    "b_exact_given_gold_a": 1,
                    "full_exact": 1,
                }
            )
    return rows


def _make_valid_waveb_dir(root: Path) -> Path:
    wb = root / "waveb_live_mock_fixture"
    q0 = {
        "stage": "q0",
        "is_mock": False,
        "backend_tuple_sha256": _BT_SHA,
        "checks": {
            "bypass_zero": True,
            "cache_intact": True,
            "frozen_weights_intact": True,
        },
        "live_gate_passed": False,
        "verdict": "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT",
        "passed": True,
    }
    q1 = {
        "stage": "q1",
        "is_mock": False,
        "backend_tuple": {"tf32_enabled": False, "gpu_name": "L4"},
        "backend_tuple_sha256": _BT_SHA,
        "execution_mode_locked": "BATCHED_CACHED",
        "fallback_to_serial_triggered": False,
        "q14_strict_6criterion_cert": {
            "host_model_verified": True,
            "is_synthetic_toy": False,
            "is_mock_host": False,
            "lora_weights_restored_exact": True,
            "passed": True,
            "criteria": {f"{i}_c": {"passed": True} for i in range(1, 7)},
        },
        "verdict": "PASS",
        "passed": True,
    }
    q2 = {
        "stage": "q2",
        "is_mock": False,
        "backend_tuple_sha256": _BT_SHA,
        "frozen_weights_immutable": True,
        "verdict": "PASS",
        "passed": True,
    }
    q3 = {
        "stage": "q3",
        "is_mock": False,
        "backend_tuple_sha256": _BT_SHA,
        "downstream_ticket_issued": True,
        "integrity_passed": True,
        "live_gate_passed": True,
        "verdict": "PASS",
        "passed": True,
        "a_s1_v2_receipt_summary": {
            "checkpoint_lora_sha256": _S1_SHA,
            "strict_6_intersection": {
                "passed": True,
                "status": "PASS_SIGNAL_GROUNDED",
                "downstream_ticket_issued": True,
                "intersection_6_conditions": {f"c{i}": True for i in range(6)},
            },
        },
        "a_d0r_3seed": {
            "seeds": list(Q3_PREREG_SEEDS),
            "seed_records": [
                {
                    "seed": s,
                    "b2_comp_strict_roots": 15,
                    "abs_flip_minus_clean_ce": 0.10,
                }
                for s in Q3_PREREG_SEEDS
            ],
            "seed_lora_sha256s": list(_D0R_SHAS),
            "raw_root_seed_view_records": _make_raw_d0r_records(),
            "reconstructed_from_rates": False,
            "gate": {"passed": True},
            "q12_b_condition_audit": {"passed": True, "reconstructed_from_rates": False},
            "never_claim_48_independent_confirmation_roots": True,
        },
        "a_s2_wsd512": {
            "source_stage_verified": "a_s1",
            "source_a_s1_lora_sha256": _S1_SHA,
            "checkpoint_lora_sha256": _S2_SHA,
            "d0r_weights_migrated": False,
            "zero_d0r_to_s2_leak_verified": True,
            "wsd_blind_branch_selection": {
                "n_candidates": 1,
                "selection_mode": "FIXED_SINGLE_BRANCH_NOT_MULTI_BRANCH_SELECTION",
                "validated_multi_branch_selection": False,
            },
            "a_s2_gate": {
                "passed": True,
                "checks": {
                    "b2_comp_ge_60_64": True,
                    "cf64_ge_58_64": True,
                    "nondeg64_ge_58_64": True,
                    "t12_ge_14_16": True,
                    "power_68_zero": True,
                    "null_68_zero": True,
                },
            },
            "independent_t12": {
                "independent_of_cf64_evaluator": True,
                "n_items": 16,
                "strict_exact_count": 15,
                "records": [{"root_id": f"t12_{i:02d}", "strict_exact": int(i < 15)} for i in range(16)],
            },
            "controls": {
                "power_68_count": 0,
                "power_68_n": 64,
                "null_68_count": 0,
                "null_68_n": 64,
            },
        },
    }
    q4 = {
        "stage": "q4",
        "is_mock": False,
        "backend_tuple_sha256": _BT_SHA,
        "is_real_qwen_tokenizer": True,
        "banned_alpha63_verified_disqualified": True,
        "validated_codecs": ["base352", "dense_signed_no_delim_155", "arrow_colon_209"],
        "winning_codec": "dense_signed_no_delim_155",
        "winning_ckpt_relpath": "q4/arms/dense_signed_no_delim_155/a_s2/checkpoints/a_s2_final.pt",
        "arm_metrics": {
            "dense_signed_no_delim_155": {
                "dual_t_oracle_gate": {
                    "passed": True,
                    "n_roots": 64,
                    "hits_0db": 61,
                    "hits_5db": 62,
                    "hits_10db": 63,
                },
                "three_layer_accuracy": {
                    "physical_oracle_table_accuracy": 1.0,
                    "serializer_value_fidelity": 1.0,
                    "host_free_paired_root_accuracy_under_oracle_table": 61.0 / 64.0,
                },
            }
        },
        "champion_lineage_ticket": {
            "codec_name": "dense_signed_no_delim_155",
            "a_s1_status": "PASS_SIGNAL_GROUNDED",
            "a_s1_lora_sha256": _S1_SHA,
            "a_s2_lora_sha256": _S2_SHA,
            "tokenizer_sha256": _TOK_SHA,
            "backend_tuple_sha256": _BT_SHA,
            "d0r_weights_migrated": False,
            "cross_codec_fallback_used": False,
            "skipped_as1_due_to_existing_pt": False,
        },
        "verdict": "PASS",
        "passed": True,
    }
    cp_ub_128 = 1.0 - (0.05 ** (1.0 / 128.0))
    q5 = {
        "stage": "q5",
        "is_mock": False,
        "backend_tuple_sha256": _BT_SHA,
        "codec_name": "dense_signed_no_delim_155",
        "strong_host_lora_sha256": _S2_SHA,
        "blind64_status": "HOLD_BLIND_SEALED_UNTOUCHED",
        "blind64_auto_unseal_allowed": False,
        "eval_1bt_pub128_summary": {
            "base_split": "s22_1bt_pub128_v1",
            "n_roots_per_panel": 128,
            "ctrl_n_requested": 128,
            "controls_passed": True,
            "integrity_passed": True,
            "passed": True,
        },
        "eval_1bt_pub128_full": {
            "independent_control_event_summary": {
                "overall_unique_root_union": {
                    "n_independent_roots": 128,
                    "k_any_false_admission_or_leak_events": 0,
                    "clopper_pearson_1s95_upper": cp_ub_128,
                },
                "by_family": {
                    "POWER_68": {"n_independent_roots": 128, "k_any_false_admission_or_leak_events": 0},
                    "NULL_68": {"n_independent_roots": 128, "k_any_false_admission_or_leak_events": 0},
                },
            }
        },
        "control_zero_event_clopper_pearson_1s95": {
            "k": 0,
            "n": 128,
            "one_sided_upper": cp_ub_128,
            "hardcoded_zero_used": False,
        },
        "hol_1bt_suite_a_to_d": {
            "host_evaluated": True,
            "is_mock_host": False,
            "passed": True,
            "integrity_passed": True,
            "subpanel_scopes": {
                "subpanel_a": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
                "subpanel_b": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
                "subpanel_c": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
                "subpanel_d": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
            },
            "subpanel_a": {"passed": True},
            "subpanel_b": {"passed": True},
            "subpanel_c": {"passed": True},
            "subpanel_d": {"passed": True},
        },
        "q12_hol_mechanism_family": {
            "bool_to_p_conversion_used": False,
            "input_mode": "ROOT_LEVEL_PAIRED_BINARY_VECTORS",
        },
        "q12_nonzero_margin_k2_inference": {
            "zero_diff_mcnemar_used": False,
            "primary_inference_method": "exact_unconditional",
            "contrasts": {
                "degraded": {
                    "margin": 0.20,
                    "methods": {
                        "exact_unconditional": {
                            "certified_global_supremum": True,
                            "bnb_converged": True,
                            "bound_method": CERTIFIED_BNB_METHOD,
                            "n_roots": 128,
                            "p_value": 0.0001,
                            "certification_gap": 5e-5,
                            "bnb_tol": 1e-4,
                            "one_sided_lower": 0.36,
                        }
                    },
                },
                "clean_ni": {
                    "margin": -0.05,
                    "methods": {
                        "exact_unconditional": {
                            "certified_global_supremum": True,
                            "bnb_converged": True,
                            "bound_method": CERTIFIED_BNB_METHOD,
                            "n_roots": 128,
                            "p_value": 0.002,
                            "certification_gap": 5e-5,
                            "bnb_tol": 1e-4,
                            "one_sided_lower": -0.01,
                        }
                    },
                },
            },
            "decision_frameworks": {
                "iut_simultaneous": {"all_components_pass": True},
                "holm_stepdown_k2": {"rejected": {"degraded": True, "clean_ni": True}},
            },
        },
        "results_table_with_row0_rulehost": [
            {
                "row_index": 0,
                "condition": "degraded",
                "panel": "B2_NONDEG64",
                "arm": "solve_sealed_table_rule_host",
                "role": "ROW0_CLOSED_DSL_CEILING_COMPARATOR",
                "root_strict_acc": 1.0,
                "n_roots": 128,
            },
            {
                "row_index": 1,
                "condition": "degraded",
                "panel": "B2_NONDEG64",
                "arm": "T_EM2",
                "role": "DEPLOYABLE",
                "root_strict_acc": 0.875,
                "n_roots": 128,
            },
        ],
        "verdict": "PASS",
        "passed": True,
    }

    for sid, obj in (("q0", q0), ("q1", q1), ("q2", q2), ("q3", q3), ("q4", q4), ("q5", q5)):
        write_json_lf_atomic(wb / sid / f"{sid}_receipt.json", obj)
    write_json_lf_atomic(
        wb / "gpu_release_receipt.json",
        {
            "session_name": "waveb-l4-test",
            "verified_released": True,
            "active_assignments_zero_verified": True,
            "zero_burn_rate_verified": True,
            "parsed_active_assignments": 0,
            "parsed_burn_rate_cu_per_hr": 0.0,
            "cleanup_failure_alert": False,
        },
    )
    run_oneshot_blind_dryrun(
        wb / "e1_dryrun",
        frozen_ckpt_sha256=_S2_SHA,
        binding_mode="BOUND_TO_Q5",
    )
    return wb


def _mutate_json(path: Path, fn: Any) -> None:
    obj = json.loads(path.read_text(encoding="utf-8"))
    fn(obj)
    write_json_lf_atomic(path, obj)


class TestE1Hydrator(unittest.TestCase):
    def test_01_full_pass_emits_ready_and_clean_lf_hygiene(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root)
            out = root / "out_e1"
            res = hydrate_e1_sixpack(waveb_dir=wb, out_dir=out, repo_root=REPO_ROOT)
            man = res["manifest"]
            self.assertEqual(man["verdict"], VERDICT_READY, man["defects"])
            self.assertTrue(man["ready_for_e1_signoff"])
            self.assertEqual(man["packages_passed"], 6)
            self.assertEqual(man["defect_count"], 0)
            self.assertEqual(man["blind64_status"], BLIND64_STATUS_LOCKED)
            self.assertFalse(man["blind128_v2_minted"])
            self.assertEqual(man["pb_v2_real_rf_tag"], PB_V2_HONEST_TAG)

            # Pure LF, no BOM, and clean repo hygiene scan on generated artifacts
            for fname in ("e1_sixpack_manifest.json", "dot_e1_signoff_dossier.md"):
                raw = (out / fname).read_bytes()
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
                self.assertNotIn(b"\r", raw)
                scan_file_hygiene(out, fname)

    def test_02_cli_exit_codes_and_allow_hold(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root)
            out_ok = root / "out_ok"
            script = REPO_ROOT / "research" / "stage22_e1_hydrator" / "hydrate_e1_sixpack.py"
            p_ok = subprocess.run(
                [sys.executable, "-B", str(script), "--waveb-dir", str(wb), "--out-dir", str(out_ok)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_ok.returncode, 0, p_ok.stdout + p_ok.stderr)
            self.assertIn(VERDICT_READY, p_ok.stdout)

            # Break Q1 -> exit 2 without --allow-hold, exit 0 with --allow-hold (still HOLD_E1!)
            _mutate_json(wb / "q1" / "q1_receipt.json", lambda d: d.__setitem__("is_mock", True))
            out_hold = root / "out_hold"
            p_fail = subprocess.run(
                [sys.executable, "-B", str(script), "--waveb-dir", str(wb), "--out-dir", str(out_hold)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_fail.returncode, 2)
            self.assertIn(VERDICT_HOLD, p_fail.stdout)

            out_allow = root / "out_allow"
            p_allow = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(script),
                    "--waveb-dir",
                    str(wb),
                    "--out-dir",
                    str(out_allow),
                    "--allow-hold",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p_allow.returncode, 0)
            man_allow = json.loads((out_allow / "e1_sixpack_manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(man_allow["verdict"], VERDICT_HOLD)
            self.assertEqual(man_allow["blind64_status"], BLIND64_STATUS_LOCKED)

    def test_03_mock_receipt_and_synthetic_q1_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root)
            _mutate_json(
                wb / "q1" / "q1_receipt.json",
                lambda d: d["q14_strict_6criterion_cert"].__setitem__("host_model_verified", False),
            )
            man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o1", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man["verdict"], VERDICT_HOLD)
            self.assertFalse(man["packages"]["E1-3"]["passed"])

            wb2 = _make_valid_waveb_dir(root / "c2")
            _mutate_json(wb2 / "q3" / "q3_receipt.json", lambda d: d.__setitem__("is_mock", True))
            man2 = hydrate_e1_sixpack(waveb_dir=wb2, out_dir=root / "o2", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man2["verdict"], VERDICT_HOLD)
            self.assertFalse(man2["packages"]["E1-3"]["passed"])

    def test_04_q3_raw_records_bcond_t12_and_controls_fail_closed(self) -> None:
        mutations = [
            lambda d: d["a_d0r_3seed"].__setitem__("reconstructed_from_rates", True),
            lambda d: d["a_d0r_3seed"]["q12_b_condition_audit"].__setitem__("passed", False),
            lambda d: d["a_s2_wsd512"]["independent_t12"].__setitem__("independent_of_cf64_evaluator", False),
            lambda d: d["a_s2_wsd512"]["controls"].__setitem__("power_68_count", 1),
            lambda d: d["a_s2_wsd512"]["controls"].__setitem__("null_68_count", 1),
        ]
        for idx, mut in enumerate(mutations):
            with self.subTest(case=idx):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(wb / "q3" / "q3_receipt.json", mut)
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-3"]["passed"])

    def test_05_q4_dual_oracle_3layer_and_lineage_fail_closed(self) -> None:
        mutations = [
            # 60/64 vs 64/64 = drop 4 > 3 fails dual T_ORACLE!
            lambda d: d["arm_metrics"]["dense_signed_no_delim_155"]["dual_t_oracle_gate"].update(
                {"hits_0db": 60, "hits_10db": 64}
            ),
            # Missing 3rd accuracy layer
            lambda d: d["arm_metrics"]["dense_signed_no_delim_155"]["three_layer_accuracy"].pop(
                "serializer_value_fidelity"
            ),
            # Cross-codec fallback in champion lineage ticket
            lambda d: d["champion_lineage_ticket"].__setitem__("cross_codec_fallback_used", True),
        ]
        for idx, mut in enumerate(mutations):
            with self.subTest(case=idx):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(wb / "q4" / "q4_receipt.json", mut)
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-3"]["passed"])

    def test_06_q5_missing_hol_host_eval_and_bool_to_p_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root)
            _mutate_json(
                wb / "q5" / "q5_receipt.json",
                lambda d: d["hol_1bt_suite_a_to_d"].__setitem__("host_evaluated", False),
            )
            man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o1", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man["verdict"], VERDICT_HOLD)
            self.assertFalse(man["packages"]["E1-4"]["passed"])

            wb2 = _make_valid_waveb_dir(root / "c2")
            _mutate_json(
                wb2 / "q5" / "q5_receipt.json",
                lambda d: d["q12_hol_mechanism_family"].__setitem__("bool_to_p_conversion_used", True),
            )
            man2 = hydrate_e1_sixpack(waveb_dir=wb2, out_dir=root / "o2", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man2["verdict"], VERDICT_HOLD)
            self.assertFalse(man2["packages"]["E1-4"]["passed"])

    def test_07_q5_nonzero_control_event_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root)
            _mutate_json(
                wb / "q5" / "q5_receipt.json",
                lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"][
                    "overall_unique_root_union"
                ].__setitem__("k_any_false_admission_or_leak_events", 1),
            )
            man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man["verdict"], VERDICT_HOLD)
            self.assertFalse(man["packages"]["E1-4"]["passed"])

    def test_08_q5_uncertified_bnb_and_missing_row0_fail_closed(self) -> None:
        mutations = [
            lambda d: d["q12_nonzero_margin_k2_inference"]["contrasts"]["degraded"]["methods"][
                "exact_unconditional"
            ].__setitem__("certified_global_supremum", False),
            lambda d: d["q12_nonzero_margin_k2_inference"].__setitem__("zero_diff_mcnemar_used", True),
            lambda d: d.__setitem__("results_table_with_row0_rulehost", []),
        ]
        for idx, mut in enumerate(mutations):
            with self.subTest(case=idx):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(wb / "q5" / "q5_receipt.json", mut)
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-4"]["passed"])

    def test_09_tampered_seal_and_second_shot_replay_blocked_in_dryrun(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bdir = root / "mock_bundle"
            meta = build_mock_sealed_bundle(bdir, split_id=DEFAULT_MOCK_SPLIT_ID, n_roots=8)
            pay = json.loads((bdir / "mock_sealed_payload.json").read_text(encoding="utf-8"))
            preds = {str(it["root_id"]): str(it["gold_option"]) for it in pay["items"]}
            gates = dict(pay["frozen_gates"])

            first = score_mock_blind_once(
                bdir, predictions=preds, frozen_ckpt_sha256=meta["frozen_checkpoint_sha256"], frozen_gates=gates
            )
            self.assertTrue(first["scored_ok"])
            self.assertEqual(first["shot_count"], 1)

            second = score_mock_blind_once(
                bdir, predictions=preds, frozen_ckpt_sha256=meta["frozen_checkpoint_sha256"], frozen_gates=gates
            )
            self.assertEqual(second["verdict"], VERDICT_HOLD)
            self.assertEqual(second["reason"], "SECOND_SHOT_FORBIDDEN")
            self.assertFalse(second["rescore_executed"])
            self.assertEqual(second["shot_count_after_replay"], 1)

            # Tamper 1 byte in a separate unconsumed mock bundle
            tdir = root / "tampered_bundle"
            tmeta = build_mock_sealed_bundle(tdir, split_id="synthetic_mock_tamper_8", n_roots=8)
            tpay = json.loads((tdir / "mock_sealed_payload.json").read_text(encoding="utf-8"))
            tpay["items"][0]["gold_option"] = "D" if tpay["items"][0]["gold_option"] != "D" else "A"
            write_json_lf_atomic(tdir / "mock_sealed_payload.json", tpay)
            tamper_res = score_mock_blind_once(
                tdir, predictions=preds, frozen_ckpt_sha256=tmeta["frozen_checkpoint_sha256"], frozen_gates=gates
            )
            self.assertEqual(tamper_res["verdict"], VERDICT_HOLD)
            self.assertTrue(tamper_res["reason"].startswith("SEAL_TAMPER_DETECTED"))
            self.assertFalse(tamper_res["scored_ok"])

            # Refuse any attempt to point dry-run at real blind64 or blind128_v2
            with self.assertRaises(PermissionError):
                build_mock_sealed_bundle(root / "bad", split_id="stage22_blind64", n_roots=8)
            with self.assertRaises(PermissionError):
                build_mock_sealed_bundle(root / "bad2", split_id="stage22_blind128_v2", n_roots=8)

    def test_10_tampered_dryrun_receipt_fails_e1_6_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root)
            _mutate_json(
                wb / "e1_dryrun" / "oneshot_dryrun_receipt.json",
                lambda d: d["second_shot_check"].__setitem__("rescore_executed", True),
            )
            man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o1", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man["verdict"], VERDICT_HOLD)
            self.assertFalse(man["packages"]["E1-6"]["passed"])

            wb2 = _make_valid_waveb_dir(root / "c2")
            _mutate_json(
                wb2 / "e1_dryrun" / "oneshot_dryrun_receipt.json",
                lambda d: d["tamper_check"].__setitem__("blocked", False),
            )
            man2 = hydrate_e1_sixpack(waveb_dir=wb2, out_dir=root / "o2", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man2["verdict"], VERDICT_HOLD)
            self.assertFalse(man2["packages"]["E1-6"]["passed"])

    def test_11_tampered_split_registry_fails_e1_2_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root)
            bad_reg = copy.deepcopy(
                json.loads((REPO_ROOT / DEFAULT_SPLIT_REL).read_text(encoding="utf-8"))
            )
            for item in bad_reg["new_splits"]:
                if item["split_id"] == "stage22_blind128_v2":
                    item["minted"] = True
            bad_path = root / "SPLIT_REGISTRY_BAD.json"
            write_json_lf_atomic(bad_path, bad_reg)
            man = hydrate_e1_sixpack(
                waveb_dir=wb,
                out_dir=root / "o",
                repo_root=REPO_ROOT,
                split_registry_path=bad_path,
            )["manifest"]
            self.assertEqual(man["verdict"], VERDICT_HOLD)
            self.assertFalse(man["packages"]["E1-2"]["passed"])
            self.assertEqual(man["blind64_status"], BLIND64_STATUS_LOCKED)

    def test_12_tampered_formal_map_and_pbv2_overclaim_fail_e1_5_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root)
            bad_map = copy.deepcopy(
                json.loads((REPO_ROOT / DEFAULT_FORMAL_REL).read_text(encoding="utf-8"))
            )
            bad_map["accounting"]["verified_public_declarations_count"] = 185
            bad_map_path = root / "FORMAL_BAD.json"
            write_json_lf_atomic(bad_map_path, bad_map)
            man = hydrate_e1_sixpack(
                waveb_dir=wb,
                out_dir=root / "o1",
                repo_root=REPO_ROOT,
                formal_map_path=bad_map_path,
                unwrap_cert_path=REPO_ROOT / "research/stage22_formal_sync/stage22_cfo_unwrap_cert.json",
            )["manifest"]
            self.assertEqual(man["verdict"], VERDICT_HOLD)
            self.assertFalse(man["packages"]["E1-5"]["passed"])

            bad_pb = copy.deepcopy(
                json.loads((REPO_ROOT / DEFAULT_PBV2_AUDIT_REL).read_text(encoding="utf-8"))
            )
            bad_pb["REAL_RF_VERIFIED"] = True
            bad_pb_path = root / "PBV2_BAD.json"
            write_json_lf_atomic(bad_pb_path, bad_pb)
            man2 = hydrate_e1_sixpack(
                waveb_dir=wb,
                out_dir=root / "o2",
                repo_root=REPO_ROOT,
                pb_v2_audit_path=bad_pb_path,
            )["manifest"]
            self.assertEqual(man2["verdict"], VERDICT_HOLD)
            self.assertFalse(man2["packages"]["E1-5"]["passed"])

    def test_13_tampered_ticket_v2_and_q0_mock_fail_e1_1_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root)
            bad_ticket = copy.deepcopy(
                json.loads((REPO_ROOT / "research/stage22_ticket_v2/R2_GATE_TICKET_V2.json").read_text(encoding="utf-8"))
            )
            bad_ticket["schema"] = "stage22_r2_gate_ticket_v1"
            bad_ticket_path = root / "TICKET_V1_BAD.json"
            write_json_lf_atomic(bad_ticket_path, bad_ticket)
            man = hydrate_e1_sixpack(
                waveb_dir=wb,
                out_dir=root / "o1",
                repo_root=REPO_ROOT,
                ticket_path=bad_ticket_path,
            )["manifest"]
            self.assertEqual(man["verdict"], VERDICT_HOLD)
            self.assertFalse(man["packages"]["E1-1"]["passed"])

            wb2 = _make_valid_waveb_dir(root / "c2")
            _mutate_json(wb2 / "q0" / "q0_receipt.json", lambda d: d.__setitem__("is_mock", True))
            man2 = hydrate_e1_sixpack(waveb_dir=wb2, out_dir=root / "o2", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man2["verdict"], VERDICT_HOLD)
            self.assertFalse(man2["packages"]["E1-1"]["passed"])

    def test_14_missing_or_unverified_gpu_release_receipt_fails_e1_4_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root / "missing")
            (wb / "gpu_release_receipt.json").unlink()
            man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o1", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man["verdict"], VERDICT_HOLD)
            self.assertFalse(man["packages"]["E1-4"]["passed"])

            wb2 = _make_valid_waveb_dir(root / "still_active")
            _mutate_json(
                wb2 / "gpu_release_receipt.json",
                lambda d: (d.__setitem__("verified_released", False), d.__setitem__("parsed_active_assignments", 1)),
            )
            man2 = hydrate_e1_sixpack(waveb_dir=wb2, out_dir=root / "o2", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man2["verdict"], VERDICT_HOLD)
            self.assertFalse(man2["packages"]["E1-4"]["passed"])


if __name__ == "__main__":
    unittest.main()
