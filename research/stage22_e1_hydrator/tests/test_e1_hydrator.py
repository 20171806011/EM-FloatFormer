"""Fail-closed unit tests for Checkpoint E1 Six-Package Hydrator & Dry-Run Harness."""
from __future__ import annotations

import copy
import json
from pathlib import Path
import shutil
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
    is_valid_sha256_hex,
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
from research.stage22_waveb_glue.waveb_q0_q5_pipeline import run_waveb_pipeline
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
    cp_ub_256 = 1.0 - (0.05 ** (1.0 / 256.0))
    q5 = {
        "stage": "q5",
        "is_mock": False,
        "backend_tuple_sha256": _BT_SHA,
        "codec_name": "dense_signed_no_delim_155",
        "strong_host_lora_sha256": _S2_SHA,
        "blind64_status": "HOLD_BLIND_SEALED_UNTOUCHED",
        "blind64_auto_unseal_allowed": False,
        "formal_pub128_support_verified": True,
        "q4_q5_root_disjoint_audit": {
            "disjoint_verified": True,
            "ticket_root_id_overlap_count": 0,
            "blind_split_violation": False,
        },
        "q12_bnb_global_supremum_certified": True,
        "outward_rounding_certificate": {"valid_outer_upper_bound": True},
        "eval_1bt_pub128_summary": {
            "base_split": "s22_1bt_pub128_v1",
            "n_roots_per_panel": 128,
            "ctrl_n_requested": 128,
            "formal_pub128_support_verified": True,
            "controls_passed": True,
            "integrity_passed": True,
            "c3_triangle_cut_audit": {"passed": True},
            "holm_k2_summary": {
                "clean_ni_passed": True,
                "tests": {
                    "B2_NONDEG64": {"passed_gate": True, "holm_rejected": True},
                    "B2_COMP": {"passed_gate": True, "holm_rejected": True},
                },
            },
            "verdict": "PASS",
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
        "independent_control_event_audit": {
            "formal_control_gate_eligible": True,
            "controls_ok": True,
            "n_independent_roots": 256,
            "k_any_false_admission_or_leak_events": 0,
            "clopper_pearson_1s95": {
                "k": 0,
                "n": 256,
                "one_sided_upper": cp_ub_256,
            },
        },
        "control_zero_event_clopper_pearson_1s95": {
            "k": 0,
            "n": 128,
            "one_sided_upper": cp_ub_128,
            "hardcoded_zero_used": False,
        },
        "hol_1bt_suite_a_to_d": {
            "is_host_evidence": False,
            "passed": True,
            "subpanel_a": {"passed": True},
            "subpanel_b": {"passed": True},
            "subpanel_c": {"passed": True},
            "subpanel_d": {"passed": True},
        },
        "hol_frozen_host_eval": {
            "host_evaluated": True,
            "is_mock_host": False,
            "full_suite_passed": True,
            "full_coverage_verified": True,
            "passed": True,
            "integrity_passed": True,
            "subpanel_scopes": {
                "subpanel_a": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
                "subpanel_b": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
                "subpanel_c": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
                "subpanel_d": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
            },
            "subpanel_a": {"evaluation_scope": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE", "passed": True},
            "subpanel_b": {"evaluation_scope": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE", "passed": True},
            "subpanel_c": {"evaluation_scope": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE", "passed": True},
            "subpanel_d": {"evaluation_scope": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE", "passed": True},
        },
        "q12_hol_mechanism_family": {
            "bool_to_p_conversion_used": False,
            "input_mode": "ROOT_LEVEL_PAIRED_BINARY_VECTORS",
            "all_rejected": True,
            "adjustment": {"all_rejected": True},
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
                "holm_stepdown_k2": {
                    "all_rejected": True,
                    "results": {
                        "degraded": {"rejected": True},
                        "clean_ni": {"rejected": True},
                    },
                },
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
                lambda d: d["hol_frozen_host_eval"].__setitem__("host_evaluated", False),
            )
            man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o1", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man["verdict"], VERDICT_HOLD)
            self.assertFalse(man["packages"]["E1-4"]["passed"])

            # Missing hol_frozen_host_eval MUST fail closed even when hol_1bt_suite_a_to_d passes!
            wb_miss = _make_valid_waveb_dir(root / "miss_hol")
            def _pop_hol_and_pass_legacy(d: dict[str, Any]) -> None:
                d.pop("hol_frozen_host_eval", None)
                d["hol_1bt_suite_a_to_d"] = {
                    "host_evaluated": True,
                    "is_mock_host": False,
                    "full_suite_passed": True,
                    "full_coverage_verified": True,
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
                }
            _mutate_json(wb_miss / "q5" / "q5_receipt.json", _pop_hol_and_pass_legacy)
            man_miss = hydrate_e1_sixpack(waveb_dir=wb_miss, out_dir=root / "o_miss", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man_miss["verdict"], VERDICT_HOLD)
            self.assertFalse(man_miss["packages"]["E1-4"]["passed"])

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

    def test_15_native_waveb_schemas_and_legacy_holm_alias_pass(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb = _make_valid_waveb_dir(root / "native")
            _mutate_json(
                wb / "q0" / "q0_receipt.json",
                lambda d: d.update({"verdict": "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT", "is_diagnostic_only": True}),
            )
            _mutate_json(
                wb / "q1" / "q1_receipt.json",
                lambda d: d.update(
                    {
                        "q0_advancement_mode": "DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT",
                        "q0_scientific_ticket_issued": False,
                        "q0_opt_in_diagnostic_only": True,
                    }
                ),
            )
            def _migrate_q3_native(d: dict[str, Any]) -> None:
                d["a_d0r_3seed"]["q12_b_condition_audit"] = {
                    "all_seeds_x_interventions_pass": True,
                    "reconstructed_from_rates": False,
                }
                s2 = d["a_s2_wsd512"]
                s2.pop("independent_t12", None)
                s2["t12_independent_eval"] = {
                    "independent_of_cf64_evaluator": True,
                    "cache_intact_all": True,
                    "n_items": 16,
                    "strict_exact": 15,
                    "records": [{"root_id": f"t12_{i:02d}", "strict_exact": int(i < 15)} for i in range(16)],
                }
                s2.pop("controls", None)
                s2["power_68_eval"] = {
                    "power_68_count": 0,
                    "ctrl_twin_identical_all": True,
                    "cache_intact_all": True,
                    "panel_eval": {"B2": {"n_roots": 64}},
                }
                s2["null_68_eval"] = {
                    "null_68_count": 0,
                    "ctrl_twin_identical_all": True,
                    "cache_intact_all": True,
                    "panel_eval": {"B2": {"n_roots": 64}},
                }
            _mutate_json(wb / "q3" / "q3_receipt.json", _migrate_q3_native)

            def _migrate_q4_native(d: dict[str, Any]) -> None:
                arm = d["arm_metrics"]["dense_signed_no_delim_155"]
                arm.pop("three_layer_accuracy", None)
                arm.update(
                    {
                        "a_s1_blocked": False,
                        "a_s2_blocked": False,
                        "qualified": True,
                        "a_s1_lora_sha256": _S1_SHA,
                        "a_s2_lora_sha256": _S2_SHA,
                        "layer1_physical_oracle_table": {
                            "canonical_table_sha256": sha256_bytes(b"canon-table"),
                            "snr_grid_db": [0.0, 5.0, 10.0, 20.0],
                            "n_roots_per_snr": 64,
                        },
                        "layer2_serializer_and_rulehost": {
                            "roundtrip_verified": True,
                            "rule_host_hits_by_snr": {"0dB": 64, "5dB": 64, "10dB": 64, "20dB": 64},
                        },
                        "layer3_frozen_host_free_run": {
                            "t_oracle_hits_by_snr": {"0dB": 61, "5dB": 62, "10dB": 63, "20dB": 64},
                            "dual_t_oracle_gate": dict(arm["dual_t_oracle_gate"]),
                            "q1_execution_mode_honored": True,
                        },
                    }
                )
                d.pop("champion_lineage_ticket", None)
                d["champion_selection_ticket"] = {
                    "winning_codec": "dense_signed_no_delim_155",
                    "winning_ckpt_relpath": "q4/arms/dense_signed_no_delim_155/a_s2/checkpoints/a_s2_final.pt",
                    "a_s1_lora_sha256": _S1_SHA,
                    "a_s2_lora_sha256": _S2_SHA,
                    "tokenizer_json_sha256": _TOK_SHA,
                    "tokenizer_vocab_size": 248320,
                    "tokenizer_eos_token_id": 248046,
                    "codec_splice_sha256": sha256_bytes(b"splice"),
                    "backend_tuple_sha256": _BT_SHA,
                    "dual_t_oracle_passed": True,
                    "is_mock": False,
                    "downstream_ticket_issued": True,
                }
            _mutate_json(wb / "q4" / "q4_receipt.json", _migrate_q4_native)

            _mutate_json(
                wb / "q5" / "q5_receipt.json",
                lambda d: (
                    d["eval_1bt_pub128_summary"].__setitem__("base_split", "stage22_1bt_v2_q5_pubconfirm128"),
                    d.__setitem__("q0_advancement_mode", "DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT"),
                    d.__setitem__("q0_scientific_ticket_issued", False),
                    d.__setitem__("q0_opt_in_diagnostic_only", True),
                    d.__setitem__(
                        "q4_champion_selection_ticket",
                        {"winning_codec": "dense_signed_no_delim_155", "a_s2_lora_sha256": _S2_SHA},
                    ),
                ),
            )
            man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o_nat", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man["verdict"], VERDICT_READY, man["defects"])
            self.assertEqual(man["packages_passed"], 6)

            # Verify legacy holm_stepdown_k2.rejected shape still passes when all_rejected & results are absent
            wb_leg = _make_valid_waveb_dir(root / "legacy_holm")
            _mutate_json(
                wb_leg / "q5" / "q5_receipt.json",
                lambda d: d["q12_nonzero_margin_k2_inference"]["decision_frameworks"].__setitem__(
                    "holm_stepdown_k2", {"rejected": {"degraded": True, "clean_ni": True}}
                ),
            )
            man_leg = hydrate_e1_sixpack(waveb_dir=wb_leg, out_dir=root / "o_leg", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man_leg["verdict"], VERDICT_READY, man_leg["defects"])

    def test_16_invariant1_q12_directed_rounding_iut_regressions(self) -> None:
        cases: list[tuple[str, Any]] = [
            ("zero_diff_mcnemar", lambda d: d["q12_nonzero_margin_k2_inference"].__setitem__("zero_diff_mcnemar_used", True)),
            ("primary_method_tango", lambda d: d["q12_nonzero_margin_k2_inference"].__setitem__("primary_inference_method", "tango_score")),
            ("n_roots_not_128", lambda d: d["q12_nonzero_margin_k2_inference"]["contrasts"]["clean_ni"]["methods"]["exact_unconditional"].__setitem__("n_roots", 64)),
            ("certified_global_supremum_false", lambda d: d["q12_nonzero_margin_k2_inference"]["contrasts"]["degraded"]["methods"]["exact_unconditional"].__setitem__("certified_global_supremum", False)),
            ("bnb_converged_false", lambda d: d["q12_nonzero_margin_k2_inference"]["contrasts"]["clean_ni"]["methods"]["exact_unconditional"].__setitem__("bnb_converged", False)),
            ("q12_bnb_global_supremum_certified_false", lambda d: d.__setitem__("q12_bnb_global_supremum_certified", False)),
            ("q12_bnb_global_supremum_certified_missing", lambda d: d.pop("q12_bnb_global_supremum_certified", None)),
            ("certification_gap_gt_tol", lambda d: d["q12_nonzero_margin_k2_inference"]["contrasts"]["degraded"]["methods"]["exact_unconditional"].__setitem__("certification_gap", 2e-4)),
            ("lb_le_margin_deg", lambda d: d["q12_nonzero_margin_k2_inference"]["contrasts"]["degraded"]["methods"]["exact_unconditional"].__setitem__("one_sided_lower", 0.20)),
            ("lb_le_margin_clean", lambda d: d["q12_nonzero_margin_k2_inference"]["contrasts"]["clean_ni"]["methods"]["exact_unconditional"].__setitem__("one_sided_lower", -0.05)),
            ("p_value_ge_0p05", lambda d: d["q12_nonzero_margin_k2_inference"]["contrasts"]["clean_ni"]["methods"]["exact_unconditional"].__setitem__("p_value", 0.05)),
            ("iut_all_components_false", lambda d: d["q12_nonzero_margin_k2_inference"]["decision_frameworks"]["iut_simultaneous"].__setitem__("all_components_pass", False)),
            ("outward_rounding_invalid", lambda d: d["outward_rounding_certificate"].__setitem__("valid_outer_upper_bound", False)),
        ]
        for label, mut in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(wb / "q5" / "q5_receipt.json", mut)
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-4"]["passed"])

    def test_17_invariant2_controls_clopper_pearson_regressions(self) -> None:
        cases: list[tuple[str, Any]] = [
            ("audit_missing", lambda d: d.pop("independent_control_event_audit", None)),
            ("audit_not_eligible", lambda d: d["independent_control_event_audit"].__setitem__("formal_control_gate_eligible", False)),
            ("audit_controls_ok_false", lambda d: d["independent_control_event_audit"].__setitem__("controls_ok", False)),
            ("audit_k_gt_0", lambda d: d["independent_control_event_audit"].__setitem__("k_any_false_admission_or_leak_events", 1)),
            ("audit_n_lt_128", lambda d: d["independent_control_event_audit"].__setitem__("n_independent_roots", 64)),
            ("audit_cp_tampered", lambda d: d["independent_control_event_audit"]["clopper_pearson_1s95"].__setitem__("one_sided_upper", 0.05)),
            ("summary_k_gt_0", lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"]["overall_unique_root_union"].__setitem__("k_any_false_admission_or_leak_events", 1)),
            ("summary_n_lt_128", lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"]["overall_unique_root_union"].__setitem__("n_independent_roots", 64)),
            ("summary_cp_tampered", lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"]["overall_unique_root_union"].__setitem__("clopper_pearson_1s95_upper", 0.10)),
            ("family_power_k_gt_0", lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"]["by_family"]["POWER_68"].__setitem__("k_any_false_admission_or_leak_events", 1)),
            ("family_null_k_gt_0", lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"]["by_family"]["NULL_68"].__setitem__("k_any_false_admission_or_leak_events", 1)),
            ("cp_zero_k_gt_0", lambda d: d["control_zero_event_clopper_pearson_1s95"].__setitem__("k", 1)),
            ("cp_zero_n_lt_128", lambda d: d["control_zero_event_clopper_pearson_1s95"].__setitem__("n", 64)),
            ("cp_zero_hardcoded", lambda d: d["control_zero_event_clopper_pearson_1s95"].__setitem__("hardcoded_zero_used", True)),
            ("cp_zero_ub_tampered", lambda d: d["control_zero_event_clopper_pearson_1s95"].__setitem__("one_sided_upper", 0.001)),
        ]
        for label, mut in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(wb / "q5" / "q5_receipt.json", mut)
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-4"]["passed"])

    def test_18_invariant3_disjointness_and_support_regressions(self) -> None:
        cases: list[tuple[str, Any]] = [
            ("disjoint_audit_missing", lambda d: d.pop("q4_q5_root_disjoint_audit", None)),
            ("disjoint_verified_false", lambda d: d["q4_q5_root_disjoint_audit"].__setitem__("disjoint_verified", False)),
            ("ticket_root_overlap_gt_0", lambda d: d["q4_q5_root_disjoint_audit"].__setitem__("ticket_root_id_overlap_count", 1)),
            ("blind_split_violation_true", lambda d: d["q4_q5_root_disjoint_audit"].__setitem__("blind_split_violation", True)),
            ("formal_pub128_support_false", lambda d: d.__setitem__("formal_pub128_support_verified", False)),
            ("summary_pub128_support_false", lambda d: d["eval_1bt_pub128_summary"].__setitem__("formal_pub128_support_verified", False)),
        ]
        for label, mut in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(wb / "q5" / "q5_receipt.json", mut)
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-4"]["passed"])

    def test_19_invariant4_public_gate_and_holm_k2_regressions(self) -> None:
        cases: list[tuple[str, Any]] = [
            ("summary_verdict_not_pass", lambda d: d["eval_1bt_pub128_summary"].__setitem__("verdict", "FAIL_CONTROLS")),
            ("c3_cut_audit_false", lambda d: d["eval_1bt_pub128_summary"]["c3_triangle_cut_audit"].__setitem__("passed", False)),
            ("clean_ni_passed_false", lambda d: d["eval_1bt_pub128_summary"]["holm_k2_summary"].__setitem__("clean_ni_passed", False)),
            ("panel_passed_gate_false", lambda d: d["eval_1bt_pub128_summary"]["holm_k2_summary"]["tests"]["B2_COMP"].__setitem__("passed_gate", False)),
            ("panel_holm_rejected_false", lambda d: d["eval_1bt_pub128_summary"]["holm_k2_summary"]["tests"]["B2_NONDEG64"].__setitem__("holm_rejected", False)),
            ("holm_stepdown_all_rejected_false", lambda d: d["q12_nonzero_margin_k2_inference"]["decision_frameworks"]["holm_stepdown_k2"].__setitem__("all_rejected", False)),
            ("holm_stepdown_hyp_rejected_false", lambda d: d["q12_nonzero_margin_k2_inference"]["decision_frameworks"]["holm_stepdown_k2"]["results"]["clean_ni"].__setitem__("rejected", False)),
            ("holm_stepdown_legacy_rejected_false", lambda d: d["q12_nonzero_margin_k2_inference"]["decision_frameworks"].__setitem__("holm_stepdown_k2", {"rejected": {"degraded": True, "clean_ni": False}})),
        ]
        for label, mut in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(wb / "q5" / "q5_receipt.json", mut)
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-4"]["passed"])

    def test_20_invariant5_frozen_host_hol_regressions(self) -> None:
        cases: list[tuple[str, Any]] = [
            ("host_evaluated_false", lambda d: d["hol_frozen_host_eval"].__setitem__("host_evaluated", False)),
            ("is_mock_host_true", lambda d: d["hol_frozen_host_eval"].__setitem__("is_mock_host", True)),
            ("full_suite_passed_false", lambda d: d["hol_frozen_host_eval"].__setitem__("full_suite_passed", False)),
            ("full_coverage_verified_false", lambda d: d["hol_frozen_host_eval"].__setitem__("full_coverage_verified", False)),
            ("bool_to_p_true", lambda d: d["q12_hol_mechanism_family"].__setitem__("bool_to_p_conversion_used", True)),
            ("input_mode_bad", lambda d: d["q12_hol_mechanism_family"].__setitem__("input_mode", "BOOL_SUMMARY")),
            ("hol_holm_all_rejected_false", lambda d: (d["q12_hol_mechanism_family"].__setitem__("all_rejected", False), d["q12_hol_mechanism_family"]["adjustment"].__setitem__("all_rejected", False))),
            ("hol_ticket_holm_all_rejected_false", lambda d: d.__setitem__("hol_preregistered_ticket", {"holm_all_rejected": False})),
        ]
        for label, mut in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(wb / "q5" / "q5_receipt.json", mut)
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-4"]["passed"])

    def test_21_invariant6_lineage_and_blind_seal_regressions(self) -> None:
        other_sha = sha256_bytes(b"different-lora-ckpt-sha")
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # 1. Q4 vs Q5 strong_host_lora_sha256 mismatch
            wb1 = _make_valid_waveb_dir(root / "q4_q5_mismatch")
            _mutate_json(wb1 / "q5" / "q5_receipt.json", lambda d: d.__setitem__("strong_host_lora_sha256", other_sha))
            man1 = hydrate_e1_sixpack(waveb_dir=wb1, out_dir=root / "o1", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man1["verdict"], VERDICT_HOLD)
            self.assertFalse(man1["packages"]["E1-4"]["passed"])

            # 2. Q5 vs E1-6 oneshot_dryrun_receipt mismatch
            wb2 = _make_valid_waveb_dir(root / "q5_e16_mismatch")
            _mutate_json(
                wb2 / "e1_dryrun" / "oneshot_dryrun_receipt.json",
                lambda d: d.__setitem__("frozen_checkpoint_sha256", other_sha),
            )
            man2 = hydrate_e1_sixpack(waveb_dir=wb2, out_dir=root / "o2", repo_root=REPO_ROOT)["manifest"]
            self.assertEqual(man2["verdict"], VERDICT_HOLD)
            self.assertFalse(man2["packages"]["E1-6"]["passed"])

            # 3. blind64 != SEALED_UNTOUCHED
            wb3 = _make_valid_waveb_dir(root / "blind64_unsealed")
            bad_reg = copy.deepcopy(
                json.loads((REPO_ROOT / DEFAULT_SPLIT_REL).read_text(encoding="utf-8"))
            )
            for item in bad_reg["legacy_splits"]:
                if item["split_id"] == "stage22_blind64":
                    item["canonical_state"] = "OPENED"
            bad_reg_path = root / "SPLIT_BAD_B64.json"
            write_json_lf_atomic(bad_reg_path, bad_reg)
            man3 = hydrate_e1_sixpack(
                waveb_dir=wb3, out_dir=root / "o3", repo_root=REPO_ROOT, split_registry_path=bad_reg_path
            )["manifest"]
            self.assertEqual(man3["verdict"], VERDICT_HOLD)
            self.assertFalse(man3["packages"]["E1-2"]["passed"])

    def test_22_e2e_mock_pipeline_parity_and_promoted_live_clone(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            wb_mock = root / "waveb_mock"
            run_waveb_pipeline(
                stage="all",
                out_dir=wb_mock,
                device="cpu",
                dtype_str="float32",
                mock=True,
            )
            write_json_lf_atomic(
                wb_mock / "gpu_release_receipt.json",
                {
                    "session_name": "waveb-l4-mock-e2e",
                    "verified_released": True,
                    "active_assignments_zero_verified": True,
                    "zero_burn_rate_verified": True,
                    "parsed_active_assignments": 0,
                    "parsed_burn_rate_cu_per_hr": 0.0,
                    "cleanup_failure_alert": False,
                },
            )

            # Part A: Untouched --mock output has HOLD_E1 with zero schema-missing / unknown-key defects
            out_a = root / "out_part_a"
            man_a = hydrate_e1_sixpack(
                waveb_dir=wb_mock,
                out_dir=out_a,
                repo_root=REPO_ROOT,
                run_dryrun_if_missing=True,
            )["manifest"]
            self.assertEqual(man_a["verdict"], VERDICT_HOLD)
            missing_defects = [d for d in man_a["defects"] if d["status"] == "MISSING"]
            self.assertEqual(missing_defects, [], msg=str(missing_defects))
            expected_mock_defect_ids = {
                "q0_live_non_mock",
                "q1_live_non_mock",
                "q1_not_mock_host",
                "q2_live_non_mock",
                "q3_live_non_mock",
                "q3_live_verdict",
                "q3_a_s1_6cond",
                "q3_ad0r_seed_0_strict",
                "q3_ad0r_seed_1_strict",
                "q3_ad0r_seed_2_strict",
                "q3_ad0r_sum44",
                "q3_ad0r_gate_passed",
                "q3_q12_b_cond",
                "q3_as2_gate",
                "q3_independent_t12",
                "q3_controls_power_null_zero",
                "q4_live_non_mock",
                "q4_passed",
                "q4_dual_t_oracle",
                "q4_3layer_accuracy",
                "q4_champion_lineage_ticket",
                "q5_live_non_mock",
                "q5_passed",
                "q5_champion_ckpt_binding",
                "q5_formal_pub128_support",
                "q5_pub128_non_mock_host",
                "q5_pub128_summary",
                "q5_indep_control_audit",
                "q5_indep_control_events",
                "q5_control_cp_bound",
                "q5_hol_non_mock_host",
                "q5_hol_passed",
                "q5_hol_holm_rejected",
                "q5_bnb_degraded_p020",
                "q5_bnb_clean_ni_m005",
                "q5_iut_pass",
                "q5_holm_stepdown_k2",
                "q5_row0_clean_B2_COMP",
                "q5_row0_clean_B2_NONDEG64",
                "q5_row0_degraded_B2_COMP",
                "q5_row0_degraded_B2_NONDEG64",
            }
            observed_ids = {d["check_id"] for d in man_a["defects"]}
            self.assertTrue(
                observed_ids.issubset(expected_mock_defect_ids),
                msg=f"Unexpected defect IDs: {sorted(observed_ids - expected_mock_defect_ids)}",
            )

            # Part B: Promoted live-scale clone of --mock output yields READY_FOR_E1_SIGNOFF (PASS_E1)
            wb_live = root / "waveb_live_promoted"
            shutil.copytree(wb_mock, wb_live)
            _mutate_json(
                wb_live / "q0" / "q0_receipt.json",
                lambda d: d.update(
                    {
                        "is_mock": False,
                        "verdict": "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT",
                        "is_diagnostic_only": True,
                        "live_gate_passed": False,
                    }
                ),
            )
            _mutate_json(
                wb_live / "q1" / "q1_receipt.json",
                lambda d: (
                    d.update(
                        {
                            "is_mock": False,
                            "verdict": "PASS",
                            "q0_advancement_mode": "DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT",
                            "q0_scientific_ticket_issued": False,
                            "q0_opt_in_diagnostic_only": True,
                        }
                    ),
                    d["q14_strict_6criterion_cert"].update({"is_mock_host": False, "host_model_verified": True}),
                ),
            )
            _mutate_json(
                wb_live / "q2" / "q2_receipt.json",
                lambda d: d.update({"is_mock": False, "verdict": "PASS"}),
            )

            def _promote_q3(d: dict[str, Any]) -> None:
                d.update(
                    {
                        "is_mock": False,
                        "verdict": "PASS",
                        "passed": True,
                        "live_gate_passed": True,
                        "integrity_passed": True,
                        "downstream_ticket_issued": True,
                    }
                )
                s1 = d["a_s1_v2_receipt_summary"]["strict_6_intersection"]
                s1.update({"passed": True, "status": "PASS_SIGNAL_GROUNDED", "downstream_ticket_issued": True})
                s1["intersection_6_conditions"] = {k: True for k in s1["intersection_6_conditions"]}
                for sr in d["a_d0r_3seed"]["seed_records"]:
                    sr["b2_comp_strict_roots"] = 15
                    sr["abs_flip_minus_clean_ce"] = 0.10
                d["a_d0r_3seed"]["gate"]["passed"] = True
                d["a_d0r_3seed"]["q12_b_condition_audit"]["all_seeds_x_interventions_pass"] = True
                s2 = d["a_s2_wsd512"]
                s2["a_s2_gate"]["passed"] = True
                s2["a_s2_gate"]["checks"] = {k: True for k in s2["a_s2_gate"]["checks"]}
                s2["a_s2_gate"]["denominators"] = {
                    "b2_n": 64,
                    "cf64_n": 64,
                    "nondeg64_n": 64,
                    "t12_n": 16,
                    "power_68_n": 64,
                    "null_68_n": 64,
                }
                s2["t12_independent_eval"] = {
                    "independent_of_cf64_evaluator": True,
                    "cache_intact_all": True,
                    "n_items": 16,
                    "strict_exact": 15,
                    "strict_exact_count": 15,
                    "records": [{"root_id": f"t12_{i:02d}", "strict_exact": int(i < 15)} for i in range(16)],
                }
                s2["power_68_eval"] = {
                    "power_68_count": 0,
                    "ctrl_twin_identical_all": True,
                    "cache_intact_all": True,
                    "panel_eval": {"B2": {"n_roots": 64}},
                }
                s2["null_68_eval"] = {
                    "null_68_count": 0,
                    "ctrl_twin_identical_all": True,
                    "cache_intact_all": True,
                    "panel_eval": {"B2": {"n_roots": 64}},
                }

            _mutate_json(wb_live / "q3" / "q3_receipt.json", _promote_q3)

            def _promote_q4(d: dict[str, Any]) -> None:
                d.update(
                    {
                        "is_mock": False,
                        "verdict": "PASS",
                        "passed": True,
                        "is_real_qwen_tokenizer": True,
                        "downstream_ticket_issued": True,
                    }
                )
                win_c = d["winning_codec"]
                arm = d["arm_metrics"][win_c]
                dual = {
                    "passed": True,
                    "n_roots": 64,
                    "hits_0db": 61,
                    "hits_5db": 62,
                    "hits_10db": 63,
                }
                arm.update(
                    {
                        "a_s1_blocked": False,
                        "a_s2_blocked": False,
                        "qualified": True,
                        "a_s1_lora_sha256": _S1_SHA,
                        "a_s2_lora_sha256": _S2_SHA,
                        "dual_t_oracle_gate": dual,
                    }
                )
                arm["layer1_physical_oracle_table"]["n_roots_per_snr"] = 64
                arm["layer3_frozen_host_free_run"]["dual_t_oracle_gate"] = dict(dual)
                tkt = d["champion_selection_ticket"]
                tkt.update(
                    {
                        "a_s1_lora_sha256": _S1_SHA,
                        "a_s2_lora_sha256": _S2_SHA,
                        "dual_t_oracle_passed": True,
                        "is_mock": False,
                        "downstream_ticket_issued": True,
                    }
                )
                if not is_valid_sha256_hex(tkt.get("tokenizer_json_sha256")):
                    tkt["tokenizer_json_sha256"] = _TOK_SHA

            _mutate_json(wb_live / "q4" / "q4_receipt.json", _promote_q4)

            cp_ub_128 = 1.0 - (0.05 ** (1.0 / 128.0))

            def _promote_q5(d: dict[str, Any]) -> None:
                d.update(
                    {
                        "is_mock": False,
                        "verdict": "PASS",
                        "passed": True,
                        "is_diagnostic_only": False,
                        "formal_pub128_support_verified": True,
                        "strong_host_lora_sha256": _S2_SHA,
                        "q0_advancement_mode": "DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT",
                        "q0_scientific_ticket_issued": False,
                        "q0_opt_in_diagnostic_only": True,
                        "q12_bnb_global_supremum_certified": True,
                    }
                )
                d["q4_champion_selection_ticket"].update(
                    {
                        "a_s1_lora_sha256": _S1_SHA,
                        "a_s2_lora_sha256": _S2_SHA,
                        "is_mock": False,
                        "downstream_ticket_issued": True,
                    }
                )
                d["eval_1bt_pub128_full"].update({"is_mock": False, "is_mock_host": False})
                d["eval_1bt_pub128_summary"].update(
                    {
                        "verdict": "PASS",
                        "passed": True,
                        "controls_passed": True,
                        "integrity_passed": True,
                        "n_roots_per_panel": 128,
                        "ctrl_n_requested": 128,
                        "formal_pub128_support_verified": True,
                        "c3_triangle_cut_audit": {"passed": True},
                        "holm_k2_summary": {
                            "clean_ni_passed": True,
                            "tests": {
                                "B2_NONDEG64": {"passed_gate": True, "holm_rejected": True},
                                "B2_COMP": {"passed_gate": True, "holm_rejected": True},
                            },
                        },
                    }
                )
                d["independent_control_event_audit"].update(
                    {
                        "formal_control_gate_eligible": True,
                        "controls_ok": True,
                        "n_independent_roots": 128,
                        "k_any_false_admission_or_leak_events": 0,
                        "clopper_pearson_1s95": {"k": 0, "n": 128, "one_sided_upper": cp_ub_128},
                    }
                )
                ctrl_sum = d["eval_1bt_pub128_full"]["independent_control_event_summary"]
                ctrl_sum["overall_unique_root_union"].update(
                    {
                        "n_independent_roots": 128,
                        "k_any_false_admission_or_leak_events": 0,
                        "clopper_pearson_1s95_upper": cp_ub_128,
                    }
                )
                for fam in ("POWER_68", "NULL_68"):
                    ctrl_sum["by_family"][fam].update(
                        {"n_independent_roots": 128, "k_any_false_admission_or_leak_events": 0}
                    )
                d["control_zero_event_clopper_pearson_1s95"] = {
                    "k": 0,
                    "n": 128,
                    "one_sided_upper": cp_ub_128,
                    "hardcoded_zero_used": False,
                }
                d["hol_frozen_host_eval"].update(
                    {
                        "host_evaluated": True,
                        "is_mock_host": False,
                        "full_suite_passed": True,
                        "full_coverage_verified": True,
                        "passed": True,
                        "integrity_passed": True,
                    }
                )
                d["q12_hol_mechanism_family"]["all_rejected"] = True
                if isinstance(d["q12_hol_mechanism_family"].get("adjustment"), dict):
                    d["q12_hol_mechanism_family"]["adjustment"]["all_rejected"] = True
                d["hol_preregistered_ticket"]["holm_all_rejected"] = True
                k2 = d["q12_nonzero_margin_k2_inference"]
                for cobj in k2["contrasts"].values():
                    eu = cobj["methods"]["exact_unconditional"]
                    eu.update(
                        {
                            "n_roots": 128,
                            "p_value": 0.001,
                            "one_sided_lower": (0.35 if float(cobj["margin"]) > 0.0 else -0.01),
                            "certified_global_supremum": True,
                            "bnb_converged": True,
                            "certification_gap": 5e-5,
                            "bnb_tol": 1e-4,
                        }
                    )
                k2["decision_frameworks"]["iut_simultaneous"]["all_components_pass"] = True
                hs2 = k2["decision_frameworks"]["holm_stepdown_k2"]
                hs2["all_rejected"] = True
                for res_obj in hs2["results"].values():
                    res_obj["rejected"] = True
                for row in d["results_table_with_row0_rulehost"]:
                    row["n_roots"] = 128

            _mutate_json(wb_live / "q5" / "q5_receipt.json", _promote_q5)
            run_oneshot_blind_dryrun(
                wb_live / "e1_dryrun",
                frozen_ckpt_sha256=_S2_SHA,
                binding_mode="BOUND_TO_Q5",
            )

            out_b = root / "out_part_b"
            man_b = hydrate_e1_sixpack(
                waveb_dir=wb_live,
                out_dir=out_b,
                repo_root=REPO_ROOT,
            )["manifest"]
            self.assertEqual(man_b["verdict"], VERDICT_READY, man_b["defects"])
            self.assertEqual(man_b["defect_count"], 0)
            self.assertEqual(man_b["packages_passed"], 6)

    def test_23_gate2_by_family_and_strict_int_regressions(self) -> None:
        q5_cases: list[tuple[str, Any]] = [
            (
                "extra_fam_n0_k1",
                lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"]["by_family"].__setitem__(
                    "EXTRA_FAM", {"n_independent_roots": 0, "k_any_false_admission_or_leak_events": 1}
                ),
            ),
            (
                "extra_fam_float_n_k1",
                lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"]["by_family"].__setitem__(
                    "EXTRA_FAM", {"n_independent_roots": 128.0, "k_any_false_admission_or_leak_events": 1}
                ),
            ),
            (
                "extra_fam_float_n_k0",
                lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"]["by_family"].__setitem__(
                    "EXTRA_FAM", {"n_independent_roots": 128.0, "k_any_false_admission_or_leak_events": 0}
                ),
            ),
            (
                "by_family_missing",
                lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"].pop("by_family", None),
            ),
            (
                "by_family_empty",
                lambda d: d["eval_1bt_pub128_full"]["independent_control_event_summary"].__setitem__("by_family", {}),
            ),
            (
                "row0_index_false",
                lambda d: d["results_table_with_row0_rulehost"][0].__setitem__("row_index", False),
            ),
            (
                "row0_index_float",
                lambda d: d["results_table_with_row0_rulehost"][0].__setitem__("row_index", 0.0),
            ),
            (
                "row0_n_roots_float",
                lambda d: d["results_table_with_row0_rulehost"][0].__setitem__("n_roots", 128.0),
            ),
        ]
        for label, mut in q5_cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(wb / "q5" / "q5_receipt.json", mut)
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-4"]["passed"])

        for label, bad_val in (("active_assignments_false", False), ("active_assignments_float", 0.0)):
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    wb = _make_valid_waveb_dir(root)
                    _mutate_json(
                        wb / "gpu_release_receipt.json",
                        lambda d, v=bad_val: d.__setitem__("parsed_active_assignments", v),
                    )
                    man = hydrate_e1_sixpack(waveb_dir=wb, out_dir=root / "o", repo_root=REPO_ROOT)["manifest"]
                    self.assertEqual(man["verdict"], VERDICT_HOLD)
                    self.assertFalse(man["packages"]["E1-4"]["passed"])


if __name__ == "__main__":
    unittest.main()
