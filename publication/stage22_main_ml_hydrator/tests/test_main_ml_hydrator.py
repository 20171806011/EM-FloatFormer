"""Unit and poison-pill tests for publication/stage22_main_ml_hydrator/."""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

PKG_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = PKG_DIR.parents[1]
MAIN_TEX_PATH = REPO_ROOT / "publication" / "stage22_main_ml_v2" / "main.tex"
FORMAL_MAP_PATH = REPO_ROOT / "research" / "stage22_formal_sync" / "FORMAL_THEOREM_MAP_V2.json"

if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from publication.stage22_main_ml_hydrator import (
    PENDING_MACRO_REGISTRY,
    ROW_ZERO_REQUIRED_TABLES,
    SYNTHETIC_WATERMARK,
    HydrationRefusalError,
    audit_registry_coverage,
    extract_pending_macros,
    format_lean_cfo_unwrap_summary,
    hydrate_main_ml,
    main as hydrator_main,
    verify_hydrated_outputs,
)
from scripts.ci.verify_manifests_and_hygiene import scan_file_hygiene

BS = chr(92)


def _write_json(path: Path, obj: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    path.write_bytes(raw)


def _make_receipts(*, is_mock: bool = False) -> dict[str, dict]:
    """Construct complete schema-accurate receipts (live or synthetic mock)."""
    verdict = "PASS_MOCK_DIAGNOSTIC" if is_mock else "PASS"
    lora_sha = "a" * 64
    return {
        "q0": {
            "stage": "q0",
            "is_mock": is_mock,
            "verdict": "PASS_MOCK_DIAGNOSTIC" if is_mock else "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT",
            "passed": True,
            "wall_seconds": 12.3456,
        },
        "q1": {
            "stage": "q1",
            "is_mock": is_mock,
            "execution_mode_locked": "BATCHED_CACHED",
            "fallback_to_serial_triggered": False,
            "passed": True,
            "verdict": verdict,
            "q14_strict_6criterion_cert": {
                "passed": True,
                "synthetic_cpu_fp32_only": False,
            },
            "m14_phase0_parity": {
                "fp32_parity": {"max_abs_dlogit": 0.0001, "cosine_sim": 0.99999},
                "bf16_parity": {"max_abs_diff": 0.0625, "argmax_flips": 0, "n_probes": 32},
                "train_grad_parity": {"passed": True},
                "stage22c_step_bench": {"serial_step_s": 2.4123, "pair_bwd_step_s": 1.1234},
                "vram_budget": {
                    "device_peak_gib": 14.2500,
                    "projected_l4_lru32_fork4_gib": 16.2400,
                    "limit_gib": 19.5000,
                },
                "active_qproj_info": {"saved_weight_plus_adam_mib": 6.0000},
                "causal_conv1d_probe": {
                    "status": "fallback_no_build_requested",
                    "backend_choice": "fla_0.6.2_pytorch_conv",
                    "build_elapsed_s": 0.0000,
                },
                "checksum_benchmark": {
                    "cpu_sha256_ms_per_sample": 3.1200,
                    "splitmix128_ms_per_sample": 0.1800,
                    "projected_cpu_sha256_1bt_s": 15.4000,
                    "selected_inner_loop_digest": "full_cpu_sha256",
                },
            },
            "optimization_telemetry": {
                "prefix_cache_bench": {
                    "colon209_ssys": {"wall_ms": 18.5000, "speedup_vs_alpha63": 1.1400},
                    "dense155_ssys": {"wall_ms": 15.2000, "speedup_vs_base352": 2.6520},
                }
            },
        },
        "q2": {
            "stage": "q2",
            "is_mock": is_mock,
            "codec_name": "base352",
            "steps_run": 16,
            "micro_batch_size_used": 4,
            "nonfinite_grad_count": 0,
            "frozen_weights_immutable": True,
            "deceptive_text_bypass": {"max_abs_diff": 0.0},
            "loss_first": 1.8421,
            "loss_last": 0.6134,
            "wall_seconds": 45.6789,
            "verdict": verdict,
            "passed": True,
        },
        "q3": {
            "stage": "q3",
            "is_mock": is_mock,
            "integrity_passed": True,
            "passed": True,
            "verdict": verdict,
            "a_s1_v2_receipt_summary": {
                "wall_seconds": 612.3400,
                "strict_6_intersection": {
                    "verdict": "PASS_SIGNAL_GROUNDED",
                    "passed": True,
                    "downstream_ticket_issued": True,
                    "metrics": {
                        "strict_k": 24,
                        "strict_n": 40,
                        "signal_causal_drop": 0.4250,
                        "gold_logit_delta": 2.1500,
                        "same_pred": 0.1750,
                        "phase_k": 7,
                        "phase_n": 8,
                        "tail16_single_ans": 0.2500,
                    },
                },
            },
            "a_d0r_3seed": {
                "wall_seconds": 2810.5000,
                "seed_records": [
                    {"seed": 22100, "b2_comp_strict_roots": 15, "b_given_gold_a_T1": 1.0, "b_given_gold_a_T2": 0.9375, "b_given_gold_a_T12": 0.9375},
                    {"seed": 22101, "b2_comp_strict_roots": 16, "b_given_gold_a_T1": 1.0, "b_given_gold_a_T2": 1.0, "b_given_gold_a_T12": 0.9375},
                    {"seed": 22102, "b2_comp_strict_roots": 14, "b_given_gold_a_T1": 0.9375, "b_given_gold_a_T2": 0.9375, "b_given_gold_a_T12": 0.9375},
                ],
                "gate": {
                    "pooled_b2_comp": "45/48",
                    "min_seed_b2_comp": 14,
                    "per_view_b_ok": True,
                    "passed": True,
                },
                "q12_b_condition_audit": {"passed": True},
            },
            "a_s2_wsd512": {
                "wall_seconds": 1950.2500,
                "d0r_weights_migrated": False,
                "zero_d0r_to_s2_leak_verified": True,
                "t12_aliased_from_cf64": False,
                "power_null_hardcoded": False,
                "a_s2_gate": {
                    "passed": True,
                    "counts": {
                        "b2_comp_strict": 61,
                        "cf64_strict": 59,
                        "nondeg64_strict": 60,
                        "t12_strict": 15,
                        "power_68_count": 0,
                        "null_68_count": 0,
                    },
                    "denominators": {
                        "b2_n": 64,
                        "cf64_n": 64,
                        "nondeg64_n": 64,
                        "t12_n": 16,
                        "power_68_n": 64,
                        "null_68_n": 64,
                    },
                },
            },
        },
        "q4": {
            "stage": "q4",
            "is_mock": is_mock,
            "passed": True,
            "verdict": verdict,
            "wall_seconds": 1420.1234,
            "winning_codec": "dense_signed_no_delim_155",
            "banned_alpha63_verified_disqualified": True,
            "arm_metrics": {
                "base352": {
                    "t_oracle_hits_by_snr": {"0dB": 59, "5dB": 60, "10dB": 61, "20dB": 62},
                    "dual_t_oracle_gate": {"n_roots": 64, "passed": True},
                },
                "dense_signed_no_delim_155": {
                    "t_oracle_hits_by_snr": {"0dB": 61, "5dB": 62, "10dB": 62, "20dB": 63},
                    "dual_t_oracle_gate": {"n_roots": 64, "passed": True},
                },
                "arrow_colon_209": {
                    "t_oracle_hits_by_snr": {"0dB": 60, "5dB": 61, "10dB": 61, "20dB": 62},
                    "dual_t_oracle_gate": {"n_roots": 64, "passed": True},
                },
            },
            "alias_bpe_audit_v1": {"mismatch_count": 16, "total_pairs": 16},
            "alias_bpe_audit_canon_v1": {"mismatch_count": 0, "total_pairs": 16, "passed": True, "wall_seconds": 8.2500},
            "nocache_bench": {"dense155_s": 540.1000, "colon209_s": 610.2000},
        },
        "q5": {
            "stage": "q5",
            "is_mock": is_mock,
            "passed": True,
            "verdict": verdict,
            "codec_name": "dense_signed_no_delim_155",
            "strong_host_lora_sha256": lora_sha,
            "blind64_status": "HOLD_BLIND_SEALED_UNTOUCHED",
            "eval_1bt_pub128_full": {
                "is_mock": is_mock,
                "t_oracle_by_snr": {
                    "0dB": {"host_acc": 0.9375},
                    "5dB": {"host_acc": 0.9531},
                    "10dB": {"host_acc": 0.9688},
                },
                "degraded": {
                    "panels": {
                        "B2_NONDEG64": {
                            "frontends": {
                                "T_EM2": {"root_strict_acc": 0.8594, "n_roots": 128},
                                "T_B0_PHYS": {"root_strict_acc": 0.3125, "n_roots": 128},
                                "T_EDGE": {"root_strict_acc": 0.8438, "n_roots": 128},
                                "T_SINGER": {"root_strict_acc": 0.8516, "n_roots": 128},
                                "T_RAW_F": {"root_strict_acc": 0.2969, "n_roots": 128},
                                "T_B0_PHYS_CAL": {"root_strict_acc": 0.3438, "n_roots": 128},
                            }
                        }
                    }
                },
            },
            "q12_nonzero_margin_k2_inference": {
                "zero_diff_mcnemar_used": False,
                "primary_inference_method": "exact_unconditional",
                "contrasts": {
                    "B2_NONDEG64_g4_5dB_EM2_minus_B0": {
                        "margin": 0.20,
                        "methods": {
                            "exact_unconditional": {
                                "delta_hat": 0.5469,
                                "one_sided_lower": 0.4531,
                                "p_value": 0.0001,
                            }
                        },
                    },
                    "B2_NONDEG64_g0_10dB_NI_EM2_minus_B0": {
                        "margin": -0.05,
                        "methods": {
                            "exact_unconditional": {
                                "delta_hat": 0.0078,
                                "one_sided_lower": -0.0234,
                                "p_value": 0.0042,
                            }
                        },
                    },
                },
                "decision_frameworks": {
                    "iut_simultaneous": {"all_components_pass": True},
                },
            },
            "q12_hol_mechanism_family": {
                "bool_to_p_conversion_used": False,
            },
            "control_zero_event_clopper_pearson_1s95": {
                "k": 0,
                "n": 256,
                "one_sided_upper": 0.0116,
            },
            "hol_1bt_suite_a_to_d": {
                "subpanel_a": {
                    "n_roots": 64,
                    "t_em2_z4_correct": 62,
                    "t_singer_z4_correct": 61,
                    "t_edge_z4_correct": 12,
                    "delta_em2_minus_edge_acc": 0.7813,
                    "evaluation_kind": "frozen_host_readout",
                    "passed": True,
                },
                "subpanel_b": {
                    "per_angle": [{"angle_deg": 45, "passed": True}, {"angle_deg": 90, "passed": True}],
                    "evaluation_kind": "frozen_host_readout",
                    "passed": True,
                },
                "subpanel_c": {
                    "n_roots": 64,
                    "exact_curved_pos_neg_max_tri_radial_diff": 0.0000,
                    "q127_noiseless_curved_pos_phi012_rad": 0.9200,
                    "q127_noiseless_curved_neg_phi012_rad": -0.9200,
                    "evaluation_kind": "synthetic_fixture",
                    "passed": True,
                },
                "subpanel_d": {
                    "n_roots_per_attack": 32,
                    "nyquist_1p15pi": {"rejected_by_glrt_gate": 32},
                    "witness_h_period128": {"rejected_with_template": 32},
                    "witness_c_interferer_20dB": {"rejected_by_glrt_sec_peak": 32},
                    "evaluation_kind": "frozen_host_readout",
                    "passed": True,
                },
            },
        },
        "q6": {
            "is_mock": is_mock,
            "q12_k_shuffle_inflated": False,
            "confirm128_effective_n": 128,
            "confirm128_verdict": "FAIL_OR_STALLED",
            "paired_logit_contrast": {"mean_logit_diff": 0.1250},
            "herm16_executed": True,
            "herm16_verdict": "KNOCKIN_DIAGNOSTIC_COMPLETE",
            "herm16_summary": {"strict_k": 54, "n_roots": 64},
            "arm_metrics": {
                "C_QGate_Bal": {"strict_k": 32, "n_roots": 128, "sign_delta_mean": 0.1100},
                "M2_act": {"strict_k": 44, "n_roots": 128, "sign_delta_mean": 0.2500},
                "M6_act": {"strict_k": 40, "n_roots": 128, "sign_delta_mean": 0.1250},
                "C3_WSD_1024_WD": {"strict_k": 28, "n_roots": 128, "sign_delta_mean": 0.0500},
                "C6_160_decoupled": {"strict_k": 30, "n_roots": 128, "sign_delta_mean": 0.0800},
            },
            "quarantined_metrics": {
                "tier0h_k2": {"active_params_label": "2.62M + 0 fe", "strict_k": 88, "n_roots": 128},
                "tier2_bilin": {"active_params_label": "2.62M + 1.2k", "strict_k": 112, "n_roots": 128},
            },
        },
        "q7_s5": {
            "is_mock": is_mock,
            "passed": True,
            "active_params_label": "2.20M",
            "arch_spec": {"num_gdn_layers": 0},
            "track1a_2seed": {"mean_l_early_over_l_late": 4.2500},
            "track1c_bcont_q24": {
                "sign_saddle_probe": {"sign_saddle_verdict": "UNIVERSAL_ZERO_SLOPE_SADDLE_AT_LORAB_ZERO"},
                "ctrl_violations": 0,
            },
        },
        "q7_1d": {
            "is_mock": is_mock,
            "active_params_label": "2.62M",
            "host_evaluated": "MockLLM(synthetic)" if is_mock else "Qwen3.5-4B-LoRA",
            "summary_table": {
                "row0_rule_host": {"heldout64_acc": 0.1250},
                "llm_host": {"heldout64_oracle_acc": 0.8750},
            },
            "controls": {"total_ctrl_violations": 0, "total_ctrl_probes": 128},
        },
        "q8": {
            "is_mock": is_mock,
            "triggered": False,
            "wall_seconds": 0.0000,
            "summary_status": "SKIPPED_GATE_CLEARED",
        },
        "e1": {
            "is_mock": is_mock,
            "blind64_unsealed_authorized": True,
            "signoff_verified": True,
            "primary_em2_minus_b0_delta": 0.5000,
            "primary_one_sided_lower": 0.3750,
            "clean_ni_one_sided_lower": -0.0313,
            "ctrl_k": 0,
            "ctrl_n": 64,
        },
    }


def _write_receipt_bundle(root: Path, receipts: dict[str, dict], include_post_q5: bool = False) -> None:
    rel_map = {
        "q0": "q0/q0_receipt.json",
        "q1": "q1/q1_receipt.json",
        "q2": "q2/q2_receipt.json",
        "q3": "q3/q3_receipt.json",
        "q4": "q4/q4_receipt.json",
        "q5": "q5/q5_receipt.json",
        "q6": "q6/waveb_q6_1c_receipt.json",
        "q7_s5": "q7/s5_receipt.json",
        "q7_1d": "q7/track1d_receipt.json",
        "q8": "q8/q8_receipt.json",
        "e1": "e1/blind64_receipt.json",
    }
    root.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(FORMAL_MAP_PATH, root / "FORMAL_THEOREM_MAP_V2.json")
    for st, rel in rel_map.items():
        if (not include_post_q5) and st in {"q6", "q7_s5", "q7_1d", "q8", "e1"}:
            continue
        _write_json(root / rel, receipts[st])


class TestMainMLHydrator(unittest.TestCase):
    def test_01_live_main_tex_extraction_and_registry_coverage(self) -> None:
        tex = MAIN_TEX_PATH.read_text(encoding="utf-8")
        cov = audit_registry_coverage(tex)
        self.assertEqual(cov["total_occurrences"], 77)
        self.assertEqual(cov["unique_macros"], 72)
        self.assertEqual(cov["unmapped_macros"], [])
        self.assertEqual(cov["unused_registry_keys"], [])
        self.assertEqual(len(PENDING_MACRO_REGISTRY), 72)
        self.assertEqual(cov["metric_slot_unique"], 71)
        self.assertEqual(cov["q0_q5_core_unique"], 40)
        self.assertEqual(cov["post_q5_unique"], 32)

    def test_02_formal_theorem_map_v2_dot59_clause6(self) -> None:
        data = json.loads(FORMAL_MAP_PATH.read_text(encoding="utf-8"))
        rendered = format_lean_cfo_unwrap_summary(data)
        self.assertIn("177+16=193", rendered)
        self.assertIn("190/1/2", rendered)
        self.assertIn("190 theorem, 1 lemma, 2 demoted propositions", rendered)
        self.assertIn("14+1+1", rendered)
        self.assertIn("6 hardware assumptions excluded", rendered)
        self.assertNotIn("193 new theorems", rendered)

        bad_status = copy.deepcopy(data)
        bad_status["ci_gate_status"] = "PENDING_CLOUD_CI"
        with self.assertRaises(HydrationRefusalError):
            format_lean_cfo_unwrap_summary(bad_status)

        bad_split = copy.deepcopy(data)
        bad_split["accounting"]["verified_public_by_kind"]["theorem"] = 191
        with self.assertRaises(HydrationRefusalError):
            format_lean_cfo_unwrap_summary(bad_split)

    def test_03_rejects_mock_receipt_without_preview_flag(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            recs = _make_receipts(is_mock=True)
            _write_receipt_bundle(root / "wb", recs, include_post_q5=False)
            with self.assertRaises(HydrationRefusalError) as ctx:
                hydrate_main_ml(
                    main_tex_path=MAIN_TEX_PATH,
                    waveb_dir=root / "wb",
                    out_tex_path=root / "out" / "main.tex",
                    report_json_path=root / "out" / "report.json",
                    allow_synthetic_preview=False,
                )
            self.assertIn("mock/synthetic", str(ctx.exception))

    def test_04_rejects_nan_infinity_and_duplicate_keys(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "q2").mkdir(parents=True)
            (root / "q2" / "q2_receipt.json").write_bytes(b'{"is_mock": false, "wall_seconds": NaN}\n')
            with self.assertRaises(HydrationRefusalError):
                hydrate_main_ml(
                    main_tex_path=MAIN_TEX_PATH,
                    waveb_dir=root,
                    out_tex_path=root / "out.tex",
                    report_json_path=root / "report.json",
                )
            (root / "q2" / "q2_receipt.json").write_bytes(b'{"is_mock": false, "wall_seconds": Infinity}\n')
            with self.assertRaises(HydrationRefusalError):
                hydrate_main_ml(
                    main_tex_path=MAIN_TEX_PATH,
                    waveb_dir=root,
                    out_tex_path=root / "out.tex",
                    report_json_path=root / "report.json",
                )
            (root / "q2" / "q2_receipt.json").write_bytes(b'{"is_mock": false, "wall_seconds": 1.0, "wall_seconds": 2.0}\n')
            with self.assertRaises(HydrationRefusalError):
                hydrate_main_ml(
                    main_tex_path=MAIN_TEX_PATH,
                    waveb_dir=root,
                    out_tex_path=root / "out.tex",
                    report_json_path=root / "report.json",
                )

    def test_05_rejects_dot59_blockers_across_q1_to_e1(self) -> None:
        cases = []
        r1 = _make_receipts(is_mock=False)
        r1["q1"]["q14_strict_6criterion_cert"]["synthetic_cpu_fp32_only"] = True
        cases.append(("q1_synth_fp32", r1, True))

        r2 = _make_receipts(is_mock=False)
        r2["q3"]["a_s2_wsd512"]["d0r_weights_migrated"] = True
        cases.append(("q3_d0r_leak", r2, True))

        r3 = _make_receipts(is_mock=False)
        r3["q3"]["a_s2_wsd512"]["t12_aliased_from_cf64"] = True
        cases.append(("q3_t12_alias", r3, True))

        r4 = _make_receipts(is_mock=False)
        r4["q4"]["winning_codec"] = "alpha63"
        cases.append(("q4_alpha63", r4, True))

        r5 = _make_receipts(is_mock=False)
        r5["q5"]["codec_name"] = "arrow_colon_209"
        cases.append(("q5_cross_codec", r5, True))

        r6 = _make_receipts(is_mock=False)
        r6["q5"]["q12_hol_mechanism_family"]["bool_to_p_conversion_used"] = True
        cases.append(("q5_bool_to_p", r6, True))

        r7 = _make_receipts(is_mock=False)
        r7["q5"]["q12_nonzero_margin_k2_inference"]["zero_diff_mcnemar_used"] = True
        cases.append(("q5_mcnemar_nonzero", r7, True))

        r8 = _make_receipts(is_mock=False)
        r8["e1"]["signoff_verified"] = False
        cases.append(("e1_unsigned", r8, True))

        for label, recs, inc_post in cases:
            with self.subTest(case=label):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    _write_receipt_bundle(root / "wb", recs, include_post_q5=inc_post)
                    with self.assertRaises(HydrationRefusalError):
                        hydrate_main_ml(
                            main_tex_path=MAIN_TEX_PATH,
                            waveb_dir=root / "wb",
                            out_tex_path=root / "out.tex",
                            report_json_path=root / "report.json",
                        )

    def test_06_rejects_raw_commit_sha_and_hygiene_leaks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            recs = _make_receipts(is_mock=False)
            recs["q1"]["m14_phase0_parity"]["causal_conv1d_probe"]["status"] = "commit 4e043906"
            _write_receipt_bundle(root / "wb", recs, include_post_q5=False)
            with self.assertRaises(HydrationRefusalError):
                hydrate_main_ml(
                    main_tex_path=MAIN_TEX_PATH,
                    waveb_dir=root / "wb",
                    out_tex_path=root / "out.tex",
                    report_json_path=root / "report.json",
                )

            recs2 = _make_receipts(is_mock=False)
            recs2["q1"]["m14_phase0_parity"]["causal_conv1d_probe"]["status"] = "owner" + "@" + "example.com"
            _write_receipt_bundle(root / "wb2", recs2, include_post_q5=False)
            with self.assertRaises(HydrationRefusalError):
                hydrate_main_ml(
                    main_tex_path=MAIN_TEX_PATH,
                    waveb_dir=root / "wb2",
                    out_tex_path=root / "out.tex",
                    report_json_path=root / "report.json",
                )

            recs3 = _make_receipts(is_mock=False)
            recs3["q1"]["m14_phase0_parity"]["causal_conv1d_probe"]["status"] = chr(67) + ":" + chr(92) + "tmp"
            _write_receipt_bundle(root / "wb3", recs3, include_post_q5=False)
            with self.assertRaises(HydrationRefusalError):
                hydrate_main_ml(
                    main_tex_path=MAIN_TEX_PATH,
                    waveb_dir=root / "wb3",
                    out_tex_path=root / "out.tex",
                    report_json_path=root / "report.json",
                )

    def test_07_rejects_tampered_row_zero(self) -> None:
        tex = MAIN_TEX_PATH.read_text(encoding="utf-8")
        bad = tex.replace(
            BS + "RowZero{Closed-DSL 5/5 ($100" + BS + "%$)}{Exact ceiling comparator}",
            "FAKE & 0 & 0 & 0 " + BS + BS,
            1,
        )
        errs = verify_hydrated_outputs(bad, "", source_tex=tex)
        self.assertTrue(any("tab:1a" in e and "RowZero" in e for e in errs), msg=str(errs))
        bad2 = tex.replace("solve_sealed_table_rule_host", "fake_rule_host", 1)
        errs2 = verify_hydrated_outputs(bad2, "", source_tex=tex)
        self.assertTrue(any("solve_sealed_table_rule_host" in e for e in errs2), msg=str(errs2))

    def test_08_live_q0_q5_hydration_and_hygiene_scan(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            recs = _make_receipts(is_mock=False)
            _write_receipt_bundle(root / "wb", recs, include_post_q5=False)
            out_tex = root / "out" / "main_hydrated.tex"
            report_path = root / "out" / "report.json"
            macros_path = root / "out" / "waveb_results_macros.tex"
            rep = hydrate_main_ml(
                main_tex_path=MAIN_TEX_PATH,
                waveb_dir=root / "wb",
                out_tex_path=out_tex,
                report_json_path=report_path,
                macros_out_path=macros_path,
                require_stages=("formal", "q1", "q2", "q3", "q4", "q5"),
            )
            self.assertTrue(rep["passed"])
            self.assertFalse(rep["synthetic_preview"])
            self.assertIsNone(rep["watermark"])
            self.assertEqual(rep["leftover_q0_q5_metric_ids"], [])
            self.assertEqual(
                rep["qualification_notes"]["q0"],
                "diagnostic_sign_probe_only_not_full_qualification",
            )
            self.assertNotIn(SYNTHETIC_WATERMARK, out_tex.read_text(encoding="utf-8"))
            self.assertIn("177+16=193", out_tex.read_text(encoding="utf-8"))
            self.assertIn("190/1/2", out_tex.read_text(encoding="utf-8"))
            self.assertIn("61/64", out_tex.read_text(encoding="utf-8"))
            self.assertIn("0/256", out_tex.read_text(encoding="utf-8"))
            # Post-Q5 remains explicitly Pending (not fabricated).
            self.assertIn("WAVE_B_E1_BLIND64_PRIMARY", rep["leftover_unique_ids"])
            self.assertIn("WAVE_B_Q6_M2_ACT_3SEED", rep["leftover_unique_ids"])
            for fp in (out_tex, macros_path, report_path):
                self.assertNotIn(b"\r", fp.read_bytes())
                scan_file_hygiene(root, fp.relative_to(root).as_posix())

    def test_09_synthetic_full_hydration_zero_pending_and_watermark(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            recs = _make_receipts(is_mock=True)
            _write_receipt_bundle(root / "wb", recs, include_post_q5=True)
            out_tex = root / "out" / "main_preview.tex"
            report_path = root / "out" / "report.json"
            macros_path = root / "out" / "waveb_results_macros.tex"
            rep = hydrate_main_ml(
                main_tex_path=MAIN_TEX_PATH,
                waveb_dir=root / "wb",
                out_tex_path=out_tex,
                report_json_path=report_path,
                macros_out_path=macros_path,
                allow_synthetic_preview=True,
                require_zero_pending=True,
            )
            tex_out = out_tex.read_text(encoding="utf-8")
            mac_out = macros_path.read_text(encoding="utf-8")
            self.assertEqual(rep["leftover_occurrence_count"], 0)
            self.assertEqual(extract_pending_macros(tex_out), [])
            self.assertTrue(rep["synthetic_preview"])
            self.assertEqual(rep["watermark"], SYNTHETIC_WATERMARK)
            self.assertIn(SYNTHETIC_WATERMARK, tex_out)
            self.assertIn(SYNTHETIC_WATERMARK, mac_out)
            self.assertEqual(rep["row_zero_tables_verified"], list(ROW_ZERO_REQUIRED_TABLES))
            for fp in (out_tex, macros_path, report_path):
                self.assertNotIn(b"\r", fp.read_bytes())
                scan_file_hygiene(root, fp.relative_to(root).as_posix())

    def test_10_use_macro_refs_and_determinism(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            recs = _make_receipts(is_mock=True)
            _write_receipt_bundle(root / "wb", recs, include_post_q5=True)
            out1 = root / "r1" / "main.tex"
            rep1 = root / "r1" / "rep.json"
            mac1 = root / "r1" / "waveb_results_macros.tex"
            out2 = root / "r2" / "main.tex"
            rep2 = root / "r2" / "rep.json"
            mac2 = root / "r2" / "waveb_results_macros.tex"
            for o, r, m in ((out1, rep1, mac1), (out2, rep2, mac2)):
                hydrate_main_ml(
                    main_tex_path=MAIN_TEX_PATH,
                    waveb_dir=root / "wb",
                    out_tex_path=o,
                    report_json_path=r,
                    macros_out_path=m,
                    allow_synthetic_preview=True,
                    require_zero_pending=True,
                    use_macro_refs=True,
                )
            self.assertEqual(out1.read_bytes(), out2.read_bytes())
            self.assertEqual(mac1.read_bytes(), mac2.read_bytes())
            t1 = out1.read_text(encoding="utf-8")
            self.assertIn(BS + "input{waveb_results_macros.tex}", t1)
            self.assertIn(BS + "WaveBVal{WAVE-B-Q3-AS2-TIME}", t1)
            self.assertEqual(extract_pending_macros(t1), [])

    def test_11_missing_receipts_never_fabricate_and_fail_when_required(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            out_tex = root / "out.tex"
            rep_path = root / "rep.json"
            rep = hydrate_main_ml(
                main_tex_path=MAIN_TEX_PATH,
                waveb_dir=root / "empty_wb",
                out_tex_path=out_tex,
                report_json_path=rep_path,
            )
            self.assertEqual(rep["hydrated_unique_count"], 0)
            self.assertEqual(rep["leftover_occurrence_count"], 77)
            with self.assertRaises(HydrationRefusalError):
                hydrate_main_ml(
                    main_tex_path=MAIN_TEX_PATH,
                    waveb_dir=root / "empty_wb",
                    out_tex_path=root / "out2.tex",
                    report_json_path=root / "rep2.json",
                    require_stages=("q3",),
                )

    def test_12_cli_exit_codes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            recs = _make_receipts(is_mock=True)
            _write_receipt_bundle(root / "wb", recs, include_post_q5=True)
            rc_refused = hydrator_main(
                [
                    "--main-tex", str(MAIN_TEX_PATH),
                    "--waveb-dir", str(root / "wb"),
                    "--out-tex", str(root / "o1.tex"),
                    "--report-json", str(root / "r1.json"),
                ]
            )
            self.assertEqual(rc_refused, 2)
            rc_ok = hydrator_main(
                [
                    "--main-tex", str(MAIN_TEX_PATH),
                    "--waveb-dir", str(root / "wb"),
                    "--out-tex", str(root / "o2.tex"),
                    "--report-json", str(root / "r2.json"),
                    "--allow-synthetic-preview",
                    "--require-zero-pending",
                ]
            )
            self.assertEqual(rc_ok, 0)
            self.assertEqual(len(hashlib.sha256((root / "o2.tex").read_bytes()).hexdigest()), 64)

    def test_13_q0_diagnostic_only_no_archived_ckpt_and_hol_frozen_host_eval_nested(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            recs = _make_receipts(is_mock=False)
            recs["q0"]["verdict"] = "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT"
            recs["q0"]["is_diagnostic_only"] = True
            recs["q0"]["live_gate_passed"] = False
            # Replace legacy hol_1bt_suite_a_to_d with nested hol_frozen_host_eval + quarantined fixture tag
            recs["q5"].pop("hol_1bt_suite_a_to_d")
            recs["q5"]["hol_frozen_host_eval"] = {
                "host_evaluated": True,
                "is_mock_host": False,
                "passed": True,
                "subpanel_a": {
                    "evaluation_scope": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
                    "frozen_host_free_run_eval": {
                        "evaluated_on_host": True,
                        "n_roots_evaluated": 64,
                        "em2_host_strict_pass": 62,
                        "b0_host_strict_pass": 18,
                        "edge_host_strict_pass": 10,
                        "em2_host_strict_acc": 62.0 / 64.0,
                        "edge_host_strict_acc": 10.0 / 64.0,
                    },
                    "frontend_synthetic_fixture_audit": {"n_roots": 64, "passed": True},
                },
                "subpanel_b": {
                    "evaluation_scope": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
                    "frozen_host_free_run_eval": {
                        "evaluated_on_host": True,
                        "per_angle": {
                            "ang_1.570796": {"evaluated_n_roots": 64, "em2_host_strict_pass": 62},
                            "ang_2.094395": {"evaluated_n_roots": 64, "em2_host_strict_pass": 61},
                        },
                    },
                    "frontend_synthetic_fixture_audit": {"passed": True},
                },
                "subpanel_c": {
                    "evaluation_scope": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
                    "frozen_host_free_run_eval": {"evaluated_on_host": False, "is_host_evidence": False},
                    "frontend_synthetic_fixture_audit": {
                        "n_roots": 64,
                        "exact_curved_pos_neg_max_tri_radial_diff": 0.0,
                        "q127_noiseless_curved_pos_phi012_rad": 0.92,
                        "q127_noiseless_curved_neg_phi012_rad": -0.92,
                        "is_host_evidence": False,
                        "passed": True,
                    },
                },
                "subpanel_d": {
                    "evaluation_scope": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
                    "frozen_host_free_run_eval": {
                        "evaluated_on_host": True,
                        "nyquist_1p15pi_host_check": {
                            "n_roots_evaluated": 32,
                            "glrt_edge01_rejected_count": 32,
                            "frozen_host_false_admission_count": 0,
                        },
                    },
                    "frontend_synthetic_fixture_audit": {
                        "n_roots_per_attack": 32,
                        "nyquist_1p15pi": {"rejected_by_glrt_gate": 32},
                        "witness_h_period128": {"rejected_with_template": 32},
                        "witness_c_interferer_20dB": {"rejected_by_glrt_sec_peak": 32},
                        "is_host_evidence": False,
                        "passed": True,
                    },
                },
            }
            _write_receipt_bundle(root / "wb", recs, include_post_q5=False)
            out_tex = root / "out" / "main_hydrated.tex"
            report_path = root / "out" / "report.json"
            macros_path = root / "out" / "waveb_results_macros.tex"
            rep = hydrate_main_ml(
                main_tex_path=MAIN_TEX_PATH,
                waveb_dir=root / "wb",
                out_tex_path=out_tex,
                report_json_path=report_path,
                macros_out_path=macros_path,
                require_stages=("formal", "q1", "q2", "q3", "q4", "q5"),
            )
            self.assertTrue(rep["passed"])
            self.assertEqual(
                rep["qualification_notes"]["q0"],
                "diagnostic_sign_probe_only_not_full_qualification",
            )
            tex_out = out_tex.read_text(encoding="utf-8")
            self.assertIn("EM2 62/64, B0 18/64, EDGE 10/64", tex_out)
            self.assertIn("2 angles checked", tex_out)
            self.assertIn("Nyq 32/32, Wit-H 32/32, Wit-C 32/32 [host-nyq, synth-witness]", tex_out)
            for fp in (out_tex, macros_path, report_path):
                self.assertNotIn(b"\r", fp.read_bytes())
                scan_file_hygiene(root, fp.relative_to(root).as_posix())

    def test_14_q5_hol_frozen_host_eval_is_mock_host_caught(self) -> None:
        for field_name in ("hol_frozen_host_eval", "eval_1bt_pub128_full"):
            with self.subTest(field=field_name):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    recs = _make_receipts(is_mock=False)
                    recs["q5"]["is_mock"] = False
                    if field_name == "hol_frozen_host_eval":
                        recs["q5"]["hol_frozen_host_eval"] = {
                            "host_evaluated": True,
                            "is_mock_host": True,
                            "passed": True,
                        }
                    else:
                        recs["q5"]["eval_1bt_pub128_full"]["is_mock"] = False
                        recs["q5"]["eval_1bt_pub128_full"]["is_mock_host"] = True
                    _write_receipt_bundle(root / "wb", recs, include_post_q5=False)

                    with self.assertRaises(HydrationRefusalError):
                        hydrate_main_ml(
                            main_tex_path=MAIN_TEX_PATH,
                            waveb_dir=root / "wb",
                            out_tex_path=root / "refused.tex",
                            report_json_path=root / "refused.json",
                            allow_synthetic_preview=False,
                        )

                    out_prev = root / "preview.tex"
                    rep_prev = root / "preview.json"
                    rep = hydrate_main_ml(
                        main_tex_path=MAIN_TEX_PATH,
                        waveb_dir=root / "wb",
                        out_tex_path=out_prev,
                        report_json_path=rep_prev,
                        allow_synthetic_preview=True,
                    )
                    self.assertTrue(rep["synthetic_preview"])
                    self.assertIn("q5", rep["synthetic_stages"])
                    self.assertEqual(rep["watermark"], SYNTHETIC_WATERMARK)
                    self.assertIn(SYNTHETIC_WATERMARK, out_prev.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
