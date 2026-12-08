"""Pure-CPU tests for M3B.2c Path B (Honest Phase 0 Negative Closure) builder, renderer, and live ledger."""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any

import pytest

from research.stage10.common.contracts import check_hygiene
from research.stage14_open_signal import stage15_train as s15_mod
from research.stage14_open_signal.structured_eval import STAGE14B_PRIMARY_FAMILIES
from scripts.ci import verify_manifests_and_hygiene as ci_hyg

REPO_ROOT = Path(__file__).resolve().parents[3]
RESULTS_STAGE15_DIR = REPO_ROOT / "research" / "stage14_open_signal" / "results_stage15"
MAX_ARTIFACT_BYTES = 25 * 1024 * 1024


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _build_synthetic_phase0_fixture(root: Path) -> None:
    """Create a complete synthetic Path B results directory for deterministic pure-CPU tests."""
    root.mkdir(parents=True, exist_ok=True)
    doses = (250_000, 500_000, 750_000)

    # Opened panels ledger (empty)
    (root / "pilot_v2_opened_panels.json").write_text(
        json.dumps(
            {
                "schema": "stage15_m3b_opened_panels_v1",
                "status": "V2_NEGATIVE_STOPPED_FOR_PHASE1",
                "qual_opened": False,
                "qual_bridge_opened": False,
                "panels": {},
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    # Frozen baselines + parity
    def _make_frz_rows(fam: str, n_pairs: int, both_ok_pairs: int) -> list[dict[str, Any]]:
        rows: list[dict[str, Any]] = []
        for i in range(n_pairs):
            ok = i < both_ok_pairs
            for m_idx in (0, 1):
                rows.append(
                    {
                        "pair_id": f"{fam}_{i:04d}",
                        "example_id": f"{fam}_{i:04d}_m{m_idx}",
                        "family": fam,
                        "member_index": m_idx,
                        "correct": ok,
                        "parsed_ok": True,
                        "raw_output": "{}",
                    }
                )
        return rows

    (root / "m3b_frozen_baseline.json").write_text(
        json.dumps(
            {
                "schema": "stage15_m3b_frozen_baseline_v1",
                "generated_utc": "2026-12-07T23:23:36+00:00",
                "stage14b_sha256": "a" * 64,
                "curve_seed": 152100,
                "cont_angle_seed": 152400,
                "hardware": {"device_type": "cuda", "gpu_name": "NVIDIA L4", "sm": "8.9", "vram_gb": 22.08},
                "eval_batch_size": 8,
                "eval_equal_length_buckets": True,
                "eval_batch_strategy": "equal_len_scored_exact",
                "frz14b_curve": {
                    "amplitude_ordering": _make_frz_rows("amplitude_ordering", 10, 1),
                    "signed_frequency_offset": _make_frz_rows("signed_frequency_offset", 10, 0),
                    "c5_relative_phase": _make_frz_rows("c5_relative_phase", 10, 0),
                },
                "frz14b_cont_diag": _make_frz_rows("c5_relative_phase", 10, 0),
            }
        ),
        encoding="utf-8",
    )
    (root / "m3b_frozen_baseline_a100.json").write_text(
        json.dumps(
            {
                "schema": "stage15_m3b_frozen_baseline_v1",
                "generated_utc": "2026-12-07T18:27:11+00:00",
                "stage14b_sha256": "a" * 64,
                "curve_seed": 152100,
                "cont_angle_seed": 152400,
                "frz14b_curve": {
                    "amplitude_ordering": _make_frz_rows("amplitude_ordering", 10, 0),
                    "signed_frequency_offset": _make_frz_rows("signed_frequency_offset", 10, 0),
                    "c5_relative_phase": _make_frz_rows("c5_relative_phase", 10, 0),
                },
                "frz14b_cont_diag": _make_frz_rows("c5_relative_phase", 10, 0),
            }
        ),
        encoding="utf-8",
    )
    (root / "m3b_frozen_baseline_cross_device_parity.json").write_text(
        json.dumps(
            {
                "schema": "stage15_m3b_frozen_baseline_cross_device_parity_v1",
                "generated_utc": "2026-12-08T13:58:07+00:00",
                "summary": {
                    "total_rows": 80,
                    "total_pairs": 40,
                    "overall_correct_agreement_rate": 0.975,
                    "overall_parsed_agreement_rate": 1.0,
                    "overall_raw_output_exact_agreement_rate": 0.975,
                    "overall_pair_both_correct_agreement_rate": 0.975,
                },
            }
        ),
        encoding="utf-8",
    )

    # Train telemetry + wheel + launcher + dispatch + sync manifests
    layer_ids = [str(i) for i in range(32) if (i + 1) % 4 != 0]
    assert len(layer_ids) == 24

    for arm_name, gpu_name, vram, q_delta in (
        ("arm_a", "NVIDIA A100-SXM4-40GB", 39.52, 0.0),
        ("arm_b", "NVIDIA A100-SXM4-80GB", 79.28, 0.005),
    ):
        (root / f"wheel_install_modal_train_arm_{arm_name}_tok750000.json").write_text(
            json.dumps(
                {
                    "schema": "stage15_modal_wheel_info_v1",
                    "gpu_name": gpu_name,
                    "sm": "8.0",
                    "vram_gb": vram,
                }
            ),
            encoding="utf-8",
        )
        (root / f"launcher_meta_modal_train_arm_{arm_name}_tok750000.json").write_text(
            json.dumps(
                {
                    "schema": "stage15_pilot_v2_modal_launcher_meta_v1",
                    "sub_action": "train_arm",
                    "action_tag": f"train_arm_{arm_name}_tok750000",
                    "gpu_requested": "A100-40GB",
                    "gpu_provisioned": gpu_name,
                    "remote_rc": 0,
                    "launcher_rc": 0,
                    "container_check": {"clean": True},
                    "billing_before": {"compute_spend_usd": 2.5},
                    "billing_after": {"compute_spend_usd": 5.0 if arm_name == "arm_a" else 7.66},
                }
            ),
            encoding="utf-8",
        )
        (root / f"dispatch_assertion_train_arm_{arm_name}_tok750000.json").write_text(
            json.dumps(
                {
                    "schema": "stage15_modal_dispatch_assertion_v1",
                    "dispatch_eval": {"fast_stack_status": "partial_fla_only"},
                    "clean_bypass_parity": {"clean_bypass_max_abs_diff": 0.0},
                }
            ),
            encoding="utf-8",
        )
        (root / f"m3b_train_{arm_name}_tok750000.json").write_text(
            json.dumps(
                {
                    "schema": "stage15_m3b_train_arm_v1",
                    "generated_utc": "2026-12-07T20:00:00+00:00",
                    "arm": arm_name,
                    "target_tokens": 750000,
                    "stream_manifest_sha256": "b" * 64,
                    "shared_lora_init": {
                        "path": chr(67) + ":" + chr(92) + "Users" + chr(92) + "fake_user" + chr(92) + "init.pt",
                        "filename": "stage15_pilot_v2_shared_init.pt",
                        "seed": 15002,
                        "num_wrapped_modules": 200,
                        "total_lora_params": 60948480,
                        "file_sha256": "c" * 64,
                        "lora_state_sha256": "d" * 64,
                    },
                    "train_summary": {
                        "seed": 15002,
                        "train_frontend": arm_name == "arm_b",
                        "num_updates": 345,
                        "clipped_updates": 2,
                        "clipped_grad_frequency": 2.0 / 345.0,
                        "processed_student_tokens": 751940,
                        "processed_grounded_tokens": 563845,
                        "processed_anchor_tokens": 188095,
                        "processed_supervised_tokens": 102176,
                        "processed_grounded_sup_tokens": 92949,
                        "processed_anchor_sup_tokens": 9227,
                        "processed_physical_value_tokens": 12016,
                        "processed_teacher_reprocessed_tokens": 68869,
                        "processed_conversations": 3160,
                        "independent_twins": 939,
                        "complete_twin_pairs": 939,
                        "by_family": {"amplitude_ordering": 500},
                        "by_unit": {"rad": 409},
                        "train_wall_s": 3500.0,
                        "tokens_per_sec": 210.0,
                        "peak_vram_gb": 9.1,
                        "pre_frontend_state_sha256": "e" * 64,
                        "post_frontend_state_sha256": ("e" if arm_name == "arm_a" else "f") * 64,
                        "q_max_delta_by_branch": {"raw_proj": q_delta, "spec_proj": 0.0, "meta_proj": 0.0},
                        "max_q_delta": q_delta,
                        "log_beta_unchanged": True,
                        "post_train_isometry_max_error": 5e-7,
                        "history": [
                            {"update": 1, "tokens": 2092, "loss": 0.37, "grounded_ce": 0.29, "anchor_ce": 0.71, "anchor_kl": 0.22},
                            {"update": 345, "tokens": 751940, "loss": 0.10, "grounded_ce": 0.06, "anchor_ce": 0.31, "anchor_kl": 0.08},
                        ],
                        "checkpoints_saved": [
                            {
                                "dose_tokens": d,
                                "path": f"/__modal/volumes/fake/stage15_m3b_{arm_name}_s15002_tok{d}.pt",
                                "filename": f"stage15_m3b_{arm_name}_s15002_tok{d}.pt",
                                "sha256": f"{'1' if arm_name == 'arm_a' else '2'}" * 64,
                                "cursor_window_idx": 115,
                                "processed_student_tokens": d + 1000,
                            }
                            for d in doses
                        ],
                    },
                }
            ),
            encoding="utf-8",
        )

    # Curve dose JSONs + L4 eval_curve launcher metadata
    margins_by_dose: dict[str, Any] = {}
    for dose in doses:
        margins_by_dose[str(dose)] = {}
        for arm_name in ("arm_a", "arm_b"):
            amp_p = 0.05 if arm_name == "arm_a" else 0.12
            amp_m = amp_p - 0.70
            per_fam_cm = {
                "amplitude_ordering": {"p": amp_p, "s": 0.05, "b": 0.10, "margin": amp_m, "passed": False},
                "signed_frequency_offset": {"p": 0.0, "s": 0.0, "b": 0.0, "margin": -0.7, "passed": False},
                "c5_relative_phase": {"p": 0.0, "s": 0.0, "b": 0.0, "margin": -0.7, "passed": False},
            }
            cm = {"arm_type": arm_name, "worst_margin": -0.7, "passed": False, "per_family": per_fam_cm}
            margins_by_dose[str(dose)][arm_name] = cm

            fam_scores = {}
            for fam in STAGE14B_PRIMARY_FAMILIES:
                is_amp = fam == "amplitude_ordering"
                p_v = amp_p if is_amp else 0.0
                s_v = 0.05 if is_amp else 0.0
                b14_v = 0.10 if is_amp else 0.0
                bcur_v = 0.05 if (is_amp and arm_name == "arm_b") else (0.0 if arm_name == "arm_b" else None)
                fam_scores[fam] = {
                    "family": fam,
                    "num_pairs": 200,
                    "both_correct_count": int(round(p_v * 200)),
                    "both_correct_acc": p_v,
                    "swap_both_correct_count": int(round(s_v * 200)),
                    "evidence_swap_acc": s_v,
                    "frozen_14b_both_correct_count": int(round(b14_v * 200)),
                    "frozen_14b_both_correct_acc": b14_v,
                    "frozen_b_current_both_correct_count": None if bcur_v is None else int(round(bcur_v * 200)),
                    "frozen_b_current_both_correct_acc": bcur_v,
                    "baseline_both_correct_count": int(round(b14_v * 200)),
                    "baseline_both_correct_acc": b14_v,
                    "swap_lead_count": 0,
                    "swap_lead": p_v - s_v,
                    "baseline_lead_count": 0,
                    "baseline_lead": p_v - b14_v,
                    "swap_donor_correct_both_acc": 0.10 if is_amp else 0.0,
                    "swap_donor_correct_marginal_acc": 0.45 if is_amp else 0.0,
                    "donor_prediction_reproduction_rate": 0.95,
                }

            dn_stages: dict[str, Any] = {}
            for st_name in ("all", "signal", "gap", "post_prompt", "answer_prefix", "answer_suffix"):
                dn_stages[st_name] = {
                    "stage": st_name,
                    "num_deltanet_layers_observed": 24,
                    "all_real_qwen_params": True,
                    "mean_cum_log_decay": -1.5,
                    "min_cum_log_decay": -4.0,
                    "max_cum_log_decay": -0.2,
                    "mean_step_log_decay": -0.21,
                    "mean_retention_exp_cum_g": 0.35,
                    "mean_beta": 0.41,
                    "per_layer": {lid: {"uses_real_qwen_params": True} for lid in layer_ids},
                }

            gap_probe = {}
            for g_len in ("0", "32", "96"):
                g_stages = {k: v for k, v in dn_stages.items() if (g_len != "0" or k != "gap")}
                cells_gp = {}
                for cname in (
                    "native_write_native_read",
                    "native_write_adapted_read",
                    "adapted_write_native_read",
                    "adapted_write_adapted_read",
                ):
                    cells_gp[cname] = {
                        "mean_ll_margin": 0.01 if g_len == "0" else 0.002,
                        "margin_delta_vs_gap0": 0.0 if g_len == "0" else -0.008,
                        "mean_first_diff_margin": 0.007,
                        "both_margin_pos_rate": 0.15,
                        "by_family": {f: {"pairs": 40, "mean_ll_margin": 0.005, "both_margin_pos_rate": 0.15} for f in STAGE14B_PRIMARY_FAMILIES},
                        "by_evidence_bucket": {"early_plus_late": {"pairs": 40, "mean_ll_margin": 0.005, "both_margin_pos_rate": 0.15}},
                    }
                gap_probe[g_len] = {
                    "gap_tokens": int(g_len),
                    "cells": cells_gp,
                    "deltanet": {"stages": g_stages, "all": g_stages["all"]},
                }

            (root / f"m3b_curve_{arm_name}_tok{dose}.json").write_text(
                json.dumps(
                    {
                        "schema": "stage15_m3b_curve_dose_v1",
                        "generated_utc": "2026-12-08T10:00:00+00:00",
                        "arm": arm_name,
                        "dose_tokens": dose,
                        "hardware": {"device_type": "cuda", "gpu_name": "NVIDIA L4", "sm": "8.9", "vram_gb": 22.08},
                        "eval_batch_size": 8,
                        "eval_equal_length_buckets": True,
                        "eval_batch_strategy": "equal_len_scored_exact",
                        "ebq_batch_size": 1,
                        "checkpoint_filename": f"stage15_m3b_{arm_name}_s15002_tok{dose}.pt",
                        "checkpoint_sha256": f"{'1' if arm_name == 'arm_a' else '2'}" * 64,
                        "reload_reverification": {
                            "passed": True,
                            "failed_checks": [],
                            "clean_bypass_max_abs_diff": 0.0,
                            "isometry_max_error": 6.5e-7,
                            "bf16_nrmse_lt_2pct_frac": 1.0,
                            "silence_max_abs": 0.0,
                            "weak_30dbc_recovery": 1.0,
                            "ebq_fork_release_gate": {"passed": True, "total_distinct_pointers": 192},
                            "c5_collision_admission": {"passed": True, "num_pairs": 200, "power_only_equal_count": 200},
                        },
                        "family_scores": fam_scores,
                        "curve_margin": cm,
                        "ebq_and_gap_probe": {
                            "num_pairs": 120,
                            "pairs_per_family": 40,
                            "disjoint_pointer_check_passed": True,
                            "wall_s": 1200.0,
                            "cell_both_acc": {
                                "native_write_native_read": 0.0,
                                "native_write_adapted_read": 0.05,
                                "adapted_write_native_read": 0.0,
                                "adapted_write_adapted_read": 0.06666666666666667 if arm_name == "arm_b" else 0.0,
                            },
                            "cell_marginal_acc": {
                                "native_write_native_read": 0.0,
                                "native_write_adapted_read": 0.19,
                                "adapted_write_native_read": 0.0,
                                "adapted_write_adapted_read": 0.17,
                            },
                            "write_gain_given_nat_read": 0.0,
                            "write_gain_given_adp_read": 0.01,
                            "read_gain_given_nat_write": 0.05,
                            "read_gain_given_adp_write": 0.06,
                            "total_gain": 0.06,
                            "by_family": {f: {"pairs": 40, "adapted_write_adapted_read": 0.0} for f in STAGE14B_PRIMARY_FAMILIES},
                            "gap_probe": gap_probe,
                        },
                        "continuous_angle_diag": {
                            "arm": arm_name,
                            "split": "cont_angle_diag",
                            "num_pairs": 200,
                            "scores": {
                                "family": "c5_relative_phase",
                                "num_pairs": 200,
                                "both_correct_acc": 0.0,
                                "evidence_swap_acc": 0.0,
                                "donor_prediction_reproduction_rate": 0.99,
                                "pair_ids": ["p0", "p1"],
                            },
                            "c5_collision_separation": {"passed": True, "num_pairs": 200, "power_only_equal_count": 200, "full_diff_count": 200},
                        },
                    }
                ),
                encoding="utf-8",
            )

            tag = f"eval_curve_{arm_name}_d{dose}"
            (root / f"launcher_meta_modal_{tag}.json").write_text(
                json.dumps(
                    {
                        "schema": "stage15_pilot_v2_modal_launcher_meta_v1",
                        "sub_action": "eval_curve",
                        "action_tag": tag,
                        "gpu_requested": "L4",
                        "gpu_provisioned": "NVIDIA L4",
                        "remote_rc": 0,
                        "launcher_rc": 0,
                        "container_check": {"clean": True},
                        "billing_before": {"compute_spend_usd": 10.0},
                        "billing_after": {"compute_spend_usd": 18.710574, "metered_cost_usd": 19.725181, "billed_cost_usd": 0.0},
                    }
                ),
                encoding="utf-8",
            )

    (root / "_ckpt_sync_manifest_eval_curve_arm_b_d750000.json").write_text(
        json.dumps(
            {
                "schema": "stage15_modal_ckpt_sync_manifest_v1",
                "checkpoints": [
                    {"filename": "stage15_m3b_arm_b_s15002_tok750000.pt", "size_bytes": 751754099, "sha256": "2" * 64}
                ],
            }
        ),
        encoding="utf-8",
    )
    (root / "modal_sync_assets_report.json").write_text(
        json.dumps(
            {
                "assets_manifest": {
                    "assets": [
                        {"remote_rel": "inputs/stage14b_full_final.pt", "size_bytes": 6582565, "sha256": "a" * 64}
                    ]
                }
            }
        ),
        encoding="utf-8",
    )

    # Curve selection JSON
    (root / "pilot_v2_curve_selection.json").write_text(
        json.dumps(
            {
                "schema": "stage15_m3b_curve_selection_v1",
                "generated_utc": "2026-12-08T13:58:07+00:00",
                "status": "CURVE_FAILED_BOTH",
                "curve_selection": {"found_pass": False, "selected_arm": None, "selected_dose_tokens": None, "worst_margin": None},
                "auto_extend_500k_to_750k": {
                    "should_extend_to_1_5m": False,
                    "arms": {
                        "arm_a": {"worst_margin_500k": -0.7, "worst_margin_750k": -0.7, "delta_margin_500k_to_750k": 0.0, "bootstrap_lcb90": 0.0, "bootstrap_ci90": [0.0, 0.0], "n_boot": 20000, "alpha": 0.1, "qualifies_for_extension": False},
                        "arm_b": {"worst_margin_500k": -0.7, "worst_margin_750k": -0.7, "delta_margin_500k_to_750k": 0.0, "bootstrap_lcb90": 0.0, "bootstrap_ci90": [0.0, 0.0], "n_boot": 20000, "alpha": 0.1, "qualifies_for_extension": False},
                    },
                },
                "curve_margins_by_dose": margins_by_dose,
                "failure_diagnosis": {
                    "diagnosis": "zero_gap_failure",
                    "best_arm": "arm_a",
                    "best_dose_tokens": 250000,
                    "best_worst_margin": -0.7,
                    "probe_evidence": [
                        {
                            "arm": "arm_a",
                            "dose_tokens": 750000,
                            "gap0_mean_ll_margin": 0.01,
                            "gap0_both_margin_pos_rate": 0.15,
                            "gap0_ebq_both_acc": 0.0,
                            "gap32_margin_delta_vs_gap0": -0.008,
                            "gap96_margin_delta_vs_gap0": -0.008,
                            "gap96_both_margin_pos_rate": 0.15,
                            "useful_zero_gap": False,
                            "decayed_with_delay": False,
                            "indicated_diagnostic": "zero_gap_failure",
                        },
                        {
                            "arm": "arm_b",
                            "dose_tokens": 750000,
                            "gap0_mean_ll_margin": 0.01,
                            "gap0_both_margin_pos_rate": 0.15,
                            "gap0_ebq_both_acc": 0.06666666666666667,
                            "gap32_margin_delta_vs_gap0": -0.008,
                            "gap96_margin_delta_vs_gap0": -0.008,
                            "gap96_both_margin_pos_rate": 0.15,
                            "useful_zero_gap": False,
                            "decayed_with_delay": False,
                            "indicated_diagnostic": "zero_gap_failure",
                        },
                    ],
                },
                "hardware_provenance": {"eval_curve_gpus": ["NVIDIA L4"]},
            }
        ),
        encoding="utf-8",
    )


def test_phase0_closure_builder_and_markdown_deterministic_on_synthetic_fixture(tmp_path: Path) -> None:
    fx_dir = tmp_path / "results_stage15"
    _build_synthetic_phase0_fixture(fx_dir)

    before_hashes = {p.name: _sha256_bytes(p.read_bytes()) for p in sorted(fx_dir.iterdir()) if p.is_file()}

    out_json_1 = tmp_path / "out1" / "m3b_phase0_negative_closure_ledger.json"
    out_md_1 = tmp_path / "out1" / "M3B_PHASE0_NEGATIVE_CLOSURE.md"
    out_json_2 = tmp_path / "out2" / "m3b_phase0_negative_closure_ledger.json"
    out_md_2 = tmp_path / "out2" / "M3B_PHASE0_NEGATIVE_CLOSURE.md"

    fixed_ts = "2026-12-08T16:40:00+00:00"
    l1 = s15_mod.build_m3b_phase0_negative_closure_ledger(
        output_dir=fx_dir,
        generated_utc=fixed_ts,
        output_json=out_json_1,
        output_md=out_md_1,
    )
    l2 = s15_mod.build_m3b_phase0_negative_closure_ledger(
        output_dir=fx_dir,
        generated_utc=fixed_ts,
        output_json=out_json_2,
        output_md=out_md_2,
    )

    # Non-mutation of all input files
    after_hashes = {p.name: _sha256_bytes(p.read_bytes()) for p in sorted(fx_dir.iterdir()) if p.is_file()}
    assert before_hashes == after_hashes

    # Determinism & exact byte parity
    assert out_json_1.read_bytes() == out_json_2.read_bytes()
    assert out_md_1.read_bytes() == out_md_2.read_bytes()
    assert l1 == l2
    assert l1["schema"] == "stage15_m3b_phase0_negative_closure_v1"
    assert l1["status"] == "V2_NEGATIVE_STOPPED_FOR_PHASE1"
    assert l1["curve_selection_status"] == "CURVE_FAILED_BOTH"
    assert l1["should_extend_to_1_5m"] is False
    assert l1["failure_diagnosis_label"] == "zero_gap_failure"
    assert l1["protocol_attestations"]["qual_opened"] is False
    assert l1["protocol_attestations"]["qual_bridge_opened"] is False
    assert l1["protocol_attestations"]["opened_panels"] == {}
    assert l1["protocol_attestations"]["ad_hoc_v2_gpu_diagnostics_launched"] is False
    assert l1["protocol_attestations"]["in_proj_ab_lora_launched"] is False
    assert l1["protocol_attestations"]["givens_mixed_launched"] is False

    # Hygiene clean even though synthetic shared_lora_init contained a Windows path
    json_txt = out_json_1.read_text(encoding="utf-8")
    assert check_hygiene([out_json_1, out_md_1])["hygiene_hits"] == 0
    assert "fake_user" not in json_txt
    assert (chr(67) + ":" + chr(92)) not in json_txt and (chr(67) + ":/") not in json_txt

    # Compact cont_diag dropped list fields
    assert "pair_ids" not in l1["curve_and_donor_by_dose"]["750000"]["arm_b"]["continuous_angle_diag"]["scores"]

    # CLI --mode phase0_closure works cleanly
    cli_json = tmp_path / "cli_ledger.json"
    cli_md = tmp_path / "cli_report.md"
    rc = s15_mod.main(
        [
            "--mode",
            "phase0_closure",
            "--output-dir",
            str(fx_dir),
            "--output-json",
            str(cli_json),
            "--output-md",
            str(cli_md),
        ]
    )
    assert rc == 0
    assert cli_json.is_file() and cli_md.is_file()
    assert check_hygiene([cli_json, cli_md])["hygiene_hits"] == 0


def test_phase0_closure_guardrails_reject_qual_or_diag_or_extend(tmp_path: Path) -> None:
    fx_qual = tmp_path / "fx_qual"
    _build_synthetic_phase0_fixture(fx_qual)
    (fx_qual / "pilot_v2_qual_report.json").write_text("{}", encoding="utf-8")
    with pytest.raises(RuntimeError, match="qual/bridge"):
        s15_mod.build_m3b_phase0_negative_closure_ledger(output_dir=fx_qual)

    fx_diag = tmp_path / "fx_diag"
    _build_synthetic_phase0_fixture(fx_diag)
    (fx_diag / "pilot_v2_diagnostic_zero_gap_failure.json").write_text("{}", encoding="utf-8")
    with pytest.raises(RuntimeError, match="diagnostic"):
        s15_mod.build_m3b_phase0_negative_closure_ledger(output_dir=fx_diag)

    fx_opened = tmp_path / "fx_opened"
    _build_synthetic_phase0_fixture(fx_opened)
    (fx_opened / "pilot_v2_opened_panels.json").write_text(
        json.dumps({"schema": "stage15_m3b_opened_panels_v1", "panels": {"qual": {"passed": False}}}),
        encoding="utf-8",
    )
    with pytest.raises(RuntimeError, match="opened panels"):
        s15_mod.build_m3b_phase0_negative_closure_ledger(output_dir=fx_opened)


def test_live_results_stage15_phase0_negative_closure_consistency() -> None:
    sel_p = RESULTS_STAGE15_DIR / "pilot_v2_curve_selection.json"
    if not sel_p.is_file():
        pytest.skip("Live results_stage15/pilot_v2_curve_selection.json not present")

    ledger_p = RESULTS_STAGE15_DIR / "m3b_phase0_negative_closure_ledger.json"
    md_p = RESULTS_STAGE15_DIR / "M3B_PHASE0_NEGATIVE_CLOSURE.md"
    opened_p = RESULTS_STAGE15_DIR / "pilot_v2_opened_panels.json"
    assert ledger_p.is_file(), f"Missing {ledger_p}"
    assert md_p.is_file(), f"Missing {md_p}"
    assert opened_p.is_file(), f"Missing {opened_p}"

    # Size & hygiene checks on new artifacts
    for art_p in (ledger_p, md_p, opened_p):
        assert art_p.stat().st_size < MAX_ARTIFACT_BYTES
        hyg = check_hygiene([art_p], repo_root=REPO_ROOT)
        assert hyg["hygiene_hits"] == 0, f"Hygiene hits in {art_p.name}: {hyg}"
        ci_hyg.scan_file_hygiene(REPO_ROOT, art_p.relative_to(REPO_ROOT).as_posix())

    # Zero qual / qual_bridge / pilot_v2_diagnostic_* files in results_stage15/
    bad_files = [
        p.name
        for p in RESULTS_STAGE15_DIR.iterdir()
        if p.is_file()
        and (
            "qual" in p.name.lower()
            or "bridge" in p.name.lower()
            or p.name.startswith("pilot_v2_diagnostic_")
        )
    ]
    assert bad_files == [], f"Unexpected qual/bridge/diagnostic artifacts: {bad_files}"

    opened = json.loads(opened_p.read_text(encoding="utf-8"))
    assert opened == {
        "schema": "stage15_m3b_opened_panels_v1",
        "status": "V2_NEGATIVE_STOPPED_FOR_PHASE1",
        "qual_opened": False,
        "qual_bridge_opened": False,
        "panels": {},
    }

    ledger = json.loads(ledger_p.read_text(encoding="utf-8"))
    sel = json.loads(sel_p.read_text(encoding="utf-8"))

    # Top-level verdict & protocol attestations
    assert ledger["schema"] == "stage15_m3b_phase0_negative_closure_v1"
    assert ledger["milestone"] == "M3B.2c"
    assert ledger["path"] == "Path_B"
    assert ledger["status"] == "V2_NEGATIVE_STOPPED_FOR_PHASE1"
    assert ledger["curve_selection_status"] == sel["status"] == "CURVE_FAILED_BOTH"
    assert ledger["should_extend_to_1_5m"] is False
    assert ledger["failure_diagnosis_label"] == "zero_gap_failure"

    att = ledger["protocol_attestations"]
    assert att["qual_opened"] is False
    assert att["qual_bridge_opened"] is False
    assert att["opened_panels"] == {}
    assert att["ad_hoc_v2_gpu_diagnostics_launched"] is False
    assert att["in_proj_ab_lora_launched"] is False
    assert att["givens_mixed_launched"] is False
    assert att["selected_arm"] is None
    assert att["selected_dose_tokens"] is None

    # Exact parity against pilot_v2_curve_selection.json (< 1e-12)
    assert ledger["auto_extend_500k_to_750k"] == sel["auto_extend_500k_to_750k"]
    assert ledger["failure_diagnosis_and_probe_evidence"]["curve_selection_750k"] == sel["failure_diagnosis"]
    assert len(ledger["failure_diagnosis_and_probe_evidence"]["probe_evidence_all_doses"]) == 6

    # Exact parity (< 1e-12) against all 6 live m3b_curve_arm_*.json files + 24/24 DeltaNet + reload checks
    for dose in (250_000, 500_000, 750_000):
        d_str = str(dose)
        for arm_name in ("arm_a", "arm_b"):
            raw = json.loads((RESULTS_STAGE15_DIR / f"m3b_curve_{arm_name}_tok{dose}.json").read_text(encoding="utf-8"))
            cd_l = ledger["curve_and_donor_by_dose"][d_str][arm_name]
            assert math.isclose(cd_l["worst_margin"], raw["curve_margin"]["worst_margin"], abs_tol=1e-12)
            assert cd_l["passed"] == raw["curve_margin"]["passed"] is False
            for fam in STAGE14B_PRIMARY_FAMILIES:
                pf_l = cd_l["per_family"][fam]
                pf_cm = raw["curve_margin"]["per_family"][fam]
                pf_fs = raw["family_scores"][fam]
                sel_pf = sel["curve_margins_by_dose"][d_str][arm_name]["per_family"][fam]
                for k_m in ("p", "s", "b", "margin"):
                    assert math.isclose(pf_l[k_m], pf_cm[k_m], abs_tol=1e-12)
                    assert math.isclose(pf_l[k_m], sel_pf[k_m], abs_tol=1e-12)
                for k_d in (
                    "swap_donor_correct_both_acc",
                    "swap_donor_correct_marginal_acc",
                    "donor_prediction_reproduction_rate",
                ):
                    assert math.isclose(pf_l[k_d], pf_fs[k_d], abs_tol=1e-12)
            assert cd_l["continuous_angle_diag"]["c5_collision_separation"] == raw["continuous_angle_diag"]["c5_collision_separation"]

            # EBQ 4-cell, 0/32/96 gap probe, and 24/24 DeltaNet layers
            ebq_l = ledger["ebq_4cell_and_0_32_96_trajectories"][d_str][arm_name]
            ebq_raw = raw["ebq_and_gap_probe"]
            assert ebq_l["disjoint_pointer_check_passed"] is True
            for ck, cv in ebq_raw["cell_both_acc"].items():
                assert math.isclose(ebq_l["cell_both_acc"][ck], cv, abs_tol=1e-12)
            for ck, cv in ebq_raw["cell_marginal_acc"].items():
                assert math.isclose(ebq_l["cell_marginal_acc"][ck], cv, abs_tol=1e-12)
            for g_str in ("0", "32", "96"):
                gp_l = ebq_l["gap_probe"][g_str]
                gp_raw = ebq_raw["gap_probe"][g_str]
                for ck in gp_raw["cells"]:
                    for mk in ("mean_ll_margin", "margin_delta_vs_gap0", "mean_first_diff_margin", "both_margin_pos_rate"):
                        assert math.isclose(gp_l["cells"][ck][mk], gp_raw["cells"][ck][mk], abs_tol=1e-12)
                expected_stages = ["all", "signal", "post_prompt", "answer_prefix", "answer_suffix"] + (["gap"] if g_str != "0" else [])
                for st_name in expected_stages:
                    st_l = gp_l["deltanet"]["stages"][st_name]
                    assert st_l["num_deltanet_layers_observed"] == 24
                    assert len(st_l["observed_layer_indices"]) == 24
                    assert st_l["all_real_qwen_params"] is True

            # Reload reverification
            rv_l = ledger["reload_reverification_by_dose"][d_str][arm_name]
            assert rv_l == raw["reload_reverification"]
            assert rv_l["passed"] is True
            assert rv_l["clean_bypass_max_abs_diff"] == 0.0
            assert rv_l["isometry_max_error"] < 1e-4

    # CPU physical reference attestation
    pref = ledger["cpu_physical_reference_check_on_curve_panel"]
    assert pref["not_a_run_m3b_diagnostic_gpu_run"] is True
    assert pref["gpu_spend_usd"] == 0.0
    assert pref["phase1_512pair_p0_p1_table_status"] == "PENDING_PHASE1"

    # Modal billing & container closure
    hw_res = ledger["hardware_and_resource_closure"]
    assert hw_res["all_containers_clean"] is True
    bill = hw_res["modal_billing_final_snapshot"]
    assert bill["compute_spend_usd"] < 27.50
    assert bill["billed_cost_usd"] == 0.0
    assert bill["within_cap"] is True
