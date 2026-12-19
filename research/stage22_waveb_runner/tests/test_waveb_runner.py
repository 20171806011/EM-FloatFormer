"""Offline CPU unit & E2E tests for `research.stage22_waveb_runner`.

Covers:
1. Gate Ticket V2 strict verification (rejects legacy v1, null thresholds, NaN/Inf,
   duplicate JSON keys, tampered HMAC signature, bad CFO half-width >= pi/256,
   disqualified `space_alpha_bijective_63`, wrong `blind64_status`).
2. All 8 Dot2API #58 poison pills verifying `launch_authorized is False` AND
   `downstream_launch_ticket is None` (not just status strings), plus baseline PASS.
3. Wave-B L4 orchestrator `Q0-Q7` dry-run, CU budget estimation & ceiling enforcement,
   refusal to launch ANY GPU step on bad ticket or failed poison pill, `_kernel_probe`
   auto-recovery on WebSocket disconnects & exhaustion, `ColabCliTransport` mocked
   `colab stop` execution, and unconditional `finally:` cleanup on errors/interrupts.
4. `blind64` hard air-gap inside `Q0-Q7`, plus explicit expiring one-shot anti-replay
   `E1_SIGNED_UNSEAL_TOKEN` verification (never opens `blind64` data).
5. Six-Package Checkpoint E1 Bundler offline dry-run: synthetic complete bundle PASS,
   plus failing to `HOLD_E1 / HOLD_BLIND` on every missing package, missing single file,
   null/NaN field, D0R weight leakage, codec mismatch, `T12=0`, disqualified `alpha63`,
   CFO alias gap, `1C`-substitution, Lean CI URL defect, and missing sign-off role.
6. Package hygiene (pure LF, UTF-8 no BOM, zero host paths/usernames/emails, finite
   JSON, zero `__pycache__`, POSIX-sorted `SHA256SUMS`).
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from typing import Any

import torch

from .. import (
    BLIND64_HOLD_STATUS,
    E1_HOLD_VERDICT,
    E1_PACKAGE_NAMES,
    E1_READY_VERDICT,
    E1_UNSEAL_TOKEN_SCHEMA,
    E1_UNSEAL_TOKEN_SCOPE,
    GATE_TICKET_V2_SCHEMA,
    GATE_TICKET_V2_SCOPE,
    POISON_PILL_IDS,
    WAVEB_PHASE_ORDER,
)
from ..e1_six_package_bundler import (
    PACKAGE_REQUIRED_FILES,
    audit_and_bundle_e1,
    main as bundler_main,
)
from ..waveb_l4_orchestrator import (
    Blind64AccessDeniedError,
    CUBudgetExceededError,
    CleanupError,
    ColabCliTransport,
    KernelRecoveryError,
    WaveBGateError,
    WaveBL4Orchestrator,
    authorize_blind64_unseal,
    main as orch_main,
    run_poison_pill_suite,
    sha256_file,
    sign_envelope,
    verify_r2_gate_ticket_v2,
    write_json_lf_atomic,
)

PKG_ROOT = Path(__file__).resolve().parents[1]
LEGACY_V1_TICKET = PKG_ROOT.parent / "stage22_r2" / "R2_GATE_TICKET.json"
TEST_HMAC_SECRET = b"offline-unit-test-hmac-key-not-for-prod"
TEST_KEY_ID = "test-arbiter-key-1"

SHA_S1 = "1" * 64
SHA_D0R = "2" * 64
SHA_S2_FROZEN = "3" * 64
SHA_BASE_W = "4" * 64
SHA_TABLE_CANON = "5" * 64
SHA_PROMPT_REND = "6" * 64
SHA_AUDIT_ISO = "7" * 64
SHA_REPLAY = "8" * 64


def _make_ticket_v2_body(*, primary_codec: str = "arrow_colon_209", max_total_cu: float = 22.3) -> dict[str, Any]:
    return {
        "schema": GATE_TICKET_V2_SCHEMA,
        "spec_id": "EMFF-S22-R2-CONTRACT-v2",
        "primary_codec": primary_codec,
        "blind64_status": BLIND64_HOLD_STATUS,
        "execution_authorization": {
            "wave_b_gpu_authorized": True,
            "scope": GATE_TICKET_V2_SCOPE,
            "blind64_authorized": False,
            "max_total_cu": max_total_cu,
        },
        "a_s1_gate": {
            "mode": "PASS_SIGNAL_GROUNDED_INTERSECTION",
            "format_init_only_emits_ticket": False,
            "drop_min": 0.30,
            "gold_logit_delta_min": 1.0,
            "same_pred_max_exclusive": 0.50,
            "phase_hits_min": 5,
            "phase_total": 8,
            "strict_hits_min": 10,
            "strict_total": 40,
            "tail16_single_ans_max": 0.45,
        },
        "a_d0r_gate": {
            "root_gate_metric": "comp_strict_roots",
            "free_10id_diagnostic_only": True,
            "d0r_weights_migrated_to_s2": False,
            "pooled_min": 44,
            "pooled_total": 48,
            "min_seed": 13,
            "seed_total": 16,
            "b_given_gold_a_min": 15,
            "abs_flip_minus_clean_max": 0.25,
        },
        "a_s2_policy": {
            "resume_from": "matching_codec_a_s1_only",
            "never_from_a_d0r": True,
            "alpha63_allowed_for_1bt": False,
            "b2_comp_op_balance_requires_t12": True,
            "dev_gate64_pass_rule": {
                "defined_in_repo_constants": True,
                "exported_thresholds": {
                    "b2_comp_strict_min": 60,
                    "b2_comp_total": 64,
                    "cf64_min": 58,
                    "cf64_total": 64,
                    "nd64_min": 58,
                    "nd64_total": 64,
                    "t12_min": 14,
                    "t12_total": 16,
                    "ctrl_max": 0,
                    "ctrl_total": 64,
                },
            },
        },
        "strong_host_1bt_policy": {
            "base_split": "stage22_1bt_pub128",
            "ctrl_n": 128,
            "min_effect_delta_root": 0.20,
            "clean_noninf_margin_pub128": 0.05,
            "clean_noninf_margin_blind64": 0.08,
            "alpha_one_sided": 0.025,
            "cfo_safe_half_width_rad": 0.011,
            "raw_g0_defect_readout": True,
            "glrt_calibration_required": True,
            "canonical_table_sha256_separate_from_prompt_sha256": True,
            "disqualified_codecs": ["space_alpha_bijective_63"],
        },
        "track_1c_policy": {
            "confirm32_status": "SPENT",
            "deferred_after_1bt": True,
            "future_confirm_split": "stage22_r2_atomic_confirm128",
        },
        "poison_pill_policy": {
            "required_poison_pill_ids": list(POISON_PILL_IDS),
            "assert_no_downstream_ticket": True,
        },
    }


def _write_signed_ticket_v2(path: Path, **kwargs: Any) -> str:
    env = sign_envelope(
        _make_ticket_v2_body(**kwargs),
        secret=TEST_HMAC_SECRET,
        key_id=TEST_KEY_ID,
        scope=GATE_TICKET_V2_SCOPE,
    )
    return write_json_lf_atomic(path, env)


def _populate_synthetic_e1_source(root: Path, *, codec: str = "arrow_colon_209") -> str:
    """Create a complete synthetic 6-package Checkpoint E1 directory tree."""
    # Package 1
    p1 = root / "pkg_1_gate_ticket_and_poison_pills"
    ticket_sha = _write_signed_ticket_v2(p1 / "R2_GATE_TICKET_V2.json", primary_codec=codec)
    pp_rec = run_poison_pill_suite(ticket_sha256=ticket_sha)
    write_json_lf_atomic(p1 / "poison_pill_receipt.json", pp_rec)
    write_json_lf_atomic(
        p1 / "legacy_v1_rejection_receipt.json",
        {
            "legacy_schema": "stage22_r2_gate_ticket_v1",
            "rejected": True,
            "launch_authorized": False,
            "downstream_ticket_issued": False,
            "reason": "legacy v1 contains null dev_gate64 thresholds",
        },
    )

    # Package 2
    p2 = root / "pkg_2_role_and_data_split_ledger"
    write_json_lf_atomic(
        p2 / "split_registry_e1.json",
        {
            "splits": {
                "train": {"role": "fit", "parent_root_ids": ["tr_0", "tr_1"]},
                "dev": {"role": "dev", "parent_root_ids": ["dv_0", "dv_1"]},
                "stage22_1bt_pub128": {"role": "public_1bt", "parent_root_ids": ["pb_0", "pb_1"]},
                "stage22_r2_atomic_confirm128": {"role": "confirm_1c", "parent_root_ids": ["c128_0"]},
                "stage22_blind64": {"role": "blind_v1", "parent_root_ids": ["b1_0"]},
                "stage22_blind128_v2": {"role": "blind_v2", "parent_root_ids": ["b2_0"]},
                "stage22_atomic_confirm32": {"role": "spent", "parent_root_ids": ["c32_0"]},
                "eng_8_reg": {"role": "regression_only", "parent_root_ids": ["e8_0"]},
            },
            "pairwise_parent_root_overlap_count": 0,
            "confirm32_status": "SPENT",
            "eng8_role": "REGRESSION_ONLY",
            "v1_blind64_status": "SEALED_UNTOUCHED",
            "v2_blind_disjoint_from_v1": True,
            "blind64_read_by_v2_selection": False,
        },
    )
    write_json_lf_atomic(
        p2 / "role_schema_and_missing_root_policy.json",
        {
            "roles": {
                "root": {"immutable": True, "description": "canonical root identity"},
                "truth": {"immutable": True, "description": "oracle label ground truth"},
                "table": {"immutable": True, "description": "pre-render sealed physical table"},
                "prediction": {"immutable": False, "description": "model output stream"},
            },
            "missing_root_scoring_policy": "SCORE_ZERO_KEEP_IN_DENOMINATOR",
            "timeout_scoring_policy": "SCORE_ZERO_KEEP_IN_DENOMINATOR",
            "over_read_policy": "SCORE_ZERO_KEEP_IN_DENOMINATOR",
            "silent_root_drop_allowed": False,
        },
    )
    write_json_lf_atomic(
        p2 / "root_isolation_audit.json",
        {
            "all_pairs_disjoint": True,
            "overlap_violations": [],
            "checked_pairs": 28,
            "audit_sha256": SHA_AUDIT_ISO,
        },
    )

    # Package 3
    p3 = root / "pkg_3_track_1a_run_tickets_and_isolation"
    write_json_lf_atomic(
        p3 / "a_s1_ticket.json",
        {
            "status": "PASS_SIGNAL_GROUNDED",
            "codec_name": codec,
            "drop": 0.45,
            "gold_logit_delta": 2.1,
            "same_pred_despite_shuffle_rate": 0.20,
            "phase_hits": 7,
            "phase_total": 8,
            "strict_hits": 25,
            "strict_total": 40,
            "tail16_single_ans": 0.30,
            "bypass_max_abs_diff": 0.0,
            "cache_intact": True,
            "power_68_strict": 0,
            "null_68_strict": 0,
            "checkpoint_lora_sha256": SHA_S1,
        },
    )
    write_json_lf_atomic(
        p3 / "a_d0r_ticket.json",
        {
            "root_gate_metric": "comp_strict_roots",
            "d0r_weights_migrated_to_s2": False,
            "d0r_checkpoint_sha256": SHA_D0R,
            "seeds": [
                {
                    "seed": 22100 + i,
                    "strict_roots": 15,
                    "n_roots": 16,
                    "b_given_gold_a_t1": 16,
                    "b_given_gold_a_t2": 15,
                    "b_given_gold_a_t12": 15,
                    "t1_t2_t12_joint_root_score": 14,
                    "abs_flip_minus_clean_ce": 0.08,
                    "free_suffix_cf_checked": True,
                    "legal_wrong_a_recomputed_ok": True,
                }
                for i in range(3)
            ],
            "controls": {
                "power_68_strict": 0,
                "null_68_strict": 0,
                "twin_cache_identical": True,
            },
        },
    )
    write_json_lf_atomic(
        p3 / "a_s2_ticket.json",
        {
            "codec_name": codec,
            "resumed_from_stage": "a_s1",
            "resumed_from_a_d0r": False,
            "d0r_weights_migrated": False,
            "source_a_s1_lora_sha256": SHA_S1,
            "b2_comp_strict_roots": 62,
            "b2_comp_n_roots": 64,
            "cf64_strict_roots": 60,
            "cf64_n_roots": 64,
            "nd64_strict_roots": 60,
            "nd64_n_roots": 64,
            "t12_strict_roots": 15,
            "t12_n_roots": 16,
            "b2_comp_op_counts": {"T1": 128, "T2": 128, "T12": 128},
            "ctrl_power_68_strict": 0,
            "ctrl_null_68_strict": 0,
            "ctrl_n": 64,
            "wsd_selector_split_disjoint_from_confirm": True,
            "per_seed_strict_and_cf_records": [{"seed": 22100, "b2_comp": 62, "cf64": 60}],
            "unique_frozen_checkpoint_sha256": SHA_S2_FROZEN,
        },
    )
    write_json_lf_atomic(
        p3 / "parity_and_cache_equiv_receipt.json",
        {
            "bypass_max_abs_diff": 0.0,
            "batch_vs_serial_grad_cos": 0.99995,
            "grad_norm_ratio_within_tol": True,
            "per_layer_parity_ok": True,
            "zero_grad_rules_match": True,
            "target_mask_identical": True,
            "optimizer_single_step_within_tol": True,
            "right_padding_serial_equiv_ok": True,
            "cache_serial_equiv_ok": True,
            "backend_tuple_locked": True,
            "backend_tuple": {"gpu": "L4", "torch": "2.14.1+cu130", "batch": 4},
            "base_frozen_weights_sha256_start": SHA_BASE_W,
            "base_frozen_weights_sha256_end": SHA_BASE_W,
        },
    )

    # Package 4
    p4 = root / "pkg_4_track_1bt_pub128_glrt_hol"
    write_json_lf_atomic(
        p4 / "pub128_eval_receipt.json",
        {
            "base_split": "stage22_1bt_pub128",
            "n_roots": 128,
            "frozen_host_checkpoint_sha256": SHA_S2_FROZEN,
            "host_trainable_params_after_freeze": 0,
            "host_frozen_weights_unchanged": True,
            "codec_name": codec,
            "pre_render_seal_separated_from_rendered_sha256": True,
            "sample_canonical_table_sha256": SHA_TABLE_CANON,
            "sample_rendered_prompt_sha256": SHA_PROMPT_REND,
            "co_primary_and_diagnostic_arms": {
                "RuleHost": 1.0,
                "T_ORACLE": 0.98,
                "T_EM2": 0.95,
                "T_EDGE": 0.95,
                "T_SINGER": 0.95,
                "T_RAW_F": 0.94,
                "T_B0_PHYS": 0.33,
                "T_B0_PHYS_CAL": 0.34,
            },
            "primary_degraded_contrast": {
                "cell": "g4_snr5",
                "estimate": 0.62,
                "one_sided_95_lb": 0.54,
                "delta_min_threshold": 0.20,
            },
            "clean_noninferiority": {
                "cell": "g0_snr10",
                "estimate": 0.0,
                "one_sided_95_lb": -0.02,
                "margin": 0.05,
            },
            "root_pairing_verified": True,
            "n_four_distinct_q_eq_1": True,
            "c3_triangle_cut_acc": 0.25,
            "uncovered_and_abstention_ledger": {
                "uncovered_count": 0,
                "abstention_count": 2,
                "rejected_admission_count": 1,
                "all_accounted_in_denominator": True,
            },
            "controls": {
                "ctrl_n": 128,
                "power_68_strict": 0,
                "null_68_strict": 0,
                "wrong_root_strict": 0,
                "twin_cache_identical": True,
            },
            "oracle_snr_transfer": {
                "snr_0db_hits": 61,
                "snr_0db_n": 64,
                "snr_5db_hits": 62,
                "snr_5db_n": 64,
                "snr_10db_hits": 63,
                "drop_vs_10db_0": 2,
                "drop_vs_10db_5": 1,
            },
        },
    )
    write_json_lf_atomic(
        p4 / "cfo_admission_receipt.json",
        {
            "time_unit": "samples",
            "phase_branch": "[-pi, pi)",
            "cfo_period_rad": math.pi / 128.0,
            "safe_half_width_rad": 0.011,
            "alias_free_qualified": True,
            "q4_pi_not_silently_mapped_to_zero": True,
            "crt_high_snr_only_tagged": True,
            "silent_pi_inversions": 0,
        },
    )
    write_json_lf_atomic(
        p4 / "glrt_calibration_receipt.json",
        {
            "complex_variance_convention": "E[|n|^2]=sigma^2_circular",
            "normalization": "unit_pilot_energy_per_sample",
            "independent_calibration_performed": True,
            "controls_evaluated": ["null", "bimodal", "wrong_root", "correlated_noise", "aliasing"],
            "false_admission_rate": 0.008,
            "miss_rate": 0.012,
            "coverage": 0.992,
            "out_of_regime_status": "UNCERTIFIED",
            "claims_alpha_level": False,
            "tail_bound_or_calibration_model": "independent_monte_carlo_subexp_calibrated",
        },
    )
    write_json_lf_atomic(
        p4 / "hol_1bt_receipt.json",
        {
            "subpanels": {"A": "PASS", "B": "PASS", "C": "PASS", "D": "PASS"},
            "raw_g0_defect_readout_used": True,
            "post_em2_g2_logged_separately": True,
            "em2_alpha_frozen": 0.65,
            "subpanel_a_pass": True,
            "subpanel_b_pass": True,
            "subpanel_c_pass": True,
            "subpanel_d_pass": True,
            "subpanel_d_silent_pi_inversions": 0,
            "nd_subset_leak_checked_per_query": True,
        },
    )

    # Package 5
    p5 = root / "pkg_5_reproducible_stats_replay_lean_ci"
    write_json_lf_atomic(
        p5 / "reproducible_stats_report.json",
        {
            "effects": [
                {
                    "name": "degraded_g4_snr5_em2_minus_b0",
                    "estimate": 0.62,
                    "numerator": 79,
                    "denominator": 128,
                    "direction": "higher_is_better",
                    "ci_lower": 0.54,
                    "ci_upper": 0.70,
                    "test_method": "paired_root_bootstrap_1s95",
                }
            ],
            "family_correction": {
                "method": "holm",
                "alpha_family": 0.05,
                "alpha_per_test": [0.025, 0.05],
                "p_values": [0.001, 0.012],
                "joint_claim_only": False,
            },
            "query_level_pvalues_in_headlines": False,
            "fail_closed_exception_audit_passed": True,
            "track_1c_substituted_for_1a_or_1b": False,
        },
    )
    write_json_lf_atomic(
        p5 / "public_replay_manifest.json",
        {
            "replay_commands": ["python -B -m unittest -v research.stage22_waveb_runner.tests.test_waveb_runner"],
            "replayed_artifacts": [
                {"name": "pub128_eval_receipt.json", "sha256": SHA_REPLAY, "reproduced_exact": True}
            ],
            "pb_v2_cpu_replay_status": "DISCLOSED_SEPARATE_TRACK",
            "all_finite_json": True,
            "hygiene_clean": True,
        },
    )
    write_json_lf_atomic(
        p5 / "lean_ci_urls.json",
        {
            "frozen_nondeg_untouched": True,
            "claim_count_verified": 1,
            "theorems": [
                {
                    "id": "two_half_complex_alias_iff",
                    "kind": "theorem",
                    "ci_status": "VERIFIED_IN_CLOUD_CI",
                    "ci_run_url": "https://github.com/20171806011/EM-FloatFormer/actions/runs/50314913121",
                    "axioms": ["propext", "Classical.choice", "Quot.sound"],
                    "zero_sorry": True,
                    "zero_warnings": True,
                    "assumptions": ["even W = 2H >= 16", "flat non-zero pilot"],
                }
            ],
        },
    )

    # Package 6
    p6 = root / "pkg_6_oneshot_scorer_dryrun_signoff"
    write_json_lf_atomic(
        p6 / "oneshot_scorer_dryrun_receipt.json",
        {
            "ran_on_blind64": False,
            "dryrun_passed": True,
            "frozen_system_id": "emff-waveb-frozen-v2",
            "frozen_entrypoint": "research.stage22_phys_1b.eval_1bt_frozen_host_v2",
            "frozen_checkpoint_sha256": SHA_S2_FROZEN,
            "permission_boundary_verified": True,
            "read_once_enforcement_tested": True,
            "post_unseal_gate_change_forbidden": True,
            "post_unseal_cherry_pick_forbidden": True,
            "missing_item_verdict": E1_HOLD_VERDICT,
            "v2_independent_seal_only": True,
            "synthetic_missing_item_triggered_hold": True,
        },
    )
    write_json_lf_atomic(
        p6 / "independent_signoff_manifest.json",
        {
            "signoffs": [
                {
                    "role": "independent_arbiter",
                    "signer_id": "arbiter-e1-01",
                    "decision": E1_READY_VERDICT,
                    "signed_at_utc": "2026-12-19T04:00:00Z",
                    "bundle_scope": "E1_PRE_UNSEAL_REVIEW",
                },
                {
                    "role": "operator",
                    "signer_id": "operator-e1-01",
                    "decision": E1_READY_VERDICT,
                    "signed_at_utc": "2026-12-19T04:01:00Z",
                    "bundle_scope": "E1_PRE_UNSEAL_REVIEW",
                },
            ],
            "gates_frozen_no_post_unseal_edit": True,
            "v1_blind64_status": BLIND64_HOLD_STATUS,
            "v2_blind_reviewed_independently": True,
        },
    )
    return ticket_sha


class _ScriptedTransport:
    """Offline mock transport simulating disconnects, CU usage, interrupts, and stop calls."""

    def __init__(
        self,
        *,
        fail_execute_before_ok: dict[str, list[Exception]] | None = None,
        probe_sequence: list[dict[str, Any] | Exception] | None = None,
        stop_should_fail: bool = False,
        wall_override_s: dict[str, float] | None = None,
    ) -> None:
        self.fail_execute_before_ok = {k: list(v) for k, v in (fail_execute_before_ok or {}).items()}
        self.probe_sequence = list(probe_sequence or [])
        self.stop_should_fail = stop_should_fail
        self.wall_override_s = dict(wall_override_s or {})
        self.executed_phases: list[str] = []
        self.probe_calls: int = 0
        self.stop_calls: list[str] = []

    def probe(self, session_id: str) -> dict[str, Any]:
        self.probe_calls += 1
        if self.probe_sequence:
            nxt = self.probe_sequence.pop(0)
            if isinstance(nxt, Exception):
                raise nxt
            return nxt
        return {"alive": True, "session_id": session_id}

    def execute_phase(self, session_id: str, phase_spec: Any, phase_config: Any) -> dict[str, Any]:
        pid = phase_spec.phase_id
        self.executed_phases.append(pid)
        errs = self.fail_execute_before_ok.get(pid)
        if errs:
            raise errs.pop(0)
        return {
            "phase_id": pid,
            "session_id": session_id,
            "status": "MOCK_PASS",
            "wall_seconds": self.wall_override_s.get(pid, 60.0),
            "blind64_touched": False,
        }

    def stop_session(self, session_id: str) -> dict[str, Any]:
        self.stop_calls.append(session_id)
        if self.stop_should_fail:
            return {"stopped": False, "session_id": session_id, "returncode": 1}
        return {"stopped": True, "session_id": session_id, "returncode": 0}


class TestWaveBRunner(unittest.TestCase):
    _prev_threads: int | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls._prev_threads = torch.get_num_threads()
        torch.set_num_threads(1)

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._prev_threads is not None:
            torch.set_num_threads(cls._prev_threads)

    def test_01_ticket_v2_verification_and_legacy_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tpath = Path(td) / "R2_GATE_TICKET_V2.json"
            _write_signed_ticket_v2(tpath)
            res = verify_r2_gate_ticket_v2(tpath, hmac_secret=TEST_HMAC_SECRET, expected_key_id=TEST_KEY_ID)
            self.assertTrue(res["passed"], res["errors"])
            self.assertTrue(res["launch_authorized"])

            # Legacy v1 ticket from repo MUST fail closed!
            if LEGACY_V1_TICKET.is_file():
                leg = verify_r2_gate_ticket_v2(LEGACY_V1_TICKET, hmac_secret=TEST_HMAC_SECRET)
                self.assertFalse(leg["passed"])
                self.assertFalse(leg["launch_authorized"])
                self.assertIsNone(leg["downstream_launch_ticket"])

            # Tampered CFO half-width (>= pi/256) MUST fail even if re-signed
            bad_cfo = _make_ticket_v2_body()
            bad_cfo["strong_host_1bt_policy"]["cfo_safe_half_width_rad"] = 0.05
            cfo_path = Path(td) / "bad_cfo.json"
            write_json_lf_atomic(
                cfo_path,
                sign_envelope(bad_cfo, secret=TEST_HMAC_SECRET, key_id=TEST_KEY_ID, scope=GATE_TICKET_V2_SCOPE),
            )
            self.assertFalse(verify_r2_gate_ticket_v2(cfo_path, hmac_secret=TEST_HMAC_SECRET)["passed"])

            # Wrong HMAC key MUST fail
            self.assertFalse(verify_r2_gate_ticket_v2(tpath, hmac_secret=b"wrong-key")["passed"])

            # Null value anywhere MUST fail
            bad_null = _make_ticket_v2_body()
            bad_null["a_s2_policy"]["dev_gate64_pass_rule"]["exported_thresholds"] = None
            null_path = Path(td) / "bad_null.json"
            write_json_lf_atomic(
                null_path,
                sign_envelope(bad_null, secret=TEST_HMAC_SECRET, key_id=TEST_KEY_ID, scope=GATE_TICKET_V2_SCOPE),
            )
            self.assertFalse(verify_r2_gate_ticket_v2(null_path, hmac_secret=TEST_HMAC_SECRET)["passed"])

            # Duplicate JSON key MUST fail
            dup_path = Path(td) / "dup.json"
            dup_path.write_text('{"schema":"stage22_r2_gate_ticket_v2","schema":"stage22_r2_gate_ticket_v2"}\n', encoding="utf-8")
            self.assertFalse(verify_r2_gate_ticket_v2(dup_path, hmac_secret=TEST_HMAC_SECRET)["passed"])

            # Non-finite NaN JSON MUST fail
            nan_path = Path(td) / "nan.json"
            nan_path.write_text('{"schema":"stage22_r2_gate_ticket_v2","x":NaN}\n', encoding="utf-8")
            self.assertFalse(verify_r2_gate_ticket_v2(nan_path, hmac_secret=TEST_HMAC_SECRET)["passed"])

    def test_02_all_eight_poison_pills_block_downstream_ticket(self) -> None:
        rec = run_poison_pill_suite(ticket_sha256="a" * 64)
        self.assertTrue(rec["all_passed"])
        self.assertTrue(rec["baseline_control_authorized"])
        self.assertEqual(rec["passed_pills"], 8)
        self.assertEqual(set(rec["results"].keys()), set(POISON_PILL_IDS))
        for pid in POISON_PILL_IDS:
            item = rec["results"][pid]
            self.assertTrue(item["passed"], f"{pid}: {item}")
            self.assertFalse(item["launch_authorized"], f"{pid} authorized launch")
            self.assertFalse(item["downstream_ticket_issued"], f"{pid} emitted downstream ticket")

    def test_03_orchestrator_refuses_launch_without_valid_ticket_or_pills(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tpath = Path(td) / "ticket_v2.json"
            _write_signed_ticket_v2(tpath)
            transport = _ScriptedTransport()
            out_dir = Path(td) / "run_bad_key"
            orch = WaveBL4Orchestrator(
                ticket_v2_path=tpath,
                out_dir=out_dir,
                transport=transport,
                hmac_secret=b"incorrect-key",
            )
            with self.assertRaises(WaveBGateError):
                orch.run_queue(phases=["Q0", "Q1"])
            self.assertEqual(transport.executed_phases, [])
            self.assertEqual(len(transport.stop_calls), 1)
            ledger = json.loads((out_dir / "waveb_run_ledger.json").read_text(encoding="utf-8"))
            self.assertEqual(ledger["status"], "FAIL_ABORTED")
            self.assertTrue(ledger["cleanup"]["cleanup_succeeded"])

            # Failed external poison-pill receipt blocks launch even with valid ticket!
            bad_pp_path = Path(td) / "bad_pp.json"
            pp = run_poison_pill_suite(ticket_sha256=sha256_file(tpath))
            pp["results"]["PP2_FORMAT_INIT_ONLY_FAKE_PASS"]["downstream_ticket_issued"] = True
            write_json_lf_atomic(bad_pp_path, pp)
            transport2 = _ScriptedTransport()
            orch2 = WaveBL4Orchestrator(
                ticket_v2_path=tpath,
                out_dir=Path(td) / "run_bad_pp",
                transport=transport2,
                hmac_secret=TEST_HMAC_SECRET,
            )
            with self.assertRaises(WaveBGateError):
                orch2.run_queue(phases=["Q0"], external_poison_pill_receipt=bad_pp_path)
            self.assertEqual(transport2.executed_phases, [])
            self.assertEqual(len(transport2.stop_calls), 1)

    def test_04_orchestrator_kernel_probe_recovery_and_cu_and_cleanup(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tpath = Path(td) / "ticket_v2.json"
            _write_signed_ticket_v2(tpath)
            sleeps: list[float] = []
            transport = _ScriptedTransport(
                fail_execute_before_ok={
                    "Q2": [ConnectionError("WebSocket 1006 disconnect")],
                },
                probe_sequence=[
                    {"alive": False},
                    {"alive": True},
                ],
            )
            out_dir = Path(td) / "run_ok"
            orch = WaveBL4Orchestrator(
                ticket_v2_path=tpath,
                out_dir=out_dir,
                transport=transport,
                hmac_secret=TEST_HMAC_SECRET,
                sleep_fn=sleeps.append,
                probe_base_backoff_s=0.25,
            )
            ledger = orch.run_queue(phases=WAVEB_PHASE_ORDER)
            self.assertEqual(ledger["status"], "PASS")
            self.assertEqual(ledger["completed_phases"], list(WAVEB_PHASE_ORDER))
            self.assertEqual(len(ledger["phase_logs"]), 8)
            self.assertEqual(len(ledger["kernel_probe_recoveries"]), 2)
            self.assertEqual(sleeps, [0.25, 0.5])
            self.assertEqual(len(transport.stop_calls), 1)
            self.assertTrue(ledger["cleanup"]["cleanup_succeeded"])
            self.assertGreater(ledger["cumulative_cu_actual_estimated"], 0.0)
            self.assertEqual(ledger["blind64_status"], BLIND64_HOLD_STATUS)

            # Retry exhaustion still invokes finally: colab stop
            exhaust_t = _ScriptedTransport(
                fail_execute_before_ok={"Q0": [ConnectionError("WebSocket connection reset")]},
                probe_sequence=[{"alive": False}, {"alive": False}],
            )
            orch_ex = WaveBL4Orchestrator(
                ticket_v2_path=tpath,
                out_dir=Path(td) / "run_exhaust",
                transport=exhaust_t,
                hmac_secret=TEST_HMAC_SECRET,
                max_probe_retries=2,
                sleep_fn=lambda _: None,
            )
            with self.assertRaises(KernelRecoveryError):
                orch_ex.run_queue(phases=["Q0"])
            self.assertEqual(len(exhaust_t.stop_calls), 1)

            # Phase CU ceiling exceeded aborts cleanly & stops session
            cu_t = _ScriptedTransport(wall_override_s={"Q0": 3600.0})
            orch_cu = WaveBL4Orchestrator(
                ticket_v2_path=tpath,
                out_dir=Path(td) / "run_cu",
                transport=cu_t,
                hmac_secret=TEST_HMAC_SECRET,
            )
            with self.assertRaises(CUBudgetExceededError):
                orch_cu.run_queue(phases=["Q0", "Q1"])
            self.assertEqual(cu_t.executed_phases, ["Q0"])
            self.assertEqual(len(cu_t.stop_calls), 1)

            # Cleanup failure surfaces loudly as CleanupError
            fail_stop_t = _ScriptedTransport(stop_should_fail=True)
            orch_stop = WaveBL4Orchestrator(
                ticket_v2_path=tpath,
                out_dir=Path(td) / "run_stop_fail",
                transport=fail_stop_t,
                hmac_secret=TEST_HMAC_SECRET,
                max_stop_retries=2,
            )
            with self.assertRaises(CleanupError):
                orch_stop.run_queue(phases=["Q0"])
            self.assertEqual(len(fail_stop_t.stop_calls), 2)

            # Disqualified codec blocked on Q5
            orch_disq = WaveBL4Orchestrator(
                ticket_v2_path=tpath,
                out_dir=Path(td) / "run_disq",
                transport=_ScriptedTransport(),
                hmac_secret=TEST_HMAC_SECRET,
            )
            with self.assertRaises(WaveBGateError):
                orch_disq.run_queue(
                    phases=["Q5"],
                    phase_configs={"Q5": {"codec_name": "space_alpha_bijective_63"}},
                )

    def test_05_colab_cli_transport_mocked_and_blind64_airgap(self) -> None:
        calls: list[list[str]] = []

        def fake_run(cmd: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
            calls.append(cmd)
            return subprocess.CompletedProcess(cmd, 0, stdout="ok\n", stderr="")

        ct = ColabCliTransport(command_runner=fake_run)
        self.assertTrue(ct.probe("s1")["alive"])
        res = ct.stop_session("s1")
        self.assertTrue(res["stopped"])
        self.assertEqual(calls[0][:2], ["colab", "status"])
        self.assertEqual(calls[1][:2], ["colab", "stop"])

        with tempfile.TemporaryDirectory() as td:
            tpath = Path(td) / "ticket_v2.json"
            _write_signed_ticket_v2(tpath)
            orch = WaveBL4Orchestrator(
                ticket_v2_path=tpath,
                out_dir=Path(td) / "run_b64",
                transport=_ScriptedTransport(),
                hmac_secret=TEST_HMAC_SECRET,
            )
            with self.assertRaises(Blind64AccessDeniedError):
                orch.run_queue(phases=["Q5"], phase_configs={"Q5": {"split": "stage22_blind64"}})
            with self.assertRaises(Blind64AccessDeniedError):
                orch.run_queue(phases=["blind64"])

            # Verify CLI dry-run exits 0 cleanly without Colab/network access
            key_file = Path(td) / "hmac.key"
            key_file.write_bytes(TEST_HMAC_SECRET)
            rc = orch_main(
                [
                    "run",
                    "--ticket",
                    str(tpath),
                    "--out-dir",
                    str(Path(td) / "cli_out"),
                    "--phases",
                    "Q0",
                    "Q1",
                    "--hmac-key-file",
                    str(key_file),
                ]
            )
            self.assertEqual(rc, 0)

    def test_06_e1_six_package_bundler_complete_and_missing_hold(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "e1_src"
            out_bundle = Path(td) / "e1_bundle"
            _populate_synthetic_e1_source(src)

            # 1. Complete synthetic bundle passes all 6 packages (still keeps blind64 sealed!)
            rep_ok = audit_and_bundle_e1(
                source_root=src,
                out_bundle_dir=out_bundle,
                hmac_secret=TEST_HMAC_SECRET,
                expected_key_id=TEST_KEY_ID,
            )
            self.assertEqual(rep_ok["verdict"], E1_READY_VERDICT, rep_ok["blockers"])
            self.assertTrue(rep_ok["all_six_packages_passed"])
            self.assertEqual(rep_ok["missing_count"], 0)
            self.assertEqual(rep_ok["packages_passed"], 6)
            self.assertEqual(rep_ok["blind64_status"], BLIND64_HOLD_STATUS)
            self.assertTrue((out_bundle / "SHA256SUMS").is_file())
            self.assertTrue((out_bundle / "e1_audit_report.json").is_file())

            # 2. Authorize explicit signed one-shot E1_SIGNED_UNSEAL_TOKEN & reject replay
            e1_report_path = out_bundle / "e1_audit_report.json"
            token_path = Path(td) / "unseal_token.json"
            token_body = {
                "schema": E1_UNSEAL_TOKEN_SCHEMA,
                "split_id": "stage22_blind64",
                "e1_bundle_sha256": sha256_file(e1_report_path),
                "frozen_host_ckpt_sha256": SHA_S2_FROZEN,
                "pre_render_table_sha256_mode": "DECOUPLED",
                "one_shot": True,
                "max_reads": 1,
                "gates_frozen_no_post_unseal_edit": True,
                "delta_ni_blind64": 0.08,
                "delta_min_root": 0.20,
                "nonce": "nonce-0123456789abcdef",
                "issued_at_utc": "2026-12-19T03:00:00Z",
                "expires_at_utc": "2026-12-19T05:00:00Z",
                "approvers": [
                    {"role": "independent_arbiter", "signer_id": "arb-1"},
                    {"role": "operator", "signer_id": "op-1"},
                ],
            }
            write_json_lf_atomic(
                token_path,
                sign_envelope(token_body, secret=TEST_HMAC_SECRET, key_id=TEST_KEY_ID, scope=E1_UNSEAL_TOKEN_SCOPE),
            )
            consumed_path = Path(td) / "consumed.json"
            auth = authorize_blind64_unseal(
                unseal_token_path=token_path,
                e1_audit_report_path=e1_report_path,
                hmac_secret=TEST_HMAC_SECRET,
                consumed_ledger_path=consumed_path,
                now_utc=datetime(2026, 12, 19, 4, 0, tzinfo=timezone.utc),
            )
            self.assertTrue(auth["authorized"])
            self.assertFalse(auth["blind64_data_opened_by_orchestrator"])
            with self.assertRaises(Blind64AccessDeniedError):
                authorize_blind64_unseal(
                    unseal_token_path=token_path,
                    e1_audit_report_path=e1_report_path,
                    hmac_secret=TEST_HMAC_SECRET,
                    consumed_ledger_path=consumed_path,
                    now_utc=datetime(2026, 12, 19, 4, 5, tzinfo=timezone.utc),
                )

            # 3. Removing ANY single required file across ALL 6 packages MUST trigger HOLD_E1 / HOLD_BLIND
            for pkg_name in E1_PACKAGE_NAMES:
                for fname in PACKAGE_REQUIRED_FILES[pkg_name]:
                    copy_root = Path(td) / f"miss_{pkg_name}_{fname.replace('.', '_')}"
                    _populate_synthetic_e1_source(copy_root)
                    (copy_root / pkg_name / fname).unlink()
                    rep = audit_and_bundle_e1(source_root=copy_root, hmac_secret=TEST_HMAC_SECRET)
                    self.assertEqual(rep["verdict"], E1_HOLD_VERDICT, f"Missed missing {pkg_name}/{fname}")
                    self.assertFalse(rep["ready_for_e1_signoff"])
                    self.assertIn(f"{pkg_name}/{fname}", rep["missing_files"])

            # 4. Semantic defects MUST also trigger HOLD_E1 / HOLD_BLIND
            def _assert_defect(mutator: Any, label: str) -> None:
                m_root = Path(td) / f"def_{label}"
                _populate_synthetic_e1_source(m_root)
                mutator(m_root)
                rep = audit_and_bundle_e1(source_root=m_root, hmac_secret=TEST_HMAC_SECRET)
                self.assertEqual(rep["verdict"], E1_HOLD_VERDICT, f"Defect not caught: {label}")
                self.assertFalse(rep["all_six_packages_passed"])

            def _d0r_leak(r: Path) -> None:
                p = r / "pkg_3_track_1a_run_tickets_and_isolation" / "a_s2_ticket.json"
                d = json.loads(p.read_text(encoding="utf-8"))
                d["source_a_s1_lora_sha256"] = SHA_D0R
                write_json_lf_atomic(p, d)

            def _t12_zero(r: Path) -> None:
                p = r / "pkg_3_track_1a_run_tickets_and_isolation" / "a_s2_ticket.json"
                d = json.loads(p.read_text(encoding="utf-8"))
                d["b2_comp_op_counts"]["T12"] = 0
                write_json_lf_atomic(p, d)

            def _c1_sub(r: Path) -> None:
                p = r / "pkg_5_reproducible_stats_replay_lean_ci" / "reproducible_stats_report.json"
                d = json.loads(p.read_text(encoding="utf-8"))
                d["track_1c_substituted_for_1a_or_1b"] = True
                write_json_lf_atomic(p, d)

            def _bad_lean_url(r: Path) -> None:
                p = r / "pkg_5_reproducible_stats_replay_lean_ci" / "lean_ci_urls.json"
                d = json.loads(p.read_text(encoding="utf-8"))
                d["theorems"][0]["ci_run_url"] = "https://example.org/not-github-ci"
                write_json_lf_atomic(p, d)

            def _missing_field(r: Path) -> None:
                p = r / "pkg_4_track_1bt_pub128_glrt_hol" / "glrt_calibration_receipt.json"
                d = json.loads(p.read_text(encoding="utf-8"))
                del d["controls_evaluated"]
                write_json_lf_atomic(p, d)

            def _bad_cfo(r: Path) -> None:
                p = r / "pkg_4_track_1bt_pub128_glrt_hol" / "cfo_admission_receipt.json"
                d = json.loads(p.read_text(encoding="utf-8"))
                d["safe_half_width_rad"] = 0.05
                write_json_lf_atomic(p, d)

            def _split_overlap(r: Path) -> None:
                p = r / "pkg_2_role_and_data_split_ledger" / "split_registry_e1.json"
                d = json.loads(p.read_text(encoding="utf-8"))
                d["splits"]["dev"]["parent_root_ids"].append("tr_0")
                write_json_lf_atomic(p, d)

            _assert_defect(_d0r_leak, "d0r_leak")
            _assert_defect(_t12_zero, "t12_zero")
            _assert_defect(_c1_sub, "track_1c_sub")
            _assert_defect(_bad_lean_url, "bad_lean_url")
            _assert_defect(_missing_field, "missing_glrt_controls")
            _assert_defect(_bad_cfo, "bad_cfo_0p05")
            _assert_defect(_split_overlap, "split_overlap")

            # 5. CLI bundler returns exit code 2 when incomplete, 0 when complete
            key_file = Path(td) / "b_hmac.key"
            key_file.write_bytes(TEST_HMAC_SECRET)
            self.assertEqual(
                bundler_main(["--source-root", str(src), "--hmac-key-file", str(key_file)]),
                0,
            )
            empty_src = Path(td) / "empty_src"
            empty_src.mkdir()
            self.assertEqual(
                bundler_main(["--source-root", str(empty_src), "--hmac-key-file", str(key_file)]),
                2,
            )

    def test_07_package_hygiene_and_sha256sums(self) -> None:
        patterns = (
            re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
            re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp)/"),
            re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
            re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
            re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
        )
        local_user = os.environ.get("USERNAME", "")
        text_exts = {".py", ".md", ".json"}

        for path in sorted(PKG_ROOT.rglob("*")):
            if path.is_dir():
                self.assertNotEqual(path.name, "__pycache__", f"Forbidden __pycache__: {path}")
                continue
            self.assertNotEqual(path.suffix, ".pyc", f"Forbidden .pyc: {path}")
            if path.suffix in text_exts or path.name == "SHA256SUMS":
                raw = path.read_bytes()
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM found in {path.name}")
                self.assertNotIn(b"\r\n", raw, f"CRLF found in {path.name}")
                txt = raw.decode("utf-8")
                norm = txt.replace("\\", "/")
                for pat in patterns:
                    self.assertIsNone(pat.search(norm), f"Hygiene pattern {pat.pattern!r} matched {path.name}")
                if len(local_user) >= 4 or (local_user and not local_user.isascii()):
                    self.assertIsNone(
                        re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", txt, re.I),
                        f"Local user identifier leaked in {path.name}",
                    )
                if path.suffix == ".json":
                    json.loads(txt, parse_constant=lambda c: (_ for _ in ()).throw(ValueError(c)))

        mf_path = PKG_ROOT / "SHA256SUMS"
        self.assertTrue(mf_path.is_file(), "Missing SHA256SUMS")
        lines = [ln for ln in mf_path.read_bytes().decode("utf-8").splitlines() if ln.strip()]
        keys: list[str] = []
        mapping: dict[str, str] = {}
        for ln in lines:
            sha, rel = ln.split("  ", 1)
            keys.append(rel)
            mapping[rel] = sha
        self.assertEqual(keys, sorted(keys), "SHA256SUMS not POSIX-sorted")
        actual_rels = sorted(
            p.relative_to(PKG_ROOT).as_posix()
            for p in PKG_ROOT.rglob("*")
            if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts and p.suffix != ".pyc"
        )
        self.assertEqual(actual_rels, sorted(mapping.keys()), "SHA256SUMS inventory mismatch")
        for rel, exp_sha in mapping.items():
            got_sha = hashlib.sha256((PKG_ROOT / rel).read_bytes()).hexdigest()
            self.assertEqual(got_sha, exp_sha, f"SHA256 mismatch for {rel}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
