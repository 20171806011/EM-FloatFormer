"""CPU Unit & Full `--mock` E2E Tests for `research.stage22_1c_waveb_glue`."""
from __future__ import annotations

import json
import math
from pathlib import Path
import tempfile
import unittest
from unittest import mock as unittest_mock

import torch

torch.set_num_threads(1)

from research.stage22_1c_waveb_glue import (
    CONFIRM128_LOCK_ALIAS_FILENAME,
    CONFIRM_JUMP_LOC_MIN_PASS_16,
    CONFIRM_PHASE_IM_MIN_PASS_16,
    CONFIRM_SIGN_MIN_PASS_32,
    DEFAULT_FROZEN_CONFIRM_PAIR,
    DEV_SCREENING_ARMS,
    EXPECTED_E1_AUTH_SCHEMA,
    EXPECTED_Q5_WAVEB_SCHEMA,
    FROZEN_DEV_SELECTION_FILENAME,
    GLUE_SPEC_ID,
    HERM16_DIAG_SPLIT_NAME,
    HERM16_REFUTE_PHASE_IM_8,
    ONE_SHOT_LOCK_FILENAME,
    POST_E1_Q6_SESSION_SCOPE,
    Q6_SHARED_LRU_SIZE,
)
from research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline import (
    AntiCheatVetoError,
    Confirm128AlreadySpentError,
    Confirm128OneShotLedger,
    DEV_SPLIT_NAME,
    DevInvariantGateError,
    DevSelectionMissingError,
    E1AuthorizationError,
    PreemptionGuardError,
    RequestedSplitForbiddenError,
    SealedBlindAccessError,
    SessionIsolationError,
    StatisticalCertificationError,
    _build_mode_control_root_events,
    _build_preflight_report,
    _verify_certified_uncond_result,
    assert_not_blind64_path,
    build_r2_equivariance_roots,
    compute_option_remap_equivariance_rate,
    compute_q12_pgf_and_null_report,
    evaluate_herm16_trigger,
    is_option_remap_equivariant_pair,
    main as glue_main,
    read_finite_json,
    run_confirm128_oneshot,
    run_conditional_herm16_knockin,
    run_exploratory_dev_screening,
    run_full_waveb_q6_pipeline,
    run_q12_power_simulation_bundle,
    run_q14_parity_and_clip_bundle,
    verify_1bt_precondition,
    verify_e1_authorization_receipt,
    verify_live_q14_parity_receipt,
    write_finite_json_lf,
)
from research.stage22_bcont_1c_v2 import S22R2_CONFIRM_SPLIT_NAME
from research.stage22_bcont_1c_v2.conjugation_gate_r2 import (
    SpentSplitError,
    assert_split_not_spent,
    build_locked_k16_derangements,
    build_stage22_r2_atomic_confirm128,
)
from research.stage22_bcont_1c_v2.frontend_1c_v2 import (
    audit_anti_cheat_invariants_i1_i6 as real_audit_i1_i6,
)
from research.stage22_bcont_1c_v2.runner_1c_v2 import compute_qwen35_4b_active_param_counts
from research.stage22_l4_engine.l4_accel_primitives import lock_backend_tuple
from research.stage22_l4_engine.wave_b_l4_plan import build_default_wave_b_manifest
from research.stage22_stats_v2.multiseed_and_power_sim import (
    Confirm128PowerConfig,
    simulate_confirm128_power,
    verify_split_locked_shuffle_plan,
)
from research.stage22_stats_v2.paired_nonzero_inference import exact_unconditional_paired_diff_test


def _make_1bt_receipt(
    *,
    is_mock: bool = True,
    verdict: str = "PASS_MOCK_DIAGNOSTIC",
    passed: bool = True,
    codec_name: str = "arrow_colon_209",
    integrity_passed: bool = True,
    controls_passed: bool = True,
    tokenizer_contract_passed: bool = True,
    weights_immutable: bool = True,
    clean_ni_passed: bool = True,
    deg_gate_passed: bool = True,
) -> dict:
    return {
        "schema": "stage22_1bt_frozen_host_eval_v2",
        "spec_id": "EMFF-STAGE22-1BT-V2",
        "base_split": "s22_1bt_pub128_v1",
        "split_tier": "pub128",
        "codec_name": codec_name,
        "is_mock": is_mock,
        "verdict": verdict,
        "passed": passed,
        "integrity_passed": integrity_passed,
        "controls_passed": controls_passed,
        "tokenizer_contract_passed": tokenizer_contract_passed,
        "host": {"frozen_weights_immutable": weights_immutable},
        "clean": {"all_parent_caches_intact": True},
        "degraded": {"all_parent_caches_intact": True},
        "holm_k2_summary": {
            "clean_ni_passed": clean_ni_passed,
            "tests": {
                "B2_NONDEG64": {"passed_gate": deg_gate_passed},
                "B2_COMP": {"passed_gate": deg_gate_passed},
            },
        },
    }


def _make_e1_auth_receipt(
    q5_sha: str,
    *,
    e1_authorized: bool = True,
    e1_sixpack_verified: bool = True,
    is_mock: bool = False,
    confirm32: str = "SPENT",
    blind64: str = "SEALED_UNTOUCHED",
    blind128_v2_status: str = "NOT_CREATED",
    q5_completed: bool = True,
    l4_released_after_q5: bool = True,
    pre_authorized_in_q0_q5: bool = False,
    piggyback_in_q0_q5_session: bool = False,
    session_scope: str = POST_E1_Q6_SESSION_SCOPE,
    q0_q5_session_id: str = "sess_q0_q5_001",
    q6_session_id: str = "sess_post_e1_q6_001",
    q6_budget_locked: bool = True,
    q6_cu_budget: float = 8.0,
) -> dict:
    return {
        "schema": EXPECTED_E1_AUTH_SCHEMA,
        "e1_authorized": e1_authorized,
        "e1_sixpack_verified": e1_sixpack_verified,
        "is_mock": is_mock,
        "confirm32": confirm32,
        "confirm32_status": confirm32,
        "blind64": blind64,
        "blind64_status": blind64,
        "blind128_v2_status": blind128_v2_status,
        "blind64_auto_unseal_allowed": False,
        "q5_1bt_receipt_sha256": q5_sha,
        "q5_completed": q5_completed,
        "l4_released_after_q5": l4_released_after_q5,
        "pre_authorized_in_q0_q5": pre_authorized_in_q0_q5,
        "piggyback_in_q0_q5_session": piggyback_in_q0_q5_session,
        "session_scope": session_scope,
        "q0_q5_session_id": q0_q5_session_id,
        "q6_session_id": q6_session_id,
        "q6_budget_locked": q6_budget_locked,
        "q6_cu_budget": q6_cu_budget,
        "confirm128_target_split": S22R2_CONFIRM_SPLIT_NAME,
    }


def _make_valid_dev_selection(
    *,
    precond_sha: str,
    backend_tuple_dict: dict,
    is_mock: bool = False,
    n_roots: int = 16,
) -> dict:
    counts = compute_qwen35_4b_active_param_counts()
    arms = list(DEFAULT_FROZEN_CONFIRM_PAIR)
    return {
        "schema": "EMFF-Q6-FROZEN-DEV-SELECTION-V1",
        "glue_spec_id": GLUE_SPEC_ID,
        "dev_split_name": DEV_SPLIT_NAME,
        "confirm128_touched": False,
        "precondition_1bt_receipt_sha256": precond_sha,
        "backend_tuple": backend_tuple_dict,
        "backend_tuple_sha256": "0" * 64,
        "screened_arms": list(DEV_SCREENING_ARMS),
        "frozen_confirm_pair": arms,
        "active_param_counts_4b": dict(counts),
        "shuffle_alignment": {
            "aligned": True,
            "n_arms": len(DEV_SCREENING_ARMS),
            "n_roots_unique": n_roots,
            "effective_sample_size_roots": n_roots,
            "k_shuffles": 16,
            "k_shuffle_inflated": False,
            "shared_shuffle_rng_tag": f"{DEV_SPLIT_NAME}::{'a' * 64}",
            "n_layers_locked": 8,
        },
        "derangement_balance_audit": {
            "k": 16,
            "n_roots": n_roots,
            "derangement_set_sha256": "a" * 64,
            "axis_no_net_zero_all_k": True,
            "jump_clean_net_zero_all_k": True,
            "phase_mod2_balanced_all_k": True,
            "phase_exact_match_le_quarter_all_k": True,
            "all_k_balanced": True,
        },
        "dev_audit": {"n_roots": n_roots},
        "arm_summaries": {
            ak: {
                "arm_id": ak,
                "regime": "B-Cont-Fixed",
                "frontend_variant": "bd_orth_constnorm",
                "strict_pass": 0,
                "n_roots": n_roots,
                "sign_delta_mean": 0.5,
                "phase_im_pure_delta_mean": 0.5,
                "uv_flip_rate": 0.5,
                "i1_i6_passed": True,
                "i1_i6_evil_passed": True,
                "pgf_calibrated": False,
                "pgf_null_role": "arm_selected_on_same_split",
                "pgf_re_signed_im_blind_present": True,
                "re_signed_im_blind_p": 0.5,
                "bypass_passed": True,
                "cache_intact_all": True,
                "power_68_strict": 0,
                "null_68_strict": 0,
                "power_68_events": 0,
                "null_68_events": 0,
            }
            for ak in DEV_SCREENING_ARMS
        },
        "is_mock": is_mock,
    }


class TestWaveBQ61CGlue(unittest.TestCase):
    def test_preemption_guard_blocks_missing_and_invalid_1bt_receipts(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # 1. Missing path / non-existent file
            with self.assertRaises(PreemptionGuardError):
                verify_1bt_precondition(None, mock=True)
            with self.assertRaises(PreemptionGuardError):
                verify_1bt_precondition(root / "does_not_exist.json", mock=True)

            # 2. Valid mock receipt passes in mock mode, MUST FAIL in live mode
            mock_rec = root / "1bt_mock.json"
            write_finite_json_lf(mock_rec, _make_1bt_receipt(is_mock=True, verdict="PASS_MOCK_DIAGNOSTIC"))
            ok_rep = verify_1bt_precondition(mock_rec, mock=True)
            self.assertTrue(ok_rep["verified"])
            with self.assertRaises(PreemptionGuardError):
                verify_1bt_precondition(mock_rec, mock=False)

            # 3. Valid live receipt passes in live mode
            live_rec = root / "1bt_live.json"
            live_sha = write_finite_json_lf(live_rec, _make_1bt_receipt(is_mock=False, verdict="PASS"))
            ok_live = verify_1bt_precondition(live_rec, mock=False)
            self.assertEqual(ok_live["receipt_sha256"], live_sha)

            # 4. Disqualified alpha63 codec rejected
            a63_rec = root / "1bt_a63.json"
            write_finite_json_lf(a63_rec, _make_1bt_receipt(is_mock=False, verdict="PASS", codec_name="space_alpha_bijective_63"))
            with self.assertRaises(PreemptionGuardError):
                verify_1bt_precondition(a63_rec, mock=False)

            # 5. Failing verdict / immutable violation / Holm fail rejected
            bad_cases = [
                _make_1bt_receipt(is_mock=False, verdict="FAIL_GATE", passed=False),
                _make_1bt_receipt(is_mock=False, verdict="PASS", weights_immutable=False),
                _make_1bt_receipt(is_mock=False, verdict="PASS", controls_passed=False),
                _make_1bt_receipt(is_mock=False, verdict="PASS", clean_ni_passed=False),
                _make_1bt_receipt(is_mock=False, verdict="PASS", deg_gate_passed=False),
            ]
            for idx, payload in enumerate(bad_cases):
                bp = root / f"bad_{idx}.json"
                write_finite_json_lf(bp, payload)
                with self.assertRaises(PreemptionGuardError):
                    verify_1bt_precondition(bp, mock=False)

            # 6. Non-finite JSON rejected
            nf_path = root / "nan_1bt.json"
            nf_path.write_text('{"passed": true, "x": NaN}\n', encoding="utf-8")
            with self.assertRaises(PreemptionGuardError):
                verify_1bt_precondition(nf_path, mock=True)

            # 7. Wave-B DAG manifest & state: Q5 incomplete / halted / mismatched SHA rejected
            bt = lock_backend_tuple("cpu")
            man = build_default_wave_b_manifest(backend_tuple=bt)
            man_path = root / "manifest.json"
            write_finite_json_lf(man_path, man)

            st_incomplete = root / "state_incomplete.json"
            write_finite_json_lf(
                st_incomplete,
                {"halted": False, "backend_tuple": bt.to_dict(), "completed_stages": {"Q4": {"passed": True}}},
            )
            with self.assertRaises(PreemptionGuardError):
                verify_1bt_precondition(live_rec, mock=False, wave_b_manifest_path=man_path, wave_b_state_path=st_incomplete, expected_backend_tuple=bt)

            st_ok = root / "state_ok.json"
            write_finite_json_lf(
                st_ok,
                {
                    "halted": False,
                    "backend_tuple": bt.to_dict(),
                    "completed_stages": {"Q5": {"passed": True, "receipt_sha256": live_sha}},
                },
            )
            rep_dag = verify_1bt_precondition(
                live_rec, mock=False, wave_b_manifest_path=man_path, wave_b_state_path=st_ok, expected_backend_tuple=bt
            )
            self.assertTrue(rep_dag["wave_b_dag_checked"])

            # 8. Sealed blind64 path & SPENT confirm32 guards
            with self.assertRaises(SealedBlindAccessError):
                assert_not_blind64_path("runs/stage22_blind64/receipt.json")
            with self.assertRaises(SpentSplitError):
                assert_split_not_spent("stage22_atomic_confirm32")

    def test_oneshot_confirm128_lock_ledger_prevents_retries_and_second_rounds(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bt = lock_backend_tuple("cpu")
            lock_p = root / ONE_SHOT_LOCK_FILENAME
            ledger = Confirm128OneShotLedger(lock_p)

            # First reservation succeeds
            res = ledger.reserve_one_shot(
                precondition_receipt_sha256="a" * 64,
                frozen_dev_selection_sha256="b" * 64,
                frozen_arms=DEFAULT_FROZEN_CONFIRM_PAIR,
                frozen_seeds=(22100,),
                backend_tuple=bt,
                derangement_k=16,
                n_per_class=4,
                is_mock=True,
            )
            self.assertEqual(res["status"], "RESERVED_SPENT")
            self.assertFalse(res["k_shuffle_inflated"])
            self.assertEqual(res["effective_sample_size_roots"], 16)

            # Second reservation MUST fail closed immediately
            with self.assertRaises(Confirm128AlreadySpentError):
                ledger.reserve_one_shot(
                    precondition_receipt_sha256="a" * 64,
                    frozen_dev_selection_sha256="b" * 64,
                    frozen_arms=DEFAULT_FROZEN_CONFIRM_PAIR,
                    frozen_seeds=(22101,),
                    backend_tuple=bt,
                    derangement_k=16,
                    n_per_class=4,
                    is_mock=True,
                )

            # Even after ABORTED_SPENT terminal state, retry MUST fail closed
            fin = ledger.finalize(status="ABORTED_SPENT", summary_sha256=None, error_message="simulated abort")
            self.assertEqual(fin["status"], "ABORTED_SPENT")
            with self.assertRaises(Confirm128AlreadySpentError):
                ledger.reserve_one_shot(
                    precondition_receipt_sha256="a" * 64,
                    frozen_dev_selection_sha256="b" * 64,
                    frozen_arms=DEFAULT_FROZEN_CONFIRM_PAIR,
                    frozen_seeds=(22100,),
                    backend_tuple=bt,
                    derangement_k=16,
                    n_per_class=4,
                    is_mock=True,
                )

    def test_confirm128_requires_frozen_dev_selection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            r_1bt = root / "1bt.json"
            write_finite_json_lf(r_1bt, _make_1bt_receipt(is_mock=True))
            precond = verify_1bt_precondition(r_1bt, mock=True)
            bt = lock_backend_tuple("cpu")
            with self.assertRaises(DevSelectionMissingError):
                run_confirm128_oneshot(
                    out_dir=root / "q6_out",
                    precondition_report=precond,
                    backend_tuple=bt,
                    mock=True,
                )

    def test_q14_parity_and_q12_power_and_pgf_guards(self) -> None:
        q14 = run_q14_parity_and_clip_bundle(mock=True, device="cpu", dtype_str="float32")
        self.assertTrue(q14["passed"])
        self.assertTrue(q14["swiglu_fp32_fused_preserves_cross_term"])
        self.assertTrue(q14["batch_grad_parity_b4_all_passed"])
        self.assertTrue(q14["rslora_m6_match"])
        self.assertTrue(q14["l4_phase0_parity_passed"])
        self.assertIn("early_lora_unit_base", q14["swiglu_early_lora_unit_base"]["regime"])

        # Q12 power anti-inflation: K=16 MUST NOT inflate n=128 to 2048
        with self.assertRaises(ValueError):
            simulate_confirm128_power(Confirm128PowerConfig(inflate_k_as_n=True, n_mc=200))

        q12 = run_q12_power_simulation_bundle(n_mc=400, seed=22058)
        self.assertEqual(q12["effective_sample_size_roots"], 128)
        self.assertFalse(q12["k_shuffle_inflated_to_2048"])
        self.assertAlmostEqual(q12["zero_event_clopper_pearson_1s95"]["0/128"], 0.023132, places=4)

        # Re-signed Im-blind PGF null calibration role guard
        roots = build_stage22_r2_atomic_confirm128(n_per_class=4, split_name="test_pgf_roots", verify_oracles=False)
        dev_pgf = compute_q12_pgf_and_null_report(roots, 6, calibration_split_role="arm_selected_on_same_split")
        self.assertFalse(dev_pgf["calibrated"])
        self.assertFalse(dev_pgf["stats_v2_pgf_nulls"]["re_signed_im_blind"]["calibrated"])
        cf_pgf = compute_q12_pgf_and_null_report(roots, 6, calibration_split_role="independent_calibration")
        self.assertTrue(cf_pgf["calibrated"])
        self.assertTrue(cf_pgf["stats_v2_pgf_nulls"]["re_signed_im_blind"]["calibrated"])

    def test_k16_split_locked_shuffle_rejects_inflation_and_arm_tag_drift(self) -> None:
        roots = build_stage22_r2_atomic_confirm128(n_per_class=4, split_name="test_k16_split", verify_oracles=False)
        _, man_a = build_locked_k16_derangements(roots, split_tag="test_k16_split", k=16)
        _, man_b = build_locked_k16_derangements(roots, split_tag="test_k16_split", k=16)
        self.assertEqual(man_a["derangement_set_sha256"], man_b["derangement_set_sha256"])

        base_plan = {
            "root_ids": [r.root_id for r in roots],
            "layer_ids": [3, 7, 11, 15],
            "shuffle_derangement_hashes": [f"{i:064x}" for i in range(16)],
            "shuffle_rng_tag": f"test_k16_split::{man_a['derangement_set_sha256']}",
            "claimed_effective_n": len(roots),
        }
        ok = verify_split_locked_shuffle_plan(
            {"m2_act": dict(base_plan), "m6_act": dict(base_plan)},
            expected_n_roots=len(roots),
            expected_k_shuffles=16,
        )
        self.assertTrue(ok["aligned"])
        self.assertEqual(ok["effective_sample_size_roots"], len(roots))
        self.assertFalse(ok["k_shuffle_inflated"])

        inflated = dict(base_plan, claimed_effective_n=len(roots) * 16)
        with self.assertRaises(ValueError):
            verify_split_locked_shuffle_plan(
                {"m2_act": dict(base_plan), "m6_act": inflated},
                expected_n_roots=len(roots),
                expected_k_shuffles=16,
            )

        drifted = dict(base_plan, shuffle_rng_tag="m6_act_custom_tag")
        with self.assertRaises(ValueError):
            verify_split_locked_shuffle_plan(
                {"m2_act": dict(base_plan), "m6_act": drifted},
                expected_n_roots=len(roots),
                expected_k_shuffles=16,
            )

    def test_herm16_trigger_logic_and_segregation(self) -> None:
        self.assertFalse(evaluate_herm16_trigger({"m2_stalled_for_herm16_trigger": False})["should_run"])
        self.assertTrue(evaluate_herm16_trigger({"m2_stalled_for_herm16_trigger": True})["should_run"])
        self.assertTrue(evaluate_herm16_trigger({"m2_stalled_for_herm16_trigger": False}, force_upper_bound=True)["should_run"])

        with tempfile.TemporaryDirectory() as td:
            out_p = Path(td)
            skipped = run_conditional_herm16_knockin(
                confirm_summary={"m2_stalled_for_herm16_trigger": False},
                out_dir=out_p,
                backend_tuple=lock_backend_tuple("cpu"),
                mock=True,
                force_upper_bound=False,
            )
            self.assertFalse(skipped["executed"])
            self.assertEqual(skipped["regime"], "B-Cont-Fixed-Herm16")
            self.assertFalse(skipped["confirm128_reused"])

    def test_full_mock_e2e_pipeline_and_second_shot_refusal(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            r_1bt = root / "1bt_mock.json"
            write_finite_json_lf(r_1bt, _make_1bt_receipt(is_mock=True, verdict="PASS_MOCK_DIAGNOSTIC"))
            out_dir = root / "waveb_q6_run"

            # Spy verifying dev screening NEVER touches confirm128 split!
            orig_builder = build_stage22_r2_atomic_confirm128
            splits_seen_in_dev: list[str] = []

            def _spy_builder(*args, **kwargs):
                sn = kwargs.get("split_name", S22R2_CONFIRM_SPLIT_NAME)
                splits_seen_in_dev.append(sn)
                return orig_builder(*args, **kwargs)

            with unittest_mock.patch(
                "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline.build_stage22_r2_atomic_confirm128",
                side_effect=_spy_builder,
            ):
                receipt = run_full_waveb_q6_pipeline(
                    receipt_1bt_path=r_1bt,
                    out_dir=out_dir,
                    device="cpu",
                    dtype_str="float32",
                    mock=True,
                    steps_override=1,
                    power_mc_n=250,
                    mock_num_layers=2,
                )

            self.assertEqual(receipt["glue_spec_id"], GLUE_SPEC_ID)
            self.assertTrue(receipt["q14_parity_passed"])
            self.assertFalse(receipt["q12_k_shuffle_inflated"])
            self.assertEqual(receipt["q12_power_mc_effective_n"], 128)
            self.assertEqual(receipt["dev_screening_arms"], list(DEV_SCREENING_ARMS))
            self.assertEqual(receipt["dev_screening_split"], DEV_SPLIT_NAME)
            self.assertFalse(receipt["dev_confirm128_touched"])
            self.assertEqual(receipt["confirm128_split"], S22R2_CONFIRM_SPLIT_NAME)
            self.assertEqual(receipt["confirm128_effective_n"], 16)
            self.assertEqual(receipt["confirm128_k_shuffles"], 16)
            self.assertTrue(receipt["confirm128_certified_global_supremum"])
            self.assertFalse(receipt["q14_live_6criterion_certified"])
            self.assertEqual(receipt["blind64_status"], "HOLD_BLIND_SEALED_UNTOUCHED")
            self.assertEqual(receipt["confirm32_status"], "SPENT")

            # Verify split execution order: dev32 before confirm128, herm16 on disjoint split
            self.assertIn(DEV_SPLIT_NAME, splits_seen_in_dev)
            self.assertEqual(splits_seen_in_dev.count(S22R2_CONFIRM_SPLIT_NAME), 1)
            idx_dev = splits_seen_in_dev.index(DEV_SPLIT_NAME)
            idx_cf = splits_seen_in_dev.index(S22R2_CONFIRM_SPLIT_NAME)
            self.assertLess(idx_dev, idx_cf)
            if receipt["herm16_executed"]:
                self.assertIn(HERM16_DIAG_SPLIT_NAME, splits_seen_in_dev)

            # Verify one-shot lock exists and blocks ANY subsequent confirm128 invocation!
            self.assertTrue((out_dir / ONE_SHOT_LOCK_FILENAME).is_file())
            self.assertTrue((out_dir / FROZEN_DEV_SELECTION_FILENAME).is_file())
            lock_data, _ = read_finite_json(out_dir / ONE_SHOT_LOCK_FILENAME)
            self.assertEqual(lock_data["status"], "COMPLETED_SPENT")

            precond = verify_1bt_precondition(r_1bt, mock=True)
            with self.assertRaises(Confirm128AlreadySpentError):
                run_confirm128_oneshot(
                    out_dir=out_dir,
                    precondition_report=precond,
                    backend_tuple=lock_backend_tuple("cpu"),
                    mock=True,
                )

            # Verify ALL emitted JSON / JSONL files are pure LF, UTF-8 no BOM, strictly finite
            for fp in sorted(out_dir.rglob("*")):
                if not fp.is_file() or fp.suffix not in (".json", ".jsonl"):
                    continue
                raw = fp.read_bytes()
                self.assertNotIn(b"\r\n", raw, f"CRLF found in {fp.name}")
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM found in {fp.name}")
                if fp.suffix == ".json":
                    read_finite_json(fp)
                else:
                    for line in raw.decode("utf-8").splitlines():
                        if line.strip():
                            json.loads(line, parse_constant=lambda t: (_ for _ in ()).throw(ValueError(t)))

            # Verify unstripped per_root_predictions.jsonl exists for confirm128 arms
            m2_jsonl = out_dir / "confirm128_oneshot" / "m2_act_s22100" / "per_root_predictions.jsonl"
            m6_jsonl = out_dir / "confirm128_oneshot" / "m6_act_s22100" / "per_root_predictions.jsonl"
            self.assertTrue(m2_jsonl.is_file())
            self.assertTrue(m6_jsonl.is_file())
            lines = [json.loads(ln) for ln in m2_jsonl.read_text(encoding="utf-8").splitlines() if ln.strip()]
            self.assertEqual(len(lines), 16)
            self.assertEqual(len(lines[0]["delta_shuf_k16"]), 16)

    def test_preflight_cli_and_hygiene_helpers(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            out_pre = root / "preflight.json"
            rc = glue_main(["preflight", "--mock", "--out", str(out_pre)])
            self.assertEqual(rc, 0)
            pre, _ = read_finite_json(out_pre)
            self.assertTrue(pre["passed"])
            self.assertTrue(pre["wave_b_manifest_valid"])
            self.assertTrue(pre["confirm32_spent_blocked"])
            self.assertTrue(all(pre["frontend_i1_i6_passed"].values()))
            self.assertEqual(pre["q12_effective_n"], 128)
            self.assertFalse(pre["q12_k_shuffle_inflated"])

            # Verify finite JSON writer rejects NaN/Infinity
            with self.assertRaises(ValueError):
                write_finite_json_lf(root / "bad_nan.json", {"v": math.nan})
            with self.assertRaises(ValueError):
                write_finite_json_lf(root / "bad_inf.json", {"v": math.inf})

    def test_negctrl_a_missing_or_mock_e1_or_q0_q5_piggyback_blocks_confirm128_spy_zero(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bt = lock_backend_tuple("cpu")
            r_1bt = root / "1bt_live.json"
            q5_sha = write_finite_json_lf(r_1bt, _make_1bt_receipt(is_mock=False, verdict="PASS"))
            precond = verify_1bt_precondition(r_1bt, mock=False, expected_backend_tuple=bt)
            out_dir = root / "q6_out"
            write_finite_json_lf(
                out_dir / FROZEN_DEV_SELECTION_FILENAME,
                _make_valid_dev_selection(precond_sha=q5_sha, backend_tuple_dict=bt.to_dict(), is_mock=False),
            )

            with (
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline._train_and_eval_r2_arm_on_split"
                ) as spy_eval,
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline.build_stage22_r2_atomic_confirm128"
                ) as spy_build,
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline.run_q14_parity_and_clip_bundle"
                ) as spy_q14,
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline.run_exploratory_dev_screening"
                ) as spy_dev,
            ):
                # 1. Missing E1 receipt in live mode (direct confirm128 & full pipeline)
                with self.assertRaises(E1AuthorizationError):
                    run_confirm128_oneshot(out_dir=out_dir, precondition_report=precond, backend_tuple=bt, mock=False)
                with self.assertRaises(E1AuthorizationError):
                    run_full_waveb_q6_pipeline(receipt_1bt_path=r_1bt, out_dir=out_dir, mock=False)

                # 2. Non-existent / mock / unauthorized / bad-status E1 receipts
                missing_p = root / "e1_missing.json"
                with self.assertRaises(E1AuthorizationError):
                    run_confirm128_oneshot(
                        out_dir=out_dir,
                        precondition_report=precond,
                        backend_tuple=bt,
                        mock=False,
                        e1_auth_receipt_path=missing_p,
                    )

                bad_auth_payloads = [
                    _make_e1_auth_receipt(q5_sha, is_mock=True),
                    _make_e1_auth_receipt(q5_sha, e1_authorized=False),
                    _make_e1_auth_receipt(q5_sha, e1_sixpack_verified=False),
                    _make_e1_auth_receipt(q5_sha, confirm32="OPEN"),
                    _make_e1_auth_receipt(q5_sha, blind64="UNSEALED"),
                    _make_e1_auth_receipt(q5_sha, blind128_v2_status="CREATED"),
                    _make_e1_auth_receipt("f" * 64),
                    _make_e1_auth_receipt(q5_sha, q6_budget_locked=False),
                    {**_make_e1_auth_receipt(q5_sha), "is_mock": "false"},
                ]
                for idx, payload in enumerate(bad_auth_payloads):
                    ep = root / f"e1_bad_{idx}.json"
                    write_finite_json_lf(ep, payload)
                    with self.assertRaises(E1AuthorizationError, msg=f"bad_auth_{idx}"):
                        run_confirm128_oneshot(
                            out_dir=out_dir,
                            precondition_report=precond,
                            backend_tuple=bt,
                            mock=False,
                            e1_auth_receipt_path=ep,
                        )

                # 3. Dot #59 Choice A: Q0-Q5 piggybacking strictly rejected
                piggyback_payloads = [
                    _make_e1_auth_receipt(q5_sha, piggyback_in_q0_q5_session=True),
                    _make_e1_auth_receipt(q5_sha, pre_authorized_in_q0_q5=True),
                    _make_e1_auth_receipt(q5_sha, l4_released_after_q5=False),
                    _make_e1_auth_receipt(q5_sha, session_scope="Q0-Q5"),
                    _make_e1_auth_receipt(q5_sha, q0_q5_session_id="same_sid", q6_session_id="same_sid"),
                ]
                for idx, payload in enumerate(piggyback_payloads):
                    ep = root / f"e1_piggy_{idx}.json"
                    write_finite_json_lf(ep, payload)
                    with self.assertRaises(SessionIsolationError, msg=f"piggy_{idx}"):
                        run_confirm128_oneshot(
                            out_dir=out_dir,
                            precondition_report=precond,
                            backend_tuple=bt,
                            mock=False,
                            e1_auth_receipt_path=ep,
                        )

                valid_e1 = root / "e1_valid.json"
                write_finite_json_lf(valid_e1, _make_e1_auth_receipt(q5_sha))
                for wb_st in (
                    {"q0_q5_session_active": True},
                    {"active_session_scope": "Q0-Q5"},
                    {"session_id": "sess_post_e1_q6_001"},
                ):
                    with self.assertRaises(SessionIsolationError):
                        run_confirm128_oneshot(
                            out_dir=out_dir,
                            precondition_report=precond,
                            backend_tuple=bt,
                            mock=False,
                            e1_auth_receipt_path=valid_e1,
                            wave_b_state=wb_st,
                        )

                self.assertEqual(spy_eval.call_count, 0)
                self.assertEqual(spy_build.call_count, 0)
                self.assertEqual(spy_q14.call_count, 0)
                self.assertEqual(spy_dev.call_count, 0)
                self.assertFalse((out_dir / ONE_SHOT_LOCK_FILENAME).exists())

    def test_negctrl_b_i1_i6_f_evil_and_dev_invariants_block_confirm128_spy_zero(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bt = lock_backend_tuple("cpu")
            r_1bt = root / "1bt_live.json"
            q5_sha = write_finite_json_lf(r_1bt, _make_1bt_receipt(is_mock=False, verdict="PASS"))
            precond = verify_1bt_precondition(r_1bt, mock=False, expected_backend_tuple=bt)
            e1_p = root / "e1_live.json"
            write_finite_json_lf(e1_p, _make_e1_auth_receipt(q5_sha))

            # Sub-case 1: Real F_evil discrete Z4 axis-snapping caught by audit_anti_cheat_invariants_i1_i6
            def _f_evil_audit(frontend, **kwargs):
                def f_evil_snap(tbl: torch.Tensor) -> torch.Tensor:
                    t = tbl.clone()
                    p = t[:, 20:24]
                    for r_idx in range(4, 10):
                        re0, im0 = float(p[r_idx, 0].item()), float(p[r_idx, 1].item())
                        mag = math.hypot(re0, im0)
                        if mag > 0.0:
                            sn = (mag if re0 >= 0 else -mag, 0.0) if abs(re0) >= abs(im0) else (0.0, mag if im0 >= 0 else -mag)
                            t[r_idx, 20:24] = torch.tensor([sn[0], sn[1], sn[0], sn[1]], dtype=torch.float32)
                    return frontend.lift_u24_direct(t)

                return real_audit_i1_i6(frontend, map_fn_override=f_evil_snap, **kwargs)

            out_evil = root / "q6_evil"
            r_mock = root / "1bt_mock.json"
            write_finite_json_lf(r_mock, _make_1bt_receipt(is_mock=True, verdict="PASS_MOCK_DIAGNOSTIC"))
            precond_mock = verify_1bt_precondition(r_mock, mock=True, expected_backend_tuple=bt)
            with (
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline.audit_anti_cheat_invariants_i1_i6",
                    side_effect=_f_evil_audit,
                ),
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline.run_confirm128_oneshot"
                ) as spy_cf,
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline._eval_panel_full_records"
                ) as spy_panel,
            ):
                with self.assertRaises(AntiCheatVetoError):
                    run_exploratory_dev_screening(
                        out_dir=out_evil,
                        precondition_report=precond_mock,
                        backend_tuple=bt,
                        mock=True,
                        steps_override=1,
                        mock_num_layers=2,
                    )
                self.assertEqual(spy_cf.call_count, 0)
                self.assertEqual(spy_panel.call_count, 0)
                self.assertFalse((out_evil / ONE_SHOT_LOCK_FILENAME).exists())

            # Sub-case 2: Tampered dev invariants MUST raise DevInvariantGateError BEFORE confirm128 evaluator
            out_inv = root / "q6_inv"
            def _mut_sel(fn):
                d = _make_valid_dev_selection(precond_sha=q5_sha, backend_tuple_dict=bt.to_dict(), is_mock=False)
                fn(d)
                return d

            tampered_cases = [
                ("f_evil_i1_i6", _mut_sel(lambda d: d["arm_summaries"]["m2_act"].__setitem__("i1_i6_passed", False))),
                ("f_evil_i6_flag", _mut_sel(lambda d: d["arm_summaries"]["m6_act"].__setitem__("i1_i6_evil_passed", False))),
                ("k16_unbalanced", _mut_sel(lambda d: d["derangement_balance_audit"].__setitem__("phase_mod2_balanced_all_k", False))),
                ("k16_inflated_2048", _mut_sel(lambda d: d["shuffle_alignment"].__setitem__("effective_sample_size_roots", 16 * 16))),
                ("dev_pgf_calibrated", _mut_sel(lambda d: d["arm_summaries"]["m2_act"].__setitem__("pgf_calibrated", True))),
                ("m2_m6_param_mismatch", _mut_sel(lambda d: d["active_param_counts_4b"].__setitem__("M6-act", 9999999))),
                ("ctrl_event_nonzero", _mut_sel(lambda d: d["arm_summaries"]["m2_act"].__setitem__("power_68_events", 1))),
                ("mock_dev_in_live", _mut_sel(lambda d: d.__setitem__("is_mock", True))),
            ]
            with (
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline._train_and_eval_r2_arm_on_split"
                ) as spy_eval,
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline.build_stage22_r2_atomic_confirm128"
                ) as spy_build,
            ):
                for label, bad_sel in tampered_cases:
                    write_finite_json_lf(out_inv / FROZEN_DEV_SELECTION_FILENAME, bad_sel)
                    with self.assertRaises(DevInvariantGateError, msg=label):
                        run_confirm128_oneshot(
                            out_dir=out_inv,
                            precondition_report=precond,
                            backend_tuple=bt,
                            mock=False,
                            e1_auth_receipt_path=e1_p,
                        )
                self.assertEqual(spy_eval.call_count, 0)
                self.assertEqual(spy_build.call_count, 0)
                self.assertFalse((out_inv / ONE_SHOT_LOCK_FILENAME).exists())

    def test_negctrl_c_spent_confirm128_lock_blocks_confirm128_spy_zero(self) -> None:
        bt = lock_backend_tuple("cpu")
        for lock_rel in (
            Path(ONE_SHOT_LOCK_FILENAME),
            Path(CONFIRM128_LOCK_ALIAS_FILENAME),
            Path("confirm128_oneshot") / CONFIRM128_LOCK_ALIAS_FILENAME,
        ):
            for lock_status in ("COMPLETED_SPENT", "ABORTED_SPENT"):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    r_1bt = root / "1bt_live.json"
                    q5_sha = write_finite_json_lf(r_1bt, _make_1bt_receipt(is_mock=False, verdict="PASS"))
                    precond = verify_1bt_precondition(r_1bt, mock=False, expected_backend_tuple=bt)
                    e1_p = root / "e1_live.json"
                    write_finite_json_lf(e1_p, _make_e1_auth_receipt(q5_sha))
                    out_dir = root / "q6_spent"
                    write_finite_json_lf(
                        out_dir / FROZEN_DEV_SELECTION_FILENAME,
                        _make_valid_dev_selection(precond_sha=q5_sha, backend_tuple_dict=bt.to_dict(), is_mock=False),
                    )
                    write_finite_json_lf(
                        out_dir / lock_rel,
                        {"schema": "EMFF-CONFIRM128-ONESHOT-LEDGER-V1", "status": lock_status},
                    )

                    with (
                        unittest_mock.patch(
                            "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline._train_and_eval_r2_arm_on_split"
                        ) as spy_eval,
                        unittest_mock.patch(
                            "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline.build_stage22_r2_atomic_confirm128"
                        ) as spy_build,
                    ):
                        with self.assertRaises(Confirm128AlreadySpentError, msg=f"{lock_rel}:{lock_status}"):
                            run_confirm128_oneshot(
                                out_dir=out_dir,
                                precondition_report=precond,
                                backend_tuple=bt,
                                mock=False,
                                e1_auth_receipt_path=e1_p,
                            )
                        with self.assertRaises(Confirm128AlreadySpentError, msg=f"full:{lock_rel}:{lock_status}"):
                            run_full_waveb_q6_pipeline(
                                receipt_1bt_path=r_1bt,
                                e1_auth_receipt_path=e1_p,
                                out_dir=out_dir,
                                mock=False,
                            )
                        self.assertEqual(spy_eval.call_count, 0)
                        self.assertEqual(spy_build.call_count, 0)

    def test_negctrl_d_confirm32_requested_blocks_confirm128_spy_zero(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bt = lock_backend_tuple("cpu")
            r_1bt = root / "1bt_live.json"
            q5_sha = write_finite_json_lf(r_1bt, _make_1bt_receipt(is_mock=False, verdict="PASS"))
            precond = verify_1bt_precondition(r_1bt, mock=False, expected_backend_tuple=bt)
            e1_p = root / "e1_live.json"
            write_finite_json_lf(e1_p, _make_e1_auth_receipt(q5_sha))
            out_dir = root / "q6_c32"
            write_finite_json_lf(
                out_dir / FROZEN_DEV_SELECTION_FILENAME,
                _make_valid_dev_selection(precond_sha=q5_sha, backend_tuple_dict=bt.to_dict(), is_mock=False),
            )

            with (
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline._train_and_eval_r2_arm_on_split"
                ) as spy_eval,
                unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline.build_stage22_r2_atomic_confirm128"
                ) as spy_build,
            ):
                for bad_split in ("stage22_atomic_confirm32", "confirm32", DEV_SPLIT_NAME):
                    with self.assertRaises(RequestedSplitForbiddenError, msg=bad_split):
                        run_confirm128_oneshot(
                            out_dir=out_dir,
                            precondition_report=precond,
                            backend_tuple=bt,
                            mock=False,
                            e1_auth_receipt_path=e1_p,
                            target_split=bad_split,
                        )
                    with self.assertRaises(RequestedSplitForbiddenError, msg=f"full:{bad_split}"):
                        run_full_waveb_q6_pipeline(
                            receipt_1bt_path=r_1bt,
                            e1_auth_receipt_path=e1_p,
                            out_dir=out_dir,
                            mock=False,
                            target_split=bad_split,
                        )
                for blind_split in ("stage22_blind64", "stage22_blind128_v2"):
                    with self.assertRaises(SealedBlindAccessError, msg=blind_split):
                        run_confirm128_oneshot(
                            out_dir=out_dir,
                            precondition_report=precond,
                            backend_tuple=bt,
                            mock=False,
                            e1_auth_receipt_path=e1_p,
                            target_split=blind_split,
                        )
                self.assertEqual(spy_eval.call_count, 0)
                self.assertEqual(spy_build.call_count, 0)
                self.assertFalse((out_dir / ONE_SHOT_LOCK_FILENAME).exists())

    def test_certified_bnb_supremum_control_events_and_live_n128_gate(self) -> None:
        # 1. Certified BnB global supremum verifier accepts real F1 output & rejects uncertified/inflated
        a_ok = [1] * 100 + [0] * 28
        b_ok = [1] * 60 + [0] * 68
        real_uncond = exact_unconditional_paired_diff_test(a_ok, b_ok, margin=0.0, alpha=0.05, compute_ci=False)
        cert_ok = _verify_certified_uncond_result(real_uncond, label="test_128", expected_n_roots=128)
        self.assertTrue(cert_ok["certified_global_supremum"])
        self.assertEqual(cert_ok["n_roots"], 128)

        for bad_patch in (
            {"certified_global_supremum": False},
            {"bnb_converged": False},
            {"bound_method": "finite_grid_max"},
            {"n_roots": 128 * 16},
            {"certification_gap": 0.5},
        ):
            with self.assertRaises(StatisticalCertificationError):
                _verify_certified_uncond_result({**real_uncond, **bad_patch}, label="bad", expected_n_roots=128)

        # 2. Live Q14 parity receipt guard rejects synthetic CPU FP32 substitution in live mode
        bt = lock_backend_tuple("cpu")
        with self.assertRaises(PreemptionGuardError):
            verify_live_q14_parity_receipt(None, expected_backend_tuple=bt, mock=False)
        with tempfile.TemporaryDirectory() as td:
            syn_p = Path(td) / "syn_parity.json"
            write_finite_json_lf(
                syn_p,
                {
                    "schema": "stage22_live_host_6criterion_parity_v1",
                    "all_passed": True,
                    "is_mock": False,
                    "synthetic_cpu_only": True,
                    "backend_tuple": bt.to_dict(),
                },
            )
            with self.assertRaises(PreemptionGuardError):
                verify_live_q14_parity_receipt(syn_p, expected_backend_tuple=bt, mock=False)

        # 3. Control-event detector catches whole-root hits, twin-cache mismatch, and twin-output leak
        roots = build_stage22_r2_atomic_confirm128(n_per_class=4, split_name="test_ctrl_ev", verify_oracles=False)
        clean_recs = [
            {
                "root_id": r.root_id,
                "a_parent_cache_sha256": "same",
                "b_parent_cache_sha256": "same",
                "a_ids": [1, 6],
                "b_ids": [1, 6],
                "a_legal": True,
                "b_legal": True,
                "a_parsed": r.query_a.truth_output,
                "b_parsed": "OTHER",
                "strict_correct": False,
            }
            for r in roots
        ]
        ev_clean, diag_clean = _build_mode_control_root_events(roots, clean_recs, cache_intact=True)
        self.assertFalse(any(ev_clean.values()))
        self.assertEqual(diag_clean["single_side_truth_hit_diag_count"], len(roots))

        dirty_recs = [dict(x) for x in clean_recs]
        dirty_recs[0]["b_parent_cache_sha256"] = "leaked"
        dirty_recs[1]["b_ids"] = [2, 6]
        dirty_recs[2]["strict_correct"] = True
        ev_dirty, diag_dirty = _build_mode_control_root_events(roots, dirty_recs, cache_intact=True)
        self.assertEqual(sum(ev_dirty.values()), 3)
        self.assertEqual(diag_dirty["twin_cache_mismatch_count"], 1)
        self.assertEqual(diag_dirty["twin_output_mismatch_count"], 1)
        self.assertEqual(diag_dirty["strict_whole_root_hit_count"], 1)

        # 4. Live confirm128 (n=128 strictly un-inflated!) with clean vs single-root-leaked control
        def _run_stubbed_live_confirm(leak_m6_control: bool) -> dict:
            with tempfile.TemporaryDirectory() as td:
                root = Path(td)
                r_1bt = root / "1bt_live.json"
                q5_sha = write_finite_json_lf(r_1bt, _make_1bt_receipt(is_mock=False, verdict="PASS"))
                precond = verify_1bt_precondition(r_1bt, mock=False, expected_backend_tuple=bt)
                e1_p = root / "e1_live.json"
                write_finite_json_lf(e1_p, _make_e1_auth_receipt(q5_sha))
                out_dir = root / "q6_live"
                write_finite_json_lf(
                    out_dir / FROZEN_DEV_SELECTION_FILENAME,
                    _make_valid_dev_selection(precond_sha=q5_sha, backend_tuple_dict=bt.to_dict(), is_mock=False),
                )

                def _stub_arm_eval(**kwargs):
                    ak = kwargs["arm_key"]
                    ev_roots = kwargs["eval_roots"]
                    is_a = ak == "m2_act"
                    rids = [r.root_id for r in ev_roots]
                    odds = [bool(r.query_a.meta.get("is_odd_parity", False)) for r in ev_roots]
                    p_ev = {rid: False for rid in rids}
                    n_ev = {rid: False for rid in rids}
                    if leak_m6_control and not is_a:
                        n_ev[rids[0]] = True
                    return {
                        "arm_key": ak,
                        "invariants_i1_i6": {"passed": True},
                        "bypass_passed": True,
                        "cache_intact_all": True,
                        "sign_strict_pass": 30 if is_a else 10,
                        "phase_im_pure_strict_pass": 15 if is_a else 4,
                        "jump_localize_only_strict_pass": 16 if is_a else 14,
                        "sign_delta_mean": 3.0 if is_a else 0.2,
                        "phase_im_pure_delta_mean": 3.0 if is_a else 0.2,
                        "uv_flip": {"flip_rate": 0.95 if is_a else 0.40},
                        "equivariance": {"alias_eq_rate": 1.0, "option_remap_eq_rate": 1.0},
                        "shuffle_plan_descriptor": {
                            "root_ids": rids,
                            "layer_ids": [3, 7, 11, 15],
                            "shuffle_derangement_hashes": [f"{i:064x}" for i in range(16)],
                            "shuffle_rng_tag": f"{S22R2_CONFIRM_SPLIT_NAME}::{kwargs['precomputed_derangements'][1]['derangement_set_sha256']}",
                            "claimed_effective_n": len(rids),
                        },
                        "_per_root_deltas": [3.0 if is_a else 0.0 for _ in rids],
                        "_per_root_hits": [1 if is_a else 0 for _ in rids],
                        "_per_root_ids": rids,
                        "_per_root_odd": odds,
                        "_power_68_root_events": p_ev,
                        "_null_68_root_events": n_ev,
                    }

                with unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline._train_and_eval_r2_arm_on_split",
                    side_effect=_stub_arm_eval,
                ):
                    return run_confirm128_oneshot(
                        out_dir=out_dir,
                        precondition_report=precond,
                        backend_tuple=bt,
                        mock=False,
                        confirm_seeds=(22100, 22101),
                        e1_auth_receipt_path=e1_p,
                    )

        clean_sum = _run_stubbed_live_confirm(leak_m6_control=False)
        self.assertEqual(clean_sum["n_roots_effective"], 128)
        self.assertFalse(clean_sum["k_shuffle_inflated_to_2048"])
        self.assertTrue(clean_sum["statistical_certification"]["certified_global_supremum"])
        self.assertEqual(clean_sum["independent_control_events"]["union_all_controls"]["n_independent_roots"], 128)
        self.assertEqual(clean_sum["independent_control_events"]["union_all_controls"]["k_events"], 0)
        self.assertTrue(clean_sum["hard_vetoes_passed"])
        self.assertEqual(clean_sum["verdict"], "PASS_NATIVE_CONJUGATION")

        leak_sum = _run_stubbed_live_confirm(leak_m6_control=True)
        self.assertEqual(leak_sum["independent_control_events"]["union_all_controls"]["n_independent_roots"], 128)
        self.assertEqual(leak_sum["independent_control_events"]["union_all_controls"]["k_events"], 1)
        self.assertFalse(leak_sum["independent_control_events"]["union_all_controls"]["controls_passed"])
        self.assertFalse(leak_sum["hard_vetoes_passed"])
        self.assertEqual(leak_sum["verdict"], "FAIL_CONTROLS")

    def test_p0_9_opt_remap_semantic_ruling_m3_thresholds_lru32_and_live_q5_q14_bridge(self) -> None:
        """Prove semantic opt_remap_eq (1.0 oracle / 0.0 'A'-memorizer), M-3 thresholds, LRU=32, & live Q5->Q6."""
        # 1. Explicit-denominator Ruling M-3 thresholds & Q6 LRU=32
        self.assertEqual(CONFIRM_SIGN_MIN_PASS_32, 15)
        self.assertEqual(CONFIRM_PHASE_IM_MIN_PASS_16, 7)
        self.assertEqual(CONFIRM_JUMP_LOC_MIN_PASS_16, 12)
        self.assertEqual(HERM16_REFUTE_PHASE_IM_8, 3)
        self.assertEqual(Q6_SHARED_LRU_SIZE, 32)

        # 2. Semantic opt_remap_eq: oracle -> 1.00, constant-'A' memorizer -> 0.00, illegal -> 0.00
        roots = build_stage22_r2_atomic_confirm128(n_per_class=4, split_name="test_opt_remap_sem", verify_oracles=True)
        _, opt_roots = build_r2_equivariance_roots(roots)
        self.assertGreater(len(opt_roots), 0)

        oracle_full = [
            {
                "root_id": r.root_id,
                "a_legal": True,
                "b_legal": True,
                "a_parsed": r.query_a.truth_output,
                "b_parsed": r.query_b.truth_output,
            }
            for r in roots
        ]
        oracle_opt = [
            {
                "root_id": r.root_id,
                "a_legal": True,
                "b_legal": True,
                "a_parsed": r.query_a.truth_output,
                "b_parsed": r.query_b.truth_output,
            }
            for r in opt_roots
        ]
        hits_or, tot_or, rate_or = compute_option_remap_equivariance_rate(roots, oracle_full, opt_roots, oracle_opt)
        self.assertEqual(hits_or, tot_or)
        self.assertEqual(rate_or, 1.0)

        const_a_full = [
            {"root_id": r.root_id, "a_legal": True, "b_legal": True, "a_parsed": "A", "b_parsed": "A"}
            for r in roots
        ]
        const_a_opt = [
            {"root_id": r.root_id, "a_legal": True, "b_legal": True, "a_parsed": "A", "b_parsed": "A"}
            for r in opt_roots
        ]
        hits_mem, tot_mem, rate_mem = compute_option_remap_equivariance_rate(roots, const_a_full, opt_roots, const_a_opt)
        self.assertEqual(tot_mem, tot_or)
        self.assertEqual(hits_mem, 0)
        self.assertEqual(rate_mem, 0.0)

        bad_illegal_opt = [
            {"root_id": r.root_id, "a_legal": False, "b_legal": True, "a_parsed": r.query_a.truth_output, "b_parsed": r.query_b.truth_output}
            for r in opt_roots
        ]
        self.assertEqual(
            compute_option_remap_equivariance_rate(roots, oracle_full, opt_roots, bad_illegal_opt)[2],
            0.0,
        )

        # 3. Ruling M-3 12/16 JUMP_LOC threshold passes at 12/16 and fails at 11/16 (fixing 15/16 cliff!)
        bt = lock_backend_tuple("cpu")
        for jump_hits, exp_pass in ((12, True), (11, False)):
            with tempfile.TemporaryDirectory() as td:
                root = Path(td)
                r_1bt = root / "1bt_live.json"
                q5_sha = write_finite_json_lf(r_1bt, _make_1bt_receipt(is_mock=False, verdict="PASS"))
                precond = verify_1bt_precondition(r_1bt, mock=False, expected_backend_tuple=bt)
                e1_p = root / "e1_live.json"
                write_finite_json_lf(e1_p, _make_e1_auth_receipt(q5_sha, blind128_v2_status="UNMINTED_UNTOUCHED"))
                out_dir = root / f"q6_jump_{jump_hits}"
                write_finite_json_lf(
                    out_dir / FROZEN_DEV_SELECTION_FILENAME,
                    _make_valid_dev_selection(precond_sha=q5_sha, backend_tuple_dict=bt.to_dict(), is_mock=False),
                )

                def _stub_jump(**kwargs):
                    ak = kwargs["arm_key"]
                    ev_roots = kwargs["eval_roots"]
                    is_a = ak == "m2_act"
                    rids = [r.root_id for r in ev_roots]
                    odds = [bool(r.query_a.meta.get("is_odd_parity", False)) for r in ev_roots]
                    return {
                        "arm_key": ak,
                        "invariants_i1_i6": {"passed": True},
                        "bypass_passed": True,
                        "cache_intact_all": True,
                        "sign_strict_pass": 15 if is_a else 10,
                        "phase_im_pure_strict_pass": 7 if is_a else 4,
                        "jump_localize_only_strict_pass": jump_hits if is_a else 10,
                        "sign_delta_mean": 3.0 if is_a else 0.2,
                        "phase_im_pure_delta_mean": 3.0 if is_a else 0.2,
                        "uv_flip": {"flip_rate": 0.90 if is_a else 0.40},
                        "equivariance": {"alias_eq_rate": 0.95, "option_remap_eq_rate": 0.95},
                        "shuffle_plan_descriptor": {
                            "root_ids": rids,
                            "layer_ids": [3, 7, 11, 15],
                            "shuffle_derangement_hashes": [f"{i:064x}" for i in range(16)],
                            "shuffle_rng_tag": f"{S22R2_CONFIRM_SPLIT_NAME}::{kwargs['precomputed_derangements'][1]['derangement_set_sha256']}",
                            "claimed_effective_n": len(rids),
                        },
                        "_per_root_deltas": [2.5 if is_a else 0.0 for _ in rids],
                        "_per_root_hits": [1 if is_a else 0 for _ in rids],
                        "_per_root_ids": rids,
                        "_per_root_odd": odds,
                        "_power_68_root_events": {rid: False for rid in rids},
                        "_null_68_root_events": {rid: False for rid in rids},
                    }

                with unittest_mock.patch(
                    "research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline._train_and_eval_r2_arm_on_split",
                    side_effect=_stub_jump,
                ):
                    cf_sum = run_confirm128_oneshot(
                        out_dir=out_dir,
                        precondition_report=precond,
                        backend_tuple=bt,
                        mock=False,
                        confirm_seeds=(22100,),
                        e1_auth_receipt_path=e1_p,
                    )
                self.assertEqual(cf_sum["arm_a_passes_native_conjugation"], exp_pass)

        # 4. Native live Q5 Wave-B receipt, UNMINTED_UNTOUCHED/NOT_CREATED_UNTOUCHED, & live Q1 4-field parity bridge
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            live_q5 = {
                "schema_version": EXPECTED_Q5_WAVEB_SCHEMA,
                "stage": "q5",
                "is_mock": False,
                "passed": True,
                "verdict": "PASS",
                "e1_signoff_ready": True,
                "codec_name": "dense_signed_no_delim_155",
                "blind64_status": "HOLD_BLIND_SEALED_UNTOUCHED",
                "blind64_auto_unseal_allowed": False,
                "primary_runtime_tokenizer_binding_audit": {"checked": True, "verified": True},
                "eval_1bt_pub128_summary": {
                    "base_split": "s22_1bt_pub128_v1",
                    "controls_passed": True,
                    "integrity_passed": True,
                    "verdict": "PASS",
                    "passed": True,
                },
                "eval_1bt_pub128_full": {
                    "schema": "stage22_1bt_frozen_host_eval_v2",
                    "base_split": "s22_1bt_pub128_v1",
                    "split_tier": "pub128",
                    "passed": True,
                    "integrity_passed": True,
                    "controls_passed": True,
                    "tokenizer_contract_passed": True,
                    "host": {"frozen_weights_immutable": True},
                    "clean": {"all_parent_caches_intact": True},
                    "degraded": {"all_parent_caches_intact": True},
                    "independent_control_event_summary": {
                        "overall_unique_root_union": {
                            "n_independent_roots": 128,
                            "k_any_false_admission_or_leak_events": 0,
                        }
                    },
                    "holm_k2_summary": {},
                },
                "independent_control_event_audit": {
                    "controls_ok": True,
                    "formal_control_gate_eligible": True,
                    "k_any_false_admission_or_leak_events": 0,
                },
                "q12_nonzero_margin_iut_verdict": {
                    "iut_all_components_pass": True,
                    "directed_rounding_cert_ok": True,
                },
                "q12_bnb_global_supremum_certified": True,
            }
            q5_p = root / "q5_receipt.json"
            q5_sha = write_finite_json_lf(q5_p, live_q5)
            wb_st_p = root / "wave_b_state.json"
            write_finite_json_lf(
                wb_st_p,
                {
                    "halted": False,
                    "backend_tuple": bt.to_dict(),
                    "completed_stages": {"Q5": {"passed": True, "receipt_sha256": q5_sha}},
                },
            )
            rep_q5 = verify_1bt_precondition(
                q5_p, mock=False, wave_b_state_path=wb_st_p, expected_backend_tuple=bt
            )
            self.assertTrue(rep_q5["verified"])
            self.assertEqual(rep_q5["receipt_sha256"], q5_sha)
            self.assertEqual(rep_q5["receipt_schema"], EXPECTED_Q5_WAVEB_SCHEMA)

            # Non-zero overall_unique_root_union event MUST fail closed!
            bad_q5 = json.loads(json.dumps(live_q5))
            bad_q5["eval_1bt_pub128_full"]["independent_control_event_summary"]["overall_unique_root_union"][
                "k_any_false_admission_or_leak_events"
            ] = 1
            bad_q5_p = root / "q5_bad_ctrl.json"
            write_finite_json_lf(bad_q5_p, bad_q5)
            with self.assertRaises(PreemptionGuardError):
                verify_1bt_precondition(bad_q5_p, mock=False)

            # E1 auth accepts both UNMINTED_UNTOUCHED and NOT_CREATED_UNTOUCHED
            for b128_st in ("UNMINTED_UNTOUCHED", "NOT_CREATED_UNTOUCHED"):
                ep = root / f"e1_{b128_st}.json"
                write_finite_json_lf(
                    ep,
                    _make_e1_auth_receipt(q5_sha, blind64="HOLD_BLIND_SEALED_UNTOUCHED", blind128_v2_status=b128_st),
                )
                e1_ok = verify_e1_authorization_receipt(ep, precondition_1bt_receipt_sha256=q5_sha, mock=False)
                self.assertTrue(e1_ok["e1_authorized"])

            # Live Q14 parity receipt tolerates live Wave-B q1_receipt.json (4-field bridge)
            q1_live_p = root / "q1_receipt.json"
            write_finite_json_lf(
                q1_live_p,
                {
                    "schema_version": EXPECTED_Q5_WAVEB_SCHEMA,
                    "stage": "q1",
                    "is_mock": False,
                    "is_synthetic_toy": False,
                    "host_model_verified": True,
                    "passed": True,
                    "c1_to_c5_passed": True,
                    "serial_reference_verified_uncached_unbatched": True,
                    "execution_mode_locked": "BATCHED_B4_UNCACHED",
                    "backend_tuple": bt.to_dict(),
                    "q14_strict_6criterion_cert": {
                        "passed": False,
                        "c1_to_c5_passed": True,
                        "is_synthetic_toy": False,
                        "host_model_verified": True,
                    },
                },
            )
            q14_ok = verify_live_q14_parity_receipt(q1_live_p, expected_backend_tuple=bt, mock=False)
            self.assertTrue(q14_ok["live_host_6criterion_certified"])
            self.assertEqual(q14_ok["selected_mode"], "BATCHED_B4_UNCACHED")


if __name__ == "__main__":
    unittest.main()
