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
    DEFAULT_FROZEN_CONFIRM_PAIR,
    DEV_SCREENING_ARMS,
    FROZEN_DEV_SELECTION_FILENAME,
    GLUE_SPEC_ID,
    HERM16_DIAG_SPLIT_NAME,
    ONE_SHOT_LOCK_FILENAME,
)
from research.stage22_1c_waveb_glue.waveb_q6_1c_pipeline import (
    Confirm128AlreadySpentError,
    Confirm128OneShotLedger,
    DEV_SPLIT_NAME,
    DevSelectionMissingError,
    PreemptionGuardError,
    SealedBlindAccessError,
    _build_preflight_report,
    assert_not_blind64_path,
    compute_q12_pgf_and_null_report,
    evaluate_herm16_trigger,
    main as glue_main,
    read_finite_json,
    run_confirm128_oneshot,
    run_conditional_herm16_knockin,
    run_exploratory_dev_screening,
    run_full_waveb_q6_pipeline,
    run_q12_power_simulation_bundle,
    run_q14_parity_and_clip_bundle,
    verify_1bt_precondition,
    write_finite_json_lf,
)
from research.stage22_bcont_1c_v2 import S22R2_CONFIRM_SPLIT_NAME
from research.stage22_bcont_1c_v2.conjugation_gate_r2 import (
    SpentSplitError,
    assert_split_not_spent,
    build_locked_k16_derangements,
    build_stage22_r2_atomic_confirm128,
)
from research.stage22_l4_engine.l4_accel_primitives import lock_backend_tuple
from research.stage22_l4_engine.wave_b_l4_plan import build_default_wave_b_manifest
from research.stage22_stats_v2.multiseed_and_power_sim import (
    Confirm128PowerConfig,
    simulate_confirm128_power,
    verify_split_locked_shuffle_plan,
)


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


if __name__ == "__main__":
    unittest.main()
