"""Unit & zero-GPU negative-control tests for `research/stage22_q7_waveb_glue`."""
from __future__ import annotations

from dataclasses import replace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import torch

from research.stage22_crossarch import S5_BANNED_CODECS
from research.stage22_crossarch.s5_qwen25_3b_config import (
    ArchitectureSpecError,
    BannedCodecError,
    QWEN25_3B_SPEC,
)
from research.stage22_q7_waveb_glue import (
    Q7_AUTH_TICKET_SCHEMA,
    Q7_AUTH_TICKET_TYPE,
    Q7_DOT58_7_FRAMING,
    Q7_REQUIRED_BLIND128_STATUS,
    Q7_REQUIRED_BLIND64_STATUS,
)
from research.stage22_q7_waveb_glue.waveb_q7_pipeline import (
    BlindSplitViolationError,
    DeviceModeConflictError,
    Q7AuthTicketError,
    Q7BackendExecutionError,
    _run_s5_certified_bnb_analysis,
    main as q7_main,
    read_finite_json,
    run_waveb_q7_pipeline,
    validate_q7_authorization_ticket,
    write_finite_json_lf,
)

torch.set_num_threads(1)


def _valid_live_ticket(**overrides: object) -> dict[str, object]:
    payload: dict[str, object] = {
        "schema": Q7_AUTH_TICKET_SCHEMA,
        "ticket_type": Q7_AUTH_TICKET_TYPE,
        "e1_signoff_id": "DOT59_E1_SIGNOFF_POST_Q5_001",
        "authorized_stages": ["Q7"],
        "rides_on_q0_q5_ticket": False,
        "host_change_acknowledged": True,
        "task_contract_acknowledged": True,
        "is_mock": False,
        "blind64_status": Q7_REQUIRED_BLIND64_STATUS,
        "blind128_v2_status": Q7_REQUIRED_BLIND128_STATUS,
        "blind128_v2_minted": False,
        "allow_blind128_v2_mint": False,
        "separate_cu_budget": True,
        "shared_with_q0_q5": False,
        "cu_budget_pool": "Q7_SEPARATE",
        "q7_cu_budget_cap": 4.25,
    }
    payload.update(overrides)
    return payload


def _assert_pure_lf_finite_json(tc: unittest.TestCase, path: Path) -> dict[str, object]:
    raw = path.read_bytes()
    tc.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {path.name}")
    tc.assertNotIn(b"\r", raw, f"CR byte found in {path.name}")
    tc.assertTrue(raw.endswith(b"\n"), f"Missing trailing LF in {path.name}")
    data, _ = read_finite_json(path)
    return data


class TestWaveBQ7Glue(unittest.TestCase):
    def test_01_full_mock_e2e_s5_then_track1d(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "q7_e2e_out"
            rc = q7_main(
                [
                    "--stage",
                    "all",
                    "--out-dir",
                    str(out_dir),
                    "--mock",
                    "--device",
                    "cpu",
                ]
            )
            self.assertEqual(rc, 0)

            master = _assert_pure_lf_finite_json(self, out_dir / "waveb_q7_receipt.json")
            s5_rec = _assert_pure_lf_finite_json(self, out_dir / "q7_s5_stage_receipt.json")
            _assert_pure_lf_finite_json(self, out_dir / "s5_qwen25_3b_receipt.json")
            t1d_rec = _assert_pure_lf_finite_json(self, out_dir / "q7_track1d_stage_receipt.json")

            # Master receipt invariants.
            self.assertTrue(master["overall_passed"])
            self.assertTrue(master["s5_passed"])
            self.assertTrue(master["track1d_passed"])
            self.assertFalse(master["halted_before_track1d"])
            self.assertTrue(master["is_mock"])
            self.assertEqual(master["device"], "cpu")
            self.assertEqual(master["auth_report"]["auth_mode"], "MOCK_CPU_ZERO_CU")
            self.assertFalse(master["auth_report"]["authorized_for_live"])
            self.assertEqual(master["blind_isolation"]["blind64_status"], Q7_REQUIRED_BLIND64_STATUS)
            self.assertEqual(master["blind_isolation"]["blind128_v2_status"], Q7_REQUIRED_BLIND128_STATUS)
            self.assertFalse(master["blind_isolation"]["blind128_v2_minted"])

            # S5 pure-attention & certified BnB checks.
            self.assertTrue(s5_rec["passed"])
            self.assertEqual(s5_rec["pure_attention_audit"]["num_gdn_layers"], 0)
            self.assertEqual(s5_rec["pure_attention_audit"]["num_full_attn_layers"], 36)
            self.assertIn("alpha63", s5_rec["banned_codecs"])
            self.assertIn("piped186", s5_rec["banned_codecs"])
            self.assertTrue(s5_rec["track1a_summary"]["all_bypass_zero"])
            self.assertTrue(s5_rec["track1c_summary"]["exact_zero_slope_on_lora_a"])
            self.assertTrue(s5_rec["certified_bnb_analysis"]["certified_global_supremum"])
            self.assertTrue(s5_rec["certified_bnb_analysis"]["bnb_converged"])
            self.assertTrue(s5_rec["certified_bnb_analysis"]["is_synthetic_smoke_fixture"])

            # Track 1D-Hard equal-budget, controls, certified BnB, and Dot #58 #7 framing.
            self.assertTrue(t1d_rec["passed"])
            self.assertEqual(t1d_rec["llm_evidence_origin"], "SYNTHETIC_MOCK_NOT_LIVE_LLM_EVIDENCE")
            self.assertEqual(t1d_rec["closed_dsl_sanity_row0"]["accuracy"], 1.0)
            self.assertTrue(t1d_rec["disjointness_vs_stage22_track1d"]["all_disjoint"])
            self.assertEqual(t1d_rec["integrity_checks"]["n_examples"], 100)
            self.assertEqual(t1d_rec["integrity_checks"]["parse_abstain_free_credit_on_abstain_gold"], 0)
            self.assertTrue(t1d_rec["integrity_checks"]["all_bnb_certified"])
            self.assertEqual(t1d_rec["equal_evidence_and_budget_contract"]["fewshot_count"], 0)
            self.assertEqual(t1d_rec["equal_evidence_and_budget_contract"]["max_new_tokens"], 2)
            self.assertTrue(t1d_rec["equal_evidence_and_budget_contract"]["same_sealed_table_sha256_all_arms"])

            acc = t1d_rec["accuracy_table"]
            self.assertEqual(acc["oracle_semantic_interpreter"], 1.0)
            self.assertLess(acc["strong_rule_full_strict"], 0.20)
            self.assertLess(acc["strong_rule_full_fallback"], 0.20)
            self.assertGreaterEqual(acc["trained_llm"], 0.80)

            eng = t1d_rec["engineering_targets_dot58_7"]
            self.assertEqual(eng["framing"], Q7_DOT58_7_FRAMING)
            self.assertFalse(eng["is_conference_acceptance_gate"])
            self.assertEqual(eng["closed_dsl_rule_host_disclosed_acc"], 1.0)
            self.assertTrue(eng["strong_rule_strict_below_20_target_met"])
            self.assertTrue(eng["llm_ge_80_target_met"])

            # Independent control event deduplication (zero double counting across twin modes).
            or_ctrl = t1d_rec["independent_control_events"]["oracle_semantic_interpreter"]
            self.assertTrue(or_ctrl["controls_passed"])
            self.assertEqual(or_ctrl["pooled_power_null_dedup"]["n_independent_roots"], 63)
            self.assertEqual(or_ctrl["pooled_power_null_dedup"]["n_duplicate_entries_collapsed"], 63)
            self.assertEqual(or_ctrl["wrong_root"]["grounded_switch_rate"], 1.0)
            self.assertEqual(or_ctrl["wrong_root"]["k_events"], 0)

            canary = t1d_rec["independent_control_events"]["stale_memorizer_canary"]
            self.assertEqual(canary["wrong_root"]["stale_original_rate"], 1.0)
            self.assertFalse(canary["wrong_root"]["controls_passed"])
            self.assertFalse(canary["power_68"]["controls_passed"])

            # Every certified paired test reports global supremum certification.
            ptests = t1d_rec["certified_paired_tests"]
            for key in (
                "oracle_vs_strong_rule_strict",
                "oracle_vs_strong_rule_fallback",
                "trained_llm_vs_strong_rule_strict",
                "trained_llm_vs_strong_rule_eng_gap60",
                "trained_llm_vs_frozen_llm",
                "g4_cfo_oracle_em2_vs_b0",
            ):
                self.assertIn(key, ptests)
                self.assertTrue(ptests[key]["certified_global_supremum"])
                self.assertTrue(ptests[key]["bnb_converged"])
                self.assertFalse(ptests[key]["exact_unconditional_bnb"]["zero_diff_mcnemar_used"])

    def test_02_negctrl_missing_or_mock_or_q0q5_ticket_zero_paid_calls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "out"
            bad_cases: list[tuple[str, dict[str, object] | None]] = [
                ("missing_none", None),
                ("mock_ticket", _valid_live_ticket(is_mock=True)),
                ("q0_q5_type", _valid_live_ticket(ticket_type="q0_q5_waveb_ticket")),
                ("q0_q5_piggyback_stages", _valid_live_ticket(authorized_stages=["Q0", "Q5", "Q7"])),
                ("rides_flag_true", _valid_live_ticket(rides_on_q0_q5_ticket=True)),
                ("host_change_unack", _valid_live_ticket(host_change_acknowledged=False)),
                ("task_contract_unack", _valid_live_ticket(task_contract_acknowledged=False)),
                ("shared_budget", _valid_live_ticket(separate_cu_budget=False)),
                ("insufficient_cu_cap", _valid_live_ticket(q7_cu_budget_cap=0.50)),
                ("mock_signoff_id", _valid_live_ticket(e1_signoff_id="MOCK_SIGNOFF")),
                ("missing_q7_stage", _valid_live_ticket(authorized_stages=["Q7_S5"])),
            ]
            with (
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_s5_crossarch") as spy_s5,
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_track1d_live_llm_arm") as spy_t1d,
            ):
                for label, payload in bad_cases:
                    tpath: Path | None = None
                    if payload is not None:
                        tpath = Path(td) / f"{label}.json"
                        write_finite_json_lf(tpath, payload)
                    with self.subTest(case=label):
                        with self.assertRaises(Q7AuthTicketError):
                            run_waveb_q7_pipeline(
                                stage="all",
                                out_dir=out_dir,
                                mock=False,
                                device="cuda",
                                e1_auth_json=tpath,
                            )
                # Nonexistent auth file path must also fail closed with zero paid calls.
                with self.assertRaises(Q7AuthTicketError):
                    run_waveb_q7_pipeline(
                        stage="all",
                        out_dir=out_dir,
                        mock=False,
                        device="cuda",
                        e1_auth_json=Path(td) / "does_not_exist.json",
                    )
                self.assertEqual(spy_s5.call_count, 0)
                self.assertEqual(spy_t1d.call_count, 0)

    def test_03_negctrl_banned_codecs_alpha63_piped186_zero_paid_calls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ticket_path = Path(td) / "q7_valid.json"
            write_finite_json_lf(ticket_path, _valid_live_ticket())
            out_dir = Path(td) / "out"
            banned_inputs = sorted(S5_BANNED_CODECS | {"ALPHA63", "PIPED186", "custom_alpha63_probe"})
            with (
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_s5_crossarch") as spy_s5,
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_track1d_live_llm_arm") as spy_t1d,
            ):
                for codec in banned_inputs:
                    with self.subTest(codec=codec, mock=True):
                        with self.assertRaises(BannedCodecError):
                            run_waveb_q7_pipeline(
                                stage="s5",
                                out_dir=out_dir,
                                mock=True,
                                device="cpu",
                                s5_codec=codec,
                            )
                    with self.subTest(codec=codec, mock=False):
                        with self.assertRaises(BannedCodecError):
                            run_waveb_q7_pipeline(
                                stage="s5",
                                out_dir=out_dir,
                                mock=False,
                                device="cuda",
                                e1_auth_json=ticket_path,
                                s5_codec=codec,
                            )
                self.assertEqual(spy_s5.call_count, 0)
                self.assertEqual(spy_t1d.call_count, 0)

    def test_04_negctrl_blind64_tampered_and_blind128_v2_zero_paid_calls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "out"
            t_b64 = Path(td) / "tampered_b64.json"
            t_b128 = Path(td) / "tampered_b128.json"
            t_mint = Path(td) / "tampered_mint.json"
            write_finite_json_lf(t_b64, _valid_live_ticket(blind64_status="UNSEALED_MODIFIED"))
            write_finite_json_lf(t_b128, _valid_live_ticket(blind128_v2_status="MINTED"))
            write_finite_json_lf(t_mint, _valid_live_ticket(blind128_v2_minted=True))

            with (
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_s5_crossarch") as spy_s5,
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_track1d_live_llm_arm") as spy_t1d,
            ):
                # Tampered CLI/arg status in mock and live modes.
                for mode in (True, False):
                    dev = "cpu" if mode else "cuda"
                    with self.assertRaises(BlindSplitViolationError):
                        run_waveb_q7_pipeline(
                            stage="all",
                            out_dir=out_dir,
                            mock=mode,
                            device=dev,
                            blind64_status="OPENED",
                        )
                # Tampered ticket fields in BOTH mock and live modes.
                for tp in (t_b64, t_b128, t_mint):
                    for mode in (True, False):
                        dev = "cpu" if mode else "cuda"
                        with self.assertRaises(BlindSplitViolationError):
                            run_waveb_q7_pipeline(
                                stage="all",
                                out_dir=out_dir,
                                mock=mode,
                                device=dev,
                                e1_auth_json=tp,
                            )
                # Forbidden split/path markers.
                with self.assertRaises(BlindSplitViolationError):
                    run_waveb_q7_pipeline(
                        stage="track1d",
                        out_dir=out_dir,
                        mock=True,
                        device="cpu",
                        requested_split="stage22_blind128_v2",
                    )
                with self.assertRaises(BlindSplitViolationError):
                    run_waveb_q7_pipeline(
                        stage="s5",
                        out_dir=Path(td) / "blind64_dump",
                        mock=True,
                        device="cpu",
                    )
                self.assertEqual(spy_s5.call_count, 0)
                self.assertEqual(spy_t1d.call_count, 0)

    def test_05_negctrl_mock_with_cuda_zero_paid_calls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "out"
            with (
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_s5_crossarch") as spy_s5,
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_track1d_live_llm_arm") as spy_t1d,
            ):
                for bad_dev in ("cuda", "CUDA", "cuda:0"):
                    with self.subTest(device=bad_dev):
                        with self.assertRaises(DeviceModeConflictError):
                            run_waveb_q7_pipeline(
                                stage="all",
                                out_dir=out_dir,
                                mock=True,
                                device=bad_dev,
                            )
                with self.assertRaises(DeviceModeConflictError):
                    q7_main(
                        [
                            "--stage",
                            "all",
                            "--out-dir",
                            str(out_dir),
                            "--mock",
                            "--device",
                            "cuda",
                        ]
                    )
                self.assertEqual(spy_s5.call_count, 0)
                self.assertEqual(spy_t1d.call_count, 0)

    def test_06_pure_attention_guard_rejects_gdn_hybrid_spec(self) -> None:
        hybrid = replace(QWEN25_3B_SPEC, num_gdn_layers=24, num_full_attn_layers=12)
        with tempfile.TemporaryDirectory() as td:
            with patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_s5_crossarch") as spy_s5:
                with self.assertRaises(ArchitectureSpecError):
                    run_waveb_q7_pipeline(
                        stage="s5",
                        out_dir=Path(td) / "out",
                        mock=True,
                        device="cpu",
                        s5_arch_spec=hybrid,
                    )
                self.assertEqual(spy_s5.call_count, 0)

    def test_07_valid_live_ticket_and_fail_closed_missing_live_artifacts(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tp = Path(td) / "q7_valid_live.json"
            write_finite_json_lf(tp, _valid_live_ticket())
            auth = validate_q7_authorization_ticket(tp, mock=False, stage="all")
            self.assertTrue(auth["authorized_for_live"])
            self.assertEqual(auth["auth_mode"], "LIVE_POST_E1_SEPARATE_Q7_TICKET")
            self.assertEqual(auth["cu_budget_cap"], 4.25)

            # Live S5 BnB must NOT fabricate synthetic outcomes when paired outcomes are absent.
            bnb_live_missing = _run_s5_certified_bnb_analysis(mock=False, s5_paired_outcomes=None)
            self.assertFalse(bnb_live_missing["passed"])
            self.assertFalse(bnb_live_missing["certified_global_supremum"])
            self.assertEqual(bnb_live_missing["evidence_origin"], "AWAITING_LIVE_PAIRED_ROOT_OUTCOMES")

            # Live Track 1D without offline local model path must fail closed before HF calls.
            with patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_track1d_live_llm_arm") as spy_t1d:
                with self.assertRaises(Q7BackendExecutionError):
                    run_waveb_q7_pipeline(
                        stage="track1d",
                        out_dir=Path(td) / "out",
                        mock=False,
                        device="cuda",
                        e1_auth_json=tp,
                        track1d_model_path=None,
                    )
                self.assertEqual(spy_t1d.call_count, 0)

    def test_08_stage_all_halts_before_track1d_when_s5_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake_s5 = {"passed": False, "receipt_sha256": "0" * 64}
            with (
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_s5_arm", return_value=fake_s5) as spy_s5,
                patch("research.stage22_q7_waveb_glue.waveb_q7_pipeline.run_track1d_arm") as spy_t1d,
            ):
                master = run_waveb_q7_pipeline(
                    stage="all",
                    out_dir=Path(td) / "out",
                    mock=True,
                    device="cpu",
                )
                self.assertEqual(spy_s5.call_count, 1)
                self.assertEqual(spy_t1d.call_count, 0)
                self.assertTrue(master["halted_before_track1d"])
                self.assertFalse(master["overall_passed"])

    def test_09_json_hygiene_rejects_bom_nonfinite_and_duplicate_keys(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p_nan = Path(td) / "nan.json"
            p_bom = Path(td) / "bom.json"
            p_dup = Path(td) / "dup.json"
            p_nan.write_bytes(b'{"x": NaN}\n')
            p_bom.write_bytes(b"\xef\xbb\xbf" + b'{"x": 1}\n')
            p_dup.write_bytes(b'{"x": 1, "x": 2}\n')
            for bad_p in (p_nan, p_bom, p_dup):
                with self.subTest(file=bad_p.name):
                    with self.assertRaises(ValueError):
                        read_finite_json(bad_p)
            with self.assertRaises(ValueError):
                write_finite_json_lf(Path(td) / "out_inf.json", {"v": float("inf")})

    def test_10_s5_bnb_supplied_outcomes_and_control_dedup_or(self) -> None:
        ids = [f"r_{i:02d}" for i in range(24)]
        outcomes = {
            "arm_a_name": "qwen25_3b_em2",
            "arm_b_name": "qwen25_3b_b0",
            "arm_a_ok": [1] * 21 + [0] * 3,
            "arm_b_ok": [1] * 6 + [0] * 18,
            "root_ids_a": ids,
            "root_ids_b": ids,
            "margin": 0.20,
            "alternative": "greater",
            # Duplicate root_id where one entry is True MUST collapse by logical OR -> k=1, n=24!
            "control_events_by_root": [(rid, False) for rid in ids] + [("r_05", True)],
        }
        res = _run_s5_certified_bnb_analysis(mock=False, s5_paired_outcomes=outcomes)
        self.assertEqual(res["evidence_origin"], "SUPPLIED_PAIRED_ROOT_OUTCOMES")
        self.assertFalse(res["is_synthetic_smoke_fixture"])
        self.assertTrue(res["certified_global_supremum"])
        self.assertTrue(res["bnb_converged"])
        self.assertEqual(res["control_events"]["n_independent_roots"], 24)
        self.assertEqual(res["control_events"]["n_duplicate_entries_collapsed"], 1)
        self.assertEqual(res["control_events"]["k_events"], 1)
        self.assertFalse(res["control_events"]["controls_passed"])
        self.assertFalse(res["passed"])


if __name__ == "__main__":
    unittest.main()
