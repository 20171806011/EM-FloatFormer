"""Comprehensive CPU unit tests for Stage 22 Dot2API #58 Ticket V2 (`research.stage22_ticket_v2`)."""
from __future__ import annotations

from contextlib import redirect_stdout
import copy
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import tempfile
import unittest

import torch

from research import stage22_host_1a as s22a
from research import stage22_host_1a_compact as s22c
from research import stage22_phys_1b as s22b

from .. import (
    A_D0R_SEEDS,
    A_S1_FORMAT_ONLY_STATUS,
    A_S1_PASS_STATUS,
    A_S1_VACUOUS_EQUIV_STATUS,
    CONFIRM128_SPLIT,
    DEV_VAL64_SPLIT,
    DOT58_POISON_PILL_IDS,
    E1_HOLD_VERDICT,
    E1_READY_VERDICT,
    E1_SIX_PACKAGE_KEYS,
    PUB128_SPLIT,
    REGRESSION_ENG8_SPLIT,
    S22_TICKET_V2_SCHEMA,
    S22_TICKET_V2_SPEC_ID,
    SPENT_CONFIRM32_SPLIT,
    V1_BLIND_SPLIT,
    V1_SUFFIX_VERSION,
    V2_BLIND_SPLIT,
    V2_SUFFIX_VERSION,
)
from ..build_ticket_v2 import (
    DEFAULT_TICKET_V2_PATH,
    build_ticket_v2,
    check_ticket_v2,
    compute_ticket_v2_sha256,
    load_json_strict,
    main as build_main,
    validate_ticket_v2_obj,
)
from ..dot58_8_poison_pills import (
    make_valid_a_d0r_payload,
    make_valid_a_s1_payload,
    make_valid_a_s2_payload,
    make_valid_data_ledger,
    make_valid_sealed_table_record,
    make_valid_t_oracle_payload,
    run_all_poison_pills,
)
from ..build_ticket_v2_1 import (
    DEFAULT_TICKET_V2_1_PATH,
    build_ticket_v2_1,
    check_ticket_v2_1,
    compute_ticket_v2_1_sha256,
    validate_ticket_v2_1_obj,
)
from ..gatekeeper_v2 import (
    evaluate_a_d0r_3seed_gate,
    evaluate_a_s1_gate,
    evaluate_a_s2_gate,
    evaluate_t_oracle_dual_gate,
    issue_downstream_launch_ticket,
    resolve_ticket_codec_alias,
    resolve_ticket_suffix_alias,
    verify_blind_domain_isolation,
    verify_confirm128_lock,
    verify_data_ledger,
    verify_e1_six_packages,
    verify_launch_ticket,
)

PKG_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PKG_ROOT.parents[1]
V1_TICKET_PATH = REPO_ROOT / "research" / "stage22_r2" / "R2_GATE_TICKET.json"
_TEST_KEY = b"unit-test-gatekeeper-signing-key-v2"


def _make_valid_e1_six_packages(
    *,
    codec_name: str = "arrow_colon_209",
    poison_report: dict | None = None,
) -> dict:
    pp = run_all_poison_pills() if poison_report is None else poison_report
    return {
        "pkg1_ticket_v2_and_poison_pills": {
            "poison_pill_report": pp,
        },
        "pkg2_role_and_data_ledger": {
            "data_ledger": make_valid_data_ledger(),
        },
        "pkg3_track1a_runs": {
            "a_s1_payload": make_valid_a_s1_payload(codec_name),
            "a_d0r_payload": make_valid_a_d0r_payload(),
            "a_s2_payload": make_valid_a_s2_payload(codec_name),
            "per_seed_strict_present": True,
            "counterfactual_free_suffix_verified": True,
            "legal_controls_zero": True,
            "batch_grad_and_cache_parity_verified": True,
            "same_codec_a_s1_warmstart": True,
            "d0r_weights_migrated": False,
            "unique_checkpoint_sha256": hashlib.sha256(b"unique-a-s2-ckpt").hexdigest(),
        },
        "pkg4_track1bt_public": {
            "t_oracle_payload": make_valid_t_oracle_payload(codec_name, hits_0=61, hits_5=62, hits_10=64),
            "sealed_table_record": make_valid_sealed_table_record(codec_name != "table_352"),
            "strong_host_frozen": True,
            "sealed_table_decoupled_from_render": True,
            "cfo_alias_free_qualified": True,
            "cfo_safe_half_width_checked_rad": 0.01,
            "q4_pi_no_silent_zero_map": True,
            "glrt_calibration_status_disclosed": True,
            "raw_g0_and_post_em2_g2_logged": True,
            "hol_panel_included": True,
            "wrong_root_power_null_controls_zero": True,
            "uncovered_and_abstentions_logged": True,
            "primary_degraded_delta_1s_lb": 0.42,
            "pub128_clean_ni_1s_lb": -0.02,
        },
        "pkg5_recomputable_stats_replay_lean": {
            "effects_denominators_directions_recomputable": True,
            "family_correction_explicit": True,
            "fail_closed_exceptions_audited": True,
            "public_replay_verified": True,
            "one_c_used_as_1a_or_1b_substitute": False,
            "lean_ci_urls": [
                {
                    "theorem": "Stage22_CFO_Unwrap.two_half_complex_alias_iff",
                    "url": "https://example.invalid/ci/runs/1",
                    "assumptions": "even W >= 16, flat pilot |p[t]| != 0",
                    "ci_status": "CLOUD_CI_GREEN",
                }
            ],
        },
        "pkg6_independent_signoff_and_oneshot_rehearsal": {
            "independent_signoff": True,
            "single_frozen_system_locked": True,
            "single_entrypoint_locked": True,
            "permissions_locked": True,
            "oneshot_scorer_rehearsal_passed": True,
            "no_post_open_gate_mutation": True,
            "v2_reviews_only_independent_seal": True,
        },
    }


class TestTicketV2(unittest.TestCase):
    _prev_threads: int | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls._prev_threads = torch.get_num_threads()
        torch.set_num_threads(1)

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._prev_threads is not None:
            torch.set_num_threads(cls._prev_threads)

    def test_01_ticket_v2_determinism_constants_and_v1_rejection(self) -> None:
        ok, msg = check_ticket_v2(DEFAULT_TICKET_V2_PATH)
        self.assertTrue(ok, msg)
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = build_main(["--check"])
        self.assertEqual(rc, 0)

        t2 = load_json_strict(DEFAULT_TICKET_V2_PATH)
        self.assertEqual(t2["schema"], S22_TICKET_V2_SCHEMA)
        self.assertEqual(t2["spec_id"], S22_TICKET_V2_SPEC_ID)

        # Repo-locked exports match live modules
        self.assertEqual(t2["repo_locked_constants"]["stage22_host_1a"]["S22A_SPEC_ID"], s22a.S22A_SPEC_ID)
        self.assertEqual(
            t2["repo_locked_constants"]["stage22_host_1a_compact"]["S22C_CODEC_EXPECTED_TOKENS"],
            s22c.S22C_CODEC_EXPECTED_TOKENS,
        )
        self.assertEqual(t2["repo_locked_constants"]["stage22_phys_1b"]["STAGE22_1B_SPEC_ID"], s22b.STAGE22_1B_SPEC_ID)

        # Exact Dot #58 binomial reference rates
        rates = t2["a_d0r_3seed_gate"]["iid_reference_rates_excluding_b_condition"]
        self.assertAlmostEqual(rates["q_0.90"]["old_3of3_15of16_pass"], 0.136374, places=6)
        self.assertAlmostEqual(rates["q_0.90"]["new_sum44_min13_root_only_pass"], 0.463266, places=6)
        self.assertAlmostEqual(rates["q_0.95"]["old_3of3_15of16_pass"], 0.532938, places=6)
        self.assertAlmostEqual(rates["q_0.95"]["new_sum44_min13_root_only_pass"], 0.905760, places=6)
        self.assertAlmostEqual(rates["q_0.97"]["old_3of3_15of16_pass"], 0.774162, places=6)
        self.assertAlmostEqual(rates["q_0.97"]["old_3of3_15of16_reject"], 0.225838, places=6)
        self.assertAlmostEqual(rates["q_0.97"]["new_sum44_min13_root_only_pass"], 0.984577, places=6)
        self.assertAlmostEqual(rates["q_0.97"]["a_s2_60of64_pass"], 0.956901, places=6)

        # Key Dot #58 policy locks
        self.assertEqual(t2["a_s2_policy"]["dev_selector_role"], "DEV_ONLY")
        self.assertEqual(t2["confirm128_policy"]["access_mode"], "SINGLE_FROZEN_COMPARISON_ONLY")
        self.assertFalse(t2["blind_domain_isolation"]["v2_may_read_v1_blind64"])
        self.assertEqual(t2["t_oracle_dual_gate"]["example_when_10db_is_64_min_required"], 61)
        self.assertFalse(t2["a_s1_gate"]["format_init_only_emits_downstream_token"])
        self.assertAlmostEqual(t2["one_bt_policy"]["cfo_safe_half_width_rad_exclusive"], math.pi / 256.0, places=12)
        self.assertFalse(t2["one_bt_policy"]["cfo_abs_0p05_is_alias_free"])

        # Old frozen V1 ticket MUST be rejected (read via standard json.loads in case Windows checkout uses CRLF)
        v1 = json.loads(V1_TICKET_PATH.read_text(encoding="utf-8"))
        v1_ok, v1_errs = validate_ticket_v2_obj(v1)
        self.assertFalse(v1_ok)
        self.assertIn("REJECTED_OLD_V1_TICKET", v1_errs)

        # Tampered ticket (null / NaN / duplicate key / CRLF) MUST be rejected
        bad_null = copy.deepcopy(t2)
        bad_null["a_s2_policy"]["dev_gate64_pass_rule"]["thresholds"] = None
        ok_n, errs_n = validate_ticket_v2_obj(bad_null)
        self.assertFalse(ok_n)
        self.assertTrue(any("NULL" in e for e in errs_n))

        with tempfile.TemporaryDirectory() as td:
            p_nan = Path(td) / "nan.json"
            p_nan.write_bytes(b'{"a": NaN}\n')
            with self.assertRaises(ValueError):
                load_json_strict(p_nan)
            p_dup = Path(td) / "dup.json"
            p_dup.write_bytes(b'{"a": 1, "a": 2}\n')
            with self.assertRaises(ValueError):
                load_json_strict(p_dup)
            p_crlf = Path(td) / "crlf.json"
            p_crlf.write_bytes(b'{"a": 1}\r\n')
            with self.assertRaises(ValueError):
                load_json_strict(p_crlf)

    def test_02_t_oracle_dual_gate_boundaries(self) -> None:
        self.assertTrue(evaluate_t_oracle_dual_gate(make_valid_t_oracle_payload("arrow_colon_209", 61, 61, 64)).passed)
        self.assertFalse(evaluate_t_oracle_dual_gate(make_valid_t_oracle_payload("arrow_colon_209", 60, 61, 64)).passed)
        self.assertFalse(evaluate_t_oracle_dual_gate(make_valid_t_oracle_payload("arrow_colon_209", 61, 60, 64)).passed)
        self.assertTrue(evaluate_t_oracle_dual_gate(make_valid_t_oracle_payload("dense_signed_no_delim_155", 58, 58, 60)).passed)
        self.assertFalse(evaluate_t_oracle_dual_gate(make_valid_t_oracle_payload("dense_signed_no_delim_155", 57, 58, 60)).passed)
        self.assertTrue(evaluate_t_oracle_dual_gate(make_valid_t_oracle_payload("table_352", 58, 58, 61)).passed)
        # alpha63 hard-blocked from 1B-T
        alpha_dec = evaluate_t_oracle_dual_gate(make_valid_t_oracle_payload("space_alpha_bijective_63", 64, 64, 64))
        self.assertFalse(alpha_dec.passed)
        # Unmatched root IDs rejected
        unmatched = make_valid_t_oracle_payload("arrow_colon_209", 64, 64, 64)
        unmatched["snrs"]["0"]["root_ids"][0] = "different_root"
        self.assertFalse(evaluate_t_oracle_dual_gate(unmatched).passed)
        # Tampered denominator rejected
        bad_den = make_valid_t_oracle_payload("arrow_colon_209", 64, 64, 64)
        bad_den["snrs"]["5"]["denominator"] = 63
        self.assertFalse(evaluate_t_oracle_dual_gate(bad_den).passed)

    def test_03_a_s1_strict_6_condition_intersection_boundaries(self) -> None:
        base = make_valid_a_s1_payload()
        base.update({
            "full_acc": 0.60,
            "shuffle_acc": 0.30,
            "drop": 0.30,
            "gold_logit_delta": 1.0,
            "same_pred_despite_shuffle_rate": 0.4999,
            "phase_correct": 5,
            "strict_pair_correct": 10,
            "tail16_single_ans": 0.45,
        })
        dec_ok = evaluate_a_s1_gate(base)
        self.assertTrue(dec_ok.passed)
        self.assertEqual(dec_ok.status, A_S1_PASS_STATUS)
        self.assertTrue(dec_ok.downstream_eligible)

        failing_muts = [
            {"full_acc": 0.5999, "shuffle_acc": 0.30, "drop": 0.2999},
            {"gold_logit_delta": 0.9999},
            {"same_pred_despite_shuffle_rate": 0.50},
            {"phase_correct": 4},
            {"strict_pair_correct": 9},
            {"tail16_single_ans": 0.4501},
        ]
        for mut in failing_muts:
            cand = copy.deepcopy(base)
            cand.update(mut)
            dec = evaluate_a_s1_gate(cand)
            self.assertFalse(dec.passed, f"Should fail for {mut}")
            self.assertEqual(dec.status, A_S1_FORMAT_ONLY_STATUS)
            self.assertEqual(dec.equivariance_status, A_S1_VACUOUS_EQUIV_STATUS)
            self.assertFalse(dec.downstream_eligible)
            self.assertIsNone(dec.launch_ticket)

    def test_04_a_d0r_3seed_a_s2_confirm128_and_blind_isolation(self) -> None:
        # 44/48 with [15, 16, 13] passes
        p_ok = make_valid_a_d0r_payload()
        for entry, sc in zip(p_ok["seeds"], (15, 16, 13)):
            entry["comp_strict_roots"] = sc
        self.assertTrue(evaluate_a_d0r_3seed_gate(p_ok).passed)

        # 44/48 with [16, 16, 12] fails min_seed >= 13
        p_min = copy.deepcopy(p_ok)
        for entry, sc in zip(p_min["seeds"], (16, 16, 12)):
            entry["comp_strict_roots"] = sc
        self.assertFalse(evaluate_a_d0r_3seed_gate(p_min).passed)

        # 43/48 with [15, 14, 14] fails sum >= 44
        p_sum = copy.deepcopy(p_ok)
        for entry, sc in zip(p_sum["seeds"], (15, 14, 14)):
            entry["comp_strict_roots"] = sc
        self.assertFalse(evaluate_a_d0r_3seed_gate(p_sum).passed)

        # Per-intervention B|gold_A < 15 fails
        p_b = copy.deepcopy(p_ok)
        p_b["seeds"][0]["b_given_gold_a_by_intervention"]["T12"]["correct"] = 14
        self.assertFalse(evaluate_a_d0r_3seed_gate(p_b).passed)

        # Boolean spoof for bypass_max_abs_diff fails
        p_bool = copy.deepcopy(p_ok)
        p_bool["bypass_max_abs_diff"] = False
        self.assertFalse(evaluate_a_d0r_3seed_gate(p_bool).passed)

        # A-S2 rejects a_d0r resume and non-DEV_ONLY a_s2_val64
        s2_bad_src = make_valid_a_s2_payload()
        s2_bad_src["resume_source"] = "a_d0r"
        self.assertFalse(evaluate_a_s2_gate(s2_bad_src).passed)
        s2_bad_val = make_valid_a_s2_payload()
        s2_bad_val["a_s2_val64_claimed_confirmatory"] = True
        self.assertFalse(evaluate_a_s2_gate(s2_bad_val).passed)

        # confirm128 single frozen comparison lock
        self.assertTrue(verify_confirm128_lock({
            "split_name": CONFIRM128_SPLIT,
            "comparison_count": 1,
            "multi_arm_sweep": False,
            "reused_for_tuning": False,
            "frozen_comparison_id": "m2_act_vs_m6_act_v1",
        })[0])
        self.assertFalse(verify_confirm128_lock({
            "split_name": CONFIRM128_SPLIT,
            "comparison_count": 2,
            "multi_arm_sweep": False,
            "reused_for_tuning": False,
            "frozen_comparison_id": "m2_vs_m6",
        })[0])

        # V1 blind64 vs V2 blind strict isolation
        self.assertTrue(verify_blind_domain_isolation(
            codec_name="table_352", suffix_version=V1_SUFFIX_VERSION, target_blind_split=V1_BLIND_SPLIT
        )[0])
        self.assertFalse(verify_blind_domain_isolation(
            codec_name="arrow_colon_209", suffix_version=V2_SUFFIX_VERSION, target_blind_split=V1_BLIND_SPLIT
        )[0])
        self.assertFalse(verify_blind_domain_isolation(
            codec_name="table_352", suffix_version=V2_SUFFIX_VERSION, target_blind_split=V1_BLIND_SPLIT
        )[0])
        self.assertTrue(verify_blind_domain_isolation(
            codec_name="dense_signed_no_delim_155", suffix_version=V2_SUFFIX_VERSION, target_blind_split=V2_BLIND_SPLIT
        )[0])
        self.assertFalse(verify_blind_domain_isolation(
            codec_name="space_alpha_bijective_63", suffix_version=V2_SUFFIX_VERSION, target_blind_split=V2_BLIND_SPLIT
        )[0])

    def test_05_all_8_dot58_poison_pills_emit_zero_tickets(self) -> None:
        report = run_all_poison_pills()
        self.assertTrue(report["all_8_blocked"], json.dumps(report, indent=2))
        self.assertEqual(report["blocked_count"], 8)
        self.assertEqual(report["total_pills"], 8)
        self.assertEqual(report["total_launch_tickets_issued"], 0)
        self.assertEqual(set(report["results"].keys()), set(DOT58_POISON_PILL_IDS))
        for pid, rec in report["results"].items():
            self.assertTrue(rec["blocked"], pid)
            self.assertFalse(rec["launch_ticket_issued"], pid)

    def test_06_happy_path_ticket_and_e1_six_packages_hold_on_any_missing(self) -> None:
        ticket = build_ticket_v2()
        t_sha = compute_ticket_v2_sha256(ticket)
        parent_sha = hashlib.sha256(b"parent-a-s2-ckpt").hexdigest()
        issued_log: list[dict] = []

        dec = issue_downstream_launch_ticket(
            ticket_v2=ticket,
            stage="one_bt",
            codec_name="arrow_colon_209",
            suffix_version=V2_SUFFIX_VERSION,
            parent_artifact_sha256=parent_sha,
            data_ledger=make_valid_data_ledger(),
            authorization_key=_TEST_KEY,
            a_s1_payload=make_valid_a_s1_payload("arrow_colon_209"),
            a_d0r_payload=make_valid_a_d0r_payload(),
            a_s2_payload=make_valid_a_s2_payload("arrow_colon_209"),
            t_oracle_payload=make_valid_t_oracle_payload("arrow_colon_209", 61, 62, 64),
            sealed_table_record=make_valid_sealed_table_record(True),
            issued_log=issued_log,
        )
        self.assertTrue(dec.passed, dec.reasons)
        self.assertIsNotNone(dec.launch_ticket)
        self.assertEqual(len(issued_log), 1)
        ok_v, msg_v = verify_launch_ticket(
            dec.launch_ticket,
            expected_ticket_v2_sha256=t_sha,
            expected_stage="one_bt",
            expected_codec="arrow_colon_209",
            authorization_key=_TEST_KEY,
        )
        self.assertTrue(ok_v, msg_v)

        # Any 1-field tamper invalidates the signed ticket
        tampered = copy.deepcopy(dec.launch_ticket)
        tampered["codec"] = "table_352"
        ok_t, _ = verify_launch_ticket(
            tampered,
            expected_ticket_v2_sha256=t_sha,
            expected_stage="one_bt",
            expected_codec="table_352",
            authorization_key=_TEST_KEY,
        )
        self.assertFalse(ok_t)

        # E1 Six-Package happy path
        pkgs = _make_valid_e1_six_packages(codec_name="arrow_colon_209")
        e1_ok = verify_e1_six_packages(
            pkgs,
            ticket_v2=ticket,
            blind_target=V2_BLIND_SPLIT,
            codec_name="arrow_colon_209",
            suffix_version=V2_SUFFIX_VERSION,
            authorization_key=_TEST_KEY,
        )
        self.assertTrue(e1_ok.passed, e1_ok.reasons)
        self.assertEqual(e1_ok.status, E1_READY_VERDICT)
        self.assertIsNotNone(e1_ok.launch_ticket)

        # Removing ANY of the 6 packages yields HOLD_E1 / HOLD_BLIND and launch_ticket=None
        for key in E1_SIX_PACKAGE_KEYS:
            incomplete = copy.deepcopy(pkgs)
            del incomplete[key]
            e1_hold = verify_e1_six_packages(
                incomplete,
                ticket_v2=ticket,
                blind_target=V2_BLIND_SPLIT,
                codec_name="arrow_colon_209",
                suffix_version=V2_SUFFIX_VERSION,
                authorization_key=_TEST_KEY,
            )
            self.assertFalse(e1_hold.passed, key)
            self.assertEqual(e1_hold.status, E1_HOLD_VERDICT, key)
            self.assertIsNone(e1_hold.launch_ticket, key)

        # Data ledger catches a_s2_val64 confirmatory claim, eng_8_reg confirmatory, missing roots
        bad_led = make_valid_data_ledger()
        bad_led["splits"][DEV_VAL64_SPLIT]["claimed_confirmatory"] = True
        self.assertFalse(verify_data_ledger(bad_led).passed)
        bad_led2 = make_valid_data_ledger()
        bad_led2["splits"][REGRESSION_ENG8_SPLIT]["claimed_confirmatory"] = True
        self.assertFalse(verify_data_ledger(bad_led2).passed)
        bad_led3 = make_valid_data_ledger()
        bad_led3["splits"][PUB128_SPLIT]["accounted_count"] = 3
        self.assertFalse(verify_data_ledger(bad_led3).passed)
        bad_led4 = make_valid_data_ledger()
        bad_led4["splits"][SPENT_CONFIRM32_SPLIT]["claimed_confirmatory"] = True
        self.assertFalse(verify_data_ledger(bad_led4).passed)

        # V2 cannot unseal V1 blind64 even with all 6 packages passing
        e1_iso = verify_e1_six_packages(
            pkgs,
            ticket_v2=ticket,
            blind_target=V1_BLIND_SPLIT,
            codec_name="arrow_colon_209",
            suffix_version=V2_SUFFIX_VERSION,
            authorization_key=_TEST_KEY,
        )
        self.assertFalse(e1_iso.passed)
        self.assertEqual(e1_iso.status, E1_HOLD_VERDICT)
        self.assertIsNone(e1_iso.launch_ticket)

    def test_07_package_hygiene_and_sha256sums(self) -> None:
        bs = chr(92)
        forbidden_substrings = (
            "C" + ":" + bs + "Use" + "rs" + bs,
            "c" + ":" + bs + "use" + "rs" + bs,
            "/" + "Use" + "rs/",
            "/" + "ho" + "me/",
            bs + ".ge" + "mini" + bs,
        )
        email_re = re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}")
        drive_re = re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/")
        local_user = os.environ.get("USERNAME", "")
        text_exts = {".py", ".md", ".json"}

        for path in sorted(PKG_ROOT.rglob("*")):
            if path.is_dir():
                self.assertNotEqual(path.name, "__pycache__", f"Forbidden __pycache__: {path}")
                continue
            self.assertNotEqual(path.suffix, ".pyc", f"Forbidden .pyc: {path}")
            if path.suffix in text_exts or path.name == "SHA256SUMS":
                raw = path.read_bytes()
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM in {path.name}")
                self.assertNotIn(b"\r\n", raw, f"CRLF in {path.name}")
                txt = raw.decode("utf-8")
                norm = txt.replace("\\", "/")
                for bad in forbidden_substrings:
                    self.assertNotIn(bad, txt, f"Host path leak in {path.name}")
                self.assertIsNone(drive_re.search(norm), f"Drive path leak in {path.name}")
                self.assertIsNone(email_re.search(txt), f"Email leak in {path.name}")
                if len(local_user) >= 4 or (local_user and not local_user.isascii()):
                    self.assertIsNone(
                        re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", txt, re.I),
                        f"Username leak in {path.name}",
                    )
                if path.suffix == ".json":
                    load_json_strict(path)
                if path.suffix == ".md":
                    for target in re.findall(r"\[[^\]\n]+\]\(([^()\s]+)\)", txt):
                        if target.startswith(("https://", "http://", "#")):
                            continue
                        tp = target.partition("#")[0]
                        if tp:
                            self.assertTrue((path.parent / tp).resolve().exists(), f"Broken link {target}")

        mf_path = PKG_ROOT / "SHA256SUMS"
        self.assertTrue(mf_path.is_file(), "Missing SHA256SUMS")
        mf_raw = mf_path.read_bytes()
        self.assertNotIn(b"\r\n", mf_raw, "CRLF in SHA256SUMS")
        expected: dict[str, str] = {}
        ordered_keys: list[str] = []
        for line in mf_raw.decode("utf-8").splitlines():
            if not line.strip():
                continue
            sha, rel = line.split("  ", 1)
            expected[rel] = sha
            ordered_keys.append(rel)
        self.assertEqual(ordered_keys, sorted(ordered_keys), "SHA256SUMS not POSIX-sorted")
        actual_rels = sorted(
            p.relative_to(PKG_ROOT).as_posix()
            for p in PKG_ROOT.rglob("*")
            if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts and p.suffix != ".pyc"
        )
        self.assertEqual(actual_rels, sorted(expected.keys()), "SHA256SUMS inventory mismatch")
        for rel, exp_sha in expected.items():
            got_sha = hashlib.sha256((PKG_ROOT / rel).read_bytes()).hexdigest()
            self.assertEqual(got_sha, exp_sha, f"SHA256 mismatch for {rel}")

    def test_08_dormant_ticket_v2_1_aliases_and_poison_pills_intact(self) -> None:
        # 1. Active locked Ticket V2 stays 100% intact and deterministic
        v2_ok, v2_msg = check_ticket_v2(DEFAULT_TICKET_V2_PATH)
        self.assertTrue(v2_ok, v2_msg)
        v2_disk = load_json_strict(DEFAULT_TICKET_V2_PATH)
        v2_sha = compute_ticket_v2_sha256(v2_disk)

        # 2. Dormant Ticket V2.1 validates strictly, binds parent V2 SHA, and is rejected by active V2 validator
        v21_disk = check_ticket_v2_1(DEFAULT_TICKET_V2_1_PATH)
        validate_ticket_v2_1_obj(v21_disk)
        self.assertEqual(v21_disk["status"], "DORMANT_PATH_B_CONTINGENCY_NOT_ACTIVE")
        self.assertFalse(v21_disk["active_for_launch"])
        self.assertEqual(v21_disk["parent_ticket_v2_sha256"], v2_sha)
        self.assertIn("leadspace_canon_219", v21_disk["codec_governance_v2_1"]["dormant_path_b_fallback_codecs"])
        self.assertEqual(v21_disk["a_s2_v2_1_curriculum_policy"]["delta_values"], [0, 1, 2, 3])
        self.assertEqual(v21_disk["a_s2_v2_1_curriculum_policy"]["b2_comp_combo_count"], 64)
        self.assertEqual(
            v21_disk["blind_domain_isolation_v2_1"]["v2_minted_status"],
            "UNMINTED_POLICY_RESERVATION_ONLY_DO_NOT_MINT",
        )
        self.assertEqual(compute_ticket_v2_1_sha256(v21_disk), compute_ticket_v2_1_sha256(build_ticket_v2_1()))
        ok_as_v2, v2_errs = validate_ticket_v2_obj(v21_disk)
        self.assertFalse(ok_as_v2)
        self.assertTrue(any("INVALID_SCHEMA" in e for e in v2_errs), v2_errs)

        # 3. Canonical alias normalization works cleanly without weakening poison-pill blocking
        for alias in ("base352", "base_352", "legacy_352", "table_352"):
            self.assertEqual(resolve_ticket_codec_alias(alias), "table_352")
            ok_v1, errs_v1 = verify_blind_domain_isolation(
                codec_name=alias, suffix_version="EMFF_STAGE22_HOST_1A_V1", target_blind_split=V1_BLIND_SPLIT
            )
            self.assertTrue(ok_v1, f"{alias}: {errs_v1}")
            ok_v2_blk, _ = verify_blind_domain_isolation(
                codec_name=alias, suffix_version=V2_SUFFIX_VERSION, target_blind_split=V2_BLIND_SPLIT
            )
            self.assertFalse(ok_v2_blk)
        self.assertEqual(resolve_ticket_suffix_alias("EMFF_STAGE22_HOST_1A_V1"), V1_SUFFIX_VERSION)
        self.assertEqual(resolve_ticket_suffix_alias("CANON-v1"), V2_SUFFIX_VERSION)
        self.assertEqual(resolve_ticket_codec_alias("compact_v2"), "compact_v2")

        # Dormant leadspace_canon_219 blocked on blind64 AND blocked on blind128_v2 unless explicitly activated
        ok_ls_b64, _ = verify_blind_domain_isolation(
            codec_name="leadspace_canon_219", suffix_version=V2_SUFFIX_VERSION, target_blind_split=V1_BLIND_SPLIT
        )
        self.assertFalse(ok_ls_b64)
        ok_ls_default, _ = verify_blind_domain_isolation(
            codec_name="leadspace_canon_219", suffix_version=V2_SUFFIX_VERSION, target_blind_split=V2_BLIND_SPLIT
        )
        self.assertFalse(ok_ls_default)
        ok_ls_active, errs_ls = verify_blind_domain_isolation(
            codec_name="leadspace_canon_219",
            suffix_version=V2_SUFFIX_VERSION,
            target_blind_split=V2_BLIND_SPLIT,
            allow_v2_1_dormant_codec=True,
        )
        self.assertTrue(ok_ls_active, errs_ls)
        # Clash control blocked on both blind domains even if dormant flag set
        ok_clash, _ = verify_blind_domain_isolation(
            codec_name="arrow_signed_aligned_209",
            suffix_version=V2_SUFFIX_VERSION,
            target_blind_split=V2_BLIND_SPLIT,
            allow_v2_1_dormant_codec=True,
        )
        self.assertFalse(ok_clash)

        # 4. ALL 8 Dot #58 poison pills MUST STILL be blocked with ZERO launch tickets issued!
        pp = run_all_poison_pills()
        self.assertTrue(pp["all_8_blocked"])
        self.assertEqual(pp["total_launch_tickets_issued"], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
