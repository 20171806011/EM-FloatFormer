"""CPU unit & integrity verification suite for `research/stage22_r2_audit`."""
from __future__ import annotations

import copy
import hashlib
import json
import math
import os
from pathlib import Path
import re
import unittest

from research.stage22_r2_audit import (
    LEGACY_EXPECTED_SPLIT_COUNT,
    LEGACY_SPLIT_REGISTRY_SHA256,
)
from research.stage22_r2_audit.build_split_registry_v2 import (
    DEFAULT_OUT_PATH as REGISTRY_V2_PATH,
    REPO_ROOT,
    build_registry_v2,
)
from research.stage22_r2_audit.c63_negative_control_archive import (
    DEFAULT_OUT_DIR as C63_OUT_DIR,
    check_sanitized_dir,
    find_privacy_leaks,
    sanitize_c63_a_d0r,
    sanitize_c63_a_s1,
)
from research.stage22_r2_audit.poison_pill_suite import (
    assert_paired_cells_aligned,
    classify_a_d0r_gate,
    evaluate_4part_glrt_admission,
    evaluate_a_s1_gate,
    evaluate_hard_controls,
    evaluate_legal_wrong_a_causal_chain,
    evaluate_public_panel_gate,
    recompute_sum_suffix_z4,
    run_poison_pill_suite,
    score_records_keep_timeouts,
)
from research.stage22_r2_audit.verify_splits_v2 import (
    SplitRegistryVerificationError,
    verify_no_pairwise_overlap,
    verify_split_registry_v2,
)

PKG_DIR = Path(__file__).resolve().parents[1]


class TestSplitRegistryV2(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.registry = json.loads(REGISTRY_V2_PATH.read_text(encoding="utf-8"))

    def test_deterministic_rebuild_matches_disk(self) -> None:
        rebuilt = build_registry_v2(REPO_ROOT)
        expected_bytes = (
            json.dumps(rebuilt, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
        ).encode("utf-8")
        self.assertEqual(REGISTRY_V2_PATH.read_bytes(), expected_bytes)

    def test_verify_splits_v2_passes(self) -> None:
        report = verify_split_registry_v2(self.registry, repo_root=REPO_ROOT)
        self.assertTrue(report["passed"])
        self.assertEqual(report["legacy_split_count"], LEGACY_EXPECTED_SPLIT_COUNT)
        self.assertEqual(report["new_split_count"], 4)
        self.assertEqual(report["legacy_sha256"], LEGACY_SPLIT_REGISTRY_SHA256)
        self.assertEqual(report["blind64_state"], "SEALED_UNTOUCHED")
        self.assertEqual(report["confirm32_state"], "SPENT")
        self.assertEqual(report["blind128_v2_state"], "MINT_ONLY_IF_V2_SUPERSEDES_V1")
        self.assertFalse(report["blind128_v2_minted"])
        self.assertEqual(report["overlap_report"]["overlap_count"], 0)
        self.assertGreater(report["overlap_report"]["n_pairwise_checks"], 700)

    def test_rejects_pairwise_overlap(self) -> None:
        with self.assertRaises(SplitRegistryVerificationError):
            verify_no_pairwise_overlap({"split_a": ["r1", "r2"], "split_b": ["r2", "r3"]})

    def test_rejects_within_split_duplicate(self) -> None:
        with self.assertRaises(SplitRegistryVerificationError):
            verify_no_pairwise_overlap({"split_a": ["r1", "r1"]})

    def test_rejects_tampered_manifest_sha(self) -> None:
        bad = copy.deepcopy(self.registry)
        for rec in bad["new_splits"]:
            if rec["split_id"] == "stage22_1bt_pub128":
                rec["manifest_sha256"] = "0" * 64
        with self.assertRaises(SplitRegistryVerificationError):
            verify_split_registry_v2(bad, repo_root=REPO_ROOT)

    def test_rejects_blind64_state_mutation(self) -> None:
        bad = copy.deepcopy(self.registry)
        for rec in bad["legacy_splits"]:
            if rec["split_id"] == "stage22_blind64":
                rec["canonical_state"] = "UNSEALED"
        with self.assertRaises(SplitRegistryVerificationError):
            verify_split_registry_v2(bad, repo_root=REPO_ROOT)

    def test_rejects_preminted_blind128_v2(self) -> None:
        bad = copy.deepcopy(self.registry)
        for rec in bad["new_splits"]:
            if rec["split_id"] == "stage22_blind128_v2":
                rec["minted"] = True
                rec["root_ids"] = ["oops_0001"]
        with self.assertRaises(SplitRegistryVerificationError):
            verify_split_registry_v2(bad, repo_root=REPO_ROOT)

    def test_rejects_reusing_spent_confirm32(self) -> None:
        bad = copy.deepcopy(self.registry)
        for rec in bad["legacy_splits"]:
            if rec["split_id"] == "stage22_atomic_confirm32":
                rec["reusable_in_stage22_confirmatory"] = True
        with self.assertRaises(SplitRegistryVerificationError):
            verify_split_registry_v2(bad, repo_root=REPO_ROOT)


class TestPoisonPillSuite(unittest.TestCase):
    def test_all_8_poison_pills_pass(self) -> None:
        report = run_poison_pill_suite()
        self.assertEqual(report["n_total"], 8)
        self.assertEqual(report["n_passed"], 8)
        self.assertTrue(report["all_passed"])
        for fx in report["fixtures"]:
            self.assertTrue(fx["passed"], msg=f"Pill {fx['pill_id']} ({fx['name']}) failed: {fx}")

    def test_pill1_extra_stop_codes(self) -> None:
        exp_bias = classify_a_d0r_gate(
            b2_comp_strict_roots=12,
            b1_strict_roots=16,
            b_abst_strict_roots=16,
            b2_jump_strict_roots=16,
            free_10id_exact=0.80,
            a_exact=0.95,
            b_exact_given_gold_a=0.95,
            s_exact_given_gold_ab=0.95,
            r_exact_given_gold_prefix=0.95,
            l_exact_given_gold_prefix=0.95,
            format_exact=1.0,
            pipes_exact=1.0,
            eos_exact=1.0,
        )
        self.assertEqual(exp_bias["status"], "STOP_EXPOSURE_BIAS")
        self.assertFalse(exp_bias["passed"])

        memo = classify_a_d0r_gate(
            b2_comp_strict_roots=12,
            b1_strict_roots=16,
            b_abst_strict_roots=16,
            b2_jump_strict_roots=16,
            free_10id_exact=0.75,
            a_exact=0.95,
            b_exact_given_gold_a=1.0,
            b_exact_given_gold_a_cf=0.50,
            s_exact_given_gold_ab=1.0,
            r_exact_given_gold_prefix=1.0,
            l_exact_given_gold_prefix=1.0,
            format_exact=1.0,
            pipes_exact=1.0,
            eos_exact=1.0,
        )
        self.assertEqual(memo["status"], "STOP_MEMORIZER_TRAP")
        self.assertFalse(memo["passed"])

    def test_pill3_extra_control_failures(self) -> None:
        low_ctrl = evaluate_hard_controls(
            n_roots=64,
            ctrl_n=4,
            power_68_strict_count=0,
            null_68_strict_count=0,
            power_68_twin_eq=True,
            null_68_twin_eq=True,
            parent_intact_all=True,
        )
        self.assertEqual(low_ctrl["status"], "FAIL_CONTROLS")
        mut_parent = evaluate_hard_controls(
            n_roots=64,
            ctrl_n=64,
            power_68_strict_count=0,
            null_68_strict_count=0,
            power_68_twin_eq=True,
            null_68_twin_eq=True,
            parent_intact_all=False,
        )
        self.assertEqual(mut_parent["status"], "FAIL_CONTROLS")
        null_leak = evaluate_hard_controls(
            n_roots=64,
            ctrl_n=64,
            power_68_strict_count=0,
            null_68_strict_count=1,
            power_68_twin_eq=True,
            null_68_twin_eq=True,
            parent_intact_all=True,
        )
        self.assertEqual(null_leak["status"], "FAIL_CONTROLS")

    def test_pill4_blocks_legacy_pass_even_with_high_alias_eq(self) -> None:
        res = evaluate_a_s1_gate(
            bypass_max_abs_diff=0.0,
            cache_intact_all=True,
            power_68_strict_count=0,
            null_68_strict_count=0,
            signal_causal_drop=0.20,
            gold_logit_delta=0.50,
            same_pred_despite_shuffle_rate=0.70,
            phase_strict_count=2,
            strict_pair_count=6,
            tail16_single_ans_loss=0.90,
            alias_equivariance=0.975,
        )
        self.assertEqual(res["status"], "FORMAT_INIT_ONLY")
        self.assertEqual(res["equivariance_status"], "VACUOUS_SIGNAL_BLIND")
        self.assertFalse(res["passed"])

    def test_pill5_alias_and_base_split_mismatch(self) -> None:
        c = [{"root_id_core": "r0", "aliases": ("K", "M"), "base_split": "s22_1bt_pub128_v1"}]
        d_alias = [{"root_id_core": "r0", "aliases": ("M", "K"), "base_split": "s22_1bt_pub128_v1"}]
        d_split = [{"root_id_core": "r0", "aliases": ("K", "M"), "base_split": "other"}]
        with self.assertRaises(AssertionError):
            assert_paired_cells_aligned(c, d_alias)
        with self.assertRaises(AssertionError):
            assert_paired_cells_aligned(c, d_split)

    def test_pill6_missing_and_over_read_kept_in_denominator(self) -> None:
        res = score_records_keep_timeouts(
            [
                {"exact_correct": True},
                {"over_read": True, "exact_correct": True},
                {"timeout": True, "exact_correct": True},
            ],
            expected_total=4,
        )
        self.assertEqual(res["correct"], 1)
        self.assertEqual(res["denominator"], 4)
        self.assertEqual(res["over_read_count"], 1)
        self.assertEqual(res["timeout_count"], 1)
        self.assertEqual(res["missing_count"], 1)
        self.assertAlmostEqual(res["accuracy"], 0.25)

    def test_pill7_stale_gold_suffix_rejected(self) -> None:
        opt = {0: "A", 1: "B", 2: "C", 3: "D"}
        s_g, r_g, l_g = recompute_sum_suffix_z4(a_val=1, b_val=2, delta=0, option_map=opt)
        res = evaluate_legal_wrong_a_causal_chain(
            [
                {
                    "a_gold": 1,
                    "b_gold": 2,
                    "a_cf": 2,
                    "delta": 0,
                    "option_map": opt,
                    "suffix_recomputed": True,
                    "s_cf": s_g,
                    "r_cf": r_g,
                    "L_cf": l_g,
                    "pred_s": s_g,
                    "pred_r": r_g,
                    "pred_L": l_g,
                }
            ]
        )
        self.assertEqual(res["status"], "FAIL_CAUSAL_CHAIN")
        self.assertEqual(res["stale_gold_suffix_count"], 1)

    def test_pill8_low_contrast_warning_and_exact_glrt_threshold(self) -> None:
        warn = evaluate_4part_glrt_admission(
            nu_hat_rad=0.01,
            mf_b_abs=0.12,
            pilot_powers=[1.0] * 512,
            glrt_sec_peak=0.10,
            sigma_hat=0.1,
        )
        self.assertTrue(warn["admitted"])
        self.assertIn("low_contrast_lt_0p15", warn["warnings"])
        self.assertAlmostEqual(warn["glrt_raw_snr_threshold"], 0.056424, places=4)
        self.assertAlmostEqual(warn["glrt_threshold"], 0.25, places=6)

        bad_ctrl = evaluate_public_panel_gate(
            strict_hits=64,
            n_roots=64,
            min_strict_rate=0.5,
            controls={"passed": False, "reasons": ["power_68_leak:1"]},
        )
        self.assertEqual(bad_ctrl["status"], "FAIL_CONTROLS")


class TestC63NegativeControlArchive(unittest.TestCase):
    def test_committed_sanitized_receipts_pass_check(self) -> None:
        report = check_sanitized_dir(C63_OUT_DIR)
        self.assertTrue(report["passed"])
        self.assertEqual(report["files_checked"], 3)
        self.assertTrue(report["lineage_match"])

    def test_exact_empirical_negative_control_numbers(self) -> None:
        s1 = json.loads((C63_OUT_DIR / "c63_a_s1_sanitized.json").read_text(encoding="utf-8"))
        d0r = json.loads((C63_OUT_DIR / "c63_a_d0r_sanitized.json").read_text(encoding="utf-8"))
        summary = json.loads((C63_OUT_DIR / "c63_negative_control_summary.json").read_text(encoding="utf-8"))

        # c63_a_s1 empirical proof & false-green diagnosis
        self.assertEqual(s1["raw_legacy_status"], "PASS")
        self.assertTrue(s1["false_green_diagnosed"])
        self.assertEqual(s1["hardened_r2_verdict"]["status"], "FORMAT_INIT_ONLY")
        self.assertEqual(s1["hardened_r2_verdict"]["equivariance_status"], "VACUOUS_SIGNAL_BLIND")
        self.assertEqual(s1["metrics"]["strict_pair_count"], 1)
        self.assertEqual(s1["metrics"]["n_pairs"], 40)
        self.assertAlmostEqual(s1["metrics"]["signal_causal_drop"], -0.025, places=6)
        self.assertAlmostEqual(s1["metrics"]["gold_logit_delta"], -0.0015625, places=7)
        self.assertAlmostEqual(s1["speedup_vs_352_wall"], 1.3932, places=3)
        self.assertNotIn("history", s1)

        # c63_a_d0r empirical proof & CLEAN-only 3:1 memorization loophole
        s256 = d0r["step_256"]
        self.assertEqual(s256["B1_strict_roots"], 0)
        self.assertEqual(s256["B_ABST_strict_roots"], 0)
        self.assertEqual(s256["B2_jump_strict_roots"], 0)
        self.assertEqual(s256["B2_comp_strict_roots"], 1)
        self.assertEqual(s256["counts"]["FREE_10ID_exact"], 9)
        self.assertEqual(s256["free_run_first_error_codes"]["ERR_A"], 23)
        self.assertEqual(s256["counts"]["B_exact_given_gold_A"], 32)
        self.assertFalse(d0r["clean_only_loophole_diagnosis"]["cf64_evaluated"])
        self.assertEqual(d0r["hardened_r2_verdict"]["status"], "STOP_ADDRESS")
        self.assertNotIn("history", d0r)

        self.assertEqual(summary["c63_a_s1"]["strict_pair"], "1/40")
        self.assertEqual(summary["c63_a_d0r"]["B_given_gold_A"], "32/32")
        self.assertEqual(summary["codec_disposition"], "OOD_CLIFF_DISQUALIFIED_FOR_1BT")

    def test_privacy_leak_detector_catches_dirty_strings(self) -> None:
        fake_win = chr(67) + ":/" + "fake_dir"
        fake_posix = "/" + "ho" + "me/" + "alice"
        fake_mail = "user" + "@" + "example" + ".com"
        self.assertIn("drive_path", find_privacy_leaks({"p": fake_win}, check_local_user=False))
        self.assertIn("private_dir", find_privacy_leaks({"p": fake_posix}, check_local_user=False))
        self.assertIn("email", find_privacy_leaks({"p": fake_mail}, check_local_user=False))

    def test_sanitizer_rejects_nonfinite_float(self) -> None:
        dirty = {
            "alphabet_sha256": "a" * 64,
            "baseline_signal_tokens": 352,
            "checkpoint_lora_sha256": "b" * 64,
            "codec_name": "space_alpha_bijective_63",
            "compact_serializer_audit": {"encode_calls": 1},
            "domain_prefix": "EMFF_STAGE22_HOST_1A_V1",
            "expected_signal_tokens": 63,
            "history": [
                {
                    "grad_norm_preclip": float("nan"),
                    "nonfinite_grad_count": 0,
                    "loss": 1.0,
                    "lr": 1e-4,
                    "grad_norm_by_task": {"SIGN": 0.1, "PHASE": 0.1, "JUMP": 0.1},
                    "loss_by_output_field": {"single_ans": 1.0},
                }
            ],
            "is_mock": True,
            "locked_train_config": {},
            "matched_baseline_spec_id": "X",
            "signal_compression_ratio": 5.5,
            "spec_id": "X",
            "stage": "run_a_s1",
            "status": "PASS",
            "total_steps": 1,
            "val_anti_shortcut_audit": {
                "NULL_68": {"ctrl_twin_identical_all": True, "strict_pair_acc": 0.0, "strict_pair_count": 0},
                "POWER_68": {"ctrl_twin_identical_all": True, "strict_pair_acc": 0.0, "strict_pair_count": 0},
                "alias_equivariance": {"semantic_equivariance_rate": 0.5},
                "cache_intact_all": True,
                "deceptive_text_bypass": {"max_abs_diff": 0.0, "passed": True},
                "full_pair_metrics": {
                    "by_flow": {"PHASE": {"n": 8, "strict_pair": 0}},
                    "first_id_flip_rate": 0.1,
                    "n_pairs": 40,
                    "side0_count": 0,
                    "side1_count": 0,
                    "strict_pair_acc": 0.0,
                    "strict_pair_count": 0,
                },
                "gold_logit_delta": 0.0,
                "matched_signal_shuffle": {
                    "orig_side0_acc": 0.0,
                    "same_pred_despite_shuffle_rate": 1.0,
                    "shuffled_acc": 0.0,
                    "signal_causal_drop": 0.0,
                },
                "option_remap_equivariance": {"semantic_equivariance_rate": 0.5},
                "prefix_hash_invariance": {"passed": True},
            },
            "wall_seconds": 10.0,
        }
        with self.assertRaises(ValueError):
            sanitize_c63_a_s1(dirty, source_sha256="c" * 64, source_bytes=10)
        dirty_d0r = {"history": [{"grad_norm_preclip": float("inf"), "nonfinite_grad_count": 0, "loss": 1.0, "lr": 1e-4, "grad_norm_by_task": {}, "loss_by_output_field": {}}]}
        with self.assertRaises(ValueError):
            sanitize_c63_a_d0r(dirty_d0r, source_sha256="d" * 64, source_bytes=10)


class TestPackageHygieneAndManifest(unittest.TestCase):
    def test_lf_utf8_no_bom_no_pycache_no_leaks_and_sha256sums(self) -> None:
        manifest_path = PKG_DIR / "SHA256SUMS"
        self.assertTrue(manifest_path.exists())
        manifest_bytes = manifest_path.read_bytes()
        self.assertNotIn(b"\r", manifest_bytes)
        self.assertFalse(manifest_bytes.startswith(b"\xef\xbb\xbf"))

        files = [
            p
            for p in PKG_DIR.rglob("*")
            if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts
        ]
        # Ensure zero __pycache__ committed/left inside package
        self.assertEqual(list(PKG_DIR.rglob("__pycache__")), [])

        rel_sorted = sorted(p.relative_to(PKG_DIR).as_posix() for p in files)
        expected_lines: list[str] = []
        local_user = os.environ.get("USERNAME", "")
        drive_pat = re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/")
        email_pat = re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}")

        for rel in rel_sorted:
            p = PKG_DIR / rel
            raw = p.read_bytes()
            self.assertNotIn(b"\r", raw, msg=f"CRLF found in {rel}")
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), msg=f"BOM found in {rel}")
            text = raw.decode("utf-8")
            norm = text.replace("\\", "/")
            self.assertIsNone(drive_pat.search(norm), msg=f"Drive path in {rel}")
            self.assertIsNone(email_pat.search(norm), msg=f"Email in {rel}")
            if len(local_user) >= 4 or (local_user and not local_user.isascii()):
                self.assertIsNone(
                    re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", text, re.I),
                    msg=f"Username in {rel}",
                )
            if rel.endswith(".json"):
                parsed = json.loads(text)
                self.assertEqual(find_privacy_leaks(parsed), [], msg=f"Privacy leak in {rel}")
                _assert_finite(parsed, rel)
            expected_lines.append(f"{hashlib.sha256(raw).hexdigest()}  {rel}\n")

        self.assertEqual(manifest_bytes.decode("utf-8"), "".join(expected_lines))

    def test_v2_1_roots_disjoint_from_split_registry_v2_and_blind128_unminted(self) -> None:
        from research.stage22_host_1a_v2.data_s22a_v2 import (
            build_s22a_v2_1_multisnr_offaxis_pools,
            build_s22a_v2_1_val64_stress,
        )
        from ..verify_splits_v2 import verify_external_roots_disjoint_from_registry_v2

        p4 = build_s22a_v2_1_multisnr_offaxis_pools(
            codec_name="base352", n_per_flow=4, verify_oracles=True
        )
        stress4 = build_s22a_v2_1_val64_stress(n_roots=4, verify_oracles=True)
        rep = verify_external_roots_disjoint_from_registry_v2({
            "a_s2_v2_1_fit": [r.root_id for fl in p4.values() for r in fl],
            "a_s2_val64_stress": [r.root_id for r in stress4["B2"]],
        })
        self.assertTrue(rep["passed"])
        self.assertTrue(rep["registry_verified"])
        self.assertFalse(rep["blind128_v2_minted"])


def _assert_finite(obj: object, ctx: str) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise AssertionError(f"Non-finite float in {ctx}: {obj!r}")


if __name__ == "__main__":
    unittest.main()
