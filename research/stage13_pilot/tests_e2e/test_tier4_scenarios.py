"""Tier 4 E2E Tests: Real-World End-to-End Pipeline & Audit Scenarios (10 Tests).

Covers `--mock-tiny` Phase 1/2/3 CLI pipelines, subprocess isolated worker
inference, sequential G0/FP64/two-sided/2x2/hygiene audit chain, budget guard,
mocked Colab lifecycle, gated live-GPU report verification, and repo purity gate.
"""
from __future__ import annotations

import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from typing import Any

import numpy as np
import torch

from research.stage13_pilot.tests_e2e import harness as H


class TestTier4Scenarios(unittest.TestCase):
    """Tier 4 Real-World End-to-End Scenarios (10 tests)."""

    def test_t4_s01_phase1_mock_tiny_cli_e2e_oracle_arm_o(self) -> None:
        script = H.MilestoneResolver.require_module_path("run_stage13_pilot", "M1")
        before = H.snapshot_tree(H.STAGE13_DIR)
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "phase1_e2e"
            cp = H.run_cli([
                str(script), "--phase", "1", "--mock-tiny", "--no-run-ablations",
                "--joint-steps", "2", "--format-steps", "2", "--rf-steps", "2",
                "--output-dir", str(out_dir), "--seed", "13001",
            ])
            self.assertEqual(cp.returncode, 0, msg=cp.stderr[-2000:])
            rep_path = out_dir / "stage13_report.json"
            self.assertTrue(rep_path.is_file())
            rep = json.loads(rep_path.read_text(encoding="utf-8"))
            H.assert_finite_json_obj(rep)
            rep_txt = json.dumps(rep)
            for fname, meta in H.EXPECTED_ALLOWLIST.items():
                self.assertIn(meta["sha256"], rep_txt, msg=f"Missing allowlist SHA for {fname}")
            arm_o = rep["arms"]["O"]
            self.assertEqual(arm_o["provenance"], "oracle_query_diagnostic")
            self.assertTrue(bool(arm_o["g0_audits"]["gate0_pure_text"]["gate0_pass"]))
            self.assertTrue(bool(arm_o["g0_audits"]["fp64_kernel_audit"]["kernel_audit_pass"]))
            self.assertEqual(int(H.run_hygiene_scan([rep_path])["hygiene_hits"]), 0)
        after = H.snapshot_tree(H.STAGE13_DIR)
        self.assertEqual(before, after, msg=f"Unexpected files in stage13_pilot: {after - before}")

    def test_t4_s02_phase2_mock_tiny_cli_e2e_c3_bplus_and_b0(self) -> None:
        H.MilestoneResolver.require_module("query_heads", "M2")
        script = H.MilestoneResolver.require_module_path("run_stage13_pilot", "M2")
        before = H.snapshot_tree(H.STAGE13_DIR)
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "phase2_e2e"
            cp = H.run_cli([str(script), "--phase", "2", "--mock-tiny", "--output-dir", str(out_dir), "--seed", "13001"])
            self.assertEqual(cp.returncode, 0, msg=cp.stderr[-2000:])
            rep = json.loads((out_dir / "stage13_report.json").read_text(encoding="utf-8"))
            H.assert_finite_json_obj(rep)
            self.assertEqual(rep["arms"]["B+"]["provenance"], "supervised_query_grounding")
            self.assertEqual(rep["arms"]["B0"]["provenance"], "end_to_end_control")
            self.assertFalse(bool(rep["arms"]["B+"]["inference_parser_used"]))
            self.assertFalse(bool(rep["arms"]["B0"]["inference_parser_used"]))
            self.assertIn("G5", rep["gates"])
            self.assertIn("attribution_2x2", rep["arms"]["B+"])
        after = H.snapshot_tree(H.STAGE13_DIR)
        self.assertEqual(before, after)

    def test_t4_s03_phase3_mock_tiny_cli_e2e_c5_coherent_phase(self) -> None:
        H.MilestoneResolver.require_module("c5_channel_experiment", "M3")
        script = H.MilestoneResolver.require_module_path("run_stage13_pilot", "M3")
        before = H.snapshot_tree(H.STAGE13_DIR)
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "phase3_e2e"
            cp = H.run_cli([str(script), "--phase", "3", "--mock-tiny", "--output-dir", str(out_dir), "--seed", "13001"])
            self.assertEqual(cp.returncode, 0, msg=cp.stderr[-2000:])
            rep = json.loads((out_dir / "stage13_report.json").read_text(encoding="utf-8"))
            H.assert_finite_json_obj(rep)
            c5 = rep["c5_channel_experiment"]
            self.assertGreaterEqual(float(c5["coherent_J"]["accuracy"]), 0.95)
            self.assertGreaterEqual(float(c5["anchor_star_3d_minus_2"]["accuracy"]), 0.95)
            self.assertLessEqual(abs(float(c5["pure_power_baseline"]["accuracy"]) - 0.5), 0.08)
        after = H.snapshot_tree(H.STAGE13_DIR)
        self.assertEqual(before, after)

    def test_t4_s04_subprocess_worker_e2e_inference_workflow(self) -> None:
        worker_path = H.MilestoneResolver.require_module_path("neural_worker_v13", "M2")
        sanitize_fn = H.MilestoneResolver.require_symbol("data_loader_v13", "sanitize_rows_for_neural_worker", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13301, milestone="M2")
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl", max_rows=4)
        fb_row = H.load_allowlist_rows("train_atomic.jsonl", max_rows=16)[14]
        perm_row = H.load_locked_challenge_rows(max_rows=7)[6]
        mixed_rows = sanitize_fn(dev_rows + [fb_row, perm_row])
        with tempfile.TemporaryDirectory() as td:
            in_p = Path(td) / "mixed_in.jsonl"
            H.write_jsonl(in_p, mixed_rows)
            for arm in ("B0", "B+"):
                bridge = H.instantiate_bridge(lm, tok, arm=arm, milestone="M2")
                H.freeze_for_joint_whitelist(bridge)
                ckpt = Path(td) / f"ckpt_{arm}.pt"
                bridge.export_checkpoint(ckpt)
                out_norm = Path(td) / f"out_{arm}_normal.jsonl"
                out_ndr = Path(td) / f"out_{arm}_ndr.jsonl"
                out_kf = Path(td) / f"out_{arm}_kf.jsonl"
                for m_name, o_p in (("normal", out_norm), ("ndr", out_ndr), ("erased_keep_flags", out_kf)):
                    cp = H.run_cli([
                        str(worker_path), "--checkpoint", str(ckpt), "--sanitized-input-jsonl", str(in_p),
                        "--output-jsonl", str(o_p), "--arm", arm, "--mode", m_name, "--mock-tiny",
                    ])
                    self.assertEqual(cp.returncode, 0, msg=cp.stderr[-1000:])
                preds_n = H.read_jsonl(out_norm)
                preds_ndr = H.read_jsonl(out_ndr)
                preds_kf = H.read_jsonl(out_kf)
                self.assertEqual(len(preds_n), 6)
                self.assertEqual([r["raw_output"] for r in preds_ndr], [r["raw_output"] for r in preds_kf])

    def test_t4_s05_full_gate0_fp64_twosided_2x2_hygiene_audit_chain(self) -> None:
        cap_fn = H.MilestoneResolver.require_symbol("eval_v13", "capture_native_gate0_reference", "M1")
        g0_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_gate0_pure_text_audit", "M1")
        fp64_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_fp64_kernel_audit", "M1")
        two_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_two_sided_erased_check", "M1")
        ndr_fn = H.MilestoneResolver.require_symbol("eval_v13", "run_ndr_eq_keep_flags", "M1")
        lm, tok = H.instantiate_tiny_mock(seed=13302, milestone="M1")
        bridge = H.instantiate_bridge(lm, tok, arm="O", milestone="M1")
        gate0_rows = H.load_allowlist_rows("gate0_pure_text_128.jsonl", max_rows=16)
        dev_rows = H.load_allowlist_rows("dev_atomic.jsonl")
        rows_512 = [dict(r, example_id=f"{r['example_id']}_{k}") for k in range(2) for r in dev_rows]
        native_ref = H.call_with_accepted_kwargs(cap_fn, lm, tok, gate0_rows, decode_steps=4)
        g0 = g0_fn(bridge, native_ref, decode_steps=4)
        fp64 = H.call_with_accepted_kwargs(fp64_fn, bridge, rows_512, H.EXPECTED_TRAIN_STATS, min_points=512, rel_tol=1e-5)
        p1_rows = [r for r in dev_rows if r["primitive"] == "P1"][:6]
        pairs = [(r, dict(r, example_id=f"{r['example_id']}_opp", target=("S1:LO ANS:NO" if "HI" in r["target"] else "S1:HI ANS:YES"))) for r in p1_rows]
        two = H.call_with_accepted_kwargs(two_fn, bridge, pairs)
        ndr = H.call_with_accepted_kwargs(ndr_fn, bridge, dev_rows[:8])
        self.assertTrue(bool(g0["gate0_pass"]))
        self.assertTrue(bool(fp64["kernel_audit_pass"]))
        self.assertTrue(bool(two["outputs_bitwise_equal"]))
        self.assertEqual(float(ndr["max_first_step_abs_logit_diff"]), 0.0)

    def test_t4_s06_budget_guard_graceful_early_exit_e2e(self) -> None:
        script = H.MilestoneResolver.require_module_path("run_stage13_pilot", "M1")
        before = H.snapshot_tree(H.STAGE13_DIR)
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "budget_stop"
            cp = H.run_cli([
                str(script), "--phase", "1", "--mock-tiny", "--no-run-ablations",
                "--joint-steps", "2", "--format-steps", "2", "--rf-steps", "2",
                "--budget-minutes", "0.0001", "--output-dir", str(out_dir),
            ])
            self.assertNotIn("Traceback (most recent call last)", cp.stderr)
            rep_path = out_dir / "stage13_report.json"
            if rep_path.is_file():
                rep = json.loads(rep_path.read_text(encoding="utf-8"))
                H.assert_finite_json_obj(rep)
                self.assertTrue(str(rep.get("status", "")) != "")
        after = H.snapshot_tree(H.STAGE13_DIR)
        self.assertEqual(before, after)

    def test_t4_s07_mocked_colab_launcher_full_lifecycle_e2e(self) -> None:
        mod = H.MilestoneResolver.require_module("launch_colab_stage13", "M1")
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "colab_e2e"
            calls: list[list[str]] = []

            def _fake_run(args: list[str], **kwargs: Any) -> subprocess.CompletedProcess[str]:
                calls.append(list(args))
                joined = " ".join(args)
                if "usage" in joined:
                    return subprocess.CompletedProcess(args, 0, "Active assignments: 0\nUsage rate: 0.00/hr\n", "")
                if "new" in joined:
                    if "A100" in joined:
                        return subprocess.CompletedProcess(args, 1, "", "unavailable")
                    return subprocess.CompletedProcess(args, 0, "connected L4", "")
                if "download" in joined:
                    import tarfile
                    tar_p = Path(args[-1])
                    tar_p.parent.mkdir(parents=True, exist_ok=True)
                    rep_f = Path(td) / "stage13_report.json"
                    rep_f.write_text('{"status": "COMPLETED", "seed": 13001}\n', encoding="utf-8")
                    with tarfile.open(tar_p, "w:gz") as tf:
                        tf.add(rep_f, arcname="stage13_report.json")
                    return subprocess.CompletedProcess(args, 0, "ok", "")
                return subprocess.CompletedProcess(args, 0, "ok", "")

            orig_run = mod.run_cmd
            orig_res = getattr(mod, "resolve_colab_exe", None)
            orig_sleep = mod.time.sleep
            try:
                mod.run_cmd = _fake_run
                mod.time.sleep = lambda _: None
                if orig_res is not None:
                    mod.resolve_colab_exe = lambda: "colab"
                rc = mod.main(["--phase", "1", "--seed", "13001", "--out-dir", str(out_dir)])
            finally:
                mod.run_cmd = orig_run
                mod.time.sleep = orig_sleep
                if orig_res is not None:
                    mod.resolve_colab_exe = orig_res
            self.assertEqual(int(rc), 0)
            self.assertTrue((out_dir / "launcher_meta.json").is_file())
            self.assertEqual(int(H.run_hygiene_scan([out_dir / "launcher_meta.json"])["hygiene_hits"]), 0)
            self.assertTrue(any("stop" in " ".join(c) for c in calls))

    def test_t4_s08_live_gpu_report_verifier_phase1(self) -> None:
        rep_path = H.MilestoneResolver.require_phase_artifact(1, "stage13_report.json", "M1")
        rep = json.loads(rep_path.read_text(encoding="utf-8"))
        H.assert_finite_json_obj(rep)
        self.assertEqual(int(H.run_hygiene_scan([rep_path])["hygiene_hits"]), 0)
        arm_o = rep["arms"]["O"]
        g0_aud = arm_o.get("g0_audits", arm_o)
        w0 = arm_o.get("w0_final", arm_o)
        dev = arm_o["dev_atomic"]
        cs = arm_o["challenge_set"]
        self.assertTrue(bool(g0_aud["gate0_pure_text"]["gate0_pass"]))
        self.assertEqual(int(g0_aud["fp64_kernel_audit"]["violations"]), 0)
        self.assertGreaterEqual(float(arm_o["thresh_flip_both_acc"]), 0.85)
        self.assertGreaterEqual(float(arm_o["dir_flip_both_acc"]), 0.85)
        self.assertGreaterEqual(float(arm_o["legal_rate"]), 0.99)
        self.assertGreaterEqual(float(arm_o["w_flip_both_acc"]), 0.75)
        self.assertGreaterEqual(float(arm_o["q_flip_both_acc"]), 0.75)
        for blk in (dev, cs):
            self.assertGreaterEqual(float(blk["P1"]), 0.80)
            self.assertGreaterEqual(float(blk["P2"]), 0.80)
            self.assertGreaterEqual(float(blk["P3_ANS"]), 0.80)
        self.assertGreaterEqual(float(H.get_first_present(w0, ("safe_recall", "w0_safe_recall"))), 0.95)
        self.assertGreaterEqual(float(H.get_first_present(w0, ("old_recall", "w0_old_recall"))), 0.95)
        self.assertGreater(float(H.get_first_present(w0, ("L_mean_nat", "L_mean"))), 5.0)
        self.assertGreater(float(H.get_first_present(w0, ("L_lcb95_nat", "L_lcb95"))), 4.0)
        self.assertTrue(bool(rep["promote_to_phase2"]))

    def test_t4_s09_live_gpu_report_verifier_phase2_and_phase3(self) -> None:
        p2_path = H.MilestoneResolver.require_phase_artifact(2, "stage13_report.json", "M2")
        p3_path = H.MilestoneResolver.require_phase_artifact(3, "stage13_report.json", "M3")
        p2 = json.loads(p2_path.read_text(encoding="utf-8"))
        p3 = json.loads(p3_path.read_text(encoding="utf-8"))
        H.assert_finite_json_obj(p2)
        H.assert_finite_json_obj(p3)
        self.assertEqual(int(H.run_hygiene_scan([p2_path, p3_path])["hygiene_hits"]), 0)
        bplus = p2["arms"]["B+"]
        self.assertEqual(bplus["provenance"], "supervised_query_grounding")
        self.assertEqual(p2["arms"]["B0"]["provenance"], "end_to_end_control")
        self.assertFalse(bool(bplus["inference_parser_used"]))
        self.assertFalse(bool(p2["arms"]["B0"]["inference_parser_used"]))
        self.assertGreater(float(bplus["p_hat_std"]), 0.05)
        self.assertGreaterEqual(float(bplus["symm_perm_stability"]), 0.95)
        self.assertGreaterEqual(float(bplus["legal_rate"]), 0.99)
        attr_m = bplus["attribution_2x2"]["matrix"]
        phat_cstar = H.get_first_present(attr_m, ("p_hat_c_star", "phat_cstar"), context="attribution_2x2.matrix")
        self.assertGreaterEqual(float(phat_cstar["exact_acc"]), 0.90)
        self.assertGreaterEqual(float(bplus["challenge_breakdowns"]["by_condition"]["8_ood_template"]["exact_acc"]), 0.85)
        cs = bplus["challenge_set"]
        self.assertGreaterEqual(float(cs["P1"]), 0.75)
        self.assertGreaterEqual(float(cs["P2"]), 0.75)
        self.assertGreaterEqual(float(cs["P3_ANS"]), 0.75)
        self.assertGreaterEqual(float(bplus["w_flip_both_acc"]), 0.70)
        self.assertGreaterEqual(float(bplus["q_flip_both_acc"]), 0.70)
        g5 = p2["gates"]["G5"]
        self.assertTrue(bool(g5["pass"]))
        merged_g5 = {**g5, **bplus}
        self.assertGreaterEqual(float(H.get_first_present(merged_g5, ("p1_p2_minus_keep_flags_diff", "keep_flags_diff"))), 0.15)
        self.assertGreater(float(H.get_first_present(merged_g5, ("p1_p2_minus_keep_flags_lcb95", "keep_flags_lcb95"))), 0.0)
        self.assertGreaterEqual(float(H.get_first_present(merged_g5, ("p1_p2_minus_fixed_unif_diff", "fixed_unif_diff"))), 0.10)
        self.assertGreater(float(H.get_first_present(merged_g5, ("p1_p2_minus_fixed_unif_lcb95", "fixed_unif_lcb95"))), 0.0)

        c5 = p3["c5_channel_experiment"]
        self.assertGreaterEqual(float(c5["coherent_J"]["accuracy"]), 0.95)
        self.assertGreaterEqual(float(c5["anchor_star_3d_minus_2"]["accuracy"]), 0.95)
        self.assertLessEqual(abs(float(c5["pure_power_baseline"]["accuracy"]) - 0.5), 0.08)
        self.assertLessEqual(abs(float(c5["self_probe_gram_baseline"]["accuracy"]) - 0.5), 0.08)
        if "arms" in p3 and "B_coherent" in p3["arms"]:
            bcoh = p3["arms"]["B_coherent"]
            self.assertEqual(int(bcoh["g0_audits"]["fp64_kernel_audit"]["violations"]), 0)
            self.assertGreaterEqual(float(bcoh["symm_perm_stability"]), 0.95)

    def test_t4_s10_full_repo_purity_frozen_immutability_and_hygiene_gate(self) -> None:
        """[Self-Contained] Full repo purity, frozen OIDs, hygiene scan, and CI scanner check."""
        ci_mod = H.get_hygiene_ci_mod()
        ignored_parts = {"__pycache__", ".pytest_cache"}
        ignored_suffixes = {".pyc", ".pyo", ".pt", ".pth", ".ckpt", ".log"}
        files = [
            p
            for p in sorted(H.STAGE13_DIR.rglob("*"))
            if (p.is_file() or p.is_symlink())
            and not any(part in ignored_parts for part in p.parts)
            and p.suffix.lower() not in ignored_suffixes
        ]
        self.assertGreater(len(files), 0)
        scan = H.run_hygiene_scan(files)
        self.assertEqual(int(scan["hygiene_hits"]), 0, msg=scan["hits"])
        for p in files:
            ci_mod.scan_file_hygiene(H.REPO_ROOT, p.relative_to(H.REPO_ROOT).as_posix())

        oid = subprocess.check_output(
            ["git", "-C", str(H.REPO_ROOT), "rev-parse", "HEAD:research/stage9a"],
            text=True,
            encoding="utf-8",
        ).strip()
        self.assertEqual(oid, H.STAGE9A_FROZEN_TREE_OID)
        for rel in H.FROZEN_TRACKED_PATHS:
            st = subprocess.check_output(
                ["git", "-C", str(H.REPO_ROOT), "status", "--porcelain", "--", rel],
                text=True,
                encoding="utf-8",
            ).strip()
            self.assertEqual(st, "", msg=f"Frozen path touched: {rel} -> {st}")
