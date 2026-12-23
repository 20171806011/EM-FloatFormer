"""Comprehensive CPU unit & E2E test suite for Stage 22 Round-2 (`research.stage22_r2`).

Covers:
1. `R2_GATE_TICKET.json` deterministic regeneration (`--check`) & exact locked constant provenance.
2. `d0r_4way_diag.py` `--mock` E2E on both `table_352` and `space_alpha_bijective_63`
   (NLL legal-set decomposition identity `< 1e-4`, 4-way keys, wrong-A recomputed counterfactuals).
3. `r2_host_runner.py` `--mock` E2E (`smoke -> run_a_s1 -> run_a_d0r 4->8 continuation -> run_a_s2 -> eval_public`)
   across `table_352` and `space_alpha_bijective_63` + fail-closed `A-D0R` isolation & codec guards.
4. `eval_1bt_strong_host_r2.py` `--mock` E2E for `table_352`, `space_alpha_bijective_63`, and
   `dense_offset_digit_131` (separate `canonical_table_sha256` vs `compact_prompt_sha256`, tamper
   rejection, source-label-swap invariance, Holm-Bonferroni correction, clean non-inferiority,
   root-level paired DiD, oracle table recovery, and `POWER_68`/`NULL_68` twin cache identity).
5. Package hygiene (pure LF, UTF-8 without BOM, zero host paths/emails, finite JSON,
   zero `__pycache__`, exact `SHA256SUMS` for `stage22_r2` and `stage22_host_1a`).
"""
from __future__ import annotations

from contextlib import redirect_stdout
import hashlib
import io
import json
import math
from pathlib import Path
import re
import tempfile
import unittest

import torch

from research import stage22_host_1a as s22a
from research import stage22_host_1a_compact as s22c
from research import stage22_phys_1b as s22b
from research.stage22_phys_1b.frontend_1bt import (
    PermittedPhysicalMetadata,
    PromptBlindPhysicalFrontend1BT,
    SealedFrontendTable1BT,
)
from research.stage22_phys_1b.panels_1bt import ALL_PANELS_1BT, build_all_panels_for_cell

from ..build_gate_ticket import (
    DEFAULT_TICKET_PATH,
    check_r2_gate_ticket,
    main as ticket_main,
)
from ..d0r_4way_diag import (
    compute_nll_legal_set_decomposition,
    main as diag_main,
)
from ..eval_1bt_strong_host_r2 import (
    apply_holm_bonferroni,
    compute_paired_did_stats,
    compute_paired_root_stats,
    main as eval_1bt_main,
    prepare_sealed_prompt_r2,
)
from ..r2_host_runner import (
    cmd_run_a_s2,
    main as runner_main,
)

PKG_ROOT = Path(__file__).resolve().parents[1]
S22A_ROOT = PKG_ROOT.parent / "stage22_host_1a"


class TestStage22R2(unittest.TestCase):
    _prev_num_threads: int | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls._prev_num_threads = torch.get_num_threads()
        torch.set_num_threads(1)

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._prev_num_threads is not None:
            torch.set_num_threads(cls._prev_num_threads)

    def test_01_gate_ticket_deterministic_check_and_provenance(self) -> None:
        ok, msg = check_r2_gate_ticket(DEFAULT_TICKET_PATH)
        self.assertTrue(ok, msg)
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = ticket_main(["--check"])
        self.assertEqual(rc, 0)

        ticket = json.loads(DEFAULT_TICKET_PATH.read_text(encoding="utf-8"))
        self.assertEqual(ticket["schema"], "stage22_r2_gate_ticket_v1")
        self.assertEqual(
            ticket["execution_order"],
            [
                "compact63_s1_160_d0r_256",
                "table352_s1_160_d0r_256_512",
                "conditional_dense131_s1_160_d0r_256",
                "a_s2_256_or_512_from_matching_a_s1",
                "frozen_strong_host_1bt",
                "checkpoint_e1_independent_signoff",
            ],
        )

        # Verify exact repo-locked constant exports match live Python modules
        c1a = ticket["repo_locked_constants"]["stage22_host_1a"]
        self.assertEqual(c1a["S22A_SPEC_ID"], s22a.S22A_SPEC_ID)
        self.assertEqual(c1a["S22A_DOMAIN_PREFIX"], s22a.S22A_DOMAIN_PREFIX)
        self.assertEqual(c1a["S22A_D0R_PASS_THRESH"], s22a.S22A_D0R_PASS_THRESH)
        self.assertEqual(c1a["S22A_S1_TOTAL_STEPS"], s22a.S22A_S1_TOTAL_STEPS)
        self.assertEqual(c1a["S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1"], s22a.S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1)
        c1c = ticket["repo_locked_constants"]["stage22_host_1a_compact"]
        self.assertEqual(c1c["S22C_CERTIFIED_SPACE_ALPHA_255_SHA256"], s22c.S22C_CERTIFIED_SPACE_ALPHA_255_SHA256)
        self.assertEqual(c1c["S22C_CODEC_EXPECTED_TOKENS"], s22c.S22C_CODEC_EXPECTED_TOKENS)
        c1b = ticket["repo_locked_constants"]["stage22_phys_1b"]
        self.assertEqual(c1b["STAGE22_1B_SPEC_ID"], s22b.STAGE22_1B_SPEC_ID)
        self.assertEqual(c1b["ALL_PANELS_1BT"], list(ALL_PANELS_1BT))

        # Verify newly pre-registered Round-2 policy sections
        d0r_g = ticket["a_d0r_gate"]
        self.assertEqual(d0r_g["root_gate_metric"], "comp_strict_roots")
        self.assertEqual(d0r_g["pass_thresh_per_16"], 15)
        self.assertTrue(d0r_g["free_10id_diagnostic_only"])

        s2_p = ticket["a_s2_policy"]
        self.assertEqual(s2_p["resume_from"], "matching_codec_a_s1_only")
        self.assertTrue(s2_p["never_from_a_d0r"])
        self.assertEqual(s2_p["engineering_checkpoint_step"], 256)
        self.assertEqual(s2_p["fixed_ceiling_step"], 512)
        self.assertIsNone(s2_p["dev_gate64_pass_rule"]["exported_thresholds"])
        self.assertFalse(s2_p["dev_gate64_pass_rule"]["defined_in_repo_constants"])
        self.assertTrue(s2_p["dev_gate64_pass_rule"]["must_be_signed_before_blind"])

        sh_p = ticket["strong_host_1bt_policy"]
        self.assertEqual(sh_p["candidate_priority"], ["table_352", "space_alpha_bijective_63", "dense_offset_digit_131"])
        self.assertEqual(sh_p["primary_degraded_cells"], [{"g_rad": 4.0, "snr_db": 0.0}, {"g_rad": 4.0, "snr_db": 5.0}])
        self.assertTrue(sh_p["holm_correction"])
        self.assertEqual(sh_p["clean_cell"], {"g_rad": 0.0, "snr_db": 10.0})
        self.assertAlmostEqual(sh_p["pre_registered_min_effect_delta_root"], 0.25, places=12)
        self.assertAlmostEqual(sh_p["clean_noninferiority_margin"], 0.05, places=12)
        self.assertAlmostEqual(sh_p["alpha_one_sided"], 0.025, places=12)
        self.assertTrue(sh_p["canonical_table_sha256_separate_from_prompt_sha256"])
        self.assertEqual(sh_p["minimum_panels"], ["B1", "AB", "B2_JUMP", "B2_COMP", "B2_NONDEG64"])

        t1c = ticket["track_1c_policy"]
        self.assertTrue(t1c["deferred_option_iii"])
        self.assertEqual(t1c["confirm32_status"], "CONSUMED_IN_PHASE1")
        self.assertEqual(t1c["future_confirm_split"], "stage22_r2_atomic_confirm64")
        self.assertEqual(ticket["blind64_status"], "HOLD_BLIND_SEALED_UNTOUCHED")

    def test_02_d0r_4way_diag_mock_e2e_table352_and_compact63(self) -> None:
        # Closed-form unit check on NLL legal-set decomposition
        logits = torch.zeros(32, dtype=torch.float32)
        logits[10] = 3.0
        logits[11] = 2.0
        logits[12] = 1.0
        logits[13] = 0.5
        dec = compute_nll_legal_set_decomposition(logits, gold_token_id=11, legal_token_ids=[10, 11, 12, 13])
        self.assertLess(dec["identity_abs_err"], 1e-12)
        self.assertEqual(dec["gold_rank_in_legal"], 2)
        self.assertAlmostEqual(dec["top1_margin_nats"], -1.0, places=6)
        self.assertGreater(dec["nll_illegal_mass"], 0.0)
        self.assertGreater(dec["nll_within_legal"], 0.0)

        with tempfile.TemporaryDirectory() as tmp:
            for codec in ("table_352", "space_alpha_bijective_63"):
                out_p = Path(tmp) / f"diag_{codec}.json"
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = diag_main(["--codec", codec, "--mock", "--out", str(out_p)])
                self.assertEqual(rc, 0)
                rep = json.loads(out_p.read_text(encoding="utf-8"))
                self.assertTrue(rep["passed"])
                self.assertTrue(rep["parent_cache_intact_all"])
                self.assertEqual(rep["codec_name"], codec)
                self.assertEqual(rep["n_roots"], 2)
                self.assertEqual(rep["n_queries"], 4)

                # Verify all 4 paired replay arms exist
                for arm_k in ("all_free", "clamp_a_only", "free_a_clamp_b", "clamp_a_and_b"):
                    self.assertIn(arm_k, rep["arms"])

                # Verify NLL decomposition identity < 1e-4 at both positions a and b
                for pos_k in ("position_a", "position_b"):
                    pos_s = rep["nll_legal_set_decomposition"][pos_k]
                    self.assertEqual(pos_s["n"], 4)
                    self.assertTrue(pos_s["identity_verified_all_lt_1e4"])
                    self.assertLess(pos_s["max_identity_abs_err"], 1e-4)

                # Verify wrong-A counterfactuals recomputed suffix and NEVER reused old gold suffix
                cf_sum = rep["wrong_a_counterfactual_summary"]
                self.assertEqual(cf_sum["n_queries"], 4)
                self.assertEqual(cf_sum["reused_old_gold_suffix_count"], 0)
                for qrec in rep["per_query"]:
                    cf = qrec["wrong_a_counterfactual"]
                    self.assertFalse(cf["reused_old_gold_suffix"])
                    self.assertNotEqual(cf["a_cf"], cf["a_gold"])
                    self.assertEqual(cf["recomputed_s_cf"], (cf["a_cf"] + cf["b_gold"]) % 4)
                    self.assertNotEqual(cf["recomputed_s_cf"], cf["old_gold_s"])
                    self.assertNotEqual(cf["recomputed_r_cf"], cf["old_gold_r"])
                    self.assertNotEqual(cf["recomputed_L_cf"], cf["old_gold_L"])
                    self.assertLess(qrec["nll_decomposition_a"]["identity_abs_err"], 1e-4)
                    self.assertLess(qrec["nll_decomposition_b"]["identity_abs_err"], 1e-4)

                # Verify triage block explicitly marked rd_triage_only_not_release_gate
                tr = rep["triage"]
                self.assertTrue(tr["rd_triage_only_not_release_gate"])
                self.assertEqual(tr["first_hop_priority_triage"], tr["rescue_fraction_clamp_a"] >= 0.50)

    def test_03_r2_host_runner_mock_e2e_continuation_and_d0r_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            for codec in ("table_352", "space_alpha_bijective_63"):
                out_dir = Path(tmp) / f"run_{codec}"
                buf = io.StringIO()
                with redirect_stdout(buf):
                    self.assertEqual(
                        runner_main(["smoke", "--out-dir", str(out_dir), "--codec", codec, "--mock"]), 0
                    )
                    self.assertEqual(
                        runner_main(["run_a_s1", "--out-dir", str(out_dir), "--codec", codec, "--mock"]), 0
                    )
                    self.assertEqual(
                        runner_main(
                            [
                                "run_a_d0r",
                                "--out-dir",
                                str(out_dir),
                                "--codec",
                                codec,
                                "--total-steps",
                                "4",
                                "--save-checkpoints",
                                "--mock",
                            ]
                        ),
                        0,
                    )

                ckpt_d0r_4 = out_dir / "checkpoints" / "a_d0r_step4.pt"
                ckpt_d0r_final = out_dir / "checkpoints" / "a_d0r_final.pt"
                self.assertTrue(ckpt_d0r_4.is_file())
                self.assertTrue(ckpt_d0r_final.is_file())

                # Continue A-D0R 4 -> 8 (mock analog of 256 -> 512) with optimizer, LR, step cursor & RNG restored!
                with redirect_stdout(buf):
                    self.assertEqual(
                        runner_main(
                            [
                                "run_a_d0r",
                                "--out-dir",
                                str(out_dir),
                                "--codec",
                                codec,
                                "--total-steps",
                                "8",
                                "--save-checkpoints",
                                "--resume-from-ckpt",
                                str(ckpt_d0r_4),
                                "--mock",
                            ]
                        ),
                        0,
                    )
                d0r_rec = json.loads((out_dir / "a_d0r_receipt.json").read_text(encoding="utf-8"))
                self.assertEqual(d0r_rec["status"], "PASS")
                self.assertFalse(d0r_rec["d0r_weights_migrated"])
                self.assertEqual(len(d0r_rec["history"]), 8)
                self.assertTrue(d0r_rec["continuation_provenance"]["is_continuation"])
                self.assertTrue(d0r_rec["continuation_provenance"]["optimizer_state_restored"])
                self.assertTrue(d0r_rec["continuation_provenance"]["rng_state_restored"])
                self.assertEqual(d0r_rec["continuation_provenance"]["resumed_from_step"], 4)
                self.assertEqual(
                    d0r_rec["continuation_provenance"]["lr_schedule_mode"],
                    "extended_schedule_from_shorter_run",
                )
                self.assertIn("2", d0r_rec["checks"])
                self.assertIn("4", d0r_rec["checks"])
                self.assertIn("8", d0r_rec["checks"])
                self.assertGreater(d0r_rec["total_signal_tokens_processed"], 0)
                self.assertTrue((out_dir / "checkpoints" / "a_d0r_step8.pt").is_file())

                # Verify d0r_4way_diag can inspect BOTH step4 and final checkpoints cleanly!
                for ck_tag, ck_p in (("s4", ckpt_d0r_4), ("fin", ckpt_d0r_final)):
                    diag_out = out_dir / f"diag_{ck_tag}.json"
                    with redirect_stdout(buf):
                        self.assertEqual(
                            diag_main(["--codec", codec, "--checkpoint", str(ck_p), "--out", str(diag_out), "--mock"]),
                            0,
                        )
                    self.assertTrue(json.loads(diag_out.read_text(encoding="utf-8"))["passed"])

                # STRICT A-D0R ISOLATION GUARD: A-S2 MUST refuse resuming from a_d0r checkpoint!
                with self.assertRaises(RuntimeError) as ctx_iso:
                    cmd_run_a_s2(
                        out_dir=out_dir,
                        codec_name=codec,
                        mock=True,
                        total_steps=4,
                        init_ckpt=ckpt_d0r_final,
                    )
                self.assertIn("A-D0R ISOLATION GUARD", str(ctx_iso.exception))

                # Complete A-S2 cleanly from matching-codec A-S1 and run eval_public
                with redirect_stdout(buf):
                    self.assertEqual(
                        runner_main(
                            [
                                "run_a_s2",
                                "--out-dir",
                                str(out_dir),
                                "--codec",
                                codec,
                                "--total-steps",
                                "4",
                                "--mock",
                            ]
                        ),
                        0,
                    )
                    self.assertEqual(
                        runner_main(["eval_public", "--out-dir", str(out_dir), "--codec", codec, "--mock"]),
                        0,
                    )

                s1_rec = json.loads((out_dir / "a_s1_receipt.json").read_text(encoding="utf-8"))
                s2_rec = json.loads((out_dir / "a_s2_receipt.json").read_text(encoding="utf-8"))
                ev_rec = json.loads((out_dir / "eval_public_receipt.json").read_text(encoding="utf-8"))

                self.assertEqual(s1_rec["status"], "PASS")
                self.assertEqual(s2_rec["status"], "PASS")
                self.assertFalse(s2_rec["resumed_from_a_d0r"])
                self.assertEqual(s2_rec["source_a_s1_lora_sha256"], s1_rec["checkpoint_lora_sha256"])
                self.assertEqual(s2_rec["fixed_ceiling_step"], 512)
                self.assertEqual(ev_rec["status"], "PASS")
                self.assertTrue(ev_rec["hard_controls_and_invariance_ok"])
                self.assertEqual(ev_rec["anti_shortcut_and_equivariance"]["deceptive_text_bypass"]["max_abs_diff"], 0.0)
                self.assertFalse(ev_rec["eng_8_regression_stress"]["is_unseen_blind"])

    def test_04_eval_1bt_strong_host_r2_mock_e2e_all_three_codecs(self) -> None:
        # Exact mathematical checks for McNemar, Holm-Bonferroni & paired DiD
        st = compute_paired_root_stats(
            em2_ok=[True, True, True, True, True, True, False, False],
            b0_ok=[False, False, False, False, False, False, False, False],
            n_boot=2000,
            seed=123,
        )
        self.assertEqual(st["n10_em2_only"], 6)
        self.assertEqual(st["n01_b0_only"], 0)
        self.assertAlmostEqual(st["delta_root_exact"], 0.75, places=12)
        self.assertAlmostEqual(st["exact_mcnemar_p_one_sided_em2_gt_b0"], 1.0 / 64.0, places=12)
        self.assertAlmostEqual(st["exact_mcnemar_p_two_sided"], 2.0 / 64.0, places=12)

        holm = apply_holm_bonferroni({"cell_a": 0.01, "cell_b": 0.02}, alpha=0.025)
        self.assertAlmostEqual(holm["cell_a"]["holm_adjusted_p"], 0.02, places=12)
        self.assertTrue(holm["cell_a"]["rejected"])
        self.assertAlmostEqual(holm["cell_b"]["holm_adjusted_p"], 0.02, places=12)
        self.assertTrue(holm["cell_b"]["rejected"])

        did = compute_paired_did_stats([1, 1, 0, 1], [0, 0, 0, 0], n_boot=2000, seed=456)
        self.assertAlmostEqual(did["mean_did"], 0.75, places=12)

        # Direct tamper rejection check on SealedFrontendTable1BT
        fe = PromptBlindPhysicalFrontend1BT()
        sample_root = build_all_panels_for_cell("s22_r2_tamper_test", 0.0, 10.0, n_roots=1, panels=("B1",))[
            "B1"
        ][0]
        sealed_ok = fe.extract_and_seal(
            sample_root.pages_i16["base"], PermittedPhysicalMetadata(frontend_name="T_EM2", mode="full")
        )
        tampered = SealedFrontendTable1BT(
            frontend_name=sealed_ok.frontend_name,
            mode=sealed_ok.mode,
            is_deployable=sealed_ok.is_deployable,
            state=sealed_ok.state,
            table_text="Z" + sealed_ok.table_text[1:],
            table_sha256=sealed_ok.table_sha256,
            state_sha256=sealed_ok.state_sha256,
            input_iq_sha256=sealed_ok.input_iq_sha256,
            sealed_before_query=True,
        )
        with self.assertRaises(RuntimeError):
            prepare_sealed_prompt_r2(tampered, codec_name="table_352", codec_bundle=None)

        # Full CLI --mock E2E for ALL 3 codecs (table_352, space_alpha_bijective_63, dense_offset_digit_131)
        with tempfile.TemporaryDirectory() as tmp:
            for codec in ("table_352", "space_alpha_bijective_63", "dense_offset_digit_131"):
                out_p = Path(tmp) / f"1bt_{codec}.json"
                buf = io.StringIO()
                with redirect_stdout(buf):
                    rc = eval_1bt_main(
                        [
                            "--codec",
                            codec,
                            "--mock",
                            "--n-roots",
                            "2",
                            "--n-boot",
                            "1000",
                            "--out",
                            str(out_p),
                        ]
                    )
                self.assertEqual(rc, 0)
                rep = json.loads(out_p.read_text(encoding="utf-8"))
                self.assertTrue(rep["passed"])
                self.assertEqual(rep["codec_name"], codec)
                self.assertTrue(rep["canonical_table_sha256_separate_from_prompt_sha256"])
                self.assertEqual(rep["host"]["trainable_params_after_freeze"], 0)
                self.assertTrue(rep["host"]["frozen_weights_unchanged"])
                self.assertTrue(rep["integrity_and_invariance_audit"]["all_passed"])
                self.assertTrue(rep["matched_clean_degraded_roots"])
                self.assertTrue(rep["controls_twin_cache_identity_all_passed"])

                # Verify both primary degraded cells and Holm-Bonferroni outputs
                self.assertEqual(
                    sorted(rep["degraded_cells"].keys()),
                    ["degraded_g4.0_snr0.0", "degraded_g4.0_snr5.0"],
                )
                for c_lbl in ("degraded_g4.0_snr0.0", "degraded_g4.0_snr5.0"):
                    self.assertIn(c_lbl, rep["holm_bonferroni"]["pooled_one_sided_alpha_025"])
                    self.assertIn(c_lbl, rep["paired_did_degraded_minus_clean"])
                    did_p = rep["paired_did_degraded_minus_clean"][c_lbl]["pooled"]
                    self.assertAlmostEqual(
                        did_p["mean_did"],
                        did_p["mean_d_degraded"] - did_p["mean_d_clean"],
                        places=12,
                    )

                # Verify clean non-inferiority margin & separate hashes per panel
                self.assertAlmostEqual(rep["clean_noninferiority"]["margin"], 0.05, places=12)
                for pname in ALL_PANELS_1BT:
                    p_obj = rep["clean"]["panels"][pname]
                    self.assertTrue(p_obj["paired_EM2_vs_B0_PHYS"]["deterministic_bound_satisfied"])
                    self.assertIn("oracle_table_state_exact_acc", p_obj["frontends"]["T_EM2"])
                    self.assertIn("pr_tables_differ_root", p_obj["paired_EM2_vs_B0_PHYS"])
                    c_sha = p_obj["frontends"]["T_EM2"]["sample_canonical_table_sha256"]
                    p_sha = p_obj["frontends"]["T_EM2"]["sample_compact_prompt_sha256"]
                    self.assertIsNotNone(c_sha)
                    if codec == "table_352":
                        self.assertIsNone(p_sha)
                    else:
                        self.assertIsNotNone(p_sha)
                        self.assertNotEqual(c_sha, p_sha)

    def test_05_package_hygiene_and_sha256sums(self) -> None:
        bs = chr(92)
        forbidden_substrings = (
            "C" + ":" + bs + "Use" + "rs" + bs,
            "c" + ":" + bs + "use" + "rs" + bs,
            "/" + "Use" + "rs/",
            "/" + "ho" + "me/",
            bs + ".ge" + "mini" + bs,
        )
        email_re = re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}")
        text_exts = {".py", ".md", ".json"}

        # 1. Hygiene across research/stage22_r2/
        for path in sorted(PKG_ROOT.rglob("*")):
            if path.is_dir():
                self.assertNotEqual(path.name, "__pycache__", f"Forbidden __pycache__ dir: {path}")
                continue
            self.assertNotEqual(path.suffix, ".pyc", f"Forbidden .pyc file: {path}")
            if path.suffix in text_exts or path.name == "SHA256SUMS":
                raw = path.read_bytes()
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {path.name}")
                self.assertNotIn(b"\r\n", raw, f"CRLF detected in {path.name}")
                txt = raw.decode("utf-8")
                if path.name != "test_stage22_r2.py":
                    for bad in forbidden_substrings:
                        self.assertNotIn(bad, txt, f"Host path leak {bad!r} in {path.name}")
                    self.assertIsNone(email_re.search(txt), f"Email pattern leak in {path.name}")
                if path.suffix == ".json":
                    parsed = json.loads(
                        txt,
                        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"Non-finite JSON: {c}")),
                    )
                    self.assertIsInstance(parsed, dict)

        # 2. Exact SHA256SUMS inventory & hash verification for BOTH stage22_r2 and stage22_host_1a
        for pkg_dir in (PKG_ROOT, S22A_ROOT):
            mf_path = pkg_dir / "SHA256SUMS"
            self.assertTrue(mf_path.is_file(), f"Missing SHA256SUMS in {pkg_dir.name}")
            mf_raw = mf_path.read_bytes()
            self.assertNotIn(b"\r\n", mf_raw, f"CRLF in {pkg_dir.name}/SHA256SUMS")
            expected: dict[str, str] = {}
            ordered_keys: list[str] = []
            for line in mf_raw.decode("utf-8").splitlines():
                if not line.strip():
                    continue
                sha, rel = line.split("  ", 1)
                expected[rel] = sha
                ordered_keys.append(rel)
            self.assertEqual(ordered_keys, sorted(ordered_keys), f"SHA256SUMS not POSIX-sorted in {pkg_dir.name}")
            actual_rels = sorted(
                p.relative_to(pkg_dir).as_posix()
                for p in pkg_dir.rglob("*")
                if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts and p.suffix != ".pyc"
            )
            self.assertEqual(actual_rels, sorted(expected.keys()), f"SHA256SUMS inventory mismatch in {pkg_dir.name}")
            for rel, exp_sha in expected.items():
                raw_b = (pkg_dir / rel).read_bytes()
                raw_sha = hashlib.sha256(raw_b).hexdigest()
                lf_sha = hashlib.sha256(raw_b.replace(b"\r\n", b"\n")).hexdigest()
                if pkg_dir == PKG_ROOT:
                    self.assertEqual(raw_sha, exp_sha, f"SHA256 mismatch for {pkg_dir.name}/{rel}")
                else:
                    self.assertIn(exp_sha, (raw_sha, lf_sha), f"SHA256 mismatch for {pkg_dir.name}/{rel}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
