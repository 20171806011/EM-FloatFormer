"""Unit tests for audit_lean_axioms_and_bv_decide.py and sync_formal_theorem_map_v3.py."""

from __future__ import annotations

import hashlib
import json
import re
import tempfile
import unittest
from pathlib import Path

from research.stage22_formal_sync import audit_lean_axioms_and_bv_decide as aud
from research.stage22_formal_sync import sync_formal_theorem_map_v3 as v3

REPO_ROOT = Path(__file__).resolve().parents[3]


class TestStaticLeanAxiomAndBvDecideAuditor(unittest.TestCase):
    def test_live_repo_passes_static_audit_zero_lean_invocation(self) -> None:
        report = aud.run_static_audit(REPO_ROOT)
        s = report["summary"]
        self.assertTrue(s["all_clean"], msg=f"Live static audit failed: {report['violations'][:10]}")
        self.assertEqual(s["exit_code"], 0)
        self.assertEqual(s["total_violations"], 0)
        self.assertGreaterEqual(s["lean_files_audited"], 31)
        self.assertGreaterEqual(s["cert_files_audited"], 6)
        self.assertGreaterEqual(s["cert_theorems_audited"], 150)

    def test_rejects_synthetic_bv_decide_ofReduceBool_sorry_admit_and_axioms(self) -> None:
        cases = [
            ("bv_decide", "theorem bad_bv : True := by bv_decide\n"),
            ("native_decide", "theorem bad_nd : True := by native_decide\n"),
            ("Lean.ofReduceBool", "theorem bad_rb : True := by exact Lean.ofReduceBool\n"),
            ("Lean.trustCompiler", "theorem bad_tc : True := by exact Lean.trustCompiler\n"),
            ("sorry", "theorem bad_sorry : True := by sorry\n"),
            ("admit", "theorem bad_admit : True := by admit\n"),
            ("sorryAx", "theorem bad_sax : True := sorryAx _ false\n"),
            ("axiom", "axiom unwhitelisted_magic : False\n"),
            ("extern", "@[extern \"c_fn\"] def f : Nat := 0\n"),
            ("opaque", "opaque hidden_val : Nat\n"),
            ("unsafe", "unsafe def bad_u : Nat := 0\n"),
        ]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for label, src in cases:
                with self.subTest(token=label):
                    fp = root / f"Synthetic_{label.replace('.', '_')}.lean"
                    fp.write_bytes(src.encode("utf-8"))
                    res = aud.audit_lean_file(fp, repo_root=root)
                    self.assertFalse(res["clean"], msg=f"Expected failure for {label}, got clean")
                    self.assertGreaterEqual(res["violation_count"], 1)
                    rc = aud.main(["--repo-root", str(root), "--static-only", "--files", str(fp), "--certs"])
                    self.assertEqual(rc, 2, msg=f"CLI must fail closed (rc=2) for {label}")

    def test_whitelisted_hw_axiom_passes_only_when_explicitly_flagged(self) -> None:
        src = "axiom hw_flat_fading_assumption : Prop\ntheorem ok : True := trivial\n"
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            fp = root / "HwSpec.lean"
            fp.write_bytes(src.encode("utf-8"))
            # Default: fail closed on axiom
            res_default = aud.audit_lean_file(fp, repo_root=root)
            self.assertFalse(res_default["clean"])
            # Explicitly flagged HW whitelist: passes
            res_wl = aud.audit_lean_file(
                fp,
                repo_root=root,
                whitelisted_hw_axioms=frozenset({"hw_flat_fading_assumption"}),
            )
            self.assertTrue(res_wl["clean"], msg=f"Unexpected violation with whitelist: {res_wl['violations']}")

    def test_rejects_disallowed_axioms_in_json_proof_certificate(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            lean_fp = root / "Demo.lean"
            lean_bytes = b"theorem demo : True := trivial\n"
            lean_fp.write_bytes(lean_bytes)
            sha = hashlib.sha256(lean_bytes).hexdigest()

            for bad_ax in ("Lean.ofReduceBool", "Lean.trustCompiler", "sorryAx", "custom_unsound_axiom"):
                with self.subTest(bad_axiom=bad_ax):
                    cert_fp = root / f"cert_{bad_ax.replace('.', '_')}.json"
                    cert = {
                        "status": "PASS",
                        "allowed_axioms": ["Classical.choice", "Quot.sound", "propext"],
                        "files": [
                            {
                                "file": "Demo.lean",
                                "sha256": sha,
                                "theorems": {
                                    "demo": ["propext", bad_ax],
                                },
                            }
                        ],
                    }
                    cert_fp.write_bytes((json.dumps(cert, indent=2) + "\n").encode("utf-8"))
                    res = aud.audit_proof_cert_json(cert_fp, repo_root=root, verify_file_sha=True)
                    self.assertFalse(res["clean"], msg=f"Cert with {bad_ax} must fail closed")
                    rc = aud.main(
                        ["--repo-root", str(root), "--static-only", "--files", str(lean_fp), "--certs", str(cert_fp)]
                    )
                    self.assertEqual(rc, 2)


class TestFormalTheoremMapV3SSOT(unittest.TestCase):
    def test_v3_map_separates_193_baseline_and_8_p04_equals_201(self) -> None:
        v3_path = REPO_ROOT / "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json"
        v2_path = REPO_ROOT / "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json"
        self.assertTrue(v3_path.is_file(), "Missing FORMAL_THEOREM_MAP_V3.json")
        self.assertTrue(v2_path.is_file(), "Backward-compatible FORMAL_THEOREM_MAP_V2.json must remain intact")

        data = json.loads(v3_path.read_bytes().decode("utf-8"))
        acct = data["accounting"]
        split = acct["split_accounting"]

        self.assertEqual(acct["baseline_verified_public_count"], 177)
        self.assertEqual(acct["approved_e1_baseline_public_count"], 193)
        self.assertEqual(acct["supplemental_p04_public_count"], 8)
        self.assertEqual(acct["verified_public_declarations_count"], 201)
        self.assertEqual(acct["approved_e1_baseline_public_count"] + acct["supplemental_p04_public_count"], 201)

        self.assertEqual(split["frozen_11file_baseline"], 177)
        self.assertEqual(split["cfo_unwrap_verified"], 16)
        self.assertEqual(split["approved_e1_baseline"], 193)
        self.assertEqual(split["supplemental_p04_cloud_ci"], 8)
        self.assertEqual(split["p04_sec34_eval_cert_bridge"], 4)
        self.assertEqual(split["p04_appendix_optimizer_micro_lemmas"], 4)
        self.assertEqual(split["paper_a_core_baseline"], 54)
        self.assertEqual(split["paper_a_total_verified"], 62)
        self.assertEqual(split["companion_note_frozen_baseline"], 139)
        self.assertEqual(split["total_verified_public"], 201)
        self.assertEqual(split["hardware_assumptions_excluded"], 6)
        self.assertTrue(split["zero_count_padding"])

        by_kind = acct["verified_public_by_kind"]
        self.assertEqual(by_kind["theorem"], 198)
        self.assertEqual(by_kind["lemma"], 1)
        self.assertEqual(by_kind["proposition"], 2)
        self.assertEqual(by_kind["hardware_assumption"], 0)
        self.assertEqual(acct["verified_private_lemma_count"], 456)

        # Verify P04 Run 50456494325 provenance and zero internal docstring leaks in paper_summary
        p04_decls = [
            d for d in data["declarations"]
            if d.get("file_path") == "research/stage22_stats_v2/formal/Stage22_Stats_BnB_Proofs.lean"
            and d.get("visibility") == "public"
        ]
        self.assertEqual(len(p04_decls), 8)
        for d in p04_decls:
            self.assertEqual(d["ci_status"], "VERIFIED_IN_CLOUD_CI")
            self.assertIn("50456494325", str(d.get("ci_url", "")))
            ps = str(d.get("paper_summary", ""))
            for forbidden in ("Dot #", "Track 1A", "T_ORACLE", "rsLoRA"):
                self.assertNotIn(forbidden, ps, msg=f"Leaked {forbidden!r} in paper_summary of {d['name']}")

        # Verify post-namespace HW assumption anchor lines (fixing legacy docstring line bug)
        hw_lines = [h["source_line"] for h in data["hardware_assumptions"]]
        self.assertEqual(hw_lines, [772, 1415, 2977, 3107, 2854, 2894])

    def test_dynamic_ssot_loader_and_fail_closed_receipt_validation(self) -> None:
        ssot = v3.load_formal_ssot_counts(REPO_ROOT)
        self.assertEqual(ssot["approved_e1_baseline"], 193)
        self.assertEqual(ssot["supplemental_p04_cloud_ci"], 8)
        self.assertEqual(ssot["verified_public_declarations_count"], 201)
        self.assertEqual(ssot["paper_a_total_verified"], 62)
        self.assertEqual(ssot["companion_note_frozen_baseline"], 139)

        # Fail-closed receipt validation raises CIReceiptError on non-HTTPS URL, non-green conclusion, bad SHA, disallowed axioms
        p04_spec = next(s for s in v3.TRACKED_STAGE22_MODULES if s["module_id"] == "stage22_stats_bnb")
        p04_rel = p04_spec["file_path"]
        p04_path = REPO_ROOT / p04_rel
        p04_sha = aud.sha256_hex(aud.lf_bytes(p04_path.read_bytes()))

        with self.assertRaises(v3.CIReceiptError):
            v3.validate_module_ci_receipt(
                module_label="stage22_stats_bnb",
                target_lean_rel=p04_rel,
                ci_url="https://github.com/o/r/actions/runs/50456494325",
                ci_conclusion="failure",
            )
        with self.assertRaises(v3.CIReceiptError):
            v3.validate_module_ci_receipt(
                module_label="stage22_stats_bnb",
                target_lean_rel=p04_rel,
                ci_url="http://insecure.example/runs/50456494325",
                ci_conclusion="success",
            )
        with tempfile.TemporaryDirectory() as td:
            bad_cert = Path(td) / "bad_cert.json"
            bad_cert.write_bytes(
                json.dumps(
                    {
                        "status": "PASS",
                        "files": [
                            {
                                "file": p04_rel,
                                "sha256": p04_sha,
                                "theorems": {"Stage22_Stats_BnB.bnb_interval_enclosure": ["propext", "Lean.ofReduceBool"]},
                            }
                        ],
                    }
                ).encode("utf-8")
            )
            with self.assertRaises(v3.CIReceiptError):
                v3.validate_module_ci_receipt(
                    module_label="stage22_stats_bnb",
                    target_lean_rel=p04_rel,
                    ci_url="https://github.com/o/r/actions/runs/50456494325",
                    ci_conclusion="success",
                    ci_cert_json=bad_cert,
                    expected_sha256_lf=p04_sha,
                    expected_public_theorems={"Stage22_Stats_BnB.bnb_interval_enclosure"},
                )


if __name__ == "__main__":
    unittest.main()
