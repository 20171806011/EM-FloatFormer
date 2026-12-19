"""Unit tests and poison-pill self-checks for publication.stage22_companion_note."""

from __future__ import annotations

import hashlib
import tempfile
import unittest
from pathlib import Path

from publication.stage22_companion_note import check_companion_note as ccn


class TestCompanionNoteIntegrity(unittest.TestCase):
    def test_full_package_passes(self) -> None:
        report = ccn.run_all_checks(verify_sums=True)
        self.assertEqual(report["status"], "PASS", msg=f"Errors: {report['errors']}")
        self.assertEqual(report["manifest"]["public_theorems"], 139)
        self.assertEqual(report["manifest"]["private_lemmas"], 158)
        self.assertEqual(report["manifest"]["frozen_11file_other_theorems"], 38)
        self.assertEqual(report["manifest"]["v3_ssot_paper_a_declarations"], 62)
        self.assertEqual(report["manifest"]["v3_ssot_total_verified"], 201)
        self.assertEqual(report["overlap"]["paper_a_core_theorems_checked"], 62)
        self.assertEqual(report["overlap"]["paper_a_core_theorem_leaks"], 0)
        self.assertEqual(report["overlap"]["shared_labels_pa"], 0)
        self.assertEqual(report["overlap"]["shared_labels_pb"], 0)
        self.assertEqual(report["overlap"]["shared_labels_ml"], 0)
        self.assertEqual(report["overlap"]["shingle10_pa_v2"], 0)
        self.assertEqual(report["overlap"]["shingle10_pb_v2"], 0)
        self.assertEqual(report["overlap"]["shingle10_ml_v2"], 0)
        self.assertGreaterEqual(report["latex"]["bib_ge_2022"], 20)
        self.assertGreaterEqual(report["latex"]["bib_ge_2022_pct"], 65.0)

    def test_math_spotchecks_pass(self) -> None:
        self.assertEqual(ccn.check_math_spotchecks(), [])

    def test_poison_pill_internal_and_cross_paper_leaks(self) -> None:
        bad = (
            "We used Dot2API and Fleet-R with 2430.99 CU at commit ea054e42 on B2_NONDEG64, "
            "0.999171, 78.53%, 139/177, P04-1, 3123d52, and "
            "https://github.com/org/repo/actions/runs/50456494325."
        )
        hits = ccn.scan_internal_leaks(bad, check_cross_paper=True)
        self.assertGreaterEqual(len(hits), 10, msg=f"Expected >=10 leaks, got {hits}")

    def test_poison_pill_host_path_and_email_and_user(self) -> None:
        bad = "Path " + chr(67) + ":" + chr(92) + "Users" + chr(92) + "sample" + chr(92) + "file.txt and " + "/" + "home/sample/x and contact test" + "@" + "example.org sample"
        hits = ccn.scan_host_and_user_leaks(bad, "synthetic", extra_username="sample")
        self.assertEqual(len(hits), 4, msg=f"Expected 4 host/user hits, got {hits}")

    def test_poison_pill_lora_impossibility_overclaim(self) -> None:
        bad = (
            "\\label{cn:thm:scope-boundary} Our frozen theorem proves that LoRA cannot solve phase reasoning."
        )
        errs = ccn.check_scope_boundary_claims(bad)
        self.assertTrue(any("overclaim" in e.lower() for e in errs), msg=f"Expected overclaim error, got {errs}")

    def test_poison_pill_latex_bib_missing_and_uncited(self) -> None:
        tex = "\\begin{document}\\cite{missing2024}\\label{cn:tab:x}\\end{document}"
        bib = "@article{unused2023,\n  author={A},\n  title={B},\n  year={2023}\n}\n"
        errs, _ = ccn.check_latex_and_bib(tex, bib)
        self.assertTrue(any("Undefined citations" in e for e in errs))
        self.assertTrue(any("Uncited BibTeX" in e for e in errs))
        self.assertTrue(any("Unreferenced table/theorem labels" in e for e in errs))

    def test_poison_pill_hygiene_crlf_bom_nan_and_sums(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            (tdir / "bad_crlf.txt").write_bytes(b"hello\r\n")
            (tdir / "bad_bom.txt").write_bytes(b"\xef\xbb\xbfhello\n")
            (tdir / "bad_nan.json").write_bytes(b'{"x": NaN}\n')
            digest = hashlib.sha256(b"other").hexdigest()
            (tdir / "SHA256SUMS").write_bytes(f"{digest}  bad_crlf.txt\n".encode("utf-8"))
            errs = ccn.check_hygiene_and_sums(tdir, verify_sums=True)
            self.assertTrue(any("CR byte" in e for e in errs), errs)
            self.assertTrue(any("UTF-8 BOM" in e for e in errs), errs)
            self.assertTrue(any("Strict JSON failure" in e for e in errs), errs)
            self.assertTrue(any("SHA256SUMS mismatch" in e for e in errs), errs)


if __name__ == "__main__":
    unittest.main()
