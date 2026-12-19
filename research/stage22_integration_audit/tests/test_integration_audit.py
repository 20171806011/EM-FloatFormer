"""CPU unit tests for `research.stage22_integration_audit`.

Verifies:
1. Clean execution of the auditor on the live repository (discovery, SHA256SUMS,
   hygiene, immutable historical guards, `blind64 = SEALED_UNTOUCHED`, and honest
   Dot #58 / Wave-0 diagnostics) without mutating the repo.
2. Clean pass on a synthetic temp git fixture including optional discovery
   (`stage21_realrf_v2`, `stage23_nextgen_proto`, `publication/stage22_*`) and
   isolated subprocess `unittest` execution with `torch.set_num_threads(1)`.
3. Injection tests catching pure-LF/CR/BOM, host path/email/credential/username,
   non-finite JSON / duplicate keys, `__pycache__`, SHA256SUMS mismatch/extra/
   missing/unsorted/duplicate, immutable dir & `Stage22_CFO_NonDeg.lean` edits,
   `blind64` seal violations, and failing unit tests.
4. Clean `eol=crlf` git-checkout mode vs dirty CRLF & `--sha-mode strict-raw`.
5. AST guardrail audit confirming zero network/Colab/Lean/Lake/Elan imports.
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import torch

from .. import PINNED_CFO_NONDEG_REL
from ..run_all_wave0_and_dot58_checks import (
    main as audit_main,
    run_integration_audit,
    sanitize_text_for_report,
    serialize_report_strict,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
CRLF = "\r" + "\n"
BOM = b"\xef\xbb\xbf"
SYNTH_USER = "synth_audit_user"
NONDEG_SYNTH_TEXT = "theorem synth_nondeg : True := by trivial\n"
NONDEG_SYNTH_SHA = hashlib.sha256(NONDEG_SYNTH_TEXT.encode("utf-8")).hexdigest()


def _write_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.replace(CRLF, "\n").encode("utf-8"))


def _write_sha256sums(pkg_dir: Path) -> None:
    rels = sorted(
        p.relative_to(pkg_dir).as_posix()
        for p in pkg_dir.rglob("*")
        if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts
    )
    lines = [f"{hashlib.sha256((pkg_dir / rel).read_bytes()).hexdigest()}  {rel}\n" for rel in rels]
    (pkg_dir / "SHA256SUMS").write_bytes("".join(lines).encode("utf-8"))


def _git(repo: Path, *args: str) -> None:
    subprocess.run(
        ["git", "-C", str(repo), *args],
        check=True,
        capture_output=True,
    )


def _init_git_repo(repo: Path) -> str:
    _git(repo, "init")
    _git(repo, "config", "core.autocrlf", "false")
    _git(repo, "config", "user.name", "Audit Fixture")
    _git(repo, "config", "user.email", "fixture" + "@local.invalid")
    _git(repo, "add", ".")
    _git(repo, "commit", "-m", "baseline")
    out = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    return out


def _build_fixture_repo(root: Path, *, test_pass: bool = True, git_init: bool = True) -> str | None:
    # Immutable historical files
    _write_lf(root / "research/stage8_experiments/frozen.txt", "immutable\n")
    _write_lf(root / "scripts/ci/check.py", "def ok():\n    return True\n")

    # stage22_phys_1b with pinned NonDeg file
    phys = root / "research/stage22_phys_1b"
    _write_lf(phys / "formal/Stage22_CFO_NonDeg.lean", NONDEG_SYNTH_TEXT)
    _write_sha256sums(phys)

    # stage22_evidence with clean blind64 attestations
    ev = root / "research/stage22_evidence"
    _write_lf(
        ev / "SPLIT_REGISTRY.json",
        json.dumps(
            {
                "splits": [
                    {
                        "split_id": "stage22_blind64",
                        "is_blind": True,
                        "lifecycle_status": "SEALED_PENDING",
                        "reusable_in_stage22_confirmatory": True,
                    }
                ]
            },
            indent=2,
            sort_keys=True,
        )
        + "\n",
    )
    _write_lf(
        ev / "evidence.jsonl",
        json.dumps(
            {
                "claim_id": "Stage22_BLIND64",
                "status": "PENDING",
                "value": None,
                "numerator": None,
                "source_artifact": None,
                "source_sha256": None,
            },
            sort_keys=True,
        )
        + "\n",
    )
    _write_sha256sums(ev)

    # stage22_demo with fast unit test verifying torch.get_num_threads() == 1
    demo = root / "research/stage22_demo"
    _write_lf(demo / "__init__.py", "")
    _write_lf(demo / "data.json", '{"alpha": 1.0, "beta": 2}\n')
    _write_lf(demo / "tests/__init__.py", "")
    assertion = "self.assertEqual(torch.get_num_threads(), 1)" if test_pass else "self.fail('injected_fail')"
    _write_lf(
        demo / "tests/test_demo.py",
        (
            "import unittest\n"
            "import torch\n"
            "class TestDemo(unittest.TestCase):\n"
            "    def test_threads(self):\n"
            f"        {assertion}\n"
        ),
    )
    _write_sha256sums(demo)

    # Optional future packages
    for rel in (
        "research/stage21_realrf_v2",
        "research/stage23_nextgen_proto",
        "publication/stage22_pub_demo",
    ):
        pkg = root / rel
        _write_lf(pkg / "README.md", "# demo\n")
        _write_sha256sums(pkg)

    return _init_git_repo(root) if git_init else None


class TestIntegrationAudit(unittest.TestCase):
    _prev_threads: int | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls._prev_threads = torch.get_num_threads()
        torch.set_num_threads(1)

    @classmethod
    def tearDownClass(cls) -> None:
        if cls._prev_threads is not None:
            torch.set_num_threads(cls._prev_threads)

    def test_01_live_repo_clean_audit_without_mutation(self) -> None:
        report = run_integration_audit(
            REPO_ROOT,
            sha_mode="auto",
            skip_tests=True,
        )
        self.assertTrue(report["hard_integrity_passed"], json.dumps(report["summary"], indent=2))
        self.assertEqual(report["overall_status"], "PASS")
        self.assertEqual(report["immutable_check"]["status"], "PASS")
        self.assertEqual(report["blind64_check"]["blind64_status"], "SEALED_UNTOUCHED")
        self.assertIn("research/stage22_integration_audit", report["discovered_packages"])
        self.assertIn("research/stage22_r2", report["discovered_packages"])
        self.assertIn("publication/stage22_review", report["discovered_packages"])
        self.assertGreaterEqual(report["discovered_package_count"], 11)
        self.assertEqual(report["unittests"]["status"], "SKIPPED_BY_FLAG")
        self.assertTrue(
            report["dot58_wave0_readiness"]["checks"]["cross_paper_badge"]["legacy_camera_ready_with_pending"]
        )
        self.assertGreaterEqual(report["dot58_wave0_readiness"]["open_wave0_item_count"], 4)

        payload = serialize_report_strict(report)
        self.assertNotIn(b"\r", payload)
        self.assertFalse(payload.startswith(BOM))
        with tempfile.TemporaryDirectory() as tmp:
            out_path = Path(tmp) / "wave0_integration_report.json"
            out_path.write_bytes(payload)
            parsed = json.loads(out_path.read_text(encoding="utf-8"))
            self.assertEqual(parsed["overall_status"], "PASS")

    def test_02_temp_fixture_clean_passes_with_single_thread_unittest(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            base = _build_fixture_repo(root, test_pass=True)
            report = run_integration_audit(
                root,
                sha_mode="strict-raw",
                baseline_ref=base,
                pinned_nondeg_sha256=NONDEG_SYNTH_SHA,
                suite_timeout=60,
            )
            self.assertEqual(report["overall_status"], "PASS", json.dumps(report, indent=2))
            self.assertEqual(report["discovered_package_count"], 6)
            self.assertIn("research/stage21_realrf_v2", report["discovered_packages"])
            self.assertIn("research/stage23_nextgen_proto", report["discovered_packages"])
            self.assertIn("publication/stage22_pub_demo", report["discovered_packages"])
            self.assertEqual(report["unittests"]["status"], "PASS")
            self.assertEqual(report["unittests"]["passed_count"], 1)
            self.assertEqual(report["unittests"]["suites"][0]["tests_run"], 1)

            # CLI smoke writing to temp report path.
            out_json = Path(tmp) / "cli_report.json"
            rc = audit_main(
                [
                    "--repo-root",
                    str(root),
                    "--output",
                    str(out_json),
                    "--sha-mode",
                    "strict-raw",
                    "--baseline-ref",
                    str(base),
                    "--skip-tests",
                ]
            )
            # Note: CLI uses real repo pinned NonDeg hash so synthetic NonDeg fails closed!
            self.assertEqual(rc, 1)
            cli_rep = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(cli_rep["immutable_check"]["status"], "FAIL")

    def test_03_catches_crlf_and_bom_violations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            base = _build_fixture_repo(root)
            demo = root / "research/stage22_demo"
            (demo / "crlf.txt").write_bytes(("line1" + CRLF + "line2" + CRLF).encode("utf-8"))
            (demo / "bom.txt").write_bytes(BOM + b"hello\n")
            _write_sha256sums(demo)

            report = run_integration_audit(
                root,
                sha_mode="strict-raw",
                baseline_ref=base,
                skip_tests=True,
                pinned_nondeg_sha256=NONDEG_SYNTH_SHA,
            )
            self.assertEqual(report["overall_status"], "FAIL")
            demo_res = next(p for p in report["packages"] if p["package"] == "research/stage22_demo")
            rules = {v["rule"] for v in demo_res["hygiene_violations"]}
            self.assertIn("non_lf_line_ending", rules)
            self.assertIn("utf8_bom", rules)

    def test_04_catches_privacy_nonfinite_json_dup_key_and_pycache(self) -> None:
        prev_user = os.environ.get("USERNAME")
        os.environ["USERNAME"] = SYNTH_USER
        try:
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp) / "repo"
                base = _build_fixture_repo(root)
                demo = root / "research/stage22_demo"
                bs = chr(92)
                drive_tok = "C" + ":" + bs + "temp" + bs + "file.txt"
                mail_tok = "alice" + "@" + "example.org"
                cred_tok = "gh" + "p_" + ("A1b2C3d4" * 3)
                leak_text = f"path={drive_tok}\nmail={mail_tok}\ncred={cred_tok}\nuser={SYNTH_USER}\n"
                _write_lf(demo / "leak.txt", leak_text)
                _write_lf(demo / "bad_nan.json", '{"x": NaN}\n')
                _write_lf(demo / "bad_dup.json", '{"x": 1, "x": 2}\n')
                _write_sha256sums(demo)
                (demo / "__pycache__").mkdir()
                (demo / "__pycache__/junk.pyc").write_bytes(b"\x00\x01")

                report = run_integration_audit(
                    root,
                    sha_mode="strict-raw",
                    baseline_ref=base,
                    skip_tests=True,
                    pinned_nondeg_sha256=NONDEG_SYNTH_SHA,
                )
                self.assertEqual(report["overall_status"], "FAIL")
                demo_res = next(p for p in report["packages"] if p["package"] == "research/stage22_demo")
                rules = {v["rule"] for v in demo_res["hygiene_violations"]}
                self.assertIn("drive_path", rules)
                self.assertIn("email", rules)
                self.assertIn("credential", rules)
                self.assertIn("local_username", rules)
                self.assertIn("invalid_or_nonfinite_json", rules)
                self.assertIn("bytecode_artifact", rules)

                scrubbed = sanitize_text_for_report(leak_text, root)
                self.assertNotIn(mail_tok, scrubbed)
                self.assertNotIn(cred_tok, scrubbed)
                self.assertNotIn(SYNTH_USER, scrubbed)
                self.assertNotIn("C:", scrubbed)
        finally:
            if prev_user is None:
                os.environ.pop("USERNAME", None)
            else:
                os.environ["USERNAME"] = prev_user

    def test_05_catches_sha256_inventory_sort_and_duplicate_violations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            base = _build_fixture_repo(root)
            demo = root / "research/stage22_demo"
            _write_lf(demo / "data.json", '{"alpha": 9.0, "beta": 2}\n')
            _write_lf(demo / "extra.txt", "unlisted\n")
            mf_lines = (demo / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
            # Reverse order and duplicate first entry; also add a phantom missing file.
            reordered = list(reversed(mf_lines)) + [mf_lines[0], ("0" * 64) + "  missing.txt"]
            _write_lf(demo / "SHA256SUMS", "\n".join(reordered) + "\n")

            report = run_integration_audit(
                root,
                sha_mode="strict-raw",
                baseline_ref=base,
                skip_tests=True,
                pinned_nondeg_sha256=NONDEG_SYNTH_SHA,
            )
            demo_res = next(p for p in report["packages"] if p["package"] == "research/stage22_demo")
            self.assertEqual(demo_res["sha256_status"], "FAIL")
            rules = {v["rule"] for v in demo_res["sha256_violations"]}
            self.assertIn("sha256_mismatch", rules)
            self.assertIn("manifest_extra_files", rules)
            self.assertIn("manifest_missing_files", rules)
            self.assertIn("manifest_not_posix_sorted", rules)
            self.assertIn("manifest_duplicate_entry", rules)

    def test_06_catches_immutable_dir_and_nondeg_modifications(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            base = _build_fixture_repo(root)
            # Working tree edit inside stage8, untracked file inside scripts/ci,
            # committed edit inside Stage22_CFO_NonDeg.lean, and allowed edit in stage21_realrf_v2.
            _write_lf(root / "research/stage8_experiments/frozen.txt", "tampered\n")
            _write_lf(root / "scripts/ci/rogue.py", "x = 1\n")
            _write_lf(root / PINNED_CFO_NONDEG_REL, "theorem tampered : True := by trivial\n")
            _git(root, "add", PINNED_CFO_NONDEG_REL)
            _git(root, "commit", "-m", "tamper nondeg")
            v2_dir = root / "research/stage21_realrf_v2"
            _write_lf(v2_dir / "README.md", "# updated v2\n")
            _write_sha256sums(v2_dir)

            report = run_integration_audit(
                root,
                sha_mode="strict-raw",
                baseline_ref=base,
                skip_tests=True,
                pinned_nondeg_sha256=NONDEG_SYNTH_SHA,
            )
            imm = report["immutable_check"]
            self.assertEqual(imm["status"], "FAIL")
            self.assertIn("research/stage8_experiments/frozen.txt", imm["dirty_paths"])
            self.assertIn("scripts/ci/rogue.py", imm["dirty_paths"])
            self.assertIn(PINNED_CFO_NONDEG_REL, imm["committed_diff_paths"])
            self.assertFalse(imm["nondeg_pin_verified"])
            self.assertNotIn("research/stage21_realrf_v2/README.md", imm["dirty_paths"])

    def test_07_catches_blind64_violation_and_failing_unittest(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            base = _build_fixture_repo(root, test_pass=False)
            demo = root / "research/stage22_demo"
            _write_lf(demo / "leak_blind64.json", "{}\n")
            _write_sha256sums(demo)

            ev = root / "research/stage22_evidence"
            _write_lf(
                ev / "SPLIT_REGISTRY.json",
                json.dumps(
                    {
                        "splits": [
                            {
                                "split_id": "stage22_blind64",
                                "is_blind": True,
                                "lifecycle_status": "OPENED",
                                "reusable_in_stage22_confirmatory": False,
                            }
                        ]
                    }
                )
                + "\n",
            )
            _write_lf(
                ev / "evidence.jsonl",
                json.dumps(
                    {
                        "claim_id": "Stage22_BLIND64",
                        "status": "OBSERVED",
                        "value": 0.5,
                        "numerator": 32,
                        "source_artifact": "bad.json",
                        "source_sha256": "0" * 64,
                    }
                )
                + "\n",
            )
            _write_sha256sums(ev)

            report = run_integration_audit(
                root,
                sha_mode="strict-raw",
                baseline_ref=base,
                pinned_nondeg_sha256=NONDEG_SYNTH_SHA,
                suite_timeout=60,
            )
            self.assertEqual(report["overall_status"], "FAIL")
            self.assertEqual(report["blind64_check"]["blind64_status"], "VIOLATION_DETECTED")
            rules = {v["rule"] for v in report["blind64_check"]["violations"]}
            self.assertIn("blind64_artifact_present", rules)
            self.assertIn("blind64_registry_not_sealed", rules)
            self.assertIn("blind64_evidence_not_pending", rules)
            self.assertEqual(report["unittests"]["status"], "FAIL")
            self.assertEqual(report["unittests"]["failed_count"], 1)

    def test_08_ast_guardrails_and_gitattributes_crlf_mode(self) -> None:
        src = (Path(__file__).resolve().parents[1] / "run_all_wave0_and_dot58_checks.py").read_text(
            encoding="utf-8"
        )
        tree = ast.parse(src)
        forbidden = {"urllib", "requests", "http", "socket", "ftplib", "ssl", "lean", "lake", "elan"}
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn(alias.name.split(".")[0], forbidden)
            elif isinstance(node, ast.ImportFrom) and node.module:
                self.assertNotIn(node.module.split(".")[0], forbidden)

        # Verify clean eol=crlf checkout passes in auto mode and fails in strict-raw or dirty mode.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            base = _build_fixture_repo(root)
            _write_lf(root / ".gitattributes", "/research/** text=auto eol=crlf\n")
            _git(root, "add", ".gitattributes")
            _git(root, "commit", "-m", "gitattributes")
            demo_data = root / "research/stage22_demo/data.json"
            lf_bytes = demo_data.read_bytes()
            demo_data.write_bytes(lf_bytes.replace(b"\n", CRLF.encode("utf-8")))

            # Clean index (checkout conversion only) -> simulate via clean blob diff:
            # Note: git status sees CRLF modification unless index already matches;
            # update-index? With autocrlf=false and text=auto eol=crlf, check-attr is crlf
            # and git status treats LF->CRLF as clean once refreshed!
            _git(root, "add", "--renormalize", "research/stage22_demo/data.json")
            auto_rep = run_integration_audit(
                root,
                sha_mode="auto",
                baseline_ref=base,
                skip_tests=True,
                pinned_nondeg_sha256=NONDEG_SYNTH_SHA,
            )
            demo_auto = next(p for p in auto_rep["packages"] if p["package"] == "research/stage22_demo")
            self.assertEqual(demo_auto["sha256_status"], "PASS")
            self.assertEqual(demo_auto["hygiene_status"], "PASS")
            self.assertEqual(demo_auto["sha256_mode"], "git_blob_lf_exact_clean_crlf_checkout")

            strict_rep = run_integration_audit(
                root,
                sha_mode="strict-raw",
                baseline_ref=base,
                skip_tests=True,
                pinned_nondeg_sha256=NONDEG_SYNTH_SHA,
            )
            demo_strict = next(p for p in strict_rep["packages"] if p["package"] == "research/stage22_demo")
            self.assertEqual(demo_strict["sha256_status"], "FAIL")
            self.assertEqual(demo_strict["hygiene_status"], "FAIL")


if __name__ == "__main__":
    unittest.main()
