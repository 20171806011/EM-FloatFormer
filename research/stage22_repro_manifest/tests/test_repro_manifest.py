"""Unit tests verifying Stage 22 V2 repro manifest integrity and hygiene."""

from __future__ import annotations

import json
import math
import subprocess
import sys
import unittest
from pathlib import Path
from typing import Any

try:
    import torch

    torch.set_num_threads(1)
except Exception:
    pass

from research.stage22_repro_manifest import (
    ALLOWED_STATUSES,
    BASELINE_VERIFIED_LEAN_PUBLIC_COUNT,
    BLIND64_STATUS_LOCK,
    PACKAGE_RELPATH,
    PENDING_STATUSES,
)
from research.stage22_repro_manifest.build_repro_manifest import (
    _iter_package_files,
    _reject_json_constant,
    build_evidence_v2_records,
    collect_manifest_data,
    find_hygiene_violations,
    load_strict_jsonl,
    main,
    render_evidence_jsonl,
    render_reproducibility_checklist,
    sha256_lf_file,
    verify_blind64_locks,
    verify_own_sha256sums,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
PKG_DIR = REPO_ROOT / PACKAGE_RELPATH


def _assert_all_finite(obj: Any, ctx: str) -> None:
    if isinstance(obj, bool) or obj is None or isinstance(obj, (str, int)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise AssertionError(f"Non-finite float {obj!r} at {ctx}")
        return
    if isinstance(obj, list):
        for idx, item in enumerate(obj):
            _assert_all_finite(item, f"{ctx}[{idx}]")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_all_finite(v, f"{ctx}.{k}")
        return
    raise AssertionError(f"Unexpected JSON type {type(obj).__name__} at {ctx}")


class TestReproManifest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.data = collect_manifest_data(REPO_ROOT)
        cls.records = build_evidence_v2_records(REPO_ROOT, cls.data)
        cls.jsonl_path = PKG_DIR / "evidence_v2_draft.jsonl"
        cls.md_path = PKG_DIR / "REPRODUCIBILITY_CHECKLIST.md"

    def test_zero_fabricated_numbers_on_pending_records(self) -> None:
        rows = load_strict_jsonl(self.jsonl_path)
        pending_wb = [r for r in rows if r["status"] == "PENDING_WAVE_B"]
        pending_ci = [r for r in rows if r["status"] == "PENDING_CLOUD_CI"]
        self.assertGreaterEqual(len(pending_wb), 20)
        self.assertGreaterEqual(len(pending_ci), 3)

        for rec in pending_wb + pending_ci:
            for field in ("value", "numerator", "source_artifact", "source_sha256", "ci_url"):
                self.assertIsNone(
                    rec.get(field),
                    f"Pending record {rec['record_id']} leaked non-null {field}={rec.get(field)!r}",
                )

        # Ensure all 7 legacy V1 PENDING claims stayed strictly null under PENDING_WAVE_B.
        legacy_pending = [
            r for r in rows if r.get("record_kind") == "LEGACY_V1_CARRYOVER" and r.get("legacy_v1_status") == "PENDING"
        ]
        self.assertEqual(len(legacy_pending), 7)
        for rec in legacy_pending:
            self.assertEqual(rec["status"], "PENDING_WAVE_B")
            self.assertIsNone(rec["value"])

        # Ensure formal verified public declaration count stays locked at 177.
        formal_lock = next(r for r in rows if r["record_id"] == "V2_LOCK_FORMAL_COUNT_177")
        self.assertEqual(formal_lock["value"], BASELINE_VERIFIED_LEAN_PUBLIC_COUNT)

    def test_finite_jsonl_and_schema_validity(self) -> None:
        rows = load_strict_jsonl(self.jsonl_path)
        self.assertEqual(len(rows), len(self.records))
        seen_ids: set[str] = set()
        for idx, rec in enumerate(rows):
            _assert_all_finite(rec, f"row[{idx}]")
            rid = rec["record_id"]
            self.assertNotIn(rid, seen_ids)
            seen_ids.add(rid)
            self.assertIn(rec["status"], ALLOWED_STATUSES)
            # Re-parse raw canonical serialization with strict constant rejection.
            json.loads(
                json.dumps(rec, allow_nan=False, ensure_ascii=False),
                parse_constant=_reject_json_constant,
            )

        # Sorted deterministically by record_id.
        ids = [r["record_id"] for r in rows]
        self.assertEqual(ids, sorted(ids))

    def test_code_verified_modules_carry_no_empirical_outcomes(self) -> None:
        rows = load_strict_jsonl(self.jsonl_path)
        code_rows = [r for r in rows if r["status"] == "CODE_VERIFIED"]
        self.assertGreaterEqual(len(code_rows), 20)
        for rec in code_rows:
            self.assertIsNone(rec.get("value"), f"CODE_VERIFIED row {rec['record_id']} must have value=None")
            self.assertIsNone(rec.get("numerator"), f"CODE_VERIFIED row {rec['record_id']} must have numerator=None")

    def test_blind64_seal_verified_across_all_sources(self) -> None:
        locks = verify_blind64_locks(REPO_ROOT)
        self.assertEqual(len(locks), 7)
        for lk in locks:
            self.assertTrue(lk["locked"], f"blind64 lock failed on {lk['source_artifact']}")

        rows = load_strict_jsonl(self.jsonl_path)
        blind_claim = next(r for r in rows if r.get("claim_id") == "Stage22_BLIND64")
        self.assertEqual(blind_claim["status"], "PENDING_WAVE_B")
        self.assertIsNone(blind_claim["value"])
        self.assertIsNone(blind_claim["source_artifact"])
        self.assertIsNone(blind_claim["source_sha256"])

        lock_rows = [r for r in rows if r["record_kind"] == "BLIND64_LOCK"]
        self.assertEqual(len(lock_rows), 7)
        for lr in lock_rows:
            self.assertEqual(lr["blind64_status"], BLIND64_STATUS_LOCK)
            self.assertEqual(lr["value"], 1)

    def test_phase1_receipts_and_v1_hashes_verified(self) -> None:
        self.assertEqual(self.data["v1_verified_bad"], [])
        self.assertGreaterEqual(len(self.data["phase1_receipts"]), 30)
        self.assertGreaterEqual(self.data["v1_verified_ok"], 95)

        rows = load_strict_jsonl(self.jsonl_path)
        c63_s1 = next(r for r in rows if r["record_id"] == "V2_C63_LIVE_A_S1_NEGCTRL")
        self.assertEqual(c63_s1["raw_legacy_status"], "PASS")
        self.assertEqual(c63_s1["hardened_r2_status"], "FORMAT_INIT_ONLY")
        self.assertEqual(c63_s1["equivariance_status"], "VACUOUS_SIGNAL_BLIND")
        self.assertEqual(c63_s1["codec_disposition"], "OOD_CLIFF_DISQUALIFIED_FOR_1BT")

        c63_d0r = next(r for r in rows if r["record_id"] == "V2_C63_LIVE_A_D0R_NEGCTRL")
        self.assertEqual(c63_d0r["hardened_r2_status"], "STOP_ADDRESS")
        self.assertFalse(c63_d0r["clean_only_cf64_evaluated"])

        c63_for = next(r for r in rows if r["record_id"] == "V2_C63_FORENSICS_AUDIT")
        self.assertFalse(c63_for["aggregate_clean_plus_ols_alone_proves_exact_3to1_mechanism"])

        pb_syn = next(r for r in rows if r["record_id"] == "V2_PB_V2_SYNTHETIC_AUDIT_ONLY")
        self.assertEqual(pb_syn["status"], "CODE_VERIFIED")
        self.assertFalse(pb_syn["real_rf_verified"])
        self.assertTrue(pb_syn["zero_fabricated_joules"])
        self.assertTrue(pb_syn["fresh_shielded_ota_8_4_8_pending"])

    def test_sha256sums_coverage_and_all_audited_dirs_pass(self) -> None:
        self.assertGreaterEqual(len(self.data["sha256_audits"]), 25)
        for rel_dir, audit in sorted(self.data["sha256_audits"].items()):
            self.assertTrue(
                audit["passed"],
                f"SHA256SUMS audit failed on {rel_dir}: {audit}",
            )

        own_errors = verify_own_sha256sums(PKG_DIR)
        self.assertEqual(own_errors, [], f"Own SHA256SUMS failed: {own_errors}")

    def test_checklist_covers_all_16_neurips_items(self) -> None:
        md = self.md_path.read_text(encoding="utf-8")
        for num in range(1, 17):
            self.assertIn(f"| **{num}** |", md, f"Missing NeurIPS checklist item {num}")
        self.assertIn("SEALED_UNTOUCHED", md)
        self.assertIn("PENDING_WAVE_B", md)
        self.assertIn("PENDING_CLOUD_CI", md)
        self.assertIn("177", md)
        self.assertIn("Stage22_CFO_Unwrap.lean", md)
        self.assertIn("solve_sealed_table_rule_host", md)
        self.assertIn("WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY", md)

    def test_pure_lf_utf8_no_bom_and_zero_host_path_or_pii_leaks(self) -> None:
        rel_files = _iter_package_files(PKG_DIR)
        self.assertGreaterEqual(len(rel_files), 7)
        for rel in rel_files:
            fpath = PKG_DIR / rel
            raw = fpath.read_bytes()
            self.assertNotIn(b"\r", raw, f"CR byte found in {rel}")
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {rel}")
            text = raw.decode("utf-8")
            violations = find_hygiene_violations(text, check_username=True)
            self.assertEqual(violations, [], f"Hygiene leak {violations} in {rel}")

    def test_deterministic_rebuild_and_cli_check(self) -> None:
        expected_jsonl = render_evidence_jsonl(self.records).encode("utf-8")
        expected_md = render_reproducibility_checklist(self.data, self.records).encode("utf-8")
        self.assertEqual(self.jsonl_path.read_bytes(), expected_jsonl)
        self.assertEqual(self.md_path.read_bytes(), expected_md)

        rc = main(["--check"])
        self.assertEqual(rc, 0)

        proc = subprocess.run(
            [sys.executable, "-B", str(PKG_DIR / "build_repro_manifest.py"), "--check"],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, f"CLI --check failed: {proc.stderr}")

    def test_hygiene_detector_catches_synthetic_violations(self) -> None:
        fake_drive = "C" + chr(58) + chr(92) + "some" + chr(92) + "path"
        fake_posix_u = chr(47) + "Us" + "ers" + chr(47) + "alice" + chr(47) + "x"
        fake_posix_h = chr(47) + "ho" + "me" + chr(47) + "bob" + chr(47) + "y"
        fake_email = "researcher" + chr(64) + "example.org"
        self.assertIn("drive_letter_path", find_hygiene_violations(fake_drive, check_username=False))
        self.assertIn("posix_user_home_path", find_hygiene_violations(fake_posix_u, check_username=False))
        self.assertIn("posix_user_home_path", find_hygiene_violations(fake_posix_h, check_username=False))
        self.assertIn("email_address", find_hygiene_violations(fake_email, check_username=False))

    def test_pending_status_rejects_non_finite_or_non_null_sha(self) -> None:
        self.assertIn("PENDING_WAVE_B", PENDING_STATUSES)
        self.assertIn("PENDING_CLOUD_CI", PENDING_STATUSES)
        with self.assertRaises(ValueError):
            _reject_json_constant("NaN")
        with self.assertRaises(ValueError):
            _reject_json_constant("Infinity")
        with self.assertRaises(FileNotFoundError):
            sha256_lf_file(PKG_DIR / "nonexistent_file.json")


if __name__ == "__main__":
    unittest.main()
