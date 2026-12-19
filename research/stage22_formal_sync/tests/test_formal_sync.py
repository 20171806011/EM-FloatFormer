#!/usr/bin/env python3
"""Unit tests for Stage 22 Cloud-CI Lean 4.36.0 theorem map synchronizer."""
from __future__ import annotations

import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage22_formal_sync.sync_formal_theorem_map_v2 import (
    ALLOWED_AXIOMS,
    BASELINE_VERIFIED_PUBLIC_COUNT,
    DECLARATION_KINDS,
    DEFAULT_OUT_REL,
    EXPECTED_LEAN_VERSION,
    EXPECTED_MATHLIB_REV,
    NONDEG_LEAN_REL,
    UNWRAP_LEAN_REL,
    BannedTokenError,
    CIReceiptError,
    build_formal_theorem_map_v2,
    ensure_finite_json,
    parse_lean_module,
    parse_lean_text,
)

SYNC_SCRIPT = REPO_ROOT / "research/stage22_formal_sync/sync_formal_theorem_map_v2.py"
MOCK_GREEN_URL = "https://github.com/org/repo/actions/runs/987654321"
MOCK_COMMIT = "0123456789abcdef0123456789abcdef01234567"


def _make_mock_cert(unwrap_parsed: dict, *, overrides: dict | None = None) -> dict:
    pub_names = sorted(
        d["qualified_name"] for d in unwrap_parsed["declarations"] if d["visibility"] != "private"
    )
    cert = {
        "status": "PASS",
        "lean_version": EXPECTED_LEAN_VERSION,
        "mathlib4_rev": EXPECTED_MATHLIB_REV,
        "allowed_axioms": list(ALLOWED_AXIOMS),
        "files": [
            {
                "file": UNWRAP_LEAN_REL,
                "sha256": unwrap_parsed["sha256"],
                "uses_mathlib": True,
                "audited_count": len(pub_names),
                "theorems": {name: ["Classical.choice", "propext"] for name in pub_names},
            }
        ],
        "total_theorems": len(pub_names),
    }
    if overrides:
        cert.update(overrides)
    return cert


class TestStage22FormalSync(unittest.TestCase):
    def test_zero_banned_tokens_and_print_axioms_parity(self) -> None:
        nondeg = parse_lean_module(REPO_ROOT, NONDEG_LEAN_REL, strict_banned=True)
        unwrap = parse_lean_module(REPO_ROOT, UNWRAP_LEAN_REL, strict_banned=True)

        self.assertEqual(nondeg["banned_token_hits"], 0)
        self.assertEqual(unwrap["banned_token_hits"], 0)
        self.assertTrue(nondeg["print_axioms_parity_ok"])
        self.assertTrue(unwrap["print_axioms_parity_ok"])
        self.assertEqual(
            sum(1 for d in nondeg["declarations"] if d["visibility"] != "private"),
            5,
        )
        self.assertEqual(
            sum(1 for d in unwrap["declarations"] if d["visibility"] != "private"),
            16,
        )
        self.assertEqual(
            sum(1 for d in unwrap["declarations"] if d["visibility"] == "private"),
            109,
        )

    def test_banned_token_scanner_catches_each_token_and_ignores_comments(self) -> None:
        benign = (
            "-- sorry admit axiom foo native_decide bv_decide\n"
            "/- nested /- sorry -/ admit axiom bar native_decide bv_decide -/\n"
            "def s : String := \"example\"\n"
            "theorem ok : True := by trivial\n"
            "#print axioms ok\n"
        )
        parsed = parse_lean_text(benign, "synthetic_ok.lean", strict_banned=True)
        self.assertEqual(parsed["banned_token_hits"], 0)
        self.assertTrue(parsed["print_axioms_parity_ok"])

        for bad_line, expected_tok in (
            ("theorem t : True := sorry", "sorry"),
            ("theorem t : True := by admit", "admit"),
            ("axiom my_bad_ax : False", "axiom "),
            ("theorem t : 1 + 1 = 2 := by native_decide", "native_decide"),
            ("theorem t : True := by bv_decide", "bv_decide"),
        ):
            with self.subTest(token=expected_tok):
                with self.assertRaises(BannedTokenError) as ctx:
                    parse_lean_text(bad_line + "\n", "synthetic_bad.lean", strict_banned=True)
                self.assertIn(expected_tok, [h["token"] for h in ctx.exception.hits])

    def test_default_map_holds_verified_count_at_177_pending_cloud_ci(self) -> None:
        doc = build_formal_theorem_map_v2(REPO_ROOT)
        ensure_finite_json(doc)

        self.assertEqual(doc["ci_gate_status"], "HOLD_COUNT_AT_177_PENDING_CLOUD_CI")
        self.assertFalse(doc["local_lean_executed"])
        self.assertTrue(doc["banned_token_audit"]["all_clean"])

        acc = doc["accounting"]
        self.assertEqual(acc["baseline_verified_public_count"], BASELINE_VERIFIED_PUBLIC_COUNT)
        self.assertEqual(acc["verified_public_declarations_count"], 177)
        self.assertEqual(acc["verified_public_declarations_delta"], 0)
        self.assertEqual(acc["pending_public_declarations_count"], 16)
        self.assertEqual(acc["pending_private_lemma_count"], 109)
        self.assertEqual(acc["verified_public_by_kind"]["hardware_assumption"], 0)
        self.assertEqual(acc["hardware_assumptions_count_excluded_from_lean_total"], 6)

        unwrap_decls = [d for d in doc["declarations"] if d.get("file_path") == UNWRAP_LEAN_REL]
        self.assertEqual(len(unwrap_decls), 125)
        for row in unwrap_decls:
            self.assertEqual(row["ci_status"], "PENDING_CLOUD_CI")
            self.assertIsNone(row["ci_url"])
            self.assertIn(row["kind"], DECLARATION_KINDS)

        # Verify all 4 required kinds appear in the unified declarations list.
        kinds_present = {d["kind"] for d in doc["declarations"]}
        self.assertEqual(kinds_present, set(DECLARATION_KINDS))

        # Verify Dot #58 #6 CRT(256,255) separation.
        crt = doc["crt_256_255_policy_split"]
        self.assertTrue(crt["algebraic_existence"]["formalized_in_lean"])
        self.assertFalse(crt["noisy_reliability_hypothesis"]["formalized_in_lean"])
        self.assertFalse(crt["noisy_reliability_hypothesis"]["derives_from_algebraic_crt"])
        self.assertEqual(crt["noisy_reliability_hypothesis"]["min_snr_db"], 30)
        self.assertEqual(
            crt["noisy_reliability_hypothesis"]["ci_status"],
            "NOT_FORMALIZED_EMPIRICAL_NOISY_HYPOTHESIS",
        )
        self.assertEqual(crt["noisy_reliability_hypothesis"]["tag"], "HIGH_SNR_ONLY_GE_30DB")

    def test_refuses_to_bump_177_without_valid_green_ci_receipt(self) -> None:
        bad_cases = [
            {"unwrap_ci_url": MOCK_GREEN_URL, "unwrap_ci_conclusion": None},
            {"unwrap_ci_url": None, "unwrap_ci_conclusion": "success"},
            {"unwrap_ci_url": MOCK_GREEN_URL, "unwrap_ci_conclusion": "failure"},
            {"unwrap_ci_url": MOCK_GREEN_URL, "unwrap_ci_conclusion": "cancelled"},
            {"unwrap_ci_url": MOCK_GREEN_URL, "unwrap_ci_conclusion": "skipped"},
            {"unwrap_ci_url": MOCK_GREEN_URL, "unwrap_ci_conclusion": "pending"},
            {"unwrap_ci_url": "http://github.com/org/repo/actions/runs/1", "unwrap_ci_conclusion": "success"},
            {"unwrap_ci_url": "PENDING", "unwrap_ci_conclusion": "success"},
            {"unwrap_ci_url": "file:///tmp/ci.json", "unwrap_ci_conclusion": "success"},
        ]
        for kwargs in bad_cases:
            with self.subTest(kwargs=kwargs):
                with self.assertRaises(CIReceiptError):
                    build_formal_theorem_map_v2(REPO_ROOT, **kwargs)

        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "should_not_exist.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SYNC_SCRIPT),
                    "--repo-root",
                    str(REPO_ROOT),
                    "--out",
                    str(out_file),
                    "--unwrap-ci-url",
                    MOCK_GREEN_URL,
                    "--unwrap-ci-conclusion",
                    "failure",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertNotEqual(proc.returncode, 0)
            self.assertFalse(out_file.exists())

    def test_clean_bump_with_mock_green_receipt_url_only(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "map_upgraded.json"
            proc = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    str(SYNC_SCRIPT),
                    "--repo-root",
                    str(REPO_ROOT),
                    "--out",
                    str(out_file),
                    "--unwrap-ci-url",
                    MOCK_GREEN_URL,
                    "--unwrap-ci-conclusion",
                    "success",
                    "--unwrap-ci-run-id",
                    "987654321",
                    "--unwrap-ci-commit",
                    MOCK_COMMIT,
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr)
            raw = out_file.read_bytes()
            self.assertNotIn(b"\r\n", raw)
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
            doc = json.loads(raw.decode("utf-8"))
            ensure_finite_json(doc)

        self.assertEqual(doc["ci_gate_status"], "UPGRADED_WITH_CLOUD_CI_RECEIPT")
        acc = doc["accounting"]
        self.assertEqual(acc["verified_public_declarations_count"], 193)
        self.assertEqual(acc["verified_public_declarations_delta"], 16)
        self.assertEqual(acc["verified_file_count"], 12)
        self.assertEqual(acc["pending_public_declarations_count"], 0)
        self.assertEqual(acc["pending_private_lemma_count"], 0)
        self.assertEqual(acc["verified_public_by_kind"]["theorem"], 190)
        self.assertEqual(acc["verified_public_by_kind"]["lemma"], 1)
        self.assertEqual(acc["verified_public_by_kind"]["proposition"], 2)
        self.assertEqual(acc["verified_public_by_kind"]["hardware_assumption"], 0)

        receipt = doc["unwrap_ci_receipt"]
        self.assertTrue(receipt["upgraded"])
        self.assertEqual(receipt["url"], MOCK_GREEN_URL)
        self.assertEqual(receipt["conclusion"], "success")
        self.assertEqual(receipt["run_id"], 987654321)
        self.assertEqual(receipt["commit"], MOCK_COMMIT)
        self.assertFalse(receipt["cert_verified"])
        self.assertEqual(receipt["axiom_provenance_source"], "receipt_url_only_no_cert_json")

        unwrap_decls = [d for d in doc["declarations"] if d.get("file_path") == UNWRAP_LEAN_REL]
        for row in unwrap_decls:
            self.assertEqual(row["ci_status"], "VERIFIED_IN_CLOUD_CI")
            self.assertEqual(row["ci_url"], MOCK_GREEN_URL)

        # Noisy CRT hypothesis MUST remain unformalized even after green CI upgrade.
        hw_crt = next(
            h for h in doc["hardware_assumptions"] if h["id"] == "hw_assumption_crt_256_255_high_snr_30db"
        )
        self.assertEqual(hw_crt["ci_status"], "NOT_FORMALIZED_EMPIRICAL_NOISY_HYPOTHESIS")

    def test_cert_json_verification_accepts_clean_and_rejects_bad_axioms(self) -> None:
        unwrap_parsed = parse_lean_module(REPO_ROOT, UNWRAP_LEAN_REL, strict_banned=True)
        with tempfile.TemporaryDirectory() as tmp:
            good_cert_path = Path(tmp) / "good_cert.json"
            good_cert = _make_mock_cert(unwrap_parsed)
            good_cert_path.write_bytes(
                (json.dumps(good_cert, indent=2) + "\n").encode("utf-8")
            )
            doc = build_formal_theorem_map_v2(
                REPO_ROOT,
                unwrap_ci_url=MOCK_GREEN_URL,
                unwrap_ci_conclusion="success",
                unwrap_ci_cert_json=good_cert_path,
            )
            self.assertTrue(doc["unwrap_ci_receipt"]["cert_verified"])
            self.assertEqual(
                doc["unwrap_ci_receipt"]["axiom_provenance_source"],
                "cloud_ci_cert_json_verified",
            )
            unwrap_pub = [
                d
                for d in doc["declarations"]
                if d.get("file_path") == UNWRAP_LEAN_REL and d.get("visibility") != "private"
            ]
            for row in unwrap_pub:
                self.assertEqual(row["verified_axioms"], ["Classical.choice", "propext"])

            # Disallowed axiom (`sorryAx`) must fail closed.
            bad_cert = _make_mock_cert(unwrap_parsed)
            first_thm = next(iter(bad_cert["files"][0]["theorems"]))
            bad_cert["files"][0]["theorems"][first_thm] = ["sorryAx"]
            bad_cert_path = Path(tmp) / "bad_cert.json"
            bad_cert_path.write_bytes(
                (json.dumps(bad_cert, indent=2) + "\n").encode("utf-8")
            )
            with self.assertRaises(CIReceiptError):
                build_formal_theorem_map_v2(
                    REPO_ROOT,
                    unwrap_ci_url=MOCK_GREEN_URL,
                    unwrap_ci_conclusion="success",
                    unwrap_ci_cert_json=bad_cert_path,
                )

            # SHA-256 mismatch must fail closed.
            sha_cert = _make_mock_cert(unwrap_parsed)
            sha_cert["files"][0]["sha256"] = "0" * 64
            sha_cert_path = Path(tmp) / "sha_cert.json"
            sha_cert_path.write_bytes(
                (json.dumps(sha_cert, indent=2) + "\n").encode("utf-8")
            )
            with self.assertRaises(CIReceiptError):
                build_formal_theorem_map_v2(
                    REPO_ROOT,
                    unwrap_ci_url=MOCK_GREEN_URL,
                    unwrap_ci_conclusion="success",
                    unwrap_ci_cert_json=sha_cert_path,
                )

    def test_committed_map_matches_generator_and_hygiene(self) -> None:
        map_path = REPO_ROOT / DEFAULT_OUT_REL
        self.assertTrue(map_path.is_file(), f"Missing generated map: {DEFAULT_OUT_REL}")
        raw = map_path.read_bytes()
        self.assertNotIn(b"\r\n", raw)
        self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
        loaded = json.loads(raw.decode("utf-8"))
        ensure_finite_json(loaded)
        rec = loaded.get("unwrap_ci_receipt") or {}
        if rec.get("upgraded"):
            cert_path = REPO_ROOT / "research/stage22_formal_sync/stage22_cfo_unwrap_cert.json"
            rebuilt = build_formal_theorem_map_v2(
                REPO_ROOT,
                unwrap_ci_url=rec.get("url"),
                unwrap_ci_conclusion=rec.get("conclusion"),
                unwrap_ci_run_id=str(rec["run_id"]) if rec.get("run_id") is not None else None,
                unwrap_ci_job_id=str(rec["job_id"]) if rec.get("job_id") is not None else None,
                unwrap_ci_commit=rec.get("commit"),
                unwrap_ci_cert_json=cert_path if cert_path.is_file() else None,
            )
            self.assertEqual(loaded["accounting"]["verified_public_declarations_count"], 193)
            self.assertTrue(rec.get("cert_verified"))
        else:
            rebuilt = build_formal_theorem_map_v2(REPO_ROOT)
        # working_tree_eol reflects host git checkout EOL (LF on Linux vs CRLF on Windows);
        # compare all deterministic digests, counts, declarations, and receipts identically.
        for doc in (loaded, rebuilt):
            for mod in doc.get("stage22_modules", []):
                mod.pop("working_tree_eol", None)
        self.assertEqual(loaded, rebuilt)
        self.assertFalse(math.isnan(loaded["crt_256_255_policy_split"]["noisy_reliability_hypothesis"]["bezout_margin_rad"]))


if __name__ == "__main__":
    unittest.main()
