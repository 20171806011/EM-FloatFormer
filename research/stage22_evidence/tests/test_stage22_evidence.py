"""Verification suite for Stage 22 Fleet-E canonical evidence source, manifests, and omnibus."""
from __future__ import annotations

import hashlib
import json
import math
import os
import re
import unittest
from pathlib import Path

from research.stage22_evidence import (
    BASE_COMMIT,
    FROZEN_HOST_REPO,
    FROZEN_HOST_REV,
    REQUIRED_RECORD_FIELDS,
    STAGE22_PENDING_CLAIM_IDS,
    STAGE22_PHASE1_OBSERVED_CLAIM_IDS,
    VALID_STATUSES,
)
from research.stage22_evidence.build_evidence_ledger import (
    PAPER_BEGIN_MARKER,
    PAPER_END_MARKER,
    STAGE22_P1_BEGIN_MARKER,
    STAGE22_P1_END_MARKER,
    RepoArchiveLoader,
    build_baseline_manifest,
    build_evidence_records,
    build_split_registry,
    dump_json_canonical,
    dump_jsonl_canonical,
    exact_pgf_stage20b_tail,
    render_historical_evidence_markdown_tables,
    render_stage22_phase1_markdown_table,
    scan_formal_lean_files,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
EVIDENCE_DIR = REPO_ROOT / "research/stage22_evidence"
OMNIBUS_DIR = REPO_ROOT / "publication/stage22_omnibus"
PROGRESS_DOC = REPO_ROOT / "docs/RESEARCH_PROGRESS.md"

HYGIENE_PATTERNS: dict[str, re.Pattern[str]] = {
    "drive path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
    "private directory": re.compile(
        r"(?i)/(?:" + "u" + "sers|" + "h" + "ome|" + "private/" + "var|" + "mnt/" + "data|" + "windows/" + "temp)/"
    ),
    "network share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
    "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
    "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
    "chat archive": re.compile(r"<(?:" + "USER_" + "REQUEST|" + "conversation_" + "history)>"),
}


def _check_finite_strict(obj: object, ctx: str) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _check_finite_strict(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _check_finite_strict(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise AssertionError(f"Non-finite float at {ctx}: {obj!r}")


def _unique_object_hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out = dict(pairs)
    if len(out) != len(pairs):
        raise AssertionError("Duplicate JSON key detected")
    return out


class TestStage22EvidenceLedger(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.evidence_path = EVIDENCE_DIR / "evidence.jsonl"
        cls.raw_lines = [
            ln
            for ln in cls.evidence_path.read_text(encoding="utf-8").splitlines()
            if ln.strip()
        ]
        cls.records = [
            json.loads(ln, object_pairs_hook=_unique_object_hook)
            for ln in cls.raw_lines
        ]
        cls.by_id = {r["claim_id"]: r for r in cls.records}

    def test_deterministic_regeneration_matches_archived_outputs(self) -> None:
        loader = RepoArchiveLoader(REPO_ROOT)
        formal_map = scan_formal_lean_files(REPO_ROOT)
        baseline = build_baseline_manifest(REPO_ROOT, loader)
        splits = build_split_registry()
        records = build_evidence_records(REPO_ROOT, loader, formal_map)

        self.assertEqual(
            dump_jsonl_canonical(records),
            (EVIDENCE_DIR / "evidence.jsonl").read_text(encoding="utf-8"),
        )
        self.assertEqual(
            dump_json_canonical(baseline),
            (EVIDENCE_DIR / "BASELINE_MANIFEST.json").read_text(encoding="utf-8"),
        )
        self.assertEqual(
            dump_json_canonical(splits),
            (EVIDENCE_DIR / "SPLIT_REGISTRY.json").read_text(encoding="utf-8"),
        )
        self.assertEqual(
            dump_json_canonical(formal_map),
            (EVIDENCE_DIR / "FORMAL_THEOREM_MAP.json").read_text(encoding="utf-8"),
        )

    def test_schema_and_observed_sha256_integrity(self) -> None:
        self.assertEqual(len(self.records), 108)
        seen: set[str] = set()
        status_counts: dict[str, int] = {}
        for rec in self.records:
            self.assertEqual(tuple(rec.keys()), REQUIRED_RECORD_FIELDS)
            cid = rec["claim_id"]
            self.assertNotIn(cid, seen)
            seen.add(cid)
            self.assertIn(rec["status"], VALID_STATUSES)
            self.assertEqual(rec["base_commit"], BASE_COMMIT)
            _check_finite_strict(rec, cid)
            status_counts[rec["status"]] = status_counts.get(rec["status"], 0) + 1

            if rec["status"] in {
                "OBSERVED",
                "DERIVED",
                "FORMALLY_PROVED",
                "CI_RUN_RECORDED_NO_INREPO_CERT",
            }:
                rel = rec["source_artifact"]
                self.assertIsInstance(rel, str)
                self.assertNotIn("\\", rel)
                src_path = REPO_ROOT / rel
                self.assertTrue(src_path.is_file(), f"Missing source_artifact: {rel}")
                actual_sha = hashlib.sha256(src_path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
                self.assertEqual(rec["source_sha256"], actual_sha, f"SHA mismatch for {cid}")
                self.assertIsNotNone(rec["value"], f"Null value on non-PENDING claim {cid}")

        self.assertEqual(status_counts.get("OBSERVED"), 91)
        self.assertEqual(status_counts.get("DERIVED"), 6)
        self.assertEqual(status_counts.get("FORMALLY_PROVED"), 3)
        self.assertEqual(status_counts.get("CI_RUN_RECORDED_NO_INREPO_CERT"), 1)
        self.assertEqual(status_counts.get("PENDING"), 7)
        self.assertEqual(self.by_id["FORMAL_STAGE22_CFO_NONDEG_THEOREMS"]["status"], "FORMALLY_PROVED")
        self.assertEqual(self.by_id["FORMAL_STAGE22_CFO_NONDEG_THEOREMS"]["value"], 5)
        self.assertEqual(
            self.by_id["FORMAL_STAGE19_20_EM_THEOREMS"]["status"],
            "CI_RUN_RECORDED_NO_INREPO_CERT",
        )

    def test_stage22_phase1_live_l4_observed_and_round2_pending_isolation(self) -> None:
        # 1. All 10 executed Stage 22 Phase-1 live L4 endpoints are OBSERVED with exact values
        expected_p1 = {
            "Stage22A_AS1": (3, 40, 0.075),
            "Stage22A_AD0R": (9, 16, 0.5625),
            "Stage22B_1BT_S1_WEAK_HOST": (None, 1920, -0.0020833333333333814),
            "Stage22C_FROZEN_EARLY_PROBES": (None, 1280, 0.882248085157092),
            "Stage22C_C1": (5, 32, 0.15625),
            "Stage22C_C2": (10, 32, 0.3125),
            "Stage22C_C3": (12, 32, 0.375),
            "Stage22C_C4": (6, 32, 0.1875),
            "Stage22C_C5": (5, 32, 0.15625),
            "Stage22_PHASE1_COLAB_L4_CU": (None, None, 22.12),
        }
        self.assertEqual(tuple(expected_p1.keys()), STAGE22_PHASE1_OBSERVED_CLAIM_IDS)
        for cid, (exp_num, exp_den, exp_val) in expected_p1.items():
            self.assertIn(cid, self.by_id)
            rec = self.by_id[cid]
            self.assertEqual(rec["status"], "OBSERVED")
            self.assertEqual(rec["numerator"], exp_num)
            self.assertEqual(rec["denominator"], exp_den)
            self.assertAlmostEqual(float(rec["value"]), exp_val, places=12)
            self.assertIsNotNone(rec["source_artifact"])
            self.assertIsNotNone(rec["source_sha256"])

        self.assertIn("STOP_ADDRESS", self.by_id["Stage22A_AD0R"]["notes"])
        self.assertIn("ERR_A=7/32", self.by_id["Stage22A_AD0R"]["notes"])
        self.assertIn("B/S/L|gold_A=32/32", self.by_id["Stage22A_AD0R"]["notes"])
        self.assertIn("confirm32=10/32", self.by_id["Stage22C_C5"]["notes"])
        self.assertIn("2430.99", self.by_id["Stage22_PHASE1_COLAB_L4_CU"]["notes"])
        self.assertIn("0.00/hr", self.by_id["Stage22_PHASE1_COLAB_L4_CU"]["notes"])

        # 2. All 7 unexecuted Round-2 & sealed endpoints remain strictly PENDING with null fields
        for cid in STAGE22_PENDING_CLAIM_IDS:
            self.assertIn(cid, self.by_id, f"Missing Stage 22 PENDING placeholder: {cid}")
            rec = self.by_id[cid]
            self.assertEqual(rec["status"], "PENDING")
            self.assertIsNone(rec["value"])
            self.assertIsNone(rec["numerator"])
            self.assertIsNone(rec["source_artifact"])
            self.assertIsNone(rec["source_sha256"])

        # 3. Every Stage22* record is accounted for cleanly
        p1_set = set(STAGE22_PHASE1_OBSERVED_CLAIM_IDS)
        pend_set = set(STAGE22_PENDING_CLAIM_IDS)
        for rec in self.records:
            cid = rec["claim_id"]
            if cid.startswith("Stage22"):
                if cid in pend_set:
                    self.assertEqual(rec["status"], "PENDING")
                else:
                    self.assertIn(cid, p1_set, f"Unexpected Stage22 record: {cid}")
                    self.assertEqual(rec["status"], "OBSERVED")

    def test_mandatory_arithmetic_reconciliations(self) -> None:
        s19b_ratio = self.by_id["S19B_RECON_SVD_OVER_RND_EXACT_VS_ROUNDED"]
        self.assertAlmostEqual(s19b_ratio["value"], 0.239955 / 0.022557, places=9)
        self.assertAlmostEqual(s19b_ratio["value"], 10.6377, places=4)
        self.assertIn("10.6195x", s19b_ratio["notes"])

        pluto_diff = self.by_id["S21O_RECON_PLUTO_RANDOM_MINUS_WILSON_PP"]
        self.assertAlmostEqual(pluto_diff["value"], 0.015023834827, places=9)
        self.assertAlmostEqual(0.181838 - 0.166814, 0.015024, places=6)
        self.assertIn("1.5024 pp", pluto_diff["notes"])

        s20_cu = self.by_id["S20_RECON_COLAB_L4_CU_NET"]
        self.assertAlmostEqual(s20_cu["value"], 2458.79 - 2453.11, places=6)
        self.assertAlmostEqual(s20_cu["value"], 5.68, places=6)

        s20b_val = self.by_id["S20B_ATOMIC_VAL32_STRICT"]
        self.assertEqual(s20b_val["numerator"], 9)
        self.assertEqual(s20b_val["denominator"], 32)
        self.assertAlmostEqual(s20b_val["value"], 0.28125, places=9)
        s20b_pgf = self.by_id["S20B_RECON_ATOMIC_VAL32_EXACT_PGF_P"]
        pgf = exact_pgf_stage20b_tail(9)
        self.assertAlmostEqual(s20b_pgf["value"], pgf["p_tail_float"], places=12)
        self.assertAlmostEqual(s20b_pgf["value"], 0.006637, places=6)

        s9a_bytes = self.by_id["S9A_SDR_CORPUS_EXACT_BYTES"]
        self.assertEqual(s9a_bytes["value"], 4019724575)

        s17a_sign = self.by_id["S17_RA_A1_DECOMP_13_11_40"]
        self.assertAlmostEqual(s17a_sign["value"], 3518265 / 4194304, places=15)
        claim_ledger_text = (EVIDENCE_DIR / "CLAIM_LEDGER.md").read_text(encoding="utf-8")
        self.assertIn("0.8388197422", claim_ledger_text)
        self.assertIn("3518265/4194304", claim_ledger_text)
        self.assertNotIn("0.8388202190", claim_ledger_text)
        self.assertIn("1669/450", claim_ledger_text)
        self.assertNotIn("3338/900", claim_ledger_text)
        self.assertIn("R2-M08", claim_ledger_text)
        self.assertIn("STOP_ADDRESS", claim_ledger_text)

    def test_baseline_split_and_formal_manifests(self) -> None:
        baseline = json.loads(
            (EVIDENCE_DIR / "BASELINE_MANIFEST.json").read_text(encoding="utf-8"),
            object_pairs_hook=_unique_object_hook,
        )
        self.assertEqual(baseline["git_baseline"]["base_commit_short"], BASE_COMMIT)
        self.assertEqual(baseline["frozen_host"]["repo_id"], FROZEN_HOST_REPO)
        self.assertEqual(baseline["frozen_host"]["revision"], FROZEN_HOST_REV)
        p1_meta = baseline["stage22_phase1_live_l4_receipts"]
        self.assertEqual(p1_meta["blind64_status_all_tracks"]["stage22_host_1a"], "SEALED_UNTOUCHED")
        self.assertEqual(p1_meta["blind64_status_all_tracks"]["stage22_phys_1b"], "SEALED_UNTOUCHED")
        self.assertEqual(p1_meta["blind64_status_all_tracks"]["stage22_bcont_1c"], "SEALED_UNTOUCHED")
        self.assertEqual(p1_meta["gpu_release"]["active_assignments_after_stop"], 0)
        self.assertAlmostEqual(p1_meta["gpu_release"]["cu_balance_after_stop"], 2430.99, places=2)
        run_ids = {r["run_id"] for r in baseline["cloud_ci_runs"]}
        for required_rid in (
            50314913121,
            50266044723,
            50237236911,
            50232253697,
            50232398323,
            50158766356,
            47431585826,
            46439135970,
        ):
            self.assertIn(required_rid, run_ids)
        for root_entry in baseline["archived_package_sha256_roots"]:
            p = REPO_ROOT / root_entry["path"]
            self.assertTrue(p.is_file())
            self.assertEqual(
                hashlib.sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest(),
                root_entry["sha256"],
            )

        splits = json.loads(
            (EVIDENCE_DIR / "SPLIT_REGISTRY.json").read_text(encoding="utf-8"),
            object_pairs_hook=_unique_object_hook,
        )
        split_map = {s["split_id"]: s for s in splits["splits"]}
        self.assertEqual(split_map["stage19_blind64"]["lifecycle_status"], "RETIRED_UNTOUCHED")
        self.assertEqual(split_map["stage19_dir64"]["lifecycle_status"], "RETIRED_UNTOUCHED")
        self.assertEqual(split_map["stage19_eng8"]["role"], "REGRESSION_ONLY_STRESS_SET")
        self.assertEqual(split_map["stage20_atomic_val32"]["role"], "HISTORICAL_REGRESSION_ONLY")
        self.assertEqual(split_map["stage22_d0r_fit16"]["lifecycle_status"], "CLOSED_EVALUATED_PHASE1")
        self.assertEqual(split_map["stage22_atomic_confirm32"]["lifecycle_status"], "CLOSED_EVALUATED_PHASE1")
        self.assertEqual(split_map["stage22_blind64"]["lifecycle_status"], "SEALED_PENDING")
        for req_split in (
            "stage22_a_s1_val40",
            "stage22_d0r_fit16",
            "stage22_1bt_s1_g4_snr0",
            "stage22_bcont_early_probes",
            "stage22_dev_gate64",
            "stage22_b2_nondeg64",
            "stage22_cf64",
            "stage22_eng8_regression",
            "stage22_atomic_dev32",
            "stage22_atomic_confirm32",
            "stage22_blind64",
        ):
            self.assertIn(req_split, split_map)

        formal = json.loads(
            (EVIDENCE_DIR / "FORMAL_THEOREM_MAP.json").read_text(encoding="utf-8"),
            object_pairs_hook=_unique_object_hook,
        )
        raw_t = formal["totals"]
        uniq_t = formal["unique_totals"]
        self.assertEqual(raw_t["static_sorry_hits"], 0)
        self.assertEqual(raw_t["banned_token_hits"], 0)
        self.assertEqual(raw_t["lean_file_count"], 29)
        self.assertEqual(uniq_t["lean_file_count"], 28)
        self.assertEqual(raw_t["duplicate_file_count"], 1)
        self.assertEqual(raw_t["total_loc"], 29991)
        self.assertEqual(uniq_t["total_loc"], 29647)
        self.assertEqual(raw_t["non_empty_code_loc"], 25872)
        self.assertEqual(uniq_t["non_empty_code_loc"], 25590)
        self.assertEqual(raw_t["public_theorem_count"], 509)
        self.assertEqual(uniq_t["public_theorem_count"], 485)
        self.assertEqual(raw_t["public_lemma_count"], 10)
        self.assertEqual(raw_t["public_declarations_count"], 519)
        self.assertEqual(uniq_t["public_declarations_count"], 495)
        self.assertEqual(raw_t["private_theorem_count"], 8)
        self.assertEqual(raw_t["private_lemma_count"], 375)
        self.assertEqual(raw_t["private_declarations_count"], 383)
        self.assertEqual(raw_t["theorem_count"], 517)
        self.assertEqual(uniq_t["theorem_count"], 493)
        self.assertEqual(raw_t["lemma_count"], 385)
        self.assertEqual(raw_t["total_declarations"], 902)
        self.assertEqual(uniq_t["total_declarations"], 878)

        by_file = {f["file_path"]: f for f in formal["files"]}
        obs_op = by_file["research/observation_to_operator/formal/ObservationOperator.lean"]
        self.assertEqual(obs_op["ci_workflow"], ".github/workflows/stage10-lean-and-audit.yml")
        self.assertEqual(obs_op["verified_cloud_ci_run_id"], 50266044723)
        self.assertEqual(obs_op["ci_status"], "VERIFIED_IN_CLOUD_CI")

        s22_cfo = by_file["research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean"]
        self.assertEqual(s22_cfo["ci_workflow"], ".github/workflows/stage22-cfo-nondeg-lean.yml")
        self.assertEqual(s22_cfo["verified_cloud_ci_run_id"], 50314913121)
        self.assertEqual(s22_cfo["verified_cloud_ci_job_id"], 155202368183)
        self.assertEqual(s22_cfo["ci_status"], "VERIFIED_IN_CLOUD_CI")
        self.assertEqual(s22_cfo["public_theorem_count"], 5)
        self.assertEqual(s22_cfo["private_lemma_count"], 57)

        by_status = {s["ci_status"]: s for s in formal["by_ci_status"]}
        self.assertEqual(by_status["VERIFIED_IN_CLOUD_CI"]["file_count"], 11)
        self.assertEqual(by_status["VERIFIED_IN_CLOUD_CI"]["public_theorem_count"], 177)
        self.assertEqual(by_status["CI_RUN_RECORDED_NO_INREPO_CERT"]["file_count"], 12)
        self.assertEqual(by_status["CI_RUN_RECORDED_NO_INREPO_CERT"]["public_declarations_count"], 191)
        self.assertEqual(by_status["ARCHIVED_STANDALONE_LEAN_PACKAGE"]["file_count"], 6)
        self.assertEqual(by_status["ARCHIVED_STANDALONE_LEAN_PACKAGE"]["unique_file_count"], 5)

    def test_paper_skeleton_tables_in_sync_and_stage22_boundaries(self) -> None:
        paper_path = OMNIBUS_DIR / "EM_FLOATFORMER_MAIN_PAPER_SKELETON.md"
        text = paper_path.read_text(encoding="utf-8")
        self.assertIn(PAPER_BEGIN_MARKER, text)
        self.assertIn(PAPER_END_MARKER, text)
        extracted = text.split(PAPER_BEGIN_MARKER, 1)[1].split(PAPER_END_MARKER, 1)[0].strip()
        expected = render_historical_evidence_markdown_tables(self.records).strip()
        self.assertEqual(extracted, expected)

        self.assertIn(STAGE22_P1_BEGIN_MARKER, text)
        self.assertIn(STAGE22_P1_END_MARKER, text)
        p1_extracted = text.split(STAGE22_P1_BEGIN_MARKER, 1)[1].split(STAGE22_P1_END_MARKER, 1)[0].strip()
        p1_expected = render_stage22_phase1_markdown_table(self.records).strip()
        self.assertEqual(p1_extracted, p1_expected)

        abstract_m = re.search(r"## Abstract\s+(.*?)\n---", text, re.S)
        self.assertIsNotNone(abstract_m)
        abstract_text = abstract_m.group(1) if abstract_m else ""
        for cid in STAGE22_PENDING_CLAIM_IDS:
            self.assertIn(f"`{cid}`", text)
            self.assertIn(cid, abstract_text, f"Abstract missing PENDING ID {cid}")
        for cid in STAGE22_PHASE1_OBSERVED_CLAIM_IDS:
            self.assertIn(f"`{cid}`", p1_extracted)

        self.assertIn("S18_POSTHOC_TESTY_BCONT32L_DEV16", extracted)
        self.assertIn("Canonical / Displayed Value", extracted)
        self.assertIn("5.72 CU", extracted)
        self.assertIn("0.01502383", extracted)
        self.assertIn("1.502383 pp", extracted)
        self.assertIn("## References", text)

        omnibus_text = (OMNIBUS_DIR / "OMNIBUS_INDEX.md").read_text(encoding="utf-8")
        for req_ref in (
            "stage22_paper_a_theory",
            "stage22_paper_b_hardware",
            "stage22_review",
            "stage22_host_1a_compact",
            "Stage22_CFO_NonDeg.lean",
            "50314913121",
            "5.72 CU",
            "1.502383 pp",
            "22.12 CU",
            "STOP_ADDRESS",
            "SEALED_UNTOUCHED",
        ):
            self.assertIn(req_ref, omnibus_text)

        progress_text = PROGRESS_DOC.read_text(encoding="utf-8")
        self.assertNotIn("GO_TO_4B_DIAGNOSTIC_RECOMMENDED", progress_text)
        self.assertNotIn("五个 Lean 4 定理", progress_text)
        self.assertNotIn("4/6 问超", progress_text)
        self.assertNotIn("600 倍", progress_text)
        self.assertNotIn("核心闭环路径", progress_text)
        self.assertIsNone(re.search(r"确实产生了.*真实因果响应", progress_text))
        self.assertIn("UNRESOLVED_NUMERIC_TO_ANSWER_OR_NATIVE_USE", progress_text)
        self.assertIn("5/7 触达 1,536 token", progress_text)
        self.assertIn("50314913121", progress_text)
        self.assertIn("### 11.", progress_text)
        self.assertIn("STOP_ADDRESS", progress_text)
        self.assertIn("22.12 CU", progress_text)
        self.assertIn("Stage22_BLIND64", progress_text)

    def test_hygiene_lf_bom_links_and_sha256sums(self) -> None:
        scoped_files = sorted(
            [
                p
                for p in list(EVIDENCE_DIR.rglob("*")) + list(OMNIBUS_DIR.rglob("*"))
                if p.is_file()
            ]
            + [PROGRESS_DOC]
        )
        local_user = os.environ.get("USERNAME", "")

        for path in scoped_files:
            rel = path.relative_to(REPO_ROOT).as_posix()
            self.assertNotIn("__pycache__", path.parts, f"Bytecode artifact found: {rel}")
            self.assertNotEqual(path.suffix, ".pyc", f"Bytecode artifact found: {rel}")
            raw = path.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {rel}")
            self.assertNotIn(b"\r", raw, f"CR/CRLF found in {rel}")
            text = raw.decode("utf-8")
            norm = text.replace("\\", "/")

            for label, pat in HYGIENE_PATTERNS.items():
                self.assertIsNone(pat.search(norm), f"{label} found in {rel}")
            if len(local_user) >= 4 or (local_user and not local_user.isascii()):
                self.assertIsNone(
                    re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", text, re.I),
                    f"Machine username found in {rel}",
                )

            if path.suffix == ".json":
                _check_finite_strict(
                    json.loads(text, object_pairs_hook=_unique_object_hook), rel
                )
            elif path.suffix == ".jsonl":
                for idx, ln in enumerate(text.splitlines(), 1):
                    if ln.strip():
                        _check_finite_strict(
                            json.loads(ln, object_pairs_hook=_unique_object_hook),
                            f"{rel}:{idx}",
                        )
            elif path.suffix == ".md":
                for target in re.findall(r"\[[^\]\n]+\]\(([^()\s]+)\)", text):
                    if target.startswith(("https://", "http://", "#")):
                        continue
                    target_path = target.partition("#")[0]
                    if not target_path:
                        continue
                    linked = (path.parent / target_path).resolve()
                    self.assertTrue(linked.exists(), f"Broken relative link `{target}` in {rel}")

        for target_dir in (EVIDENCE_DIR, OMNIBUS_DIR):
            manifest_path = target_dir / "SHA256SUMS"
            self.assertTrue(manifest_path.is_file(), f"Missing SHA256SUMS in {target_dir}")
            raw_lines = [
                ln for ln in manifest_path.read_text(encoding="utf-8").splitlines() if ln.strip()
            ]
            rel_names: list[str] = []
            expected_map: dict[str, str] = {}
            for ln in raw_lines:
                digest, rel_name = ln.split("  ", 1)
                rel_names.append(rel_name)
                expected_map[rel_name] = digest
            self.assertEqual(rel_names, sorted(rel_names), f"SHA256SUMS not POSIX-sorted in {target_dir}")

            actual_rels = {
                p.relative_to(target_dir).as_posix()
                for p in target_dir.rglob("*")
                if p.is_file() and p.name != "SHA256SUMS"
            }
            self.assertEqual(actual_rels, set(expected_map.keys()))
            for rel_name, exp_sha in expected_map.items():
                got_sha = hashlib.sha256((target_dir / rel_name).read_bytes()).hexdigest()
                self.assertEqual(got_sha, exp_sha, f"SHA256SUMS mismatch for {target_dir.name}/{rel_name}")


if __name__ == "__main__":
    unittest.main()
