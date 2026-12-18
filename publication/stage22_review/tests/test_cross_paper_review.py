"""Verification suite for Stage 22 Fleet-R Wave-4 post-remediation cross-paper recertification.

Run from the repository root with bytecode generation disabled:
    python -B -m unittest -v publication.stage22_review.tests.test_cross_paper_review
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import re
import unittest
from pathlib import Path
from typing import Any

from publication.stage22_review import (
    STAGE22_PENDING_CLAIM_IDS,
    STAGE22_PHASE1_OBSERVED_CLAIM_IDS,
)
from publication.stage22_review import check_cross_paper_consistency as engine

PKG_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = PKG_DIR.parent.parent
AUDIT_JSON_PATH = PKG_DIR / "cross_paper_audit.json"
REPORT_MD_PATH = PKG_DIR / "REFEREE_AUDIT_REPORT.md"
README_MD_PATH = PKG_DIR / "README.md"
SHA256SUMS_PATH = PKG_DIR / "SHA256SUMS"


def _reject_nonfinite(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant detected: {token}")


def _unique_object_hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out = dict(pairs)
    if len(out) != len(pairs):
        raise AssertionError("Duplicate JSON key detected")
    return out


def _walk_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _walk_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _walk_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise AssertionError(f"Non-finite float at {ctx}: {obj!r}")


def _iter_pkg_files() -> list[Path]:
    return sorted(p for p in PKG_DIR.rglob("*") if p.is_file())


class TestCrossPaperReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.audit_text = AUDIT_JSON_PATH.read_text(encoding="utf-8")
        cls.audit = json.loads(
            cls.audit_text,
            parse_constant=_reject_nonfinite,
            object_pairs_hook=_unique_object_hook,
        )
        cls.report_text = REPORT_MD_PATH.read_text(encoding="utf-8")

    def test_01_static_engine_has_zero_subprocess_or_lean_calls(self) -> None:
        src = (PKG_DIR / "check_cross_paper_consistency.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        forbidden = {"subprocess", "pty", "shlex"}
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn(alias.name.split(".")[0], forbidden)
            elif isinstance(node, ast.ImportFrom) and node.module:
                self.assertNotIn(node.module.split(".")[0], forbidden)
            elif isinstance(node, ast.Attribute) and node.attr in {"system", "popen"}:
                self.fail(f"Forbidden shell attribute .{node.attr}")

    def test_02_deterministic_regeneration_and_check_mode(self) -> None:
        _walk_finite(self.audit)
        recomputed = engine.run_cross_paper_audit(REPO_ROOT)
        rendered = engine.dump_canonical_json(recomputed).encode("utf-8")
        self.assertEqual(
            AUDIT_JSON_PATH.read_bytes(),
            rendered,
            "cross_paper_audit.json drifted from fresh deterministic recomputation",
        )
        rc = engine.main(["--repo-root", str(REPO_ROOT), "--out", str(AUDIT_JSON_PATH), "--check"])
        self.assertEqual(rc, 0)

    def test_03_unified_lean_2x2_and_zero_ci_discrepancies(self) -> None:
        lean = self.audit["checks"]["lean_metrics_and_ci"]
        scan = lean["independent_static_scan"]
        self.assertEqual(scan["raw_lean_files"], 29)
        self.assertEqual(scan["unique_lean_files"], 28)
        self.assertEqual(scan["total_loc_raw"], 29991)
        self.assertEqual(scan["unique_loc"], 29647)
        self.assertEqual(scan["non_empty_code_loc_stripped_raw"], 25872)
        self.assertEqual(scan["non_empty_code_loc_stripped_unique"], 25590)
        self.assertEqual(scan["banned_token_hits"], [])
        self.assertEqual(scan["raw_total_declarations"], 902)
        self.assertEqual(scan["unique_total_declarations"], 878)

        c = scan["exact_2x2_contingency"]
        self.assertEqual(c["public_theorem"], 509)
        self.assertEqual(c["public_lemma"], 10)
        self.assertEqual(c["private_theorem"], 8)
        self.assertEqual(c["private_lemma"], 375)
        self.assertEqual(c["protected_theorem"], 0)
        self.assertEqual(c["protected_lemma"], 0)

        self.assertEqual(scan["visibility_axis"]["public_total_raw"], 519)
        self.assertEqual(scan["visibility_axis"]["public_total_unique"], 495)
        self.assertEqual(scan["visibility_axis"]["private_total_raw"], 383)
        self.assertEqual(len(scan["eight_private_theorems"]), 8)
        self.assertEqual(len(scan["ten_public_lemmas"]), 10)

        self.assertTrue(lean["all_totals_in_exact_parity"])
        self.assertTrue(lean["unified_totals_parity"]["verified_ci_files_match"])
        self.assertTrue(lean["unified_totals_parity"]["verified_ci_theorems_match"])
        self.assertTrue(lean["unified_totals_parity"]["stage22_cfo_nondeg_run_50314913121_match"])

        ci = lean["ci_provenance_discrepancies"]
        self.assertEqual(ci["count"], 0)
        self.assertEqual(ci["items"], [])
        self.assertFalse(ci["observation_operator_misattributed_by_fleet_e"])
        self.assertFalse(ci["stage19_20_status_contradiction"])

        self.assertFalse(lean["paper_a_sec33_four_theorems_bug"]["paper_a_md_hit"])
        self.assertFalse(lean["paper_a_sec33_four_theorems_bug"]["paper_a_tex_hit"])
        self.assertFalse(lean["progress_stage12_five_theorems_bug"]["hit"])
        self.assertFalse(lean["r2_m05_precision"]["zenodo_overlap_stage9a_33_bug"])
        self.assertFalse(lean["r2_m05_precision"]["claim_ledger_unreduced_3338_900_bug"])

    def test_04_stage9a_bytes_headline_numbers_and_zero_defects(self) -> None:
        sb = self.audit["checks"]["stage9a_bytes"]
        self.assertEqual(sb["inputs_json_file_count"], 30)
        self.assertEqual(sb["inputs_json_exact_bytes"], 4019724575)
        self.assertEqual(sb["delta_rounded_minus_exact"], 225)
        self.assertTrue(sb["canonical_jsons_agree"])
        self.assertEqual(sb["active_doc_unreconciled_4019724800"], [])
        self.assertEqual(sb["r2_m08_reconciliation"]["status"], "RECONCILED_IMMUTABLE_ARCHIVE")
        self.assertTrue(sb["r2_m08_reconciliation"]["reconciled_in_paper_b_md"])
        self.assertTrue(sb["r2_m08_reconciliation"]["reconciled_in_paper_b_tex"])
        self.assertTrue(sb["r2_m08_reconciliation"]["reconciled_in_claim_ledger"])

        hn = self.audit["checks"]["headline_numbers"]
        pa = hn["presence_and_agreement"]
        self.assertTrue(pa["cttc_auroc_0p999171"]["json_exact_match"])
        self.assertAlmostEqual(pa["cttc_auroc_0p999171"]["evidence_jsonl"], 0.9991708551221706, places=12)
        self.assertTrue(pa["pluto_matched_k_ser"]["json_exact_match"])
        self.assertAlmostEqual(pa["pluto_matched_k_ser"]["wilson_evidence_jsonl"], 0.16681372549019607, places=12)
        self.assertAlmostEqual(pa["pluto_matched_k_ser"]["random_wor_evidence_jsonl"], 0.18183756031709558, places=12)
        self.assertTrue(pa["stage19b_svd_over_rnd"]["json_exact_match"])
        self.assertAlmostEqual(pa["stage19b_svd_over_rnd"]["exact_ratio"], 10.637717781619896, places=9)
        self.assertEqual(pa["stage20_colab_cu"]["net_cu_evidence_jsonl"], 5.68)
        self.assertEqual(pa["stage20_colab_cu"]["total_cu_with_retry"], 5.72)
        self.assertTrue(pa["stage20_colab_cu"]["omnibus_index_mentions_5p72"])
        self.assertTrue(pa["stage20_colab_cu"]["main_paper_skeleton_mentions_5p72"])
        self.assertTrue(pa["stage20b_9_of_32_and_pgf_p"]["json_exact_match"])
        self.assertAlmostEqual(pa["stage20b_9_of_32_and_pgf_p"]["evidence_jsonl_p"], 0.00663716271062806, places=12)

        defects = hn["subtle_numerical_defects"]
        self.assertEqual(defects["claim_ledger_s17a_sign_test_10dp_typo"]["claim_ledger_lines"], [])
        self.assertEqual(defects["paper_b_cantelli_downward_rounding"]["invalid_downward_rounded_hits"], [])
        self.assertEqual(defects["paper_b_tex_bolds_non_maximum_pluto_auroc"]["paper_b_tex_lines"], [])
        self.assertTrue(defects["paper_b_selective_pluto_brier_omission"]["mentioned_in_paper_b_md"])
        self.assertTrue(defects["paper_b_selective_pluto_brier_omission"]["mentioned_in_paper_b_tex"])
        self.assertFalse(defects["paper_b_orep_caveat_k297_vs_k294_conflict"]["detected"])
        self.assertTrue(defects["paper_b_orep_caveat_k297_vs_k294_conflict"]["clarified_m2_297_vs_orep_294"])

    def test_05_stage22_phase1_live_l4_and_round2_pending_verified(self) -> None:
        p1 = self.audit["checks"]["stage22_phase1_live_l4"]
        self.assertTrue(p1["all_verified"])
        self.assertEqual(p1["violations"], [])
        self.assertEqual(p1["archived_file_sha256_checks_passed"], 23)
        self.assertEqual(p1["observed_claim_count"], len(STAGE22_PHASE1_OBSERVED_CLAIM_IDS))
        self.assertTrue(p1["hard_controls_and_gpu_stop_verified"])
        for track_dir, bstat in p1["blind64_status_all_tracks"].items():
            self.assertEqual(bstat, "SEALED_UNTOUCHED", f"blind64 touched in {track_dir}")
        for cid in STAGE22_PHASE1_OBSERVED_CLAIM_IDS:
            self.assertTrue(p1["per_claim_verification"][cid]["verified"], f"Phase-1 claim failed: {cid}")

        oc = self.audit["checks"]["overclaims_and_pending"]
        self.assertTrue(oc["hard_overclaims_clean"])
        self.assertEqual(oc["pending_ledger_violations"], [])
        self.assertEqual(oc["pending_doc_violations"], [])
        self.assertEqual(oc["hard_overclaim_hits"], [])
        self.assertEqual(oc["main_paper_abstract_missing_pending_ids"], [])
        self.assertEqual(oc["downgrade_compliance_violations"], [])
        self.assertEqual(self.audit["baseline_host_lock"]["pending_record_count"], len(STAGE22_PENDING_CLAIM_IDS))

        lx = self.audit["checks"]["latex_and_formatting"]
        self.assertEqual(lx["broken_markdown_links"], [])

        pa_tex = lx["latex_manuscripts"]["paper_a_tex"]
        self.assertTrue(pa_tex["environments_balanced"])
        self.assertEqual(pa_tex["uncited_bibitems"], [])
        self.assertEqual(pa_tex["unreferenced_labels"], [])
        self.assertEqual(pa_tex["undefined_citations"], [])
        self.assertEqual(pa_tex["undefined_refs"], [])

        pb_tex = lx["latex_manuscripts"]["paper_b_tex"]
        self.assertTrue(pb_tex["environments_balanced"])
        self.assertTrue(pb_tex["all_figures_exist"])
        self.assertEqual(pb_tex["uncited_bibitems"], [])
        self.assertEqual(pb_tex["unreferenced_labels"], [])
        self.assertFalse(pb_tex["figure_numbering_inverted"])
        self.assertEqual(pb_tex["figure_stem_numbers_in_appearance_order"], [1, 2, 3, 4])
        self.assertTrue(pb_tex["table_count_parity"])
        self.assertEqual(pb_tex["md_table_count"], 5)
        self.assertEqual(pb_tex["tex_table_count"], 5)
        self.assertEqual(pb_tex["resizebox_table_count"], 0)
        self.assertEqual(pb_tex["caption_panel_anomalies"], [])
        self.assertFalse(lx["paper_b_md_vs_tex_parity"]["b4_r_phi_dropped_in_tex"])

    def test_06_camera_ready_pass_and_wave2_resolution_table(self) -> None:
        self.assertEqual(self.audit["summary"]["verdict"], "CAMERA_READY_PASS")
        self.assertEqual(self.audit["summary"]["severity_counts"], {"CRITICAL": 0, "MAJOR": 0, "MINOR": 0})
        self.assertEqual(self.audit["summary"]["total_findings"], 0)
        self.assertEqual(self.audit["findings"], [])
        self.assertEqual(self.audit["summary"]["wave2_findings_closed"], 17)
        self.assertEqual(self.audit["summary"]["wave2_findings_total"], 17)

        res_table = self.audit["wave2_referee_resolution_table"]
        self.assertEqual(len(res_table), 17)
        for item in res_table:
            self.assertTrue(item["verified"], f"Wave-2 finding not verified closed: {item['finding_id']}")
            self.assertIn(item["finding_id"], self.report_text, f"Finding {item['finding_id']} missing from report")
            if item["finding_id"] == "R2-M08":
                self.assertEqual(item["status"], "RECONCILED_IMMUTABLE_ARCHIVE")
            else:
                self.assertEqual(item["status"], "RESOLVED")

        link_re = re.compile(r"\[[^\]\n]+\]\(([^()\s]+)\)")
        for md_path in (REPORT_MD_PATH, README_MD_PATH):
            text = md_path.read_text(encoding="utf-8")
            for target in link_re.findall(text):
                if target.startswith(("https://", "http://", "#")):
                    continue
                target_path = target.partition("#")[0]
                if not target_path:
                    continue
                linked = (md_path.parent / target_path).resolve()
                self.assertTrue(
                    linked.exists(),
                    f"Broken relative Markdown link `{target}` in {md_path.name}",
                )

    def test_07_repository_hygiene_and_sha256sums(self) -> None:
        hygiene_patterns: dict[str, re.Pattern[str]] = {
            "drive path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:/"),
            "private directory": re.compile(
                r"(?i)/(?:" + "u" + "sers|" + "h" + "ome|" + "private/" + "var|" + "mnt/" + "data|" + "windows/" + "temp)/"
            ),
            "network share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
            "email": re.compile(r"[\w.%+-]+(?<!\.T)@[\w.-]+\.[A-Za-z]{2,}"),
            "credential": re.compile(r"(?:gh[pousr]_|github_pat_|sk-proj-)[A-Za-z0-9_]{16,}"),
            "chat archive": re.compile(r"<(?:" + "USER_" + "REQUEST|" + "conversation_" + "history)>"),
        }
        local_user = os.environ.get("USERNAME", "")

        for p in PKG_DIR.rglob("*"):
            self.assertNotEqual(p.name, "__pycache__", f"Unexpected __pycache__: {p}")
            self.assertNotIn(p.suffix.lower(), {".pyc", ".pyo"}, f"Unexpected bytecode: {p}")

        for path in _iter_pkg_files():
            rel = path.relative_to(PKG_DIR).as_posix()
            raw = path.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM detected in {rel}")
            self.assertNotIn(b"\r", raw, f"CR/CRLF line ending detected in {rel}")
            text = raw.decode("utf-8")
            norm = text.replace("\\", "/")

            for label, pat in hygiene_patterns.items():
                self.assertIsNone(pat.search(norm), f"{label} found in {rel}")
            if len(local_user) >= 4 or (local_user and not local_user.isascii()):
                self.assertIsNone(
                    re.search(r"(?<!\w)" + re.escape(local_user) + r"(?!\w)", text, re.I),
                    f"Machine username found in {rel}",
                )
            if path.suffix == ".json":
                _walk_finite(
                    json.loads(text, parse_constant=_reject_nonfinite, object_pairs_hook=_unique_object_hook),
                    rel,
                )

        self.assertTrue(SHA256SUMS_PATH.is_file(), "Missing publication/stage22_review/SHA256SUMS")
        lines = [ln for ln in SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines() if ln.strip()]
        recorded: dict[str, str] = {}
        ordered_paths: list[str] = []
        line_re = re.compile(r"^([0-9a-f]{64})  (.+)$")
        for ln in lines:
            m = line_re.match(ln)
            self.assertIsNotNone(m, f"Malformed SHA256SUMS line: {ln!r}")
            assert m is not None
            digest, rel_name = m.group(1), m.group(2)
            self.assertNotIn(rel_name, recorded)
            recorded[rel_name] = digest
            ordered_paths.append(rel_name)

        self.assertEqual(ordered_paths, sorted(ordered_paths))
        actual_files = {
            p.relative_to(PKG_DIR).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in _iter_pkg_files()
            if p != SHA256SUMS_PATH
        }
        self.assertEqual(set(recorded.keys()), set(actual_files.keys()))
        for rel_name, exp_sha in recorded.items():
            self.assertEqual(actual_files[rel_name], exp_sha, f"SHA-256 mismatch for {rel_name}")


if __name__ == "__main__":
    unittest.main()
