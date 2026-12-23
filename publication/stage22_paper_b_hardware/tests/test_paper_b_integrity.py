"""Integrity, statistical reproducibility, scientific honesty, and repository hygiene tests for Paper B."""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
import unittest
from pathlib import Path
from typing import Any

from publication.stage22_paper_b_hardware.verify_paper_b_stats import build_verified_paper_b_tables

PKG_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = PKG_DIR.parent.parent
TABLES_PATH = PKG_DIR / "verified_paper_b_tables.json"
MANUSCRIPT_MD = PKG_DIR / "PAPER_B_MANUSCRIPT.md"
MANUSCRIPT_TEX = PKG_DIR / "PAPER_B_MANUSCRIPT.tex"
README_MD = PKG_DIR / "README.md"
FIGURES_DIR = PKG_DIR / "figures"
SHA256SUMS_PATH = PKG_DIR / "SHA256SUMS"

EXPECTED_FIG_STEMS = (
    "fig1_level2_antishortcut_audit",
    "fig2_cttc_pluto_hardware_replay",
    "fig3_usrp_lv5_early_late_and_r27",
    "fig4_stage20c_synthetic_phase_diagram",
)

TEXT_SUFFIXES = {".py", ".md", ".tex", ".json", ".svg", ""}


def _assert_no_nonfinite_json(raw_text: str) -> Any:
    def _reject_constant(token: str) -> Any:
        raise ValueError(f"Non-finite JSON constant detected: {token}")

    return json.loads(raw_text, parse_constant=_reject_constant)


def _walk_finite(obj: Any) -> None:
    if isinstance(obj, dict):
        for v in obj.values():
            _walk_finite(v)
    elif isinstance(obj, list):
        for v in obj:
            _walk_finite(v)
    elif isinstance(obj, float):
        if not math.isfinite(obj):
            raise AssertionError(f"Non-finite float in JSON: {obj!r}")


class TestPaperBIntegrity(unittest.TestCase):
    def test_01_reverify_matches_archived_verified_tables(self) -> None:
        self.assertTrue(TABLES_PATH.is_file(), "verified_paper_b_tables.json missing")
        raw = TABLES_PATH.read_text(encoding="utf-8")
        archived = _assert_no_nonfinite_json(raw)
        _walk_finite(archived)
        recomputed = build_verified_paper_b_tables(repo_root=REPO_ROOT)
        self.assertEqual(
            json.dumps(recomputed, sort_keys=True, allow_nan=False),
            json.dumps(archived, sort_keys=True, allow_nan=False),
            "verify_paper_b_stats.py output diverged from verified_paper_b_tables.json",
        )

    def test_02_headline_numerical_invariants(self) -> None:
        data = json.loads(TABLES_PATH.read_text(encoding="utf-8"))
        contract = data["domain_separation_contract"]
        self.assertTrue(contract["domain1_is_real_hardware_offline_archive_only"])
        self.assertFalse(contract["domain1_fresh_shielded_ota_claimed"])
        self.assertFalse(contract["domain1_is_blind"])
        self.assertTrue(contract["domain2_is_synthetic_physical_operator_only"])
        self.assertFalse(contract["domain2_claims_superiority_over_singer_or_edge"])
        self.assertFalse(contract["conflates_domain1_and_domain2_as_hardware_pairformer_or_llm"])
        self.assertTrue(contract["zero_fabricated_joules"])

        d1 = data["domain1_real_hardware_offline_archive"]
        m = d1["manifest_and_statistical_units"]
        self.assertEqual(m["manifest_file_count_verified"], 30)
        self.assertEqual(m["manifest_total_bytes_exact"], 4_019_724_575)
        self.assertEqual(m["complex_entry_counts"]["combined_total_complex_entries"], 449_680_104)
        self.assertEqual(m["effective_statistical_units"]["cttc_capture_clusters"], 9)
        self.assertEqual(m["effective_statistical_units"]["cttc_test_pairs"], 2124)
        self.assertEqual(m["effective_statistical_units"]["pluto_test_batches_20col"], 102)
        self.assertEqual(m["effective_statistical_units"]["pluto_test_columns"], 2040)

        # CTTC headline numbers
        cttc = d1["cttc_x310_loco_and_reproduction"]["o_corrected_9fold_loco"]
        self.assertAlmostEqual(cttc["pooled_scores"]["r"]["overall_auroc_ser_ge_0p05"], 0.9991708551221706, places=12)
        self.assertAlmostEqual(cttc["pooled_scores"]["r"]["overall_auroc_fer"], 0.9871883555044874, places=12)
        self.assertAlmostEqual(cttc["ece_ratio_dd_evm_over_r"], 5.79589588, places=5)
        self.assertAlmostEqual(cttc["f708_snr10_within_capture_beat_spur"]["fer_auroc_gain_pp"], 33.4244435767, places=5)
        self.assertTrue(cttc["cross_capture_calibration_saturation_audit"]["all_matched_k_arms_identical"])

        # Pluto matched-k & significance audit
        pmk = d1["pluto_850_natural_stress_and_matched_k"]["matched_k_significance_audit"]
        self.assertEqual(pmk["total_billed_reads_k"], 474)
        self.assertAlmostEqual(pmk["ser_point_contrasts_pp"]["random_wor_minus_wilson_pp"], 1.5023834827, places=5)
        self.assertLess(pmk["aggregate_102batch_wor_significance"]["cantelli_distribution_free_one_sided_p_upper_bound"], 0.006)
        self.assertEqual(pmk["archived_10batch_boundary_cluster_tests"]["vs_random_wor_1024"]["wilson_wins_count"], 10)
        self.assertTrue(pmk["honest_ser_vs_fer_triage_finding"]["wilson_beats_wor_on_ser"])
        self.assertFalse(pmk["honest_ser_vs_fer_triage_finding"]["wilson_beats_wor_on_fer"])

        # Two-level anti-shortcut audit
        anti_rows = d1["two_level_anti_shortcut_audit"]["table"]
        self.assertEqual(len(anti_rows), 4)
        for row in anti_rows:
            self.assertTrue(row["level1_pass"])
            self.assertEqual(row["level1_zero_phase_dd_auroc"], 0.5)
            self.assertEqual(row["level1_zero_phase_b4_auroc"], 0.5)
            self.assertFalse(row["level2_literal_pass"])
            if row["corpus"] == "CTTC_X310":
                self.assertTrue(row["level2_phase_pure_pass"])
                self.assertEqual(row["level2_phase_pure_zero_phase_dd_auroc"], 0.5)
                self.assertEqual(row["level2_phase_pure_zero_phase_coverage"], 1.0)

        # USRP LV5
        lv5 = d1["usrp_lv5_verification"]["real_usrp_x310_verification"]
        self.assertEqual(lv5["r26_paired_error_frechet_9captures"]["captures_satisfying_frechet_bounds"], 9)
        self.assertAlmostEqual(lv5["r27_matched_2w_vs_3w"]["two_witness_chi2_p"], 0.555661247, places=6)
        self.assertAlmostEqual(lv5["r27_matched_2w_vs_3w"]["three_witness_chi2_p"], 0.011517007, places=6)
        self.assertTrue(d1["usrp_lv5_verification"]["r27_exact_theory"]["common_fault_rejected_despite_100pct_agreement"])

        # Verify R2-m01 caveat clarification in o_reproduction_m2
        orep_caveats = d1["cttc_x310_loco_and_reproduction"]["o_reproduction_m2"]["caveats"]
        self.assertTrue(
            any(
                "(M2 original reported k=297; Stage 21-O O-reproduction triggers k=294 vs nominal random k=292)" in c
                for c in orep_caveats
            ),
            "Missing M2 k=297 vs Stage 21-O k=294 clarifying parenthetical in caveats",
        )

        # Domain 2 synthetic grid
        d2 = data["domain2_synthetic_stage20c_operator"]["aggregate_verification"]
        self.assertEqual(d2["total_roots_evaluated"], 3456)
        self.assertEqual(d2["gpu_cu_consumed"], 0.0)
        self.assertEqual(d2["ceiling_ties_vs_singer"], 54)
        self.assertEqual(d2["ceiling_ties_vs_edge"], 54)
        self.assertEqual(d2["controls_zero_checks_passed"], 1080)
        self.assertAlmostEqual(d2["exact_mcnemar_64_vs_0_p"], 2.0 ** (-63), places=25)

    def test_03_figures_exist_valid_and_referenced(self) -> None:
        md_text = MANUSCRIPT_MD.read_text(encoding="utf-8")
        tex_text = MANUSCRIPT_TEX.read_text(encoding="utf-8")
        readme_text = README_MD.read_text(encoding="utf-8")
        for stem in EXPECTED_FIG_STEMS:
            png_p = FIGURES_DIR / f"{stem}.png"
            svg_p = FIGURES_DIR / f"{stem}.svg"
            self.assertTrue(png_p.is_file(), f"Missing PNG figure: {png_p.name}")
            self.assertTrue(svg_p.is_file(), f"Missing SVG figure: {svg_p.name}")
            png_bytes = png_p.read_bytes()
            svg_text = svg_p.read_text(encoding="utf-8")
            self.assertTrue(png_bytes.startswith(b"\x89PNG\r\n\x1a\n"), f"Invalid PNG magic: {png_p.name}")
            self.assertIn("<svg", svg_text)
            self.assertIn("</svg>", svg_text)
            self.assertGreater(len(png_bytes), 20_000)
            self.assertLess(len(png_bytes), 1_000_000, f"PNG exceeds 1 MB: {png_p.name}")
            self.assertLess(len(svg_text.encode("utf-8")), 1_000_000, f"SVG exceeds 1 MB: {svg_p.name}")
            rel_png = f"figures/{stem}.png"
            self.assertIn(rel_png, md_text, f"{rel_png} not referenced in PAPER_B_MANUSCRIPT.md")
            self.assertIn(rel_png, tex_text, f"{rel_png} not referenced in PAPER_B_MANUSCRIPT.tex")
            self.assertIn(rel_png, readme_text, f"{rel_png} not referenced in README.md")

        # Strict Fig 1 -> Fig 2 -> Fig 3 -> Fig 4 appearance order in BOTH .md and .tex
        md_figs = re.findall(r"!\[[^\]]*\]\((figures/fig(\d+)_[^)]+\.png)\)", md_text)
        tex_figs = re.findall(r"\x5cincludegraphics(?:\[[^\]]*\])?\{(figures/fig(\d+)_[^}]+\.png)\}", tex_text)
        self.assertEqual([int(n) for _, n in md_figs], [1, 2, 3, 4], "Inverted figure order in PAPER_B_MANUSCRIPT.md")
        self.assertEqual([int(n) for _, n in tex_figs], [1, 2, 3, 4], "Inverted figure order in PAPER_B_MANUSCRIPT.tex")

    def test_04_markdown_relative_links_resolve(self) -> None:
        link_re = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")
        for doc in (MANUSCRIPT_MD, README_MD):
            text = doc.read_text(encoding="utf-8")
            for target in link_re.findall(text):
                if target.startswith(("http://", "https://", "mailto:", "#")):
                    continue
                target_path = (doc.parent / target.split("#")[0]).resolve()
                self.assertTrue(target_path.exists(), f"Broken relative link {target!r} in {doc.name}")

    def test_05_scientific_honesty_and_domain_separation_guardrails(self) -> None:
        fig_gen_src = (PKG_DIR / "generate_paper_b_figures.py").read_text(encoding="utf-8")
        # Enforce valid Cantelli ceiling (reject downward-rounded <= 0.0057 or = 0.005738 / <= 0.005738)
        invalid_cantelli_re = re.compile(r"(?:<=|\\le)\s*0\.0057(?![4-9]|39|3845)|\b0\.005738(?!45)")
        self.assertIsNone(
            invalid_cantelli_re.search(fig_gen_src),
            "Downward-rounded Cantelli bound detected in generate_paper_b_figures.py",
        )
        self.assertIn("Cantelli p<=0.00574", fig_gen_src)

        for doc_path in (MANUSCRIPT_MD, MANUSCRIPT_TEX):
            txt = doc_path.read_text(encoding="utf-8")
            # Required provenance & honesty markers
            self.assertIn("HISTORICAL_OFFLINE_ARCHIVE", txt.replace("\\_", "_"))
            self.assertIn("BLOCKED_NOT_AUTHORIZED_FOR_FRESH_OTA_CLAIMS", txt.replace("\\_", "_"))
            self.assertIn("ZERO_FABRICATED_JOULES", txt.replace("\\_", "_"))
            self.assertIn("ceiling_tie", txt.replace("\\_", "_"))
            self.assertIn("449,680,104", txt.replace("{,}", ","))
            self.assertIn("4,019,724,575", txt.replace("{,}", ","))
            self.assertIn("MODEL_UNKNOWN", txt.replace("\\_", "_"))
            self.assertIn("SealedMemoryChannel", txt)
            # Valid Cantelli ceiling (<= 0.00574 / <= 0.005739) and zero downward rounding
            self.assertIsNone(
                invalid_cantelli_re.search(txt),
                f"Downward-rounded Cantelli bound detected in {doc_path.name}",
            )
            self.assertTrue(
                ("0.00574" in txt) and ("0.005739" in txt),
                f"Missing valid Cantelli ceiling (0.005739 / 0.00574) in {doc_path.name}",
            )
            # Honest Pluto Stress Brier disclosure & non-maximum bolding guard
            self.assertIn("0.069093", txt, f"Missing Pluto Stress dd_evm Brier in {doc_path.name}")
            self.assertIn("0.087135", txt, f"Missing Pluto Stress r Brier in {doc_path.name}")
            self.assertNotIn(r"\textbf{0.973132}", txt, f"Non-maximum 0.973132 bolded in {doc_path.name}")
            self.assertNotIn("**`0.973132`**", txt, f"Non-maximum 0.973132 bolded in {doc_path.name}")
            # Forbidden overclaims
            lower = txt.lower()
            self.assertNotIn("79.6% energy", lower)
            self.assertNotIn("outperforms singer", lower)
            self.assertNotIn("superior to singer", lower)
            self.assertNotIn("beats singer", lower)
            self.assertNotIn("beats edge", lower)
            self.assertNotIn("hardware em-pairformer validated", lower)
            self.assertNotIn("fresh shielded ota pass", lower)

    def test_05b_latex_citations_labels_tables_and_md_parity(self) -> None:
        tex_text = MANUSCRIPT_TEX.read_text(encoding="utf-8")
        md_text = MANUSCRIPT_MD.read_text(encoding="utf-8")

        # 1. 0 uncited \bibitem entries & 0 undefined citations in .tex
        bibitems = re.findall(r"\x5cbibitem\{([^}]+)\}", tex_text)
        self.assertGreaterEqual(len(bibitems), 10, "Expected at least 10 bibliography entries (including peer-reviewed refs)")
        cite_groups = re.findall(r"\x5ccite(?:\[[^\]]*\])?\{([^}]+)\}", tex_text)
        cited_keys = {k.strip() for grp in cite_groups for k in grp.split(",") if k.strip()}
        uncited = [b for b in bibitems if b not in cited_keys]
        undefined_cites = sorted(cited_keys - set(bibitems))
        self.assertEqual(uncited, [], f"Uncited \\bibitem entries in PAPER_B_MANUSCRIPT.tex: {uncited}")
        self.assertEqual(undefined_cites, [], f"Undefined \\cite keys in PAPER_B_MANUSCRIPT.tex: {undefined_cites}")

        # 2. Matching inline citations [1]..[N] in PAPER_B_MANUSCRIPT.md
        md_refs_section = md_text.split("## References", 1)[1]
        md_ref_nums = [int(n) for n in re.findall(r"^(\d+)\.\s+", md_refs_section, re.M)]
        self.assertEqual(md_ref_nums, list(range(1, len(bibitems) + 1)), "MD reference list mismatch vs .tex bibitems")
        md_body = md_text.split("## References", 1)[0]
        md_cited_nums: set[int] = set()
        for grp in re.findall(r"\[(\d+(?:\s*,\s*\d+)*)\]", md_body):
            for num_s in grp.split(","):
                md_cited_nums.add(int(num_s.strip()))
        missing_md_cites = sorted(set(md_ref_nums) - md_cited_nums)
        self.assertEqual(missing_md_cites, [], f"Uncited references in PAPER_B_MANUSCRIPT.md: {missing_md_cites}")

        # 3. 0 orphaned \label anchors & 0 undefined \ref/\eqref calls in .tex
        labels = re.findall(r"\x5clabel\{([^}]+)\}", tex_text)
        self.assertGreaterEqual(len(labels), 9)
        refs = set(re.findall(r"\x5c(?:eq|page|auto|c)?ref\{([^}]+)\}", tex_text))
        orphaned_labels = [lb for lb in labels if lb not in refs]
        undefined_refs = sorted(refs - set(labels))
        self.assertEqual(orphaned_labels, [], f"Orphaned \\label entries in PAPER_B_MANUSCRIPT.tex: {orphaned_labels}")
        self.assertEqual(undefined_refs, [], f"Undefined \\ref entries in PAPER_B_MANUSCRIPT.tex: {undefined_refs}")

        # 4. All 5 tables present in BOTH .md and .tex, zero \resizebox, b4_r_phi present, Fig 4 (A)/(B)/(C)
        md_table_count = len(re.findall(r"^\| :---|^\|---", md_text, re.M))
        tex_table_count = len(re.findall(r"\x5cbegin\{table\}", tex_text))
        self.assertEqual(md_table_count, 5, f"Expected 5 Markdown tables, found {md_table_count}")
        self.assertEqual(tex_table_count, 5, f"Expected 5 LaTeX tables, found {tex_table_count}")
        self.assertNotIn(r"\resizebox{", tex_text, "Replace \\resizebox table wrappers with uniform typography")
        self.assertIn("b4\\_r\\_phi", tex_text, "Missing restored b4_r_phi row in PAPER_B_MANUSCRIPT.tex")
        self.assertIn("`b4_r_phi`", md_text, "Missing b4_r_phi row in PAPER_B_MANUSCRIPT.md")
        self.assertIn(r"\textbf{0.973135}", tex_text, "Expected r_mag 0.973135 bolded in PAPER_B_MANUSCRIPT.tex")
        self.assertIn("**`0.973135`**", md_text, "Expected r_mag 0.973135 bolded in PAPER_B_MANUSCRIPT.md")
        self.assertNotIn("(Top)", tex_text, "Figure 4 caption must use (A)/(B)/(C), not (Top)")
        self.assertIn("(A)", tex_text)

        # 5. Balanced LaTeX environments
        env_stack: list[str] = []
        for m in re.finditer(r"\x5c(begin|end)\{([A-Za-z0-9_*]+)\}", tex_text):
            kind, name = m.group(1), m.group(2)
            if kind == "begin":
                env_stack.append(name)
            else:
                self.assertTrue(env_stack, f"Unmatched \\end{{{name}}}")
                top = env_stack.pop()
                self.assertEqual(top, name, f"Mismatched environment: \\begin{{{top}}} closed by \\end{{{name}}}")
        self.assertEqual(env_stack, [], f"Unclosed LaTeX environments: {env_stack}")

    def test_06_repository_hygiene_lf_utf8_no_bom_no_host_paths_no_pyc(self) -> None:
        drive_re = re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:[/\\]")
        email_re = re.compile(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
        unix_home_re = re.compile(r"(?i)(^|[^A-Za-z0-9_])/(users|home)/")

        env_users = {
            v.strip()
            for k in ("USERNAME", "USER")
            for v in (os.environ.get(k, ""),)
            if v.strip() and len(v.strip()) >= 2
        }

        all_files = sorted(p for p in PKG_DIR.rglob("*") if p.is_file())
        self.assertGreater(len(all_files), 10)
        for p in all_files:
            self.assertNotEqual(p.suffix.lower(), ".pyc", f"Bytecode file found: {p}")
            self.assertNotIn("__pycache__", p.parts, f"__pycache__ directory found: {p}")
            if p.suffix.lower() in TEXT_SUFFIXES:
                raw = p.read_bytes()
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM found in {p.name}")
                self.assertNotIn(b"\r", raw, f"CR/CRLF line ending found in {p.name}")
                text = raw.decode("utf-8")
                self.assertIsNone(drive_re.search(text), f"Windows drive path leaked in {p.name}")
                self.assertIsNone(unix_home_re.search(text), f"Unix home/users path leaked in {p.name}")
                self.assertIsNone(email_re.search(text), f"Email leaked in {p.name}")
                for uname in env_users:
                    self.assertNotIn(uname, text, f"Host username leaked in {p.name}")

    def test_07_sha256sums_complete_and_exact(self) -> None:
        self.assertTrue(SHA256SUMS_PATH.is_file(), "SHA256SUMS missing")
        lines = [ln.strip() for ln in SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines() if ln.strip()]
        recorded: dict[str, str] = {}
        for ln in lines:
            parts = ln.split("  ", 1)
            self.assertEqual(len(parts), 2, f"Malformed SHA256SUMS line: {ln!r}")
            digest, rel = parts
            self.assertRegex(digest, r"^[0-9a-f]{64}$")
            recorded[rel] = digest

        actual_files = sorted(
            p.relative_to(PKG_DIR).as_posix()
            for p in PKG_DIR.rglob("*")
            if p.is_file() and p != SHA256SUMS_PATH and "__pycache__" not in p.parts and p.suffix != ".pyc"
        )
        self.assertEqual(sorted(recorded.keys()), actual_files, "SHA256SUMS file list mismatch")
        for rel, expected_hex in recorded.items():
            actual_hex = hashlib.sha256((PKG_DIR / rel).read_bytes()).hexdigest()
            self.assertEqual(actual_hex, expected_hex, f"SHA-256 mismatch on {rel}")


if __name__ == "__main__":
    unittest.main()
