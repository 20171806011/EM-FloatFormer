"""Integrity, provenance, and hygiene test suite for Stage 22 Paper A.

Run from the repository root with bytecode generation disabled:
    python -B -m unittest -v publication.stage22_paper_a_theory.tests.test_paper_a_integrity
"""

from __future__ import annotations

import ast
import hashlib
import json
import pathlib
import re
import tempfile
import unittest

from publication.stage22_paper_a_theory import (
    ALLOWED_AXIOMS,
    EXPECTED_LEAN_VERSION,
    EXPECTED_MATHLIB4_REV,
    build_theorem_map,
)


PKG_DIR = pathlib.Path(__file__).resolve().parent.parent
REPO_ROOT = PKG_DIR.parent.parent
MAP_JSON_PATH = PKG_DIR / "THEOREM_TO_AXIOM_MAP.json"
MAP_MD_PATH = PKG_DIR / "THEOREM_TO_AXIOM_MAP.md"
PAPER_MD_PATH = PKG_DIR / "PAPER_A_MANUSCRIPT.md"
PAPER_TEX_PATH = PKG_DIR / "PAPER_A_MANUSCRIPT.tex"
OVERLAP_MD_PATH = PKG_DIR / "ZENODO_5PAPER_OVERLAP_MATRIX.md"
README_PATH = PKG_DIR / "README.md"
SHA256SUMS_PATH = PKG_DIR / "SHA256SUMS"


def _reject_nonfinite(token: str) -> None:
    raise ValueError(f"Non-finite JSON constant encountered: {token}")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _iter_pkg_files() -> list[pathlib.Path]:
    return sorted(p for p in PKG_DIR.rglob("*") if p.is_file())


class TestPaperAIntegrity(unittest.TestCase):
    """End-to-end static integrity checks for the Stage 22 Paper A package."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.map_data = json.loads(
            MAP_JSON_PATH.read_text(encoding="utf-8"),
            parse_constant=_reject_nonfinite,
        )
        cls.paper_md = PAPER_MD_PATH.read_text(encoding="utf-8")
        cls.paper_tex = PAPER_TEX_PATH.read_text(encoding="utf-8")
        cls.overlap_md = OVERLAP_MD_PATH.read_text(encoding="utf-8")

    def test_build_theorem_map_has_no_local_lean_or_subprocess_calls(self) -> None:
        src = (PKG_DIR / "build_theorem_map.py").read_text(encoding="utf-8")
        tree = ast.parse(src)
        forbidden_modules = {"subprocess", "pty", "shlex"}
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn(
                        alias.name.split(".")[0],
                        forbidden_modules,
                        f"Forbidden subprocess-like import: {alias.name}",
                    )
            elif isinstance(node, ast.ImportFrom) and node.module:
                self.assertNotIn(
                    node.module.split(".")[0],
                    forbidden_modules,
                    f"Forbidden subprocess-like import: {node.module}",
                )
            elif isinstance(node, ast.Attribute) and node.attr in {"system", "popen"}:
                self.fail(f"Forbidden shell invocation attribute: .{node.attr}")

    def test_build_theorem_map_deterministic_reproduction(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            rc = build_theorem_map.main(
                ["--repo-root", str(REPO_ROOT), "--out-dir", tmpdir]
            )
            self.assertEqual(rc, 0)
            gen_json = (pathlib.Path(tmpdir) / "THEOREM_TO_AXIOM_MAP.json").read_bytes()
            gen_md = (pathlib.Path(tmpdir) / "THEOREM_TO_AXIOM_MAP.md").read_bytes()
            self.assertEqual(
                gen_json,
                MAP_JSON_PATH.read_bytes(),
                "THEOREM_TO_AXIOM_MAP.json is not byte-identical to fresh regeneration.",
            )
            self.assertEqual(
                gen_md,
                MAP_MD_PATH.read_bytes(),
                "THEOREM_TO_AXIOM_MAP.md is not byte-identical to fresh regeneration.",
            )

        rc_check = build_theorem_map.main(
            ["--repo-root", str(REPO_ROOT), "--out-dir", str(PKG_DIR), "--check"]
        )
        self.assertEqual(rc_check, 0)

    def test_json_summary_invariants_and_strict_ci_policy(self) -> None:
        summary = self.map_data["summary"]
        self.assertEqual(summary["expected_lean_version"], EXPECTED_LEAN_VERSION)
        self.assertEqual(summary["expected_mathlib4_rev"], EXPECTED_MATHLIB4_REV)
        self.assertEqual(
            summary["analysis_mode"], "STATIC_READ_ONLY_NO_LOCAL_LEAN_EXECUTION"
        )
        self.assertEqual(summary["total_lean_files"], 29)
        self.assertEqual(summary["unique_lean_files"], 28)
        self.assertEqual(summary["total_lean_loc"], 29991)
        self.assertEqual(summary["unique_lean_loc"], 29647)
        self.assertNotEqual(
            summary["total_lean_loc"], summary["total_public_theorems_and_lemmas"]
        )
        self.assertEqual(summary["total_public_theorems"], 509)
        self.assertEqual(summary["unique_public_theorems"], 485)
        self.assertEqual(summary["total_public_lemmas"], 10)
        self.assertEqual(summary["unique_public_lemmas"], 10)
        self.assertEqual(summary["total_public_theorems_and_lemmas"], 519)
        self.assertEqual(summary["unique_public_theorems_and_lemmas"], 495)
        self.assertEqual(summary["total_private_theorems"], 8)
        self.assertEqual(summary["total_private_lemmas"], 375)
        self.assertEqual(summary["total_private_theorems_and_lemmas"], 383)
        self.assertEqual(summary["total_keyword_theorems_raw"], 517)
        self.assertEqual(summary["total_keyword_theorems_unique"], 493)
        self.assertEqual(summary["total_keyword_lemmas_raw"], 385)
        self.assertEqual(summary["total_keyword_lemmas_unique"], 385)
        self.assertEqual(summary["total_declarations_raw"], 902)
        self.assertEqual(summary["total_declarations_unique"], 878)
        self.assertEqual(
            summary["visibility_keyword_breakdown_2x2"],
            {
                "raw": {
                    "public_theorem": 509,
                    "public_lemma": 10,
                    "private_theorem": 8,
                    "private_lemma": 375,
                    "protected_theorem": 0,
                    "protected_lemma": 0,
                    "public_total": 519,
                    "private_total": 383,
                    "keyword_theorem_total": 517,
                    "keyword_lemma_total": 385,
                    "grand_total": 902,
                },
                "unique": {
                    "public_theorem": 485,
                    "public_lemma": 10,
                    "private_theorem": 8,
                    "private_lemma": 375,
                    "protected_theorem": 0,
                    "protected_lemma": 0,
                    "public_total": 495,
                    "private_total": 383,
                    "keyword_theorem_total": 493,
                    "keyword_lemma_total": 385,
                    "grand_total": 878,
                },
            },
        )
        self.assertEqual(summary["total_audited_print_axioms"], 497)
        self.assertEqual(summary["unique_audited_print_axioms"], 473)
        self.assertEqual(summary["total_definitions"], 438)
        self.assertEqual(summary["unique_definitions"], 424)
        self.assertEqual(summary["verified_in_cloud_ci_files"], 11)
        self.assertEqual(summary["verified_in_cloud_ci_theorems"], 177)
        self.assertEqual(summary["static_only_needs_ci_check_files"], 18)
        self.assertEqual(summary["static_only_needs_ci_check_theorems_raw"], 342)
        self.assertEqual(summary["static_only_needs_ci_check_theorems_unique"], 318)
        self.assertEqual(
            summary["verified_in_cloud_ci_theorems"]
            + summary["static_only_needs_ci_check_theorems_raw"],
            summary["total_public_theorems_and_lemmas"],
        )
        self.assertEqual(summary["files_with_banned_tokens"], [])
        self.assertEqual(summary["files_with_utf8_bom"], [])
        self.assertEqual(len(self.map_data["files"]), 29)
        self.assertEqual(len(self.map_data["theorems"]), 519)

        allowed = set(ALLOWED_AXIOMS)
        for thm in self.map_data["theorems"]:
            status = thm["verification_status"]
            self.assertIn(
                status, {"VERIFIED_IN_CLOUD_CI", "STATIC_ONLY_NEEDS_CI_CHECK"}
            )
            if status == "VERIFIED_IN_CLOUD_CI":
                self.assertTrue(
                    thm["ci_run_id"],
                    f"Missing Cloud CI Run ID on {thm['qualified_name']}",
                )
                self.assertTrue(
                    thm["ci_workflow"],
                    f"Missing ci_workflow on {thm['qualified_name']}",
                )
                self.assertTrue(
                    thm["strict_3_axiom_compliant"],
                    f"Non-compliant axiom status on {thm['qualified_name']}",
                )
                if thm["axioms_reported"] is not None:
                    self.assertTrue(
                        set(thm["axioms_reported"]).issubset(allowed),
                        f"Disallowed axiom in {thm['qualified_name']}: {thm['axioms_reported']}",
                    )

    def test_every_lean_file_sha256_and_theorem_line_exists_verbatim(self) -> None:
        file_lines_cache: dict[str, list[str]] = {}
        for fentry in self.map_data["files"]:
            rel = fentry["file"]
            fpath = REPO_ROOT / rel
            self.assertTrue(fpath.is_file(), f"Missing Lean file on disk: {rel}")

            raw = fpath.read_bytes()
            lf_bytes = raw.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
            crlf_bytes = lf_bytes.replace(b"\n", b"\r\n")
            self.assertEqual(
                _sha256_bytes(lf_bytes),
                fentry["file_sha256_lf"],
                f"LF SHA-256 mismatch for {rel}",
            )
            self.assertEqual(
                _sha256_bytes(crlf_bytes),
                fentry["file_sha256_crlf"],
                f"CRLF SHA-256 mismatch for {rel}",
            )
            lines = lf_bytes.decode("utf-8").splitlines()
            self.assertEqual(
                len(lines), fentry["loc_total"], f"LOC mismatch for {rel}"
            )
            file_lines_cache[rel] = lines

            if fentry["ci_workflow"]:
                self.assertTrue(
                    (REPO_ROOT / fentry["ci_workflow"]).is_file(),
                    f"Missing workflow file: {fentry['ci_workflow']}",
                )
            for wf in fentry["detected_workflows"]:
                self.assertTrue(
                    (REPO_ROOT / wf).is_file(), f"Missing detected workflow file: {wf}"
                )
            for opt_path in (
                fentry["ci_cert_path"],
                fentry["axiom_log_path"],
                fentry["ci_verifier_script"],
            ):
                if opt_path:
                    self.assertTrue(
                        (REPO_ROOT / opt_path).is_file(),
                        f"Missing referenced CI/log/verifier file: {opt_path}",
                    )

        for thm in self.map_data["theorems"]:
            rel = thm["file"]
            line_no = thm["line"]
            lines = file_lines_cache[rel]
            self.assertGreaterEqual(line_no, 1)
            self.assertLessEqual(line_no, len(lines))
            line_text = lines[line_no - 1]
            expected_pat = re.compile(
                rf"\b{re.escape(thm['kind'])}\s+{re.escape(thm['short_name'])}\b"
            )
            self.assertRegex(
                line_text,
                expected_pat,
                f"Declaration mismatch at {rel}:{line_no}: {line_text!r}",
            )

    def test_manuscripts_match_verified_theorems_paths_and_metrics(self) -> None:
        full_names = {t["qualified_name"] for t in self.map_data["theorems"]}
        short_names = {t["short_name"] for t in self.map_data["theorems"]}
        lean_paths = {f["file"] for f in self.map_data["files"]}

        # Every concrete .lean path mentioned in MD or TEX must exist on disk.
        lean_path_re = re.compile(r"research/[A-Za-z0-9_./-]+\.lean")
        for label, text in [("MD", self.paper_md), ("TEX", self.paper_tex)]:
            found_paths = set(lean_path_re.findall(text))
            self.assertTrue(found_paths, f"No research/*.lean paths found in {label}")
            for p in found_paths:
                self.assertIn(
                    p,
                    lean_paths,
                    f"Cited Lean path in {label} not in THEOREM_TO_AXIOM_MAP: {p}",
                )
                self.assertTrue((REPO_ROOT / p).is_file(), f"Missing {p}")

        # Flagship fully qualified theorem names must exist verbatim in JSON & both manuscripts.
        flagship_full = [
            "Stage22_CFO_NonDeg.edge_only_cfo_gauge_nonidentifiability",
            "Stage22_CFO_NonDeg.intraburst_two_half_breaks_gauge",
            "Stage22_CFO_NonDeg.b2_nondeg64_zero_single_edge_mi",
            "Stage22_CFO_NonDeg.b2_collapsible_edge_pairs_exact_count",
            "Stage22_CFO_NonDeg.deterministic_frontend_host_bound",
            "Stage21_LV5.two_witness_equal_law",
            "Stage21_LV5.three_view_inverse",
            "Stage21_LV5.frechet_paired_error",
            "Stage21_LV5.receipt_charge_and_budget",
            "Stage21_LV5.same_target_majority_and_transport",
            "Stage20_Locked.c4_exact_power",
            "Stage20_Locked.comp_fiber_and_interventions",
            "Stage20_Locked.canonical_relabel_conjugate",
            "Stage20_Locked.tree_gauge_and_cycle",
            "Stage20_Locked.centered_phase_bound",
            "Stage20_Locked.triangle_covariance",
            "Stage20_Locked.integer_gate_certificates",
            "Stage10.TheoremSuite.robust_shrinkage_relative_to_fallback",
        ]
        for name in flagship_full:
            self.assertIn(name, full_names)
            self.assertIn(name, self.paper_md)
            self.assertIn(name, self.paper_tex)

        # Stage 10 & representative Stage 12 C1..C5 theorem short names cited in Section 3-4.
        cited_shorts = [
            "single_anchor_unidentifiability_and_counterexample",
            "projection_visibility_and_collinear_blindspot",
            "collinear_phase_jump_blindspot",
            "robust_shrinkage_relative_to_fallback",
            "operator_error_to_discrete_decision_margin",
            "gated_state_operator_rank_separation",
            "gated_state_matrix_factorization_gap",
            "lagrange_two_point",
            "ray_speed_product",
            "readout_sensitivity_product",
            "one_power_lipschitz_counterexample",
            "paired_sqnorm",
            "paired_order_bound",
            "rank1_monotone_threshold_counterexamples",
            "arbitrary_line_quarter_turn_lower_bound",
            "zero_bias_semicircle_three_yes_four_no",
            "barycentric_knot_interpolation_exact_and_quadratic_bound",
            "sqSimplex_fiber_card",
            "smoothCE_min_iff_threshold",
            "softmaxJac_binary_counterexample_sqrt2",
            "lse_strict_convex_mod_const",
            "rms_order_invariance",
            "window_selective_readout_bound",
            "gram_condition_optimal_iff",
            "decision_weight_ratio",
            "equal_prior_band_nonempty_iff",
            "diagGram_eq_iff_coordU1Equiv",
            "self_and_real_probe_exact_o2_quotient",
            "fixed_intensity_chart_lower_bound",
            "fixed_dual_simplex_heads_projected_fiber_and_collision",
        ]
        for name in cited_shorts:
            self.assertIn(name, short_names, f"Missing short theorem name: {name}")
            self.assertIn(name, self.paper_md)
            self.assertIn(name, self.paper_tex)

        # Core Run IDs, exact counts, and mandatory non-overclaim guard tokens.
        required_tokens = [
            "50314913121",
            "155202368183",
            "50237236911",
            "47431585826",
            "50266044723",
            "46439135970",
            "29,991",
            "29,647",
            "519",
            "495",
            "177",
            "342",
            "318",
            "0.006637",
            "1669/450",
            "10.6377x",
            "10.6195x",
            "not sufficient causal attribution",
            "FRESH_SHIELDED_OTA_8_4_8_PENDING",
            "ZERO_FABRICATED_JOULES = true",
            "ARCHIVE_REPLAY",
            "Lean.ofReduceBool",
        ]
        for tok in required_tokens:
            self.assertIn(tok, self.paper_md, f"Missing token in MD: {tok}")
            self.assertIn(tok, self.paper_tex, f"Missing token in TEX: {tok}")

    def test_stage22_cfo_nondeg_inclusion_and_metadata(self) -> None:
        target = "research/stage22_phys_1b/formal/Stage22_CFO_NonDeg.lean"
        matches = [f for f in self.map_data["files"] if f["file"] == target]
        self.assertEqual(len(matches), 1, f"Expected exact entry for {target}")
        rec = matches[0]
        self.assertEqual(rec["verification_status"], "VERIFIED_IN_CLOUD_CI")
        self.assertEqual(
            rec["ci_workflow"], ".github/workflows/stage22-cfo-nondeg-lean.yml"
        )
        self.assertEqual(rec["ci_run_id"], 50314913121)
        self.assertEqual(rec["ci_job_id"], 155202368183)
        self.assertTrue(rec["ci_verified_commit"].startswith("ea054e42"))
        self.assertTrue(rec["warning_as_error"])
        self.assertEqual(rec["public_theorem_count"], 5)
        self.assertEqual(rec["public_lemma_count"], 0)
        self.assertEqual(rec["private_theorem_count"], 0)
        self.assertEqual(rec["private_lemma_count"], 57)
        self.assertEqual(rec["audited_print_axioms_count"], 5)
        self.assertTrue(rec["print_axioms_matches_all_public"])

    def test_latex_zero_uncited_bibitems_and_zero_unreferenced_labels(self) -> None:
        tex = self.paper_tex
        bs = re.escape(chr(92))
        bibitems = re.findall(bs + r"bibitem\{([^}]+)\}", tex)
        self.assertEqual(len(bibitems), len(set(bibitems)), "Duplicate bibitem keys")
        self.assertEqual(len(bibitems), 14, f"Expected 14 bibitem entries, got {len(bibitems)}")
        self.assertIn("stage22cfo", bibitems)

        cites_raw = re.findall(bs + r"cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
        cited: set[str] = set()
        for grp in cites_raw:
            cited.update(x.strip() for x in grp.split(",") if x.strip())

        uncited = [b for b in bibitems if b not in cited]
        undefined_cites = sorted(c for c in cited if c not in set(bibitems))
        self.assertEqual(uncited, [], f"Uncited bibitem entries in Paper A .tex: {uncited}")
        self.assertEqual(
            undefined_cites,
            [],
            f"Undefined cite keys in Paper A .tex: {undefined_cites}",
        )

        labels = re.findall(bs + r"label\{([^}]+)\}", tex)
        self.assertEqual(len(labels), len(set(labels)), "Duplicate label anchors")
        refs = set(re.findall(bs + r"(?:eq|page|auto|c)?ref\{([^}]+)\}", tex))
        unreferenced = [lb for lb in labels if lb not in refs]
        undefined_refs = sorted(r for r in refs if r not in set(labels))
        self.assertEqual(
            unreferenced,
            [],
            f"Unreferenced label anchors in Paper A .tex: {unreferenced}",
        )
        self.assertEqual(
            undefined_refs,
            [],
            f"Undefined ref keys in Paper A .tex: {undefined_refs}",
        )

        # Mirror check for Markdown inline numeric citations [1]..[14]
        md_refs_section = self.paper_md.split("## References", 1)[1]
        md_ref_nums = [int(x) for x in re.findall(r"(?m)^(\d+)\.\s+", md_refs_section)]
        self.assertEqual(md_ref_nums, list(range(1, len(bibitems) + 1)))
        md_body = self.paper_md.split("## References", 1)[0]
        md_cited = {int(x) for x in re.findall(r"\[(\d+)\]", md_body)}
        missing_md_cites = sorted(set(md_ref_nums) - md_cited)
        self.assertEqual(
            missing_md_cites,
            [],
            f"Uncited reference numbers in Paper A .md: {missing_md_cites}",
        )

    def test_referee_remediation_guards(self) -> None:
        # R2-M02: no uncontextualized 6x / 6.25x chance multiples
        bs = re.escape(chr(92))
        chance_re = re.compile(r"6(?:\.25)?(?:" + bs + r"times|x)[`$]*\s*chance")
        self.assertIsNone(chance_re.search(self.paper_md), "R2-M02 regression in MD")
        self.assertIsNone(chance_re.search(self.paper_tex), "R2-M02 regression in TEX")

        # R2-M05: Section 3.3 must say Three theorems, not Four theorems
        self.assertNotIn("Four theorems in `Stage20_Locked.lean`", self.paper_md)
        self.assertNotIn(
            "Four theorems in " + chr(92) + "code{Stage20_Locked.lean}", self.paper_tex
        )
        self.assertIn("Three theorems in `Stage20_Locked.lean`", self.paper_md)
        self.assertIn(
            "Three theorems in " + chr(92) + "code{Stage20_Locked.lean}", self.paper_tex
        )

        # R2-m05: precise Stage 9 grouping & Stage 22B non-overlap in overlap matrix
        self.assertNotIn("Stage 9A (`33` theorems)", self.overlap_md)
        self.assertNotIn("Stage 9A (33 theorems)", self.overlap_md)
        self.assertIn(
            "Stage 9 Q1/Q1-U1 & 9A (33 public theorems across 5 files; 9 in SharedRouting.lean)",
            self.overlap_md,
        )
        self.assertIn("Stage22_CFO_NonDeg.lean", self.overlap_md)
        self.assertIn("50314913121", self.overlap_md)

    def test_zero_claims_of_local_lean_execution(self) -> None:
        forbidden_claim_patterns = [
            re.compile(r"\bran\s+(?:lean|lake|elan)\s+locally\b", re.I),
            re.compile(r"\bexecuted\s+(?:lean|lake|elan)\s+locally\b", re.I),
            re.compile(r"\bcompiled\s+locally\s+(?:with|using)\s+lean\b", re.I),
            re.compile(r"\bverified\s+locally\s+(?:with|using)\s+lean\b", re.I),
            re.compile(r"\blocal\s+lean\s+build\s+passed\b", re.I),
        ]
        for path in _iter_pkg_files():
            if path.suffix not in {".md", ".tex"}:
                continue
            text = path.read_text(encoding="utf-8")
            for pat in forbidden_claim_patterns:
                self.assertIsNone(
                    pat.search(text),
                    f"Prohibited local Lean execution claim in {path.name}: {pat.pattern}",
                )

    def test_latex_structure_and_balanced_environments(self) -> None:
        tex = self.paper_tex
        self.assertTrue(tex.startswith("\\documentclass"))
        self.assertIn("\\begin{document}", tex)
        self.assertIn("\\end{document}", tex)

        # Check matched \begin{...} / \end{...}
        env_re = re.compile(r"\\(begin|end)\{([A-Za-z0-9_*]+)\}")
        stack: list[str] = []
        for match in env_re.finditer(tex):
            kind, name = match.group(1), match.group(2)
            if kind == "begin":
                stack.append(name)
            else:
                self.assertTrue(stack, f"Unmatched \\end{{{name}}}")
                top = stack.pop()
                self.assertEqual(
                    top, name, f"Mismatched LaTeX env: \\begin{{{top}}} vs \\end{{{name}}}"
                )
        self.assertEqual(stack, [], f"Unclosed LaTeX environments: {stack}")

        # Ensure no raw unescaped '#' inside \code{...}
        code_macro_re = re.compile(re.escape(chr(92) + "code{") + r"([^{}]*)" + r"\}")
        for match in code_macro_re.finditer(tex):
            self.assertNotIn(
                "#",
                match.group(1),
                f"Raw '#' inside \\code{{...}} causes TeX parameter errors: {match.group(0)}",
            )

        # Verify balanced unescaped braces
        depth = 0
        i = 0
        n = len(tex)
        while i < n:
            ch = tex[i]
            if ch == "\\":
                i += 2
                continue
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                self.assertGreaterEqual(depth, 0, "Negative brace depth in LaTeX")
            i += 1
        self.assertEqual(depth, 0, f"Unbalanced braces in LaTeX (final depth={depth})")

    def test_repository_hygiene_all_package_files(self) -> None:
        # Zero __pycache__ or .pyc artifacts anywhere inside package directory
        for p in PKG_DIR.rglob("*"):
            self.assertNotEqual(p.name, "__pycache__", f"Unexpected __pycache__: {p}")
            self.assertNotIn(p.suffix, {".pyc", ".pyo"}, f"Unexpected bytecode file: {p}")

        drive_path_re = re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:(?:\\|/(?!/))")
        bs = chr(92)
        host_dir_re = re.compile(
            r"(?:/" + "u" + "sers/|/" + "h" + "ome/|" + bs + bs + "u" + "sers" + bs + bs + ")",
            re.IGNORECASE,
        )
        email_re = re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b")
        host_user = pathlib.Path.home().name

        for path in _iter_pkg_files():
            rel = path.relative_to(PKG_DIR).as_posix()
            raw = path.read_bytes()
            self.assertFalse(
                raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM detected in {rel}"
            )
            self.assertNotIn(b"\r", raw, f"CR/CRLF line ending detected in {rel}")
            text = raw.decode("utf-8")

            self.assertIsNone(
                drive_path_re.search(text), f"Drive path detected in {rel}"
            )
            self.assertIsNone(
                host_dir_re.search(text), f"Host home directory pattern in {rel}"
            )
            if len(host_user) >= 2:
                self.assertNotIn(
                    host_user, text, f"Local OS username leaked in {rel}"
                )
            self.assertIsNone(email_re.search(text), f"Email address leaked in {rel}")

            if path.suffix == ".json":
                json.loads(text, parse_constant=_reject_nonfinite)

    def test_markdown_relative_links_resolve(self) -> None:
        link_re = re.compile(r"(?<!\!)\[[^\]]+\]\(([^)\s]+)\)")
        for md_path in sorted(PKG_DIR.rglob("*.md")):
            in_fence = False
            for lineno, line in enumerate(
                md_path.read_text(encoding="utf-8").splitlines(), 1
            ):
                stripped = line.lstrip()
                if stripped.startswith("```") or stripped.startswith("~~~"):
                    in_fence = not in_fence
                    continue
                if in_fence:
                    continue
                for target in link_re.findall(line):
                    if target.startswith(("http://", "https://", "mailto:", "#")):
                        continue
                    rel_part = target.split("#", 1)[0]
                    if not rel_part:
                        continue
                    resolved = (md_path.parent / rel_part).resolve()
                    self.assertTrue(
                        resolved.exists(),
                        f"Broken relative link in {md_path.name}:{lineno} -> {target}",
                    )

    def test_sha256sums_complete_and_exact(self) -> None:
        self.assertTrue(SHA256SUMS_PATH.is_file(), "Missing SHA256SUMS manifest")
        lines = SHA256SUMS_PATH.read_text(encoding="utf-8").splitlines()
        self.assertTrue(lines, "SHA256SUMS is empty")

        recorded: dict[str, str] = {}
        ordered_paths: list[str] = []
        line_re = re.compile(r"^([0-9a-f]{64})  (.+)$")
        for line in lines:
            m = line_re.match(line)
            self.assertIsNotNone(m, f"Malformed SHA256SUMS line: {line!r}")
            assert m is not None
            digest, rel = m.group(1), m.group(2)
            self.assertNotIn(rel, recorded, f"Duplicate entry in SHA256SUMS: {rel}")
            recorded[rel] = digest
            ordered_paths.append(rel)

        self.assertEqual(
            ordered_paths, sorted(ordered_paths), "SHA256SUMS entries must be sorted"
        )

        actual_files = {
            p.relative_to(PKG_DIR).as_posix(): _sha256_bytes(p.read_bytes())
            for p in _iter_pkg_files()
            if p != SHA256SUMS_PATH
        }
        self.assertEqual(
            set(recorded.keys()),
            set(actual_files.keys()),
            "SHA256SUMS file list does not match directory contents",
        )
        for rel, expected_digest in recorded.items():
            self.assertEqual(
                actual_files[rel],
                expected_digest,
                f"SHA-256 mismatch for {rel}",
            )


if __name__ == "__main__":
    unittest.main()
