"""Comprehensive unit and integration tests for audit_and_build_portfolio.py."""

from __future__ import annotations

import json
import math
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from publication.stage22_portfolio_build import (
    PACKAGE_ID,
    PRIOR_ZENODO_PREPRINT_CATALOG,
)
from publication.stage22_portfolio_build.audit_and_build_portfolio import (
    _sanitize_text,
    discover_portfolio,
    main,
    parse_bibtex_log,
    parse_bibtex_text,
    parse_latex_log,
    run_portfolio_audit_and_build,
    strip_volatile_fields,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))


def _make_bib(prefix: str, *, ext_years: tuple[int, int, int] = (2023, 2024, 2025)) -> str:
    return (
        f"@article{{{prefix}a,\n"
        f"  author = {{Alpha, A.}},\n"
        f"  title = {{Coherent Bounds {prefix}}},\n"
        f"  journal = {{Journal of Signals}},\n"
        f"  year = {{{ext_years[0]}}},\n"
        f"}}\n"
        f"@inproceedings{{{prefix}b,\n"
        f"  author = {{Beta, B.}},\n"
        f"  title = {{Gauge Symmetry {prefix}}},\n"
        f"  booktitle = {{Conference on Theory}},\n"
        f"  year = {{{ext_years[1]}}},\n"
        f"}}\n"
        f"@article{{{prefix}c,\n"
        f"  author = {{Gamma, C.}},\n"
        f"  title = {{Modern Calibration {prefix}}},\n"
        f"  journal = {{Transactions}},\n"
        f"  year = {{{ext_years[2]}}},\n"
        f"}}\n"
        f"@misc{{stage_internal_{prefix},\n"
        f"  author = {{Archive}},\n"
        f"  title = {{EM-FloatFormer supplement {prefix}}},\n"
        f"  year = {{2025}},\n"
        f"}}\n"
    )


def _make_tex(
    *,
    title: str,
    prefix: str,
    thm_header: str,
    fig_name: str,
    table_id: str,
    table_rows: str,
    bib_mode: str = "external",
    extra_body: str = "",
) -> str:
    if bib_mode == "external":
        bib_block = f"\\bibliography{{refs_{prefix}}}\n"
    else:
        bib_block = (
            "\\begin{thebibliography}{4}\n"
            f"\\bibitem{{{prefix}a}} A. Alpha, Coherent Bounds {prefix}, Journal, 2023.\n"
            f"\\bibitem{{{prefix}b}} B. Beta, Gauge Symmetry {prefix}, Conf., 2024.\n"
            f"\\bibitem{{{prefix}c}} C. Gamma, Modern Calibration {prefix}, Trans., 2025.\n"
            f"\\bibitem{{stage_internal_{prefix}}} EM-FloatFormer supplement {prefix}, 2025.\n"
            "\\end{thebibliography}\n"
        )
    return (
        "\\documentclass{article}\n"
        "\\usepackage{graphicx}\n"
        f"\\title{{{title}}}\n"
        "\\begin{document}\n"
        + chr(92) + "maketitle\n"
        + f"\\section{{Overview}}\\label{{sec:{prefix}_ov}}\n"
        f"See Section~\\ref{{sec:{prefix}_ov}}, Theorem~\\ref{{thm:{prefix}_1}}, "
        f"Table~\\ref{{{table_id}}}, Figure~\\ref{{fig:{prefix}_1}}, "
        f"and~\\cite{{{prefix}a,{prefix}b,{prefix}c,stage_internal_{prefix}}}.\n"
        f"\\begin{{theorem}}[{thm_header}]\\label{{thm:{prefix}_1}}\n"
        "Formal statement holds.\n"
        "\\end{theorem}\n"
        f"\\begin{{table}}\\caption{{Primary Results {prefix}}}\\label{{{table_id}}}\n"
        "\\begin{tabular}{ll}\\toprule Model & Score \\\\\\midrule\n"
        f"{table_rows}\n"
        + chr(92) + "bottomrule" + chr(92) + "end{tabular}" + chr(92) + "end{table}\n"
        + f"\\begin{{figure}}\\includegraphics{{{fig_name}}}"
        f"\\caption{{Plot {prefix}}}\\label{{fig:{prefix}_1}}\\end{{figure}}\n"
        f"{extra_body}"
        f"{bib_block}"
        "\\end{document}\n"
    )


def _create_clean_4paper_repo(root: Path) -> None:
    specs = [
        (
            "publication/stage22_paper_a_v2",
            "PAPER_A_V2_MANUSCRIPT.tex",
            "Formal Theory Paper A",
            "pa",
            "Two-Witness Bound, 21-A",
            "fig_pa1_unique.pdf",
            "tab:pa1_unique",
            "Theorem 21-A & Verified \\\\ Theorem 21-B & Verified \\\\",
        ),
        (
            "publication/stage22_companion_note",
            "COMPANION_NOTE_MANUSCRIPT.tex",
            "Companion Non-LoRA Note",
            "cn",
            "RMSNorm Ray Bound, Stage12Math.C1",
            "fig_cn1_unique.pdf",
            "tab:cn1_unique",
            "Module C1 & 38 theorems \\\\ Module C2 & 9 theorems \\\\",
        ),
        (
            "publication/stage22_paper_b_v2",
            "PAPER_B_V2_MANUSCRIPT.tex",
            "Real RF Offline Audit",
            "pb",
            "Holonomy Variance Identity",
            "fig_pb1_unique.pdf",
            "tab:pb1_unique",
            "CTTC Cluster Units & 9 captures \\\\ Pluto Batch Units & 102 batches \\\\",
        ),
        (
            "publication/stage22_main_ml_v2",
            "MAIN_ML_V2_MANUSCRIPT.tex",
            "Main ML Benchmark Paper",
            "ml",
            "Evaluation Protocol Scope",
            "fig_ml1_unique.pdf",
            "tab:ml1_unique",
            "solve_sealed_table_rule_host & 100.0 pct \\\\ Frozen Host Baseline & 50.0 pct \\\\",
        ),
    ]
    for drel, fname, title, pfx, thm, fig, tid, trows in specs:
        d = root / drel
        _write(
            d / fname,
            _make_tex(
                title=title,
                prefix=pfx,
                thm_header=thm,
                fig_name=fig,
                table_id=tid,
                table_rows=trows,
                bib_mode="external",
            ),
        )
        _write(d / f"refs_{pfx}.bib", _make_bib(pfx))
        _write(d / fig, f"%PDF-1.4 fake-{pfx}\n")


def _assert_finite(obj: object) -> None:
    if isinstance(obj, dict):
        for v in obj.values():
            _assert_finite(v)
    elif isinstance(obj, list):
        for v in obj:
            _assert_finite(v)
    elif isinstance(obj, float):
        if not math.isfinite(obj):
            raise AssertionError(f"Non-finite float found: {obj!r}")


class TestPortfolioBuildHarness(unittest.TestCase):
    def test_clean_4paper_v2_pass_and_legacy_precedence(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_4paper_repo(root)
            # Add superseded legacy Paper A; discovery must pick v2 and not collide with legacy.
            _write(
                root / "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex",
                _make_tex(
                    title="Legacy Paper A",
                    prefix="pa",
                    thm_header="Two-Witness Bound, 21-A",
                    fig_name="fig_pa1_unique.pdf",
                    table_id="tab:pa1_unique",
                    table_rows="Theorem 21-A & Verified \\\\ Theorem 21-B & Verified \\\\",
                    bib_mode="inline",
                ),
            )
            _write(root / "publication/stage22_paper_a_theory/fig_pa1_unique.pdf", "%PDF-1.4 fake-pa\n")

            disc = discover_portfolio(root)
            self.assertEqual(len(disc["selected"]), 4)
            self.assertEqual(disc["missing_canonical_roles"], [])
            self.assertEqual(len(disc["alternates"]), 1)
            self.assertEqual(disc["alternates"][0]["dir_rel"], "publication/stage22_paper_a_theory")

            report = run_portfolio_audit_and_build(root, skip_compile=True)
            _assert_finite(report)
            self.assertEqual(report["package_id"], PACKAGE_ID)
            self.assertEqual(report["summary"]["blocker_count"], 0)
            self.assertEqual(report["summary"]["warning_count"], 0)
            self.assertTrue(report["summary"]["all_syntax_ok"])
            self.assertTrue(report["summary"]["all_bib_policy_ok"])
            self.assertTrue(report["summary"]["all_hygiene_clean"])
            self.assertTrue(report["summary"]["overlap_clean"])
            self.assertEqual(len(report["pairwise_zero_overlap"]["pairwise_comparisons"]), 6)
            self.assertEqual(
                len(report["pairwise_zero_overlap"]["zenodo_preprint_checks"]),
                len(PRIOR_ZENODO_PREPRINT_CATALOG),
            )
            self.assertEqual(report["summary"]["verdict_code"], "PASS_WITH_WARNINGS")

    def test_pdflatex_absent_syntax_only_mode(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_4paper_repo(root)
            with mock.patch("publication.stage22_portfolio_build.audit_and_build_portfolio.shutil.which", return_value=None):
                report = run_portfolio_audit_and_build(root, skip_compile=False)
            self.assertEqual(report["execution_policy"]["compile_mode"], "syntax_only_pdflatex_absent")
            self.assertFalse(report["execution_policy"]["pdflatex_available"])
            self.assertEqual(report["summary"]["blocker_count"], 0)
            self.assertEqual(report["summary"]["compiled_tex_count"], 0)

    def test_latex_unbalanced_env_braces_undef_ref_unused_label(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_4paper_repo(root)
            bad_tex = (
                "\\documentclass{article}\n"
                "\\begin{document}\n"
                "\\begin{table}\n"
                "\\begin{tabular}{l} broken {brace \\end{table}\n"
                "See \\ref{sec:missing_target} and \\label{sec:never_used}.\n"
                "\\bibliography{refs_pa}\n"
                "\\end{document}\n"
            )
            _write(root / "publication/stage22_paper_a_v2/PAPER_A_V2_MANUSCRIPT.tex", bad_tex)
            report = run_portfolio_audit_and_build(root, skip_compile=True)
            pa = next(m for m in report["manuscripts"] if m["role"] == "paper_a_formal")
            la = pa["latex_audit"]
            self.assertFalse(la["environments"]["balanced"])
            self.assertTrue(la["environments"]["mismatched_environments"])
            self.assertFalse(la["braces"]["balanced"])
            self.assertEqual(la["braces"]["unclosed_open_count"], 1)
            self.assertEqual(la["undefined_reference_count"], 1)
            self.assertEqual(la["unused_label_count"], 1)
            self.assertIn("LATEX_SYNTAX_OR_REF_ERROR", [b["blocker_id"] for b in report["blockers"]])

    def test_verbatim_and_comments_do_not_trigger_false_positives(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_4paper_repo(root)
            extra = (
                "% \\begin{fake} \\ref{nope} \\cite{nope} {\n"
                "\\begin{verbatim}\n"
                "\\begin{unclosed} \\ref{nope} \\cite{nope} {unbalanced\n"
                "\\end{verbatim}\n"
                "Inline \\verb|\\ref{nope} \\cite{nope} {| and escaped \\% percent and \\{brace\\}.\n"
            )
            _write(
                root / "publication/stage22_paper_a_v2/PAPER_A_V2_MANUSCRIPT.tex",
                _make_tex(
                    title="Formal Theory Paper A",
                    prefix="pa",
                    thm_header="Two-Witness Bound, 21-A",
                    fig_name="fig_pa1_unique.pdf",
                    table_id="tab:pa1_unique",
                    table_rows="Theorem 21-A & Verified \\\\ Theorem 21-B & Verified \\\\",
                    extra_body=extra,
                ),
            )
            report = run_portfolio_audit_and_build(root, skip_compile=True)
            self.assertEqual(report["summary"]["blocker_count"], 0)

    def test_bibtex_parser_integrity_and_freshness_ratio(self) -> None:
        raw_bib = (
            '@string{jrn = "Journal of Signals"}\n'
            "@article{dup1, author={A}, title={One}, journal=jrn, year={2024}}\n"
            "@article{dup1, author={B}, title={Two}, journal=jrn, year={2025}}\n"
            "@misc{bad_entry\n"
        )
        parsed = parse_bibtex_text(raw_bib, "refs.bib")
        self.assertEqual(parsed["duplicate_keys"], ["dup1"])
        self.assertTrue(parsed["malformed_entries"])
        self.assertEqual(parsed["entries"][0]["fields"]["journal"], "Journal of Signals")

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_4paper_repo(root)
            # Stale external year (< 2022) and undefined citation + unused key.
            _write(
                root / "publication/stage22_paper_b_v2/refs_pb.bib",
                _make_bib("pb", ext_years=(2010, 2012, 2015))
                + "@article{orphan_pb, author={X}, title={Unused}, journal={J}, year={2015}}\n",
            )
            _write(
                root / "publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex",
                _make_tex(
                    title="Real RF Offline Audit",
                    prefix="pb",
                    thm_header="Holonomy Variance Identity",
                    fig_name="fig_pb1_unique.pdf",
                    table_id="tab:pb1_unique",
                    table_rows="CTTC Cluster Units & 9 captures \\\\ Pluto Batch Units & 102 batches \\\\",
                    extra_body="Missing ref \\cite{nonexistent_key}.\n",
                ),
            )
            report = run_portfolio_audit_and_build(root, skip_compile=True)
            pb = next(m for m in report["manuscripts"] if m["role"] == "paper_b_real_rf")
            ba = pb["bibliography_audit"]
            self.assertFalse(ba["freshness_ok"])
            self.assertEqual(ba["max_ext_ref_year"], 2015)
            self.assertFalse(ba["integrity_ok"])
            self.assertEqual(ba["undefined_citation_count"], 1)
            self.assertEqual(ba["unused_bib_keys"], ["orphan_pb"])
            bids = {b["blocker_id"] for b in report["blockers"]}
            self.assertIn("BIBTEX_INTEGRITY_ERROR", bids)
            self.assertIn("BIB_POLICY_FAILURE", bids)

    def test_low_external_citation_ratio_flagged(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_4paper_repo(root)
            _write(
                root / "publication/stage22_paper_a_v2/refs_pa.bib",
                "@article{paa, author={A}, title={Ext}, journal={J}, year={2024}}\n"
                "@misc{stage1, title={EM-FloatFormer research/stage1}, year={2025}}\n"
                "@misc{stage2, title={EM-FloatFormer research/stage2}, year={2025}}\n",
            )
            _write(
                root / "publication/stage22_paper_a_v2/PAPER_A_V2_MANUSCRIPT.tex",
                _make_tex(
                    title="Formal Theory Paper A",
                    prefix="pa",
                    thm_header="Two-Witness Bound, 21-A",
                    fig_name="fig_pa1_unique.pdf",
                    table_id="tab:pa1_unique",
                    table_rows="Theorem 21-A & Verified \\\\ Theorem 21-B & Verified \\\\",
                    extra_body="\\cite{stage1,stage2}\n",
                ),
            )
            report = run_portfolio_audit_and_build(root, skip_compile=True)
            pa = next(m for m in report["manuscripts"] if m["role"] == "paper_a_formal")
            self.assertFalse(pa["bibliography_audit"]["external_ratio_ok"])
            self.assertLess(pa["bibliography_audit"]["external_ratio"], 0.65)

    def test_pairwise_and_zenodo_overlaps_caught(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_4paper_repo(root)
            shared_rows = "Shared Metric Alpha Beta & 0.999171 \\\\ Shared Metric Gamma Delta & 0.987188 \\\\"
            _write(
                root / "publication/stage22_paper_a_v2/PAPER_A_V2_MANUSCRIPT.tex",
                _make_tex(
                    title="Formal Theory Paper A",
                    prefix="pa",
                    thm_header="Two-Witness Bound, 21-A, Z01-Thm 1",
                    fig_name="fig_shared.pdf",
                    table_id="tab:pa1_unique",
                    table_rows=shared_rows,
                    extra_body="\\subsection{C1: RMSNorm Saturation}\n\\section{Online Memory Beyond Predictive Rank}\n",
                ),
            )
            _write(root / "publication/stage22_paper_a_v2/fig_shared.pdf", "%PDF-identical-bytes\n")
            _write(
                root / "publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex",
                _make_tex(
                    title="Real RF Offline Audit",
                    prefix="pb",
                    thm_header="Duplicate Theorem, 21-A",
                    fig_name="fig_other_name.pdf",
                    table_id="tab:pb1_unique",
                    table_rows=shared_rows,
                ),
            )
            _write(root / "publication/stage22_paper_b_v2/fig_other_name.pdf", "%PDF-identical-bytes\n")
            _write(
                root / "publication/stage22_companion_note/COMPANION_NOTE_MANUSCRIPT.tex",
                _make_tex(
                    title="Companion Non-LoRA Note",
                    prefix="cn",
                    thm_header="RMSNorm Ray Bound, Stage12Math.C1",
                    fig_name="fig_shared.pdf",
                    table_id="tab:cn1_unique",
                    table_rows="Module C1 & 38 theorems \\\\ Module C2 & 9 theorems \\\\",
                ),
            )
            _write(root / "publication/stage22_companion_note/fig_shared.pdf", "%PDF-different\n")

            report = run_portfolio_audit_and_build(root, skip_compile=True)
            ov = report["pairwise_zero_overlap"]
            self.assertFalse(ov["clean"])
            rules = set(ov["by_rule"])
            self.assertIn("D12_shared_theorem_id", rules)
            self.assertIn("D12_shared_primary_table", rules)
            self.assertIn("D12_shared_figure", rules)
            self.assertIn("D12_paper_a_includes_stage12_c1_c5", rules)
            self.assertIn("D12_prior_zenodo_overlap", rules)

    def test_internal_codenames_and_host_path_redaction(self) -> None:
        fake_win_path = "C:" + "\\Us" + "ers\\sample_acct\\secret.tex"
        fake_mail = "researcher" + "@" + "example.org"
        fake_codename_a = "Fleet" + "-X9"
        fake_codename_b = "Dot" + "2API"
        fake_colab = "co" + "lab"
        fake_cu = "2430" + ".99"
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_4paper_repo(root)
            _write(
                root / "publication/stage22_paper_a_v2/PAPER_A_V2_MANUSCRIPT.tex",
                _make_tex(
                    title="Formal Theory Paper A",
                    prefix="pa",
                    thm_header="Two-Witness Bound, 21-A",
                    fig_name="fig_pa1_unique.pdf",
                    table_id="tab:pa1_unique",
                    table_rows="Theorem 21-A & Verified \\\\ Theorem 21-B & Verified \\\\",
                    extra_body=(
                        f"% {fake_codename_a} {fake_codename_b} {fake_colab} {fake_cu}\n"
                        f"% {fake_win_path} {fake_mail}\n"
                    ),
                ),
            )
            report = run_portfolio_audit_and_build(root, skip_compile=True)
            serialized = json.dumps(report)
            self.assertNotIn("sample_acct", serialized)
            self.assertNotIn(fake_mail, serialized)
            pa = next(m for m in report["manuscripts"] if m["role"] == "paper_a_formal")
            rules = set(pa["hygiene_audit"]["by_rule"])
            self.assertIn("D10_fleet_codename", rules)
            self.assertIn("D10_dot2api_or_internal_tag", rules)
            self.assertIn("D10_colab", rules)
            self.assertIn("D10_cu_balance", rules)
            self.assertIn("D10_host_path", rules)
            self.assertIn("D10_email", rules)
            self.assertIn("INTERNAL_TOKEN_OR_HYGIENE_LEAK", [b["blocker_id"] for b in report["blockers"]])

    def test_log_parsers_and_sanitizer(self) -> None:
        fake_path = "C:" + "\\Us" + "ers\\acct\\build\\paper.tex"
        raw_log = (
            f"({fake_path}\n"
            "Overfull \\hbox (53.25209pt too wide) in paragraph at lines 182--182\n"
            "Overfull \\vbox (4.5pt too high) has occurred while \\output is active\n"
            "Underfull \\hbox (badness 10000) in paragraph at lines 10--12\n"
            "LaTeX Warning: Reference `sec:foo' on page 2 undefined on input line 30.\n"
            "LaTeX Warning: Citation `bar2024' on page 3 undefined on input line 42.\n"
            "LaTeX Warning: Label `sec:dup' multiply defined.\n"
            "LaTeX Warning: Label(s) may have changed. Rerun to get cross-references right.\n"
            "! Undefined control sequence.\n"
            "Output written on paper.pdf (19 pages, 675010 bytes).\n"
        )
        parsed = parse_latex_log(raw_log)
        self.assertEqual(parsed["error_count"], 1)
        self.assertEqual(parsed["overfull_hbox_count"], 1)
        self.assertAlmostEqual(parsed["max_overfull_hbox_pt"], 53.25209, places=5)
        self.assertEqual(parsed["overfull_vbox_count"], 1)
        self.assertEqual(parsed["underfull_hbox_count"], 1)
        self.assertEqual(parsed["undefined_references"], ["sec:foo"])
        self.assertEqual(parsed["undefined_citations"], ["bar2024"])
        self.assertEqual(parsed["multiply_defined_labels"], ["sec:dup"])
        self.assertTrue(parsed["rerun_needed"])
        self.assertEqual(parsed["page_count"], 19)
        self.assertNotIn("acct", json.dumps(parsed))

        blg = parse_bibtex_log("Warning--empty journal in foo2024\nRepeated entry---line 10\n")
        self.assertEqual(blg["warning_count"], 1)
        self.assertEqual(blg["error_count"], 1)

        san = _sanitize_text(f"Path {fake_path} and mail a" + "@" + "b.co")
        self.assertNotIn("acct", san)
        self.assertIn("<redacted_host_path>", san)
        self.assertIn("<redacted_email>", san)

    def test_mocked_2pass_pdflatex_and_bibtex_execution(self) -> None:
        calls: list[list[str]] = []

        class _FakeProc:
            def __init__(self, rc: int = 0, stdout: str = "", stderr: str = "") -> None:
                self.returncode = rc
                self.stdout = stdout
                self.stderr = stderr

        def _fake_run(cmd: list[str], cwd: Path | None = None, **kwargs: object) -> _FakeProc:
            calls.append(list(cmd))
            if "--version" in cmd:
                return _FakeProc(0, "pdfTeX (TeX Live 2025)\n")
            exe = Path(cmd[0]).name
            if exe == "pdflatex":
                stem = Path(cmd[-1]).stem
                assert cwd is not None
                (cwd / f"{stem}.aux").write_text("\\bibdata{refs_pa}\n", encoding="utf-8")
                (cwd / f"{stem}.pdf").write_bytes(b"%PDF-1.4\n")
                (cwd / f"{stem}.log").write_text(
                    "Overfull \\hbox (12.5pt too wide) in paragraph at lines 5--5\n"
                    f"Output written on {stem}.pdf (4 pages, 12345 bytes).\n",
                    encoding="utf-8",
                )
                return _FakeProc(0)
            if exe == "bibtex":
                stem = cmd[-1]
                assert cwd is not None
                (cwd / f"{stem}.blg").write_text("Warning--empty pages in paa\n", encoding="utf-8")
                return _FakeProc(0)
            return _FakeProc(0)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_4paper_repo(root)
            with mock.patch("publication.stage22_portfolio_build.audit_and_build_portfolio.subprocess.run", side_effect=_fake_run):
                report = run_portfolio_audit_and_build(
                    root,
                    pdflatex_bin="/mock/pdflatex",
                    bibtex_bin="/mock/bibtex",
                )
            self.assertEqual(report["summary"]["compiled_tex_count"], 4)
            self.assertEqual(report["summary"]["compiled_tex_ok_count"], 4)
            self.assertEqual(report["summary"]["total_overfull_hboxes"], 4)
            self.assertEqual(report["summary"]["blocker_count"], 0)
            # Confirm each manuscript ran pass1 + bibtex + pass2 (plus 1 version probe).
            pa_res = report["compile_results"]["publication/stage22_paper_a_v2/PAPER_A_V2_MANUSCRIPT.tex"]
            self.assertEqual([p["pass"] for p in pa_res["passes"]], ["pdflatex_pass1", "pdflatex_pass2"])
            self.assertTrue(pa_res["bibtex"]["executed"])
            self.assertEqual(pa_res["bibtex"]["log"]["warning_count"], 1)
            self.assertTrue(any("-no-shell-escape" in c for c in calls))

    def test_live_repo_baseline_syntax_and_v31_integration(self) -> None:
        report = run_portfolio_audit_and_build(REPO_ROOT, skip_compile=True)
        _assert_finite(report)
        paths = {m["rel_path"] for m in report["manuscripts"]}
        self.assertIn("publication/stage22_paper_a_v2/main.tex", paths)
        self.assertIn("publication/stage22_companion_note/main.tex", paths)
        self.assertIn("publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex", paths)
        self.assertIn("publication/stage22_main_ml_v2/main.tex", paths)
        self.assertTrue(report["v31_cross_paper_audit"]["executed"])
        self.assertGreaterEqual(report["v31_cross_paper_audit"]["blocker_count"], 6)
        self.assertFalse(report["summary"]["audit_clean_for_strict"])

        # Confirm strict CLI exits 2 on unpatched repo and zero host username leaks appear.
        with tempfile.TemporaryDirectory() as td:
            out_json = Path(td) / "r.json"
            rc = main(["--repo-root", str(REPO_ROOT), "--out", str(out_json), "--skip-compile", "--strict"])
            self.assertEqual(rc, 2)
            saved = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertEqual(strip_volatile_fields(saved), strip_volatile_fields(report))
            local_user = os.environ.get("USERNAME", "")
            if local_user and (len(local_user) >= 4 or not local_user.isascii()):
                self.assertNotIn(local_user, out_json.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
