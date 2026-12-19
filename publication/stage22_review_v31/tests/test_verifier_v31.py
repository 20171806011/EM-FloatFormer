"""Unit test suite for Publication Consistency & Epistemic Verifier v3.1."""

from __future__ import annotations

import json
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from publication.stage22_review_v31 import (
    ALLOWED_LEAN_AXIOMS,
    BASE_CI_VERIFIED_THEOREM_COUNT,
    CIStatus,
    MIN_BASELINE_BLOCKERS,
)
from publication.stage22_review_v31.check_cross_paper_consistency_v31 import (
    dump_canonical_json,
    main,
    run_audit_v31,
)

REPO_ROOT = Path(__file__).resolve().parents[3]


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))


def _clean_bib(prefix: str) -> str:
    return (
        "\\begin{thebibliography}{4}\n"
        f"\\bibitem{{{prefix}a}} A.~Author, ``Recent coherent result,'' Journal, 2023.\n"
        f"\\bibitem{{{prefix}b}} B.~Author, ``Gauge-invariant evaluation,'' Conference, 2024.\n"
        f"\\bibitem{{{prefix}c}} C.~Author, ``Modern signal audit,'' Transactions, 2025.\n"
        f"\\bibitem{{stage_internal_{prefix}}} EM-FloatFormer archive supplement, 2025.\n"
        "\\end{thebibliography}\n"
    )


def _create_clean_fixture(root: Path, *, paper_a_theorem_count: int = 177) -> None:
    ev_rows = [
        {
            "claim_id": "SYNTH_OBS_1",
            "status": "OBSERVED",
            "value": 1.0,
            "numerator": 64,
            "source_artifact": "results/synth.json",
            "source_sha256": "0" * 64,
        },
        {
            "claim_id": "FORMAL_CORE",
            "status": "FORMALLY_PROVED",
            "value": paper_a_theorem_count,
            "numerator": paper_a_theorem_count,
            "source_artifact": "formal/Core.lean",
            "source_sha256": "1" * 64,
        },
    ]
    _write(
        root / "research/stage22_evidence/evidence.jsonl",
        "".join(json.dumps(r, sort_keys=True) + "\n" for r in ev_rows),
    )
    _write(
        root / "research/stage22_evidence/CLAIM_LEDGER.md",
        "# Claim Ledger\n\n"
        "| Claim ID | Track | Status |\n"
        "| :--- | :--- | :--- |\n"
        "| `SYNTH_OBS_1` | Core | `OBSERVED` |\n"
        "| `FORMAL_CORE` | Formal | `FORMALLY_PROVED` |\n",
    )
    _write(
        root / "research/stage22_evidence/FORMAL_THEOREM_MAP.json",
        json.dumps(
            {
                "files": [
                    {
                        "file_path": "formal/Core.lean",
                        "ci_status": CIStatus.VERIFIED_IN_CLOUD_CI.value,
                        "public_theorem_count": BASE_CI_VERIFIED_THEOREM_COUNT,
                    }
                ]
            },
            indent=2,
        )
        + "\n",
    )

    _write(
        root / "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex",
        "\\documentclass{article}\n"
        "\\title{Formal Theory of Coherent Gauge Bounds}\n"
        "\\begin{document}\n"
        "\x5cmaketitle\n"
        f"\\begin{{abstract}}We verify {paper_a_theorem_count} theorems in Cloud CI.\\end{{abstract}}\n"
        "\\section{Identifiability}\n"
        "\\begin{theorem}[Two-Witness Bound, 21-A]\\label{thm:pa_21a} Statement.\\end{theorem}\n"
        "\\includegraphics{fig_pa1.pdf}\n"
        "\\begin{table}\\caption{Formal Summary}\\label{tab:pa1}\n"
        "\x5cbegin{tabular}{ll}\x5cmidrule Theorem & Status \x5c\x5c 21-A & Verified \x5c\x5c \x5cbottomrule\x5cend{tabular}\n"
        "\\end{table}\n"
        + _clean_bib("pa")
        + "\\end{document}\n",
    )
    _write(root / "publication/stage22_paper_a_theory/fig_pa1.pdf", "PDF-PA1")

    _write(
        root / "publication/stage22_companion_note/COMPANION_NOTE_MANUSCRIPT.tex",
        "\\documentclass{article}\n"
        "\\title{Frozen-Host Geometric Obstructions Note}\n"
        "\\begin{document}\n"
        "\x5cmaketitle\n"
        "\\begin{abstract}Companion non-LoRA theoretical note covering frozen interfaces.\\end{abstract}\n"
        "\\subsection{C1: RMSNorm Saturation}\n"
        "\\begin{theorem}[RMSNorm Ray Bound, Stage12Math.C1]\\label{thm:cn_c1} Statement.\\end{theorem}\n"
        "\\includegraphics{fig_cn1.pdf}\n"
        "\\begin{table}\\caption{Companion Summary}\\label{tab:cn1}\n"
        "\x5cbegin{tabular}{ll}\x5cmidrule Module & Theorems \x5c\x5c C1 & 38 \x5c\x5c \x5cbottomrule\x5cend{tabular}\n"
        "\\end{table}\n"
        + _clean_bib("cn")
        + "\\end{document}\n",
    )
    _write(root / "publication/stage22_companion_note/fig_cn1.pdf", "PDF-CN1")

    _write(
        root / "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex",
        "\\documentclass{article}\n"
        "\\title{Two-Level Anti-Shortcut Audit on Real RF Archives}\n"
        "\\begin{document}\n"
        "\x5cmaketitle\n"
        "\\begin{abstract}Audit of offline SDR archives with full disclosures.\\end{abstract}\n"
        "\\section{Replay}\n"
        "\\includegraphics{fig_pb1.pdf}\n"
        "\\begin{table}\\caption{RF Corpus Summary}\\label{tab:pb1}\n"
        "\x5cbegin{tabular}{ll}\x5cmidrule Corpus & Metric \x5c\x5c Archive & 0.999 \x5c\x5c \x5cbottomrule\x5cend{tabular}\n"
        "\\end{table}\n"
        + _clean_bib("pb")
        + "\\end{document}\n",
    )
    _write(root / "publication/stage22_paper_b_hardware/fig_pb1.pdf", "PDF-PB1")

    _write(
        root / "publication/stage22_main_ml/MAIN_ML_MANUSCRIPT.tex",
        "\\documentclass{article}\n"
        "\\title{Empirical Evaluation of Hybrid Signal Reasoning}\n"
        "\\begin{document}\n"
        "\x5cmaketitle\n"
        "\\begin{abstract}Controlled evaluation across open-spec and closed benchmarks.\\end{abstract}\n"
        "\\section{Results}\n"
        "\\includegraphics{fig_ml1.pdf}\n"
        "\\begin{table}\\caption{Main 1A and 1B-T Benchmark Results}\\label{tab:ml1}\n"
        "\\begin{tabular}{ll}\\midrule\n"
        "solve_sealed_table_rule_host & 1.000 \\\\\n"
        "Candidate Model & 0.950 \\\\\n"
        "\x5cbottomrule\x5cend{tabular}\n"
        "\\end{table}\n"
        + _clean_bib("ml")
        + "\\end{document}\n",
    )
    _write(root / "publication/stage22_main_ml/fig_ml1.pdf", "PDF-ML1")


def _append_to_paper_a(root: Path, snippet: str) -> None:
    p = root / "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex"
    txt = p.read_text(encoding="utf-8")
    p.write_bytes(txt.replace("\\section{Identifiability}", f"\\section{{Identifiability}}\n{snippet}").encode("utf-8"))


def _append_to_main_ml(root: Path, snippet: str) -> None:
    p = root / "publication/stage22_main_ml/MAIN_ML_MANUSCRIPT.tex"
    txt = p.read_text(encoding="utf-8")
    p.write_bytes(txt.replace("\\section{Results}", f"\\section{{Results}}\n{snippet}").encode("utf-8"))


class TestVerifierV31(unittest.TestCase):
    def test_baseline_repo_catches_at_least_six_blockers_and_revokes_camera_ready(self) -> None:
        payload = run_audit_v31(REPO_ROOT, strict_submission=True)
        # Ensure strictly finite JSON serializes cleanly
        serialized = dump_canonical_json(payload)
        self.assertIn('"schema_version": "stage22_cross_paper_audit_v31"', serialized)

        summary = payload["summary"]
        self.assertGreaterEqual(summary["blocker_count"], MIN_BASELINE_BLOCKERS)
        self.assertTrue(summary["meets_min_baseline_blocker_threshold"])
        self.assertTrue(summary["camera_ready_pass_revoked"])
        self.assertFalse(summary["submission_ready"])
        self.assertEqual(summary["strict_submission_exit_code"], 2)
        self.assertEqual(summary["verdict"], "WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY (7_PENDING)")
        self.assertEqual(summary["allowed_ci_verified_theorem_count"], 177)

        blocker_ids = {b["blocker_id"] for b in payload["blockers"]}
        self.assertIn("V31-PENDING-CLAIMS", blocker_ids)
        self.assertIn("V31-STALE-CAMERA-READY-BADGE", blocker_ids)
        self.assertIn("V31-LEAN-INFLATION", blocker_ids)
        self.assertIn("V31-D9-BANNED-OVERCLAIMS", blocker_ids)
        self.assertIn("V31-D10-INTERNAL-TOKEN-LEAKS", blocker_ids)
        self.assertIn("V31-D11-BIBLIOGRAPHY-FRESHNESS", blocker_ids)
        self.assertIn("V31-D12-PORTFOLIO-OVERLAP-OR-RULEHOST", blocker_ids)

        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "audit.json"
            rc = main(["--repo-root", str(REPO_ROOT), "--out", str(out), "--strict-submission"])
            self.assertEqual(rc, 2)

    def test_clean_synthetic_fixture_passes_strict_mode(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            out = root / "out.json"
            rc = main(["--repo-root", str(root), "--out", str(out), "--strict-submission"])
            self.assertEqual(rc, 0)
            payload = json.loads(out.read_text(encoding="utf-8"))
            self.assertEqual(payload["summary"]["verdict"], "SUBMISSION_READY_PASS")
            self.assertEqual(payload["summary"]["blocker_count"], 0)
            self.assertTrue(payload["summary"]["submission_ready"])
            self.assertFalse(payload["summary"]["camera_ready_pass_revoked"])

    def test_pending_claim_revokes_camera_ready_and_exits_nonzero(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            ev_path = root / "research/stage22_evidence/evidence.jsonl"
            ev_path.write_bytes(
                (
                    ev_path.read_text(encoding="utf-8")
                    + json.dumps(
                        {
                            "claim_id": "Stage22_BLIND64",
                            "status": "PENDING",
                            "value": None,
                            "numerator": None,
                            "source_artifact": None,
                            "source_sha256": None,
                        }
                    )
                    + "\n"
                ).encode("utf-8")
            )
            ld_path = root / "research/stage22_evidence/CLAIM_LEDGER.md"
            ld_path.write_bytes(
                (ld_path.read_text(encoding="utf-8") + "| `Stage22_BLIND64` | Blind | `PENDING` |\n").encode("utf-8")
            )
            _write(
                root / "publication/stage22_review/cross_paper_audit.json",
                json.dumps({"summary": {"verdict": "CAMERA_READY_PASS"}}) + "\n",
            )
            payload = run_audit_v31(root, strict_submission=True)
            self.assertEqual(payload["summary"]["verdict"], "WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY (1_PENDING)")
            self.assertEqual(payload["summary"]["strict_submission_exit_code"], 2)
            ids = {b["blocker_id"] for b in payload["blockers"]}
            self.assertIn("V31-PENDING-CLAIMS", ids)
            self.assertIn("V31-STALE-CAMERA-READY-BADGE", ids)

    def test_pending_drift_and_nonnull_fields_caught(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            ev_path = root / "research/stage22_evidence/evidence.jsonl"
            ev_path.write_bytes(
                (
                    ev_path.read_text(encoding="utf-8")
                    + json.dumps(
                        {
                            "claim_id": "Stage22A_CF64",
                            "status": "PENDING",
                            "value": 0.5,
                            "numerator": None,
                            "source_artifact": None,
                            "source_sha256": None,
                        }
                    )
                    + "\n"
                ).encode("utf-8")
            )
            payload = run_audit_v31(root, strict_submission=True)
            ids = {b["blocker_id"] for b in payload["blockers"]}
            self.assertIn("V31-PENDING-NONNULL-FIELDS", ids)
            self.assertIn("V31-LEDGER-EVIDENCE-DRIFT", ids)

    def test_lean_inflation_and_ci_enum_177_to_185_gating(self) -> None:
        # 1. Abstract inflation (519, 29,991, 342 STATIC_ONLY)
        for bad_text in (
            "519 public declarations",
            "29,991 physical LOC",
            "342 STATIC_ONLY declarations",
        ):
            with self.subTest(abstract_inflation=bad_text):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    _create_clean_fixture(root)
                    p = root / "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex"
                    p.write_bytes(
                        p.read_text(encoding="utf-8")
                        .replace("177 theorems in Cloud CI.", f"177 theorems and {bad_text}.")
                        .encode("utf-8")
                    )
                    payload = run_audit_v31(root, strict_submission=True)
                    self.assertIn("V31-LEAN-INFLATION", {b["blocker_id"] for b in payload["blockers"]})

        # 2. Claiming 185 without green Cloud-CI URL fails
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root, paper_a_theorem_count=185)
            payload = run_audit_v31(root, strict_submission=True)
            self.assertEqual(payload["summary"]["allowed_ci_verified_theorem_count"], 177)
            rules = {v["rule"] for v in payload["checks"]["lean_inflation_and_ci_enum"]["violations"]}
            self.assertIn("LEAN_PREMATURE_185_CLAIM", rules)

        # 3. Bad CI registry URL rejected
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root, paper_a_theorem_count=185)
            reg = root / "ci_reg.json"
            _write(
                reg,
                json.dumps(
                    {
                        "module": "research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean",
                        "ci_status": CIStatus.CLOUD_CI_UNWRAP_GREEN.value,
                        "ci_run_url": "https://example.org/not-github-actions",
                        "conclusion": "success",
                        "warning_as_error": True,
                        "banned_token_hits": 0,
                        "public_theorem_count": 8,
                        "axioms": list(ALLOWED_LEAN_AXIOMS),
                    }
                ),
            )
            payload = run_audit_v31(root, strict_submission=True, ci_registry_path=reg)
            ids = {b["blocker_id"] for b in payload["blockers"]}
            self.assertIn("V31-INVALID-UNWRAP-CI-REGISTRY", ids)
            self.assertEqual(payload["summary"]["allowed_ci_verified_theorem_count"], 177)

        # 4. Valid green Cloud-CI URL unlocks 185 and passes cleanly
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root, paper_a_theorem_count=185)
            reg = root / "ci_reg.json"
            _write(
                reg,
                json.dumps(
                    {
                        "module": "research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean",
                        "ci_status": CIStatus.CLOUD_CI_UNWRAP_GREEN.value,
                        "ci_run_url": "https://github.com/example-org/EM-FloatFormer/actions/runs/50999999999",
                        "conclusion": "success",
                        "warning_as_error": True,
                        "banned_token_hits": 0,
                        "public_theorem_count": 8,
                        "axioms": list(ALLOWED_LEAN_AXIOMS),
                    }
                ),
            )
            payload = run_audit_v31(root, strict_submission=True, ci_registry_path=reg)
            self.assertEqual(payload["summary"]["allowed_ci_verified_theorem_count"], 185)
            self.assertEqual(payload["summary"]["verdict"], "SUBMISSION_READY_PASS")

        # 5. Invalid ci_status enum rejected
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            _write(
                root / "research/stage22_evidence/FORMAL_THEOREM_MAP.json",
                json.dumps(
                    {
                        "files": [
                            {
                                "file_path": "formal/Core.lean",
                                "ci_status": "MADE_UP_GREEN",
                                "public_theorem_count": 177,
                            }
                        ]
                    }
                ),
            )
            payload = run_audit_v31(root, strict_submission=True)
            self.assertIn("V31-INVALID-CI-STATUS-ENUM", {b["blocker_id"] for b in payload["blockers"]})

    def test_d9_every_banned_overclaim_caught_individually(self) -> None:
        cases = [
            ("We observe a 3.712x attention speedup.", "D9_attn_speedup_3p712x"),
            ("Stage-1 Proto-Grokking explains convergence.", "D9_proto_grokking"),
            ("Our model gains 7x PHASE accuracy.", "D9_7x_phase"),
            ("Shuffle drop shows 16.3x accuracy lift.", "D9_16p3x_overclaim"),
            ("The query-level p-value = 0.002 rejects the null.", "D9_query_level_pvalue"),
            ("The aggregate p-value <= 0.01 supports our claim.", "D9_query_level_pvalue"),
            ("Across 1,920 paired queries, delta = -0.002 (p = 0.917).", "D9_query_level_pvalue"),
        ]
        for snippet, expected_rule in cases:
            with self.subTest(snippet=snippet):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    _create_clean_fixture(root)
                    _append_to_main_ml(root, snippet)
                    payload = run_audit_v31(root, strict_submission=True)
                    d9 = payload["checks"]["D9_banned_overclaims"]
                    self.assertFalse(d9["clean"])
                    self.assertIn(expected_rule, d9["by_rule"])

        # Root-clustered qualifier allows paired-query reporting
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            _append_to_main_ml(root, "Across 1,920 paired queries, root-clustered p = 0.04.")
            payload = run_audit_v31(root, strict_submission=True)
            self.assertTrue(payload["checks"]["D9_banned_overclaims"]["clean"])

    def test_d10_every_internal_token_caught_individually(self) -> None:
        fake_win_path = chr(67) + ":" + chr(92) + "SampleRoot" + chr(92) + "work"
        fake_posix_path = "/" + "h" + "ome" + "/alice/repo"
        fake_email = "researcher" + "@" + "example.org"
        cases = [
            ("Reviewed by Fleet-R auditors.", "D10_fleet_codename"),
            ("Consulted Dot2API packet 57.", "D10_dot2api_or_internal_tag"),
            ("Executed on colab L4 runtime.", "D10_colab"),
            ("CU balance dropped to 2430.99.", "D10_cu_balance"),
            ("Anchored at commit ea054e42.", "D10_raw_commit_sha"),
            (f"Saved at {fake_win_path}.", "D10_host_path"),
            (f"Mounted from {fake_posix_path}.", "D10_host_path"),
            (f"Contact {fake_email}.", "D10_email"),
        ]
        for snippet, expected_rule in cases:
            with self.subTest(rule=expected_rule):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    _create_clean_fixture(root)
                    _append_to_paper_a(root, snippet)
                    payload = run_audit_v31(root, strict_submission=True)
                    d10 = payload["checks"]["D10_internal_tokens"]
                    self.assertFalse(d10["clean"])
                    self.assertIn(expected_rule, d10["by_rule"])

        # Runtime OS username scrub test
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            _append_to_paper_a(root, "Prepared by SynthTestOperator yesterday.")
            with mock.patch.dict(os.environ, {"USERNAME": "SynthTestOperator"}):
                payload = run_audit_v31(root, strict_submission=True)
            d10 = payload["checks"]["D10_internal_tokens"]
            self.assertFalse(d10["clean"])
            self.assertIn("D10_local_username", d10["by_rule"])

    def test_d11_bibliography_freshness_and_external_ratio(self) -> None:
        # 1. Stale external bibliography (even with 2026 internal self-preprint!)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            p = root / "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex"
            txt = p.read_text(encoding="utf-8")
            old_bib = (
                "\\begin{thebibliography}{4}\n"
                "\\bibitem{e1} A.~One, ``Old,'' Journal, 2015.\n"
                "\\bibitem{e2} B.~Two, ``Older,'' Journal, 2019.\n"
                "\\bibitem{e3} C.~Three, ``Last old,'' Journal, 2021.\n"
                "\\bibitem{stage_self} EM-FloatFormer preprint, 2026.\n"
                "\\end{thebibliography}\n"
            )
            txt = txt.replace(_clean_bib("pa"), old_bib)
            p.write_bytes(txt.encode("utf-8"))
            payload = run_audit_v31(root, strict_submission=True)
            rules = {v["rule"] for v in payload["checks"]["D11_bibliography_freshness"]["violations"]}
            self.assertIn("D11_stale_bibliography", rules)
            self.assertNotIn("D11_low_external_ratio", rules)

        # 2. Low external ratio (< 65%)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            p = root / "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex"
            txt = p.read_text(encoding="utf-8")
            low_ext = (
                "\\begin{thebibliography}{4}\n"
                "\\bibitem{e1} A.~One, ``Recent,'' Journal, 2024.\n"
                "\\bibitem{e2} B.~Two, ``Recent2,'' Journal, 2025.\n"
                "\\bibitem{stage_i1} EM-FloatFormer internal note A, 2025.\n"
                "\\bibitem{stage_i2} EM-FloatFormer internal note B, 2026.\n"
                "\\end{thebibliography}\n"
            )
            txt = txt.replace(_clean_bib("pb"), low_ext)
            p.write_bytes(txt.encode("utf-8"))
            payload = run_audit_v31(root, strict_submission=True)
            rules = {v["rule"] for v in payload["checks"]["D11_bibliography_freshness"]["violations"]}
            self.assertIn("D11_low_external_ratio", rules)

    def test_d12_every_overlap_and_rulehost_violation_caught_individually(self) -> None:
        # 1. Paper A includes Stage12Math.C1..C5
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            _append_to_paper_a(root, "\\subsection{C1: RMSNorm Saturation}\n")
            payload = run_audit_v31(root, strict_submission=True)
            self.assertIn(
                "D12_paper_a_includes_stage12_c1_c5",
                payload["checks"]["D12_portfolio_zero_overlap"]["by_rule"],
            )

        # 2. Shared main theorem ID across Paper A and Main ML
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            _append_to_main_ml(root, "\\begin{theorem}[Repeated, 21-A] Duplicated.\\end{theorem}\n")
            payload = run_audit_v31(root, strict_submission=True)
            self.assertIn(
                "D12_shared_main_theorem_id",
                payload["checks"]["D12_portfolio_zero_overlap"]["by_rule"],
            )

        # 3. Prior Zenodo preprint theorem overlap
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            _append_to_paper_a(
                root,
                "\\begin{theorem}[What survives a destructive read, Z02-Thm1] Overlap.\\end{theorem}\n",
            )
            payload = run_audit_v31(root, strict_submission=True)
            self.assertIn(
                "D12_prior_zenodo_theorem_overlap",
                payload["checks"]["D12_portfolio_zero_overlap"]["by_rule"],
            )

        # 4. Shared figure stem across Paper A and Paper B
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            _write(root / "publication/stage22_paper_b_hardware/fig_pa1.pdf", "DIFF-BYTES")
            p = root / "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex"
            p.write_bytes(p.read_text(encoding="utf-8").replace("fig_pb1.pdf", "fig_pa1.pdf").encode("utf-8"))
            payload = run_audit_v31(root, strict_submission=True)
            self.assertIn(
                "D12_shared_figure",
                payload["checks"]["D12_portfolio_zero_overlap"]["by_rule"],
            )

        # 5. Shared figure SHA-256 even with distinct filenames
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            _write(root / "publication/stage22_paper_b_hardware/fig_pb1.pdf", "PDF-PA1")
            payload = run_audit_v31(root, strict_submission=True)
            self.assertIn(
                "D12_shared_figure",
                payload["checks"]["D12_portfolio_zero_overlap"]["by_rule"],
            )

        # 6. Shared primary table label across two roles
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            p = root / "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex"
            p.write_bytes(p.read_text(encoding="utf-8").replace("tab:pb1", "tab:pa1").encode("utf-8"))
            payload = run_audit_v31(root, strict_submission=True)
            self.assertIn(
                "D12_shared_primary_table",
                payload["checks"]["D12_portfolio_zero_overlap"]["by_rule"],
            )

        # 7. Shared table content fingerprint across renamed tables
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            dup_rows = (
                "ConditionAlpha & 0.912345 & 0.881122 \\\\\n"
                "ConditionBeta & 0.774411 & 0.663322 \\\\\n"
            )
            pa = root / "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex"
            pb = root / "publication/stage22_paper_b_hardware/PAPER_B_MANUSCRIPT.tex"
            pa.write_bytes(
                pa.read_text(encoding="utf-8").replace("Theorem & Status \\\\ 21-A & Verified \\\\", dup_rows).encode("utf-8")
            )
            pb.write_bytes(
                pb.read_text(encoding="utf-8").replace("Corpus & Metric \\\\ Archive & 0.999 \\\\", dup_rows).encode("utf-8")
            )
            payload = run_audit_v31(root, strict_submission=True)
            self.assertIn(
                "D12_shared_primary_table",
                payload["checks"]["D12_portfolio_zero_overlap"]["by_rule"],
            )

        # 8. RuleHost missing from Row 0 (even if placed on Row 1!)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _create_clean_fixture(root)
            ml = root / "publication/stage22_main_ml/MAIN_ML_MANUSCRIPT.tex"
            ml.write_bytes(
                ml.read_text(encoding="utf-8")
                .replace(
                    "solve_sealed_table_rule_host & 1.000 \\\\\nCandidate Model & 0.950 \\\\",
                    "Candidate Model & 0.950 \\\\\nsolve_sealed_table_rule_host & 1.000 \\\\",
                )
                .encode("utf-8")
            )
            payload = run_audit_v31(root, strict_submission=True)
            self.assertIn(
                "D12_missing_rule_host_row0",
                payload["checks"]["D12_portfolio_zero_overlap"]["by_rule"],
            )


if __name__ == "__main__":
    unittest.main()
