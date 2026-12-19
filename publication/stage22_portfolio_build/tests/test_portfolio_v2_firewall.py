"""Unit tests for d12_corpus_policy, d12_firewall, check_cross_paper_consistency_v32, and build_and_audit_v2."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from publication.stage22_portfolio_build import build_and_audit_v2 as bv2
from publication.stage22_portfolio_build import d12_firewall as fw
from publication.stage22_review_v31 import check_cross_paper_consistency_v32 as v32

REPO_ROOT = Path(__file__).resolve().parents[3]


def _write_clean_v2_fixture(root: Path, overrides: dict[str, str] | None = None) -> None:
    """Create a minimal, clean 4-paper v2 fixture repository for fail-closed testing."""
    overrides = overrides or {}
    # Copy FORMAL_THEOREM_MAP_V3.json for dynamic SSOT resolution
    ssot_src = REPO_ROOT / "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json"
    ssot_dst = root / "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V3.json"
    ssot_dst.parent.mkdir(parents=True, exist_ok=True)
    ssot_dst.write_bytes(ssot_src.read_bytes())

    bib_template = (
        "@article{ext2024a,\n  author={Author, Alice},\n  title={Modern External Result},\n"
        "  journal={Journal of Science},\n  year={2024}\n}\n"
        "@article{ext2023b,\n  author={Builder, Bob},\n  title={Second External Study},\n"
        "  journal={Proceedings of Theory},\n  year={2023}\n}\n"
    )
    files: dict[str, str] = {
        "publication/stage22_paper_a_v2/main.tex": (
            "\\documentclass{article}\n\\begin{document}\n"
            "\\section{Formal Theory}\\label{pa:sec}\n"
            "This formal paper verifies 193 approved baseline plus 8 supplemental declarations (201 total) "
            "using constant 0.993574 and cites \\cite{ext2024a,ext2023b} (see Section~\\ref{pa:sec}).\n"
            "\\bibliographystyle{plain}\n\\bibliography{refs}\n\\end{document}\n"
        ),
        "publication/stage22_paper_a_v2/refs.bib": bib_template,
        "publication/stage22_companion_note/main.tex": (
            "\\documentclass{article}\n\\begin{document}\n"
            "\\section{Frozen Interfaces}\\label{cn:sec}\n"
            "This companion note isolates 139 frozen interface theorems independently of empirical benchmarks "
            "and cites \\cite{ext2024a,ext2023b} (Section~\\ref{cn:sec}).\n"
            "\\bibliographystyle{plain}\n\\bibliography{refs}\n\\end{document}\n"
        ),
        "publication/stage22_companion_note/refs.bib": bib_template,
        "publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex": (
            "\\documentclass{article}\n\\begin{document}\n"
            "\\section{Hardware Audit}\\label{pb:sec}\n"
            "This RF benchmark evaluates ORACLE TX 9-16, CTTC, Pluto, POWDER-RENEW, WiSig Days 1-3 odd RX, "
            "LoRa, RadioML, and LV5-ANG-v1.1 with AUROC 0.999171 \\cite{ext2024a,ext2023b} (Section~\\ref{pb:sec}).\n"
            "\\bibliographystyle{plain}\n\\bibliography{references}\n\\end{document}\n"
        ),
        "publication/stage22_paper_b_v2/references.bib": bib_template,
        "publication/stage22_main_ml_v2/main.tex": (
            "\\documentclass{article}\n\\begin{document}\n"
            "\\section{Main ML}\\label{ml:sec}\n"
            "The previously conjectured 3.712x speedup is mathematically refuted on ORACLE TX 1-8 \\cite{ext2024a,ext2023b}.\n"
            "\\begin{table}[t]\n\\caption{Main Benchmark Results}\\label{ml:tab}\n"
            "\\begin{tabular}{ll}\\toprule Method & Score \\\\\\midrule\n"
            "\\texttt{solve\\_sealed\\_table\\_rule\\_host} & 1.000 \\\\\n"
            "Baseline Adapter & 0.875 \\\\\\bottomrule\\end{tabular}\\end{table}\n"
            "See Section~\\ref{ml:sec} and Table~\\ref{ml:tab}.\n"
            "\\bibliographystyle{plain}\n\\bibliography{refs}\n\\end{document}\n"
        ),
        "publication/stage22_main_ml_v2/refs.bib": bib_template,
    }
    files.update(overrides)
    for rel, content in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(content.encode("utf-8"))


class TestD12CorpusPolicyAndFirewall(unittest.TestCase):
    def test_can_cannot_receipt_rules(self) -> None:
        pol = fw.load_corpus_policy()
        self.assertEqual(fw.assert_receipt_respects_can_cannot("main_ml_paper", ["ORACLE_TX_1_8"], pol), [])
        self.assertEqual(
            fw.assert_receipt_respects_can_cannot(
                "paper_b_real_rf", ["ORACLE_TX_9_16", "CTTC_PLUTO_POWDER_RENEW_LORA_RADIOML_LV5", "WISIG_DAYS_1_3_ODD_RX"], pol
            ),
            [],
        )
        self.assertEqual(fw.assert_receipt_respects_can_cannot("stage24_paper_c", ["WISIG_DAY_4_EVEN_RX"], pol), [])
        # Cross-boundary rejections
        self.assertTrue(fw.assert_receipt_respects_can_cannot("main_ml_paper", ["ORACLE_TX_9_16"], pol))
        self.assertTrue(fw.assert_receipt_respects_can_cannot("paper_b_real_rf", ["ORACLE_TX_1_8"], pol))
        self.assertTrue(fw.assert_receipt_respects_can_cannot("paper_b_real_rf", ["WISIG_DAY_4_EVEN_RX"], pol))
        self.assertTrue(fw.assert_receipt_respects_can_cannot("paper_a_formal", ["ORACLE_TX_1_8"], pol))

    def test_rejects_cross_paper_corpus_leaks_and_raw_oracle_serials(self) -> None:
        leak_cases = [
            ("main_ml_paper", "publication/stage22_main_ml_v2/main.tex", "Evaluated on ORACLE TX 9-16 split.", "MAIN_ML_FORBIDS_ORACLE_TX_9_16"),
            ("main_ml_paper", "publication/stage22_main_ml_v2/main.tex", "Evaluated on CTTC archive.", "MAIN_ML_FORBIDS_CTTC"),
            ("main_ml_paper", "publication/stage22_main_ml_v2/main.tex", "Captured via ADALM-PLUTO SDR.", "MAIN_ML_FORBIDS_PLUTO"),
            ("main_ml_paper", "publication/stage22_main_ml_v2/main.tex", "Captured on POWDER-RENEW testbed.", "MAIN_ML_FORBIDS_POWDER_RENEW"),
            ("main_ml_paper", "publication/stage22_main_ml_v2/main.tex", "Tested on WiSig Days 1-3.", "MAIN_ML_FORBIDS_WISIG"),
            ("main_ml_paper", "publication/stage22_main_ml_v2/main.tex", "Trained on LoRa RFFI bursts.", "MAIN_ML_FORBIDS_LORA_RF"),
            ("main_ml_paper", "publication/stage22_main_ml_v2/main.tex", "Tested on RadioML 2018.01A.", "MAIN_ML_FORBIDS_RADIOML"),
            ("main_ml_paper", "publication/stage22_main_ml_v2/main.tex", "Tested on LV5-ANG-v1.1 coax.", "MAIN_ML_FORBIDS_LV5_ANG"),
            ("paper_b_real_rf", "publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex", "Tested on ORACLE TX 1-8 transmitters.", "PAPER_B_FORBIDS_ORACLE_TX_1_8"),
            ("paper_b_real_rf", "publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex", "Evaluated on WiSig Day 4 heldout.", "PAPER_B_FORBIDS_WISIG_DAY4_OR_EVEN_RX"),
            ("paper_b_real_rf", "publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex", "Evaluated on WiSig even RX nodes.", "PAPER_B_FORBIDS_WISIG_DAY4_OR_EVEN_RX"),
            ("paper_b_real_rf", "publication/stage22_paper_b_v2/PAPER_B_V2_MANUSCRIPT.tex", "Raw USRP serial 3123D79 observed.", "D12_RAW_ORACLE_USRP_SERIAL"),
            ("main_ml_paper", "publication/stage22_main_ml_v2/main.tex", "Transmitter serial 3123d52 used.", "D12_RAW_ORACLE_USRP_SERIAL"),
            ("paper_a_formal", "publication/stage22_paper_a_v2/main.tex", "Device 3124E4A tested.", "D12_RAW_ORACLE_USRP_SERIAL"),
            ("paper_a_formal", "publication/stage22_paper_a_v2/main.tex", "Metric 0.999171 reproduced here.", "D12_PAPER_B_METRIC_LEAK"),
        ]
        for role, target_rel, bad_line, expected_rule in leak_cases:
            with self.subTest(role=role, expected_rule=expected_rule):
                with tempfile.TemporaryDirectory() as td:
                    root = Path(td)
                    _write_clean_v2_fixture(root)
                    p = root / target_rel
                    txt = p.read_text(encoding="utf-8").replace("\\end{document}", f"{bad_line}\n\\end{{document}}")
                    p.write_bytes(txt.encode("utf-8"))
                    ms = [{"role": role, "rel_path": target_rel, "format": "tex"}]
                    res = fw.run_d12_firewall(root, ms)
                    self.assertFalse(res["clean"], msg=f"Expected {expected_rule} failure")
                    self.assertIn(expected_rule, res["by_rule"], msg=f"Got rules: {res['by_rule']}")

    def test_bib_d10_and_run_url_and_serial_hygiene(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_clean_v2_fixture(root)
            bib_p = root / "publication/stage22_paper_a_v2/refs.bib"
            bib_p.write_bytes(
                (
                    bib_p.read_text(encoding="utf-8")
                    + "@misc{badref, author={A}, title={Fleet-X 3123d52}, year={2026}, "
                    + "note={https://github.com/org/repo/actions/runs/50456494325}}\n"
                ).encode("utf-8")
            )
            res = fw.run_d12_firewall(
                root, [{"role": "paper_a_formal", "rel_path": "publication/stage22_paper_a_v2/main.tex", "format": "tex"}]
            )
            self.assertFalse(res["clean"])
            self.assertIn("D10_RAW_GITHUB_ACTIONS_RUN_URL", res["by_rule"])
            self.assertIn("D12_RAW_ORACLE_USRP_SERIAL", res["by_rule"])
            self.assertIn("D10_fleet_codename_bib", res["by_rule"])


class TestFailClosedPortfolioBuildV2(unittest.TestCase):
    def test_clean_4paper_v2_fixture_passes_rc0_and_injected_blocker_fails_rc2(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_clean_v2_fixture(root)
            # Clean fixture -> rc == 0
            rc_clean = bv2.main(["--repo-root", str(root), "--mode", "full", "--skip-compile", "--skip-lean-static"])
            self.assertEqual(rc_clean, 0)

            # Inject affirmative D9 overclaim -> fail closed rc == 2
            ml_p = root / "publication/stage22_main_ml_v2/main.tex"
            orig = ml_p.read_text(encoding="utf-8")
            ml_p.write_bytes(
                orig.replace("\\end{document}", "Our architecture achieves a 3.712x speedup on long context.\n\\end{document}").encode("utf-8")
            )
            rc_d9 = bv2.main(["--repo-root", str(root), "--mode", "full", "--skip-compile", "--skip-lean-static"])
            self.assertEqual(rc_d9, 2)

            # Restore and inject raw ORACLE serial -> fail closed rc == 2
            ml_p.write_bytes(
                orig.replace("\\end{document}", "Hardware unit 3123D52 evaluated.\n\\end{document}").encode("utf-8")
            )
            rc_serial = bv2.main(["--repo-root", str(root), "--mode", "full", "--skip-compile", "--skip-lean-static"])
            self.assertEqual(rc_serial, 2)

            # Restore and inject broken citation -> fail closed rc == 2
            ml_p.write_bytes(
                orig.replace("\\end{document}", "Missing cite \\cite{nonexistent2026}.\n\\end{document}").encode("utf-8")
            )
            rc_cite = bv2.main(["--repo-root", str(root), "--mode", "full", "--skip-compile", "--skip-lean-static"])
            self.assertEqual(rc_cite, 2)

    def test_v1_fallback_retired_when_v2_missing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _write_clean_v2_fixture(root)
            (root / "publication/stage22_paper_a_v2/main.tex").unlink()
            # Even if a legacy V1 file exists, v2 build MUST fail closed!
            v1_p = root / "publication/stage22_paper_a_theory/PAPER_A_MANUSCRIPT.tex"
            v1_p.parent.mkdir(parents=True, exist_ok=True)
            v1_p.write_bytes(b"\\documentclass{article}\\begin{document}Legacy\\end{document}\n")
            rc = bv2.main(["--repo-root", str(root), "--mode", "day0", "--skip-compile", "--skip-lean-static"])
            self.assertEqual(rc, 2)

    def test_live_repo_day0_passes_and_full_fails_closed_on_wave_b_blockers(self) -> None:
        rep_day0 = bv2.run_build_and_audit_v2(REPO_ROOT, mode="day0", compile_tex=False)
        self.assertTrue(rep_day0["summary"]["passed"], msg=f"Day-0 blockers: {rep_day0['blockers']}")
        self.assertEqual(rep_day0["summary"]["exit_code"], 0)
        self.assertEqual(rep_day0["summary"]["ssot_total_verified"], 201)
        self.assertTrue(rep_day0["summary"]["lean_static_audit_passed"])

        rep_full = bv2.run_build_and_audit_v2(REPO_ROOT, mode="full", compile_tex=False)
        self.assertFalse(rep_full["summary"]["passed"])
        self.assertEqual(rep_full["summary"]["exit_code"], 2)
        self.assertIn("V32-PENDING-CLAIMS", rep_full["summary"]["blocker_ids"])


if __name__ == "__main__":
    unittest.main()
