"""Unit and poison-pill tests for publication/stage22_main_ml_v2/."""

from __future__ import annotations

import hashlib
import importlib.util
import sys
import unittest
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parent.parent
CHECKER_PATH = PKG_DIR / "check_main_ml_v2.py"

SPEC = importlib.util.spec_from_file_location("check_main_ml_v2", CHECKER_PATH)
assert SPEC is not None and SPEC.loader is not None
checker = importlib.util.module_from_spec(SPEC)
sys.modules["check_main_ml_v2"] = checker
SPEC.loader.exec_module(checker)


class TestMainMLV2Package(unittest.TestCase):
    def test_full_package_passes(self) -> None:
        errs = checker.run_all_checks(PKG_DIR, check_sums=True)
        self.assertEqual(errs, [], msg="\n".join(errs))

    def test_external_ref_count_and_no_duplicates(self) -> None:
        bib_text = (PKG_DIR / "refs.bib").read_text(encoding="utf-8")
        entries, errs = checker.parse_bib_entries(bib_text)
        self.assertEqual(errs, [])
        ext_22_26 = [
            k for k, yr in entries.items()
            if k not in checker.COMPANION_BIB_KEYS and 2022 <= yr <= 2026
        ]
        self.assertGreaterEqual(len(ext_22_26), 45)
        self.assertEqual(len(ext_22_26), 76)

    def test_poison_pill_rejects_missing_row_zero(self) -> None:
        tex = (PKG_DIR / "main.tex").read_text(encoding="utf-8")
        bib = (PKG_DIR / "refs.bib").read_text(encoding="utf-8")
        bad = tex.replace(r"\RowZero{Closed-DSL 5/5 ($100\%$)}{Exact ceiling comparator}", "bad & 0 & 0 & 0 \\\\", 1)
        errs = checker.verify_main_tex_and_bib(bad, bib)
        self.assertTrue(any("tab:1a" in e and "RowZero" in e for e in errs), msg=str(errs))

    def test_poison_pill_rejects_internal_leak(self) -> None:
        tex = (PKG_DIR / "main.tex").read_text(encoding="utf-8")
        bib = (PKG_DIR / "refs.bib").read_text(encoding="utf-8")
        bad = tex.replace("Anonymous Authors", "Dot2API Astra Anonymous")
        errs = checker.verify_main_tex_and_bib(bad, bib)
        self.assertTrue(any("Dot2API" in e for e in errs), msg=str(errs))

    def test_poison_pill_rejects_non_wave_b_pending(self) -> None:
        tex = (PKG_DIR / "main.tex").read_text(encoding="utf-8")
        bib = (PKG_DIR / "refs.bib").read_text(encoding="utf-8")
        bad = tex + "\n\\PENDING{TBD_FAKE}\n"
        errs = checker.verify_main_tex_and_bib(bad, bib)
        self.assertTrue(any("WAVE_B_" in e for e in errs), msg=str(errs))

    def test_poison_pill_rejects_crlf_and_non_finite_json(self) -> None:
        _, crlf_errs = checker.check_text_hygiene("sample.tex", b"hello\r\nworld\n")
        self.assertTrue(any("CRLF" in e for e in crlf_errs))
        _, nan_errs = checker.check_text_hygiene("sample.json", b'{"x": NaN}\n')
        self.assertTrue(any("non-finite" in e for e in nan_errs))

    def test_poison_pill_rejects_unescaped_amp(self) -> None:
        errs = checker.check_latex_balance("\\begin{document}\nA & B\n\\end{document}\n")
        self.assertTrue(any("unescaped '&'" in e for e in errs))

    def test_sha256_integrity_helper(self) -> None:
        raw = (PKG_DIR / "main.tex").read_bytes()
        self.assertNotIn(b"\r", raw)
        self.assertEqual(len(hashlib.sha256(raw).hexdigest()), 64)


if __name__ == "__main__":
    unittest.main()
