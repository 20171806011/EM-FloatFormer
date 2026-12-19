"""Unit and hygiene tests for publication/stage22_figures_kit/."""

from __future__ import annotations

import hashlib
import json
import math
import re
import struct
import sys
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path

PKG_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = PKG_DIR.parents[1]
FIG_DIR = PKG_DIR / "figures"
MANIFEST_PATH = PKG_DIR / "figures_manifest.json"
SUMS_PATH = PKG_DIR / "SHA256SUMS"
PB_V2_FIG_DIR = REPO_ROOT / "publication" / "stage22_paper_b_v2" / "figures"

EXPECTED_STEMS = (
    "fig_a1_k4_subset_leakage_map",
    "fig_a2_cfo_alias_and_em2_contraction",
    "fig_m1_c63_vs_352_and_memorizer_trap",
    "fig_m2_l4_roofline_and_speedup",
    "fig_m3_three_barrier_factorization",
    "fig_m4_bcont_c5_clip_hijack_and_pgf",
)


def _build_forbidden_patterns() -> list[tuple[str, re.Pattern[str]]]:
    """Construct portable-hygiene regexes without literal host path tokens."""
    bs = chr(92)
    col = chr(58)
    at = chr(64)
    # Windows drive root pattern: [A-Za-z]:\ followed by word char
    win_drive = r"\b[A-Za-z]" + re.escape(col + bs) + r"[A-Za-z0-9_]"
    # User profile directories built dynamically
    u_word = "".join(["U", "s", "e", "r", "s"])
    h_word = "".join(["h", "o", "m", "e"])
    win_users = re.escape(bs + u_word + bs)
    posix_users = "/" + u_word + "/[A-Za-z0-9_.-]+"
    posix_home = "/" + h_word + "/[A-Za-z0-9_.-]+"
    # Email pattern built dynamically
    email_pat = r"[A-Za-z0-9._%+-]+" + re.escape(at) + r"[A-Za-z0-9.-]+\.[A-Za-z]{2,}"
    return [
        ("win_drive", re.compile(win_drive)),
        ("win_user_dir", re.compile(win_users, re.IGNORECASE)),
        ("posix_user_dir", re.compile(posix_users)),
        ("posix_home_dir", re.compile(posix_home)),
        ("email", re.compile(email_pat)),
    ]


def _parse_strict_json(path: Path) -> dict:
    def _bad_const(token: str) -> None:
        raise ValueError(f"Non-finite JSON constant rejected: {token}")

    with path.open("r", encoding="utf-8") as fh:
        return json.load(fh, parse_constant=_bad_const)


def _read_png_ihdr(path: Path) -> tuple[int, int]:
    raw = path.read_bytes()
    if raw[:8] != b"\x89PNG\r\n\x1a\n":
        raise AssertionError(f"Invalid PNG signature in {path.name}")
    length, chunk_type = struct.unpack(">I4s", raw[8:16])
    if chunk_type != b"IHDR" or length != 13:
        raise AssertionError(f"Malformed PNG IHDR in {path.name}")
    width, height = struct.unpack(">II", raw[16:24])
    return width, height


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


class TestFiguresKit(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if str(PKG_DIR) not in sys.path:
            sys.path.insert(0, str(PKG_DIR))
        import generate_all_figures as gen

        cls.gen = gen
        cls.manifest = _parse_strict_json(MANIFEST_PATH)

    def test_exact_12_outputs_and_zero_overlap(self) -> None:
        files = sorted(p.name for p in FIG_DIR.iterdir() if p.is_file())
        expected = sorted(
            f"{stem}.{ext}" for stem in EXPECTED_STEMS for ext in ("png", "svg")
        )
        self.assertEqual(files, expected)
        if PB_V2_FIG_DIR.exists():
            pb_names = {p.name for p in PB_V2_FIG_DIR.iterdir() if p.is_file()}
            self.assertEqual(set(files) & pb_names, set())
        self.assertFalse(self.manifest["overlap_with_paper_b_v2_figures"])
        self.assertFalse(self.manifest["fabricated_wave_b_values"])

    def test_png_validity_and_resolution(self) -> None:
        for stem in EXPECTED_STEMS:
            png_path = FIG_DIR / f"{stem}.png"
            w, h = _read_png_ihdr(png_path)
            self.assertGreaterEqual(w, 2400, f"{stem}.png width too low: {w}")
            self.assertGreaterEqual(h, 900, f"{stem}.png height too low: {h}")
            self.assertGreater(png_path.stat().st_size, 50_000)

    def test_svg_vector_xml_and_determinism(self) -> None:
        for stem in EXPECTED_STEMS:
            svg_path = FIG_DIR / f"{stem}.svg"
            raw = svg_path.read_bytes()
            self.assertNotIn(b"\r", raw, f"{stem}.svg contains CR")
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"{stem}.svg has BOM")
            tree = ET.parse(svg_path)
            root = tree.getroot()
            self.assertIn("svg", root.tag)
            self.assertIn("viewBox", root.attrib)
            txt = raw.decode("utf-8")
            self.assertNotIn("<dc:date>", txt)
            self.assertNotIn("<image ", txt)
            self.assertIn("<text ", txt)
            self.assertIn("<path ", txt)

    def test_manifest_matches_disk_and_exact_math(self) -> None:
        self.assertEqual(self.manifest["figure_count"], 6)
        self.assertEqual(self.manifest["artifact_count"], 12)
        by_stem = {r["stem"]: r for r in self.manifest["figures"]}
        self.assertEqual(set(by_stem.keys()), set(EXPECTED_STEMS))

        for stem, rec in by_stem.items():
            png_p = PKG_DIR / rec["png"]
            svg_p = PKG_DIR / rec["svg"]
            self.assertEqual(_sha256_file(png_p), rec["png_sha256"])
            self.assertEqual(_sha256_file(svg_p), rec["svg_sha256"])
            self.assertEqual(png_p.stat().st_size, rec["png_bytes"])
            self.assertEqual(svg_p.stat().st_size, rec["svg_bytes"])

        # Re-verify core exact mathematical invariants
        k4 = self.gen.enumerate_k4_z4_subsets()
        self.assertEqual(k4["mi_totals"], {"0": 23, "1": 1, "2": 40})
        a1 = by_stem["fig_a1_k4_subset_leakage_map"]["verified_numbers"]
        self.assertEqual(a1["mi_totals"], {"0": 23, "1": 1, "2": 40})
        self.assertEqual(a1["coboundary_valid_5db"], 1536)
        self.assertEqual(a1["coboundary_truth_5db"], 0)

        a2 = by_stem["fig_a2_cfo_alias_and_em2_contraction"]["verified_numbers"]
        self.assertAlmostEqual(a2["alias_period_rad"], math.pi / 128.0, places=7)
        self.assertAlmostEqual(a2["safe_half_width_rad"], math.pi / 256.0, places=7)
        self.assertAlmostEqual(a2["em2_lambda"], 0.15752839, places=6)
        d0, d1, d2 = self.gen.compute_em2_contraction(math.pi / 2.0, alpha=0.65, window_len=512)
        self.assertAlmostEqual(d0, math.sqrt(2.0), places=9)
        self.assertAlmostEqual(d2, 0.35129286373380286, places=9)
        self.assertAlmostEqual(a2["alpha90_g2"], d2, places=5)
        self.assertAlmostEqual(a2["alpha90_g1"], d1, places=5)

        m1 = by_stem["fig_m1_c63_vs_352_and_memorizer_trap"]["verified_numbers"]
        self.assertEqual(m1["base352_b2_comp_s256"], 9)
        self.assertEqual(m1["base352_b_given_gold_a_s256"], 32)
        self.assertEqual(m1["base352_clipped_steps"], 176)
        self.assertEqual(m1["c63_b2_comp_s256"], 1)
        self.assertEqual(m1["c63_b1_s256"], 0)
        self.assertEqual(m1["c63_b_given_gold_a_s256"], 32)
        self.assertEqual(m1["c63_clipped_steps"], 19)

        m2 = by_stem["fig_m2_l4_roofline_and_speedup"]["verified_numbers"]
        self.assertEqual(m2["l4_peak_tflops_bf16"], 121.0)
        self.assertEqual(m2["l4_bw_gbs"], 300.0)
        self.assertAlmostEqual(m2["l4_ridge_flops_per_byte"], 121000.0 / 300.0, places=3)
        self.assertEqual(m2["fa_flops_share_pct"], 0.55)
        self.assertEqual(m2["gdn_page_mib_fp32"], 49.50)
        self.assertAlmostEqual(m2["live_c63_a_s1_speedup_vs_352"], 1012.579 / 726.801, places=3)

        m4 = by_stem["fig_m4_bcont_c5_clip_hijack_and_pgf"]["verified_numbers"]
        self.assertAlmostEqual(m4["c5_w_sq_share_pct"], 91.5153, places=2)
        self.assertEqual(m4["c5_dead_cols"], 800)
        self.assertEqual(m4["c5_total_cols"], 960)
        self.assertAlmostEqual(m4["pgf_e_uniform"], 3.7089, places=3)
        self.assertAlmostEqual(m4["pgf_e_global_blind"], 7.7000, places=3)
        self.assertAlmostEqual(m4["pgf_e_resigned_pop"], 11.2000, places=3)
        self.assertAlmostEqual(m4["pgf_p12_resigned_pop"], 0.4479, places=3)
        self.assertAlmostEqual(m4["pgf_e_resigned_dev32"], 11.5000, places=3)
        self.assertAlmostEqual(m4["pgf_p12_resigned_dev32"], 0.4936, places=3)

        # Cross-check discrete PGF sums to 1.0
        for probs in (
            [(8, 0.25), (8, 1.0 / 9.0), (8, 1.0 / 16.0), (8, 1.0 / 25.0)],
            [(8, 0.25), (8, 0.40), (8, 0.0625), (8, 0.25)],
            [(8, 0.25), (8, 0.40), (8, 0.50), (8, 0.25)],
            [(8, 0.25), (8, 7.0 / 16.0), (8, 0.50), (8, 0.25)],
        ):
            self.assertAlmostEqual(float(self.gen.exact_pgf_pmf(probs).sum()), 1.0, places=12)

    def test_hygiene_lf_nobom_no_host_strings_no_pycache(self) -> None:
        patterns = _build_forbidden_patterns()
        text_exts = {".py", ".md", ".json", ".svg"}
        all_files = sorted(p for p in PKG_DIR.rglob("*") if p.is_file())
        for p in all_files:
            self.assertNotIn("__pycache__", p.parts, f"Found __pycache__: {p}")
            if p.suffix in text_exts or p.name == "SHA256SUMS":
                raw = p.read_bytes()
                self.assertNotIn(b"\r", raw, f"CR found in {p.relative_to(PKG_DIR)}")
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM in {p.relative_to(PKG_DIR)}")
                txt = raw.decode("utf-8")
                for label, pat in patterns:
                    m = pat.search(txt)
                    self.assertIsNone(
                        m,
                        f"Forbidden {label} token in {p.relative_to(PKG_DIR)}: {m.group(0) if m else ''}",
                    )

    def test_sha256sums_posix_sorted_and_exact(self) -> None:
        raw = SUMS_PATH.read_bytes()
        self.assertNotIn(b"\r", raw)
        self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
        lines = raw.decode("utf-8").splitlines()
        rel_names: list[str] = []
        listed: dict[str, str] = {}
        for line in lines:
            digest, rel = line.split("  ", 1)
            self.assertEqual(len(digest), 64)
            rel_names.append(rel)
            listed[rel] = digest
        self.assertEqual(rel_names, sorted(rel_names), "SHA256SUMS must be POSIX-sorted")

        actual_files = sorted(
            p.relative_to(PKG_DIR).as_posix()
            for p in PKG_DIR.rglob("*")
            if p.is_file() and p.name != "SHA256SUMS" and "__pycache__" not in p.parts
        )
        self.assertEqual(rel_names, actual_files)
        for rel, expected_digest in listed.items():
            self.assertEqual(_sha256_file(PKG_DIR / rel), expected_digest, f"SHA mismatch: {rel}")


if __name__ == "__main__":
    unittest.main()
