"""Behavior tests for CI verification and Stage 9B blind scoring scripts."""
from __future__ import annotations

import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path

CI_DIR = Path(__file__).resolve().parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import blind_score_stage9b as blind  # noqa: E402
import verify_lean  # noqa: E402
import verify_manifests_and_hygiene as hygiene  # noqa: E402


class TestVerifyLean(unittest.TestCase):
    def test_strip_comments_ignores_commented_sorry_and_preserves_strings(self) -> None:
        src = (
            "-- sorry admit axiom\n"
            "/- nested /- sorry -/ admit -/\n"
            'def msg := "sorry"\n'
            "namespace Foo\n"
            "theorem ok : True := trivial\n"
            "end Foo\n"
            "#print axioms Foo.ok\n"
        )
        clean = verify_lean.strip_lean_comments(src)
        self.assertNotIn("admit", clean)
        pub, prints = verify_lean.parse_declarations_and_prints(clean)
        self.assertEqual(pub, {"Foo.ok"})
        self.assertEqual(prints, ["Foo.ok"])

    def test_parse_declarations_handles_section_and_qualified_prints(self) -> None:
        src = (
            "namespace A2Frontier\n"
            "section Inner\n"
            "theorem cluster_mse : True := trivial\n"
            "private theorem helper : True := trivial\n"
            "end Inner\n"
            "end A2Frontier\n"
            "#print axioms A2Frontier.cluster_mse\n"
        )
        pub, prints = verify_lean.parse_declarations_and_prints(src)
        self.assertEqual(pub, {"A2Frontier.cluster_mse"})
        self.assertEqual(prints, ["A2Frontier.cluster_mse"])

    def test_static_check_rejects_bom_and_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bom_file = Path(tmp) / "Bom.lean"
            bom_file.write_bytes(b"\xef\xbb\xbftheorem t : True := trivial\n")
            with self.assertRaises(ValueError):
                verify_lean.static_check_file(bom_file)

            sorry_file = Path(tmp) / "Sorry.lean"
            sorry_file.write_text("theorem t : True := by sorry\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                verify_lean.static_check_file(sorry_file)


class TestBlindScoreStage9B(unittest.TestCase):
    def test_rejects_static_table_in_host_manifest(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            host = d / "routing_host.json"
            host.write_text(json.dumps({"rows": [], "table": [[0, 1]]}), encoding="utf-8")
            sums = hashlib.sha256(host.read_bytes()).hexdigest()
            (d / "SHA256SUMS").write_text(f"{sums}  routing_host.json\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                blind.inspect_stage9b_dir(d)

    def test_independent_blind_scoring_validates_accuracy(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            host = d / "routing_host.json"
            host.write_text(json.dumps({"rows": [{"id": "r1"}, {"id": "r2"}]}), encoding="utf-8")
            emit = d / "matched_emit.jsonl"
            emit.write_text(
                json.dumps({"id": "r1", "query": "q0", "soft": [0.4, -0.1]}) + "\n"
                + json.dumps({"id": "r2", "query": "q0", "soft": [-0.3, 0.2]}) + "\n",
                encoding="utf-8",
            )
            truth = d / "routing_truth.json"
            truth.write_text(
                json.dumps({"rows": [{"id": "r1", "correct": [[1, 0]]}, {"id": "r2", "correct": [[0, 1]]}]}),
                encoding="utf-8",
            )
            preds = d / "matched_actions.jsonl"
            preds.write_text(
                json.dumps({"id": "r1", "query": "q0", "action": 0}) + "\n"
                + json.dumps({"id": "r2", "query": "q0", "action": 0}) + "\n",
                encoding="utf-8",
            )
            lines = []
            for p in sorted(d.iterdir()):
                lines.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n")
            (d / "SHA256SUMS").write_text("".join(lines), encoding="utf-8")

            report = blind.inspect_stage9b_dir(d)
            score = report["scores"]["matched_actions.jsonl"]
            self.assertEqual(score["correct"], 1)
            self.assertEqual(score["total"], 2)
            self.assertAlmostEqual(score["accuracy"], 0.5)

    def test_rejects_emit_leak_keys(self) -> None:
        for bad_key in ("capture_id", "fold", "arm", "stratum", "donor_id"):
            with tempfile.TemporaryDirectory() as tmp:
                d = Path(tmp)
                host = d / "routing_host.json"
                host.write_text(json.dumps({"rows": [{"id": "r1"}]}), encoding="utf-8")
                emit = d / "s00_emit.jsonl"
                emit.write_text(
                    json.dumps({"id": "r1", "query_id": "q0", "soft": [0.1], bad_key: "leak"}) + "\n",
                    encoding="utf-8",
                )
                lines = [
                    f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n"
                    for p in sorted(d.iterdir())
                ]
                (d / "SHA256SUMS").write_text("".join(lines), encoding="utf-8")
                with self.assertRaises(ValueError):
                    blind.inspect_stage9b_dir(d)

    def test_rejects_duplicate_and_incomplete_predictions(self) -> None:
        truth_obj = {
            "questions": ["q0", "q1"],
            "rows": [{"id": "r1", "correct": [[1, 0], [0, 1]]}],
        }
        dup_preds = [
            {"id": "r1", "query": "q0", "action": 0},
            {"id": "r1", "query": "q0", "action": 0},
        ]
        with self.assertRaises(ValueError):
            blind.score_prediction_stream(truth_obj, dup_preds)

        incomplete_preds = [{"id": "r1", "query": "q0", "action": 0}]
        with self.assertRaises(ValueError):
            blind.score_prediction_stream(truth_obj, incomplete_preds)

    def test_rejects_bool_action_and_invokes_package_scorer(self) -> None:
        truth_obj = {"questions": ["q0"], "rows": [{"id": "r1", "correct": [[1, 0]]}]}
        with self.assertRaises(ValueError):
            blind.score_prediction_stream(truth_obj, [{"id": "r1", "query": "q0", "action": True}])

        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            (d / "routing_host.json").write_text(json.dumps({"rows": [{"id": "r1"}]}), encoding="utf-8")
            (d / "blind_score.py").write_text(
                "import argparse, json\n"
                "from pathlib import Path\n"
                "ap = argparse.ArgumentParser()\n"
                "ap.add_argument('--out', type=Path, required=True)\n"
                "args = ap.parse_args()\n"
                "args.out.write_text(json.dumps({'status': 'ok', 'checked': 1}), encoding='utf-8')\n",
                encoding="utf-8",
            )
            lines = [
                f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n"
                for p in sorted(d.iterdir())
            ]
            (d / "SHA256SUMS").write_text("".join(lines), encoding="utf-8")
            report = blind.inspect_stage9b_dir(d)
            self.assertEqual(report["scores"]["package_scorer"]["status"], "ok")


class TestHygiene(unittest.TestCase):
    def test_hygiene_rejects_drive_path_and_non_finite_json(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bad_md = root / "bad.md"
            bad_md.write_text("Path: " + "D" + ":\\secret\\file\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                hygiene.scan_file_hygiene(root, "bad.md")

            bad_json = root / "bad.json"
            bad_json.write_text('{"x": NaN}', encoding="utf-8")
            with self.assertRaises(ValueError):
                hygiene.scan_file_hygiene(root, "bad.json")

    def test_stage9a_windows_collation_matches_immutable_manifest_and_detects_tamper(self) -> None:
        repo_root = CI_DIR.parent.parent
        msg = hygiene.verify_stage9a_with_windows_collation(repo_root)
        self.assertIn("Verified 50 files", msg)

        with tempfile.TemporaryDirectory() as tmp:
            fake_root = Path(tmp)
            s9a = fake_root / "research/stage9a"
            s9a.mkdir(parents=True)
            (s9a / "audit.py").write_bytes(
                (repo_root / "research/stage9a/audit.py").read_bytes()
            )
            (s9a / "DATA.md").write_bytes(b"# Data\n")
            # PureWindowsPath order puts audit.py before DATA.md
            entries = []
            for fname in ["audit.py", "DATA.md"]:
                digest = hashlib.sha256((s9a / fname).read_bytes()).hexdigest()
                entries.append(f"{digest}  {fname}\n")
            (s9a / "SHA256SUMS").write_bytes("".join(entries).encode("utf-8"))
            self.assertIn(
                "Verified 2 files",
                hygiene.verify_stage9a_with_windows_collation(fake_root, expected_count=2),
            )

            # Tampering DATA.md must fail checksum verification
            (s9a / "DATA.md").write_bytes(b"# Tampered\n")
            with self.assertRaises(RuntimeError):
                hygiene.verify_stage9a_with_windows_collation(fake_root, expected_count=2)

    def test_hygiene_allows_valid_binary_suffixes_and_checks_size(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            png = root / "plot.png"
            png.write_bytes(b"\x89PNG\r\n\x1a\n\xff\xfe\xfd")
            hygiene.scan_file_hygiene(root, "plot.png")

            gz = root / "data.json.gz"
            gz.write_bytes(b"\x1f\x8b\x08\x00\x00\x00\x00\x00\x02\xff")
            hygiene.scan_file_hygiene(root, "data.json.gz")

    def test_hygiene_email_excludes_matrix_transpose_matmul_and_rejects_real_email(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            py_ok = root / "ok.py"
            py_ok.write_text("err = u.T@u-torch.eye(192)\n", encoding="utf-8")
            hygiene.scan_file_hygiene(root, "ok.py")

            py_bad = root / "bad.py"
            py_bad.write_text("contact = 'alice" + "@" + "example.com'\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                hygiene.scan_file_hygiene(root, "bad.py")

    def test_hygiene_legacy_allowlist_rejects_tampered_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rel = "research/stage11_pilot/launch_colab_stage11.py"
            target = root / rel
            target.parent.mkdir(parents=True)
            target.write_text("x = '" + "C" + ":/tampered/path'\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                hygiene.scan_file_hygiene(root, rel)


if __name__ == "__main__":
    unittest.main()
