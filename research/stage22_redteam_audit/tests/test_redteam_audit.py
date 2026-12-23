"""Unit and regression test suite for `research/stage22_redteam_audit`.

Verifies that every AST, prose, CRLF-brittleness, and cross-package semantic
red-team detector fires accurately on synthetic planted Dot #59-class bugs,
stays clean on benign fail-closed code, validates `redteam_findings.json`, and
checks package hygiene + `SHA256SUMS`.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from research.stage22_redteam_audit import (
    AUDIT_SCHEMA_ID,
    TARGET_PACKAGES,
    scan_crlf_test_source,
    scan_cross_package_semantics,
    scan_prose_text,
    scan_python_source,
)
from scripts.ci.verify_manifests_and_hygiene import scan_file_hygiene, unique_object_hook

PKG_DIR = Path(__file__).resolve().parents[1]
REPO_ROOT = PKG_DIR.parents[1]
_BS = chr(92)
_CR = chr(13)
_LF = chr(10)


def _check_finite(obj: object) -> None:
    if isinstance(obj, dict):
        for v in obj.values():
            _check_finite(v)
    elif isinstance(obj, list):
        for v in obj:
            _check_finite(v)
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise AssertionError(f"Non-finite JSON value detected: {obj!r}")


def _git_eol_is_crlf(repo_rel: str) -> bool:
    try:
        proc = subprocess.run(
            ["git", "check-attr", "eol", "--", repo_rel],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=False,
        )
        return proc.returncode == 0 and proc.stdout.strip().endswith(": crlf")
    except OSError:
        return False


class TestRedTeamDetectors(unittest.TestCase):
    def test_01_hardcoded_cp_zero_and_ctrl_zero_fires(self) -> None:
        src = (
            "def eval_controls(n):\n"
            "    ub = clopper_pearson_upper_1s(0, n, alpha=0.05)\n"
            "    ub2 = clopper_pearson_bounds(k_events=0, n=n)\n"
            "    return {'power_68_count': 0, 'null_68_count': 0, 'ub': ub, 'ub2': ub2}\n"
        )
        hits = scan_python_source(src, "research/demo/live.py")
        rules = [h.rule_id for h in hits]
        self.assertEqual(rules.count("RT01_HARDCODED_CP_ZERO"), 2)
        self.assertEqual(rules.count("RT01_HARDCODED_CTRL_ZERO"), 2)
        self.assertTrue(all(h.severity == "P0" for h in hits))

    def test_02_bool_to_pvalue_holm_fires(self) -> None:
        src = (
            "def fake_hol(ok_a, ok_b):\n"
            "    p_raw = 0.0 if ok_a else 1.0\n"
            "    adj = holm_bonferroni_stepdown([p_raw, 0.0 if ok_b else 1.0])\n"
            "    return adj\n"
        )
        hits = scan_python_source(src, "research/demo/hol.py")
        holm_hits = [h for h in hits if h.rule_id == "RT02_BOOL_TO_PVALUE_HOLM"]
        self.assertGreaterEqual(len(holm_hits), 2)
        self.assertTrue(all(h.severity == "P0" for h in holm_hits))

    def test_03_fraction_reconstruction_fires(self) -> None:
        src = (
            "def reconstruct(acc, n):\n"
            "    k = round(acc * n)\n"
            "    return [1] * round(acc * n) + [0] * (n - int(round(acc * n)))\n"
        )
        hits = scan_python_source(src, "research/demo/stats.py")
        rec_hits = [h for h in hits if h.rule_id == "RT03_FRACTION_RECONSTRUCTION"]
        self.assertGreaterEqual(len(rec_hits), 2)
        self.assertTrue(all(h.severity == "P0" for h in rec_hits))

    def test_04_silent_live_fallback_fires(self) -> None:
        src = (
            "def run_eval(cfg, codec_name, *, mock: bool = True):\n"
            "    mode = cfg.get('mode', 'BATCHED_CACHED')\n"
            "    codec = codec_name or 'base352'\n"
            "    try:\n"
            "        return execute(mode, codec)\n"
            "    except RuntimeError:\n"
            "        return execute_mock(mock=True) or 'BATCHED_CACHED'\n"
        )
        hits = scan_python_source(src, "research/demo/runner.py")
        rule_ids = {h.rule_id for h in hits}
        self.assertIn("RT04_DEFAULT_MOCK_TRUE", rule_ids)
        self.assertIn("RT04_SILENT_LIVE_FALLBACK", rule_ids)
        self.assertGreaterEqual(len([h for h in hits if h.rule_id == "RT04_SILENT_LIVE_FALLBACK"]), 3)

    def test_05_metric_aliasing_fires(self) -> None:
        src = (
            "def summarize(cf64_strict, full_root_strict):\n"
            "    t12_correct = cf64_strict\n"
            "    out = {'a_exact': full_root_strict, 'u_gt_v_err_a': 1.0 - full_root_strict}\n"
            "    return out, t12_correct\n"
        )
        hits = scan_python_source(src, "research/demo/metrics.py")
        alias_hits = [h for h in hits if h.rule_id == "RT05_METRIC_ALIASING"]
        self.assertEqual(len(alias_hits), 3)
        self.assertTrue(all(h.severity == "P0" for h in alias_hits))

    def test_06_file_existence_bypass_fires_and_negative_guard_clean(self) -> None:
        bad = (
            "def maybe_skip(ckpt):\n"
            "    if ckpt.exists():\n"
            "        return torch.load(ckpt)\n"
            "    return None\n"
        )
        good = (
            "def load_jsonl(jsonl_path):\n"
            "    if jsonl_path is None or not jsonl_path.is_file():\n"
            "        return {}\n"
            "    return {'ok': 1}\n"
        )
        good_receipt = (
            "def load_with_receipt(ckpt):\n"
            "    if ckpt.exists():\n"
            "        verify_receipt_sha256(ckpt)\n"
            "        return torch.load(ckpt)\n"
            "    raise FileNotFoundError(ckpt)\n"
        )
        self.assertEqual(
            [h.rule_id for h in scan_python_source(bad, "research/demo/pipe.py")],
            ["RT06_FILE_EXISTENCE_BYPASS"],
        )
        self.assertEqual(scan_python_source(good, "research/demo/pipe.py"), [])
        self.assertEqual(scan_python_source(good_receipt, "research/demo/pipe.py"), [])

    def test_07_prose_overclaims_fires_and_respects_negation(self) -> None:
        bad_prose = (
            "We proved 193 new theorems in Lean.\n"
            "Stage 10 CI proved the 16 declarations.\n"
            "CRT(256,255) >= 30 dB is formally proved in Lean.\n"
            "This module is real-RF verified.\n"
            "Legacy upgrade 177 -> 185.\n"
        )
        safe_prose = (
            "We must not write 193 new theorems; 177 frozen + 16 additive = 193.\n"
            "Stage 10 CI is NOT the proof source of the 16 declarations.\n"
            "Practical CRT >= 30 dB is NOT formally proved in Lean.\n"
            "Not real-RF verified (CACHE_ABSENT).\n"
        )
        bad_hits = scan_prose_text(bad_prose, "publication/demo/main.tex")
        bad_rules = {h.rule_id for h in bad_hits}
        self.assertIn("RT07_PROSE_193_NEW", bad_rules)
        self.assertIn("RT07_PROSE_STAGE10_PROVED_16", bad_rules)
        self.assertIn("RT07_PROSE_CRT_30DB_LEAN", bad_rules)
        self.assertIn("RT07_PROSE_REAL_RF_VERIFIED", bad_rules)
        self.assertIn("RT07_PROSE_177_TO_185", bad_rules)
        self.assertEqual(scan_prose_text(safe_prose, "publication/demo/main.tex"), [])

    def test_08_crlf_test_brittleness_classification(self) -> None:
        lit_crlf = _BS + "r" + _BS + "n"
        lit_cr = _BS + "r"
        unguarded_src = (
            "def test_hygiene(self, raw):\n"
            f'    self.assertNotIn(b"{lit_crlf}", raw)\n'
        )
        os_guarded_src = (
            "def test_hygiene(self, raw):\n"
            '    if os.name != "nt":\n'
            f'        self.assertNotIn(b"{lit_crlf}", raw)\n'
        )
        git_idx_src = (
            "def test_hygiene(self, idx_raw):\n"
            f'    self.assertNotIn(b"{lit_cr}", idx_raw)\n'
        )
        h_ung = scan_crlf_test_source(unguarded_src, "research/stage22_demo/tests/test_demo.py")
        h_os = scan_crlf_test_source(os_guarded_src, "research/stage22_demo/tests/test_demo.py")
        h_idx = scan_crlf_test_source(git_idx_src, "research/stage22_demo/tests/test_demo.py")
        h_pub = scan_crlf_test_source(unguarded_src, "publication/stage22_demo/tests/test_demo.py")
        self.assertIn("[UNGUARDED_TRACKED]", h_ung[0].message)
        self.assertIn("[GUARDED_OS_OR_GIT]", h_os[0].message)
        self.assertIn("[GUARDED_GIT_INDEX]", h_idx[0].message)
        self.assertIn("[PUBLICATION_EXEMPT]", h_pub[0].message)

    def test_09_benign_code_returns_clean(self) -> None:
        clean_src = (
            "def evaluate_live(k_events, n_roots, arm_a, arm_b, all_passed, *, mock: bool = False):\n"
            "    mode = 'BATCHED_CACHED' if all_passed else 'SERIAL_B1_UNCACHED'\n"
            "    cp = clopper_pearson_bounds(k_events, n_roots, alpha=0.05)\n"
            "    res = exact_unconditional_paired_diff_test(arm_a, arm_b, margin=0.20)\n"
            "    adj = holm_bonferroni_stepdown([res['p_value']])\n"
            "    if not all_passed:\n"
            "        raise ValueError('parity gate failed')\n"
            "    return {'mode': mode, 'cp': cp, 'adj': adj}\n"
            "\n"
            "def zero_se_guard(obs_se, obs_mean, d0, alternative):\n"
            "    if obs_se == 0.0:\n"
            "        if alternative == 'greater':\n"
            "            p_val = 0.0 if obs_mean > d0 else 1.0\n"
            "        elif alternative == 'less':\n"
            "            p_val = 0.0 if obs_mean < d0 else 1.0\n"
            "        else:\n"
            "            p_val = 0.0\n"
            "        return p_val\n"
            "    return 0.5\n"
        )
        self.assertEqual(scan_python_source(clean_src, "research/demo/clean.py"), [])

    def test_10_cross_package_semantics_on_synthetic_repo(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            def _put(rel: str, text: str) -> None:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(text, encoding="utf-8")

            _put(
                "research/stage22_host_1a_v2/train_eval_s22a_v2.py",
                "def validate_q_gate_flags(p0_act_active_q_only, isolate_q_gate):\n"
                "    raise ValueError('p0_act_active_q_only=True requires isolate_q_gate=True')\n"
                "total_hits = b1_hits + ab_hits + b2_comp_hits\n"
                '"power_68_count": ev_p68["B2"]["comp_strict_roots"],\n'
                "def save_verified_v2_checkpoint():\n    return {}\n"
                "def load_verified_v2_checkpoint():\n    return {}\n"
                's1_ckpt_path = out_dir / "checkpoints" / "a_s1_final.pt"\n'
                "s1_ckpt_path = source_ckpt if source_ckpt is not None else out_dir\n",
            )
            _put(
                "research/stage22_bcont_1c_v2/runner_1c_v2.py",
                "def validate_h6_lora_flags():\n"
                "    raise ValueError('compact_q_only=True requires isolate_q_gate=True')\n",
            )
            _put(
                "research/stage22_l4_engine/l4_accel_primitives.py",
                "def validate_qproj_flags():\n"
                "    raise ValueError('compact_q_only and isolate_q_gate are mutually exclusive')\n",
            )
            _put(
                "research/stage22_l4_engine/wave_b_l4_plan.py",
                '{"stage_id": "Q6", "requires_e1_signoff": False}\n'
                '{"stage_id": "Q7", "requires_e1_signoff": False}\n'
                "def validate_wave_b_manifest(m):\n    return m\n",
            )
            _put(
                "research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py",
                "nyq_rej_ok = all(v == 1 for v in d_glrt_rej_ok) and all(v == 0 for v in d_rule_false_adm)\n",
            )
            hits = scan_cross_package_semantics(root)
            rule_ids = {h.rule_id for h in hits}
            self.assertTrue(
                {
                    "RT09_H6_FLAG_CONTRADICTION",
                    "RT10_CONTROL_COUNTER_OMISSION",
                    "RT11_UNRECEIPTED_CKPT_NO_CODEC",
                    "RT12_WAVEB_E1_SIGNOFF_FALSE",
                    "RT13_NYQUIST_HOST_UNCHECKED",
                }.issubset(rule_ids)
            )


class TestRedTeamArtifactIntegrity(unittest.TestCase):
    def test_11_findings_json_schema_finite_and_lf(self) -> None:
        fp = PKG_DIR / "redteam_findings.json"
        self.assertTrue(fp.is_file(), "redteam_findings.json missing")
        raw = fp.read_bytes()
        self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
        self.assertNotIn((_CR + _LF).encode("ascii"), raw)
        doc = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object_hook)
        _check_finite(doc)
        self.assertEqual(doc["schema_id"], AUDIT_SCHEMA_ID)
        self.assertEqual(tuple(doc["audit_scope"]["target_packages"]), TARGET_PACKAGES)
        self.assertTrue(doc["audit_scope"]["read_only_repo_audit"])
        self.assertFalse(doc["audit_scope"]["local_lean_executed"])
        self.assertFalse(doc["audit_scope"]["blind64_accessed"])
        self.assertEqual(doc["summary"]["total_findings"], len(doc["findings"]))
        # Verify zero RT02 false positive from paired_nonzero_inference zero-SE branch
        rt02_hits = [f for f in doc["findings"] if f["rule_id"] == "RT02_BOOL_TO_PVALUE_HOLM"]
        self.assertEqual(rt02_hits, [])
        # Verify RT08 catches unguarded brittle tests across research/stage22_*/tests/
        rt08_hits = [f for f in doc["findings"] if f["rule_id"] == "RT08_CRLF_TEST_BRITTLENESS"]
        self.assertGreater(len(rt08_hits), 20)

    def test_12_package_hygiene_and_sha256sums(self) -> None:
        sums_path = PKG_DIR / "SHA256SUMS"
        self.assertTrue(sums_path.is_file(), "SHA256SUMS missing")
        sums_raw = sums_path.read_bytes()
        self.assertFalse(sums_raw.startswith(b"\xef\xbb\xbf"))
        if os.name != "nt" or not _git_eol_is_crlf(sums_path.relative_to(REPO_ROOT).as_posix()):
            self.assertNotIn(_CR.encode("ascii"), sums_raw)

        actual_files = sorted(
            p.relative_to(PKG_DIR).as_posix()
            for p in PKG_DIR.rglob("*")
            if p.is_file() and "__pycache__" not in p.parts and p.name != "SHA256SUMS"
        )
        manifest_keys: list[str] = []
        manifest_map: dict[str, str] = {}
        for line in sums_raw.replace(b"\r\n", b"\n").decode("utf-8").splitlines():
            if not line.strip():
                continue
            digest, rel = line.split("  ", 1)
            self.assertEqual(len(digest), 64)
            manifest_keys.append(rel)
            manifest_map[rel] = digest

        self.assertEqual(manifest_keys, sorted(manifest_keys))
        self.assertEqual(manifest_keys, actual_files)

        for rel in actual_files:
            fp = PKG_DIR / rel
            repo_rel = fp.relative_to(REPO_ROOT).as_posix()
            scan_file_hygiene(REPO_ROOT, repo_rel)
            raw = fp.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM in {rel}")
            raw_sha = hashlib.sha256(raw).hexdigest()
            lf_sha = hashlib.sha256(raw.replace(b"\r\n", b"\n")).hexdigest()
            if os.name == "nt" and _git_eol_is_crlf(repo_rel):
                self.assertIn(manifest_map[rel], (raw_sha, lf_sha), f"SHA mismatch for {rel}")
            else:
                self.assertNotIn(_CR.encode("ascii"), raw, f"CR byte in {rel}")
                self.assertEqual(manifest_map[rel], raw_sha, f"SHA mismatch for {rel}")


if __name__ == "__main__":
    unittest.main()
