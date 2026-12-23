"""Unit & CLI tests for Dot2API #59 Wave-B GPU pre-flight packet generator.

Covers:
- Live repository inspection (`emff-q25`): verifies all `W01..W10` + `Q12` + `Q14`
  modules, `baseline_audit_v31.json`, `c63_negative_control_summary.json`,
  `SPLIT_REGISTRY_V2.json`, `poison_pill_suite.py` (8/8), and AST symbol existence
  for every Dot #58 item (`1..8`); confirms fail-closed `HOLD_WAVE_B_GPU` on current
  HEAD while `Q11`/`--lean-ci-url`/`--unit-test-log` remain pending.
- Complete synthetic repo assembly -> `GO_WAVE_B_GPU` (keeping `blind64 = SEALED_UNTOUCHED`,
  `E1 = HOLD_E1`, `HOLD_BLIND`).
- Incomplete / corrupted fixtures -> fail-closed `HOLD_WAVE_B_GPU` on every blocker mode.
- Nested-comment Lean static scanner, privacy/hygiene scanner, finite JSON check, and CLI exit codes.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

try:
    import torch

    torch.set_num_threads(1)
except ImportError:
    pass

from research.stage22_dot59_packet import (
    BLIND64_REQUIRED_STATUS,
    BLIND_STATUS_LOCK,
    E1_STATUS_LOCK,
    VERDICT_GO_WAVE_B_GPU,
    VERDICT_HOLD_WAVE_B_GPU,
)
from research.stage22_dot59_packet.build_dot59_packet import (
    BASELINE_V31_REL,
    C63_SUMMARY_REL,
    GLRT_CALIB_FILENAME,
    LEAN_INDEX_REL,
    LEAN_UNWRAP_REL,
    LEAN_WORKFLOW_REL,
    POISON_PILL_REL,
    Q_MODULE_SPECS,
    SPLIT_REGISTRY_V2_REL,
    VERIFY_SPLITS_V2_REL,
    WAVE_MODULE_SPECS,
    _dot58_modification_specs,
    assert_finite_json,
    audit_dot59_blocker_closures,
    build_dot59_packet,
    inspect_lean_file_static,
    render_dot59_markdown,
    scan_privacy_and_hygiene_text,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
VALID_CI_URL = "https://github.com/example-org/EM-FloatFormer/actions/runs/12345678901"


def _write_lf(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.replace("\r\n", "\n").encode("utf-8"))


def _write_pkg_sums(pkg_dir: Path) -> None:
    entries: list[str] = []
    files = sorted(
        (p for p in pkg_dir.rglob("*") if p.is_file() and p.name != "SHA256SUMS"),
        key=lambda p: p.relative_to(pkg_dir).as_posix(),
    )
    for f in files:
        rel = f.relative_to(pkg_dir).as_posix()
        digest = hashlib.sha256(f.read_bytes()).hexdigest()
        entries.append(f"{digest}  {rel}")
    _write_lf(pkg_dir / "SHA256SUMS", "\n".join(entries) + "\n")


def _build_complete_synthetic_repo(
    root: Path,
    *,
    include_glrt: bool = True,
    glrt_payload: dict | None = None,
    include_optional_q: bool = True,
    blind64_state: str = "SEALED_UNTOUCHED",
    unit_log_text: str = "Ran 42 tests in 0.123s\n\nOK\n",
) -> Path:
    """Create a minimal faithful synthetic repo with all W01..W10, Q11..Q22 & symbols."""
    # Collect required symbols per file from canonical Dot #58 mapping
    syms_by_file: dict[str, tuple[list[str], bool]] = {}
    for spec in _dot58_modification_specs():
        for ref in spec["code_refs"]:
            rel = ref["path"]
            is_lean = bool(ref.get("is_lean", False))
            existing, prev_lean = syms_by_file.get(rel, ([], is_lean))
            merged = list(dict.fromkeys(existing + list(ref["symbols"])))
            syms_by_file[rel] = (merged, prev_lean or is_lean)

    # Create stub files for every mapped path
    for rel, (syms, is_lean) in syms_by_file.items():
        if rel in (BASELINE_V31_REL, C63_SUMMARY_REL, SPLIT_REGISTRY_V2_REL):
            continue
        if rel == POISON_PILL_REL:
            defs = "\n".join(f"def {s}(*args, **kwargs):\n    return None\n" for s in syms)
            _write_lf(
                root / rel,
                f"# synthetic poison pill suite\n"
                f"DOWNSTREAM_TICKET_CHECK = 'no_downstream_ticket'\n"
                f"{defs}\n",
            )
        elif rel == VERIFY_SPLITS_V2_REL:
            defs = "\n".join(f"def {s}(*args, **kwargs):\n    return None\n" for s in syms)
            _write_lf(root / rel, f"{defs}\n")
        elif is_lean:
            hdr = "/- header comment noting zero sorry / admit / native_decide / bv_decide -/\n"
            body = "\n".join(f"theorem {s} : True := by trivial" for s in syms)
            _write_lf(root / rel, hdr + body + "\n")
        elif rel.endswith(".py"):
            defs = "\n".join(f"def {s}(*args, **kwargs):\n    return None\n" for s in syms)
            _write_lf(root / rel, f"{defs}\n")
        else:
            _write_lf(root / rel, "# synthetic artifact\n")

    # Key JSON artifacts
    _write_lf(
        root / BASELINE_V31_REL,
        json.dumps(
            {
                "verdict": "WAVE4_ARCHIVE_INTEGRITY_PASS_ONLY (7_PENDING)",
                "pending_count": 7,
                "camera_ready_pass_revoked": True,
                "archive_integrity_ok": True,
                "submission_ready": False,
                "blockers": [{"blocker_id": "V31-PENDING-CLAIMS", "hit_count": 7}],
            },
            indent=2,
            sort_keys=True,
        )
        + "\n",
    )
    _write_lf(
        root / C63_SUMMARY_REL,
        json.dumps(
            {
                "codec_name": "space_alpha_bijective_63",
                "codec_disposition": "OOD_CLIFF_DISQUALIFIED_FOR_1BT",
                "privacy_hygiene_verified": True,
                "c63_a_s1": {
                    "raw_legacy_status": "PASS",
                    "hardened_r2_status": "FORMAT_INIT_ONLY",
                    "false_green_diagnosed": True,
                    "strict_pair": "1/40",
                    "signal_causal_drop": -0.025,
                },
                "c63_a_d0r": {
                    "hardened_r2_status": "STOP_ADDRESS",
                    "B2_comp": "1/16",
                    "B_given_gold_A": "32/32",
                },
            },
            indent=2,
            sort_keys=True,
        )
        + "\n",
    )
    _write_lf(
        root / SPLIT_REGISTRY_V2_REL,
        json.dumps(
            {
                "legacy_split_count": 35,
                "new_split_count": 4,
                "blind64_mde_banner": {"status": blind64_state},
                "legacy_splits": [
                    {"split_id": "stage22_blind64", "canonical_state": blind64_state},
                    {"split_id": "stage22_atomic_confirm32", "canonical_state": "SPENT"},
                ],
                "new_splits": [
                    {"split_id": "stage22_1bt_pub128", "canonical_state": "REGISTERED_PENDING_EVAL"},
                    {"split_id": "stage22_r2_atomic_confirm128", "canonical_state": "REGISTERED_PENDING_EVAL"},
                    {"split_id": "a_s2_val64", "canonical_state": "REGISTERED_PENDING_EVAL"},
                    {
                        "split_id": "stage22_blind128_v2",
                        "canonical_state": "MINT_ONLY_IF_V2_SUPERSEDES_V1",
                        "minted": False,
                    },
                ],
            },
            indent=2,
            sort_keys=True,
        )
        + "\n",
    )

    # Ensure every W01..W10 package directory has __init__.py, a dummy test, and SHA256SUMS
    pkg_dirs: list[Path] = []
    for spec in WAVE_MODULE_SPECS:
        if spec["kind"] in ("package", "package_pair"):
            for rel in spec["paths"]:
                pkg_dirs.append(root / rel)
    for spec in Q_MODULE_SPECS:
        if spec["kind"] == "package":
            pkg_dirs.append(root / spec["paths"][0])
        elif spec["kind"] == "discovery" and include_optional_q:
            pkg_dirs.append(root / spec["candidate_dirs"][0])

    for pdir in pkg_dirs:
        if not (pdir / "__init__.py").exists():
            _write_lf(pdir / "__init__.py", '"""Synthetic package."""\n')
        tdir = pdir / "tests"
        if not (tdir / "test_stub.py").exists():
            _write_lf(tdir / "test_stub.py", "def test_ok():\n    assert True\n")
        _write_pkg_sums(pdir)

    if include_glrt:
        gp = root / "research" / "stage22_glrt_calib" / GLRT_CALIB_FILENAME
        payload = glrt_payload if glrt_payload is not None else {"certified": True, "status": "CERTIFIED"}
        _write_lf(gp, json.dumps(payload, indent=2, sort_keys=True) + "\n")

    log_path = root / "unit_tests.log"
    _write_lf(log_path, unit_log_text)
    return log_path


class TestDot59PacketGenerator(unittest.TestCase):
    def test_live_repo_dry_run_honest_hold(self) -> None:
        pkt = build_dot59_packet(REPO_ROOT, run_live_checks=True)
        self.assertEqual(pkt["wave_modules_present_verified"], 10)
        self.assertEqual(pkt["wave_modules_total"], 10)
        self.assertEqual(pkt["blind64_status"], BLIND64_REQUIRED_STATUS)
        self.assertEqual(pkt["e1_status"], E1_STATUS_LOCK)
        self.assertEqual(pkt["blind_status"], BLIND_STATUS_LOCK)
        self.assertEqual(len(pkt["dot58_modifications"]), 8)

        # Every code reference across Dot #58 items 1..8 must have zero missing AST symbols
        for mod in pkt["dot58_modifications"]:
            self.assertNotEqual(mod["status"], "MISSING_REQUIRED", f"Mod #{mod['id']} missing refs: {mod}")
            for ev in mod["evidence_items"]:
                self.assertTrue(ev["exists"], f"Missing file in Mod #{mod['id']}: {ev['path']}")
                self.assertEqual(ev["missing_symbols"], [], f"Missing symbols in {ev['path']}")

        # Key artifacts verified live
        self.assertTrue(pkt["artifacts"]["baseline_audit_v31"]["valid"])
        self.assertTrue(pkt["artifacts"]["c63_negative_control"]["valid"])
        self.assertTrue(pkt["artifacts"]["split_registry_v2"]["valid"])
        self.assertEqual(pkt["artifacts"]["split_registry_v2"]["overlap_report"]["overlap_count"], 0)
        self.assertTrue(pkt["artifacts"]["poison_pill_suite"]["valid"])
        self.assertEqual(pkt["artifacts"]["poison_pill_suite"]["n_passed"], 8)

        # Q12 & Q14 merged; Q11 glrt_calibration_table.json, --lean-ci-url, --unit-test-log pending
        q_status = {q["slot"]: q["status"] for q in pkt["q_modules"]}
        self.assertEqual(q_status["Q12"], "PRESENT_VERIFIED")
        self.assertEqual(q_status["Q14"], "PRESENT_VERIFIED")
        self.assertEqual(pkt["verdict"], VERDICT_HOLD_WAVE_B_GPU)
        blocker_ids = {b["id"] for b in pkt["blockers"]}
        if (REPO_ROOT / "research/stage22_glrt_calib/glrt_calibration_table.json").is_file():
            self.assertTrue(pkt["artifacts"]["glrt_calibration_table"]["certified"])
        else:
            self.assertIn("MISSING_GLRT_CALIBRATION_TABLE", blocker_ids)
        self.assertIn("MISSING_OR_INVALID_LEAN_CI_URL", blocker_ids)
        self.assertIn("MISSING_OR_FAILING_UNIT_TEST_LOG", blocker_ids)

        md = render_dot59_markdown(pkt)
        self.assertIn("HOLD_WAVE_B_GPU", md)
        self.assertIn("SEALED_UNTOUCHED", md)
        self.assertEqual(scan_privacy_and_hygiene_text(md), [])

    def test_complete_synthetic_emits_go_wave_b_gpu(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            log_path = _build_complete_synthetic_repo(root)
            pkt = build_dot59_packet(
                root,
                lean_ci_url=VALID_CI_URL,
                unit_test_log_path=log_path,
                run_live_checks=False,
                require_all_q_slots=True,
            )
            self.assertEqual(pkt["verdict"], VERDICT_GO_WAVE_B_GPU, msg=pkt["blockers"])
            self.assertEqual(pkt["blocker_count"], 0)
            self.assertEqual(pkt["blind64_status"], BLIND64_REQUIRED_STATUS)
            self.assertEqual(pkt["e1_status"], E1_STATUS_LOCK)
            self.assertEqual(pkt["blind_status"], BLIND_STATUS_LOCK)
            self.assertTrue(pkt["wave_b_unlock_only"])
            md = render_dot59_markdown(pkt)
            self.assertIn("GO_WAVE_B_GPU", md)
            self.assertIn(VALID_CI_URL, md)
            self.assertIn("SEALED_UNTOUCHED", md)
            self.assertEqual(scan_privacy_and_hygiene_text(md), [])

    def test_hold_on_missing_glrt_calibration(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            log_path = _build_complete_synthetic_repo(root, include_glrt=False)
            pkt = build_dot59_packet(
                root, lean_ci_url=VALID_CI_URL, unit_test_log_path=log_path, run_live_checks=False
            )
            self.assertEqual(pkt["verdict"], VERDICT_HOLD_WAVE_B_GPU)
            self.assertIn("MISSING_GLRT_CALIBRATION_TABLE", {b["id"] for b in pkt["blockers"]})

    def test_hold_on_uncertified_or_nan_glrt_calibration(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo_uncert"
            log_path = _build_complete_synthetic_repo(
                root, glrt_payload={"certified": False, "status": "UNCERTIFIED"}
            )
            pkt = build_dot59_packet(
                root, lean_ci_url=VALID_CI_URL, unit_test_log_path=log_path, run_live_checks=False
            )
            self.assertEqual(pkt["verdict"], VERDICT_HOLD_WAVE_B_GPU)
            self.assertIn("GLRT_CALIBRATION_UNCERTIFIED", {b["id"] for b in pkt["blockers"]})

            root_nan = Path(tmp) / "repo_nan"
            log_nan = _build_complete_synthetic_repo(root_nan)
            _write_lf(
                root_nan / "research" / "stage22_glrt_calib" / GLRT_CALIB_FILENAME,
                '{"certified": true, "threshold": NaN}\n',
            )
            pkt_nan = build_dot59_packet(
                root_nan, lean_ci_url=VALID_CI_URL, unit_test_log_path=log_nan, run_live_checks=False
            )
            self.assertEqual(pkt_nan["verdict"], VERDICT_HOLD_WAVE_B_GPU)
            self.assertEqual(pkt_nan["artifacts"]["glrt_calibration_table"]["status"], "INVALID_JSON")

    def test_hold_on_missing_or_invalid_lean_ci_url(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            log_path = _build_complete_synthetic_repo(root)
            for bad_url in (
                None,
                "",
                "http://github.com/org/repo/actions/runs/123",
                "https://evil.example/org/repo/actions/runs/123",
                "https://github.com/org/repo/actions/runs/123?token=abc",
                "https://github.com/org/repo/actions/runs/notanumber",
            ):
                pkt = build_dot59_packet(
                    root, lean_ci_url=bad_url, unit_test_log_path=log_path, run_live_checks=False
                )
                self.assertEqual(pkt["verdict"], VERDICT_HOLD_WAVE_B_GPU, f"bad_url={bad_url!r}")
                self.assertIn("MISSING_OR_INVALID_LEAN_CI_URL", {b["id"] for b in pkt["blockers"]})

    def test_hold_on_missing_or_failing_unit_test_log(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            for label, txt in (
                ("fail", "Ran 10 tests in 0.1s\n\nFAILED (failures=1)\n"),
                ("zero", "Ran 0 tests in 0.0s\n\nOK\n"),
                ("garbage", "some arbitrary text without summary\n"),
            ):
                root = Path(tmp) / f"repo_{label}"
                log_path = _build_complete_synthetic_repo(root, unit_log_text=txt)
                pkt = build_dot59_packet(
                    root, lean_ci_url=VALID_CI_URL, unit_test_log_path=log_path, run_live_checks=False
                )
                self.assertEqual(pkt["verdict"], VERDICT_HOLD_WAVE_B_GPU, label)
                self.assertIn("MISSING_OR_FAILING_UNIT_TEST_LOG", {b["id"] for b in pkt["blockers"]})

    def test_hold_on_missing_wave_module_and_tampered_sha256sums(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo_missing_w03"
            log_path = _build_complete_synthetic_repo(root)
            # Remove W03 package contents
            w03 = root / "research" / "stage22_phys_1b_v2"
            for f in sorted(w03.rglob("*"), reverse=True):
                if f.is_file():
                    f.unlink()
                else:
                    f.rmdir()
            w03.rmdir()
            pkt = build_dot59_packet(
                root, lean_ci_url=VALID_CI_URL, unit_test_log_path=log_path, run_live_checks=False
            )
            self.assertEqual(pkt["verdict"], VERDICT_HOLD_WAVE_B_GPU)
            self.assertIn("MOD_W03_MISSING", {b["id"] for b in pkt["blockers"]})

            # Tamper SHA256SUMS of W08
            root2 = Path(tmp) / "repo_tamper"
            log2 = _build_complete_synthetic_repo(root2)
            _write_lf(root2 / "research" / "stage22_l4_engine" / "__init__.py", '"""TAMPERED"""\n')
            pkt2 = build_dot59_packet(
                root2, lean_ci_url=VALID_CI_URL, unit_test_log_path=log2, run_live_checks=False
            )
            self.assertEqual(pkt2["verdict"], VERDICT_HOLD_WAVE_B_GPU)
            self.assertIn("MOD_W08_PRESENT_INTEGRITY_FAIL", {b["id"] for b in pkt2["blockers"]})

    def test_hold_on_require_all_q_slots_and_blind64_tamper(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo_no_opt_q"
            log_path = _build_complete_synthetic_repo(root, include_optional_q=False)
            pkt_default = build_dot59_packet(
                root,
                lean_ci_url=VALID_CI_URL,
                unit_test_log_path=log_path,
                run_live_checks=False,
                require_all_q_slots=False,
            )
            self.assertEqual(pkt_default["verdict"], VERDICT_GO_WAVE_B_GPU)
            pkt_strict = build_dot59_packet(
                root,
                lean_ci_url=VALID_CI_URL,
                unit_test_log_path=log_path,
                run_live_checks=False,
                require_all_q_slots=True,
            )
            self.assertEqual(pkt_strict["verdict"], VERDICT_HOLD_WAVE_B_GPU)

            root_unsealed = Path(tmp) / "repo_unsealed"
            log_u = _build_complete_synthetic_repo(root_unsealed, blind64_state="OPEN_LEAK")
            pkt_u = build_dot59_packet(
                root_unsealed,
                lean_ci_url=VALID_CI_URL,
                unit_test_log_path=log_u,
                run_live_checks=False,
            )
            self.assertEqual(pkt_u["verdict"], VERDICT_HOLD_WAVE_B_GPU)
            self.assertIn("CRITICAL_BLIND64_SEAL", {b["id"] for b in pkt_u["blockers"]})

    def test_cli_exit_codes_and_output_hygiene(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            out_go = Path(tmp) / "out_go"
            out_hold = Path(tmp) / "out_hold"
            log_path = _build_complete_synthetic_repo(root)

            proc_go = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-m",
                    "research.stage22_dot59_packet.build_dot59_packet",
                    "--repo-root",
                    str(root),
                    "--out-dir",
                    str(out_go),
                    "--lean-ci-url",
                    VALID_CI_URL,
                    "--unit-test-log",
                    str(log_path),
                    "--skip-live-checks",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_go.returncode, 0, msg=proc_go.stderr)
            raw_json = (out_go / "dot59_checklist.json").read_bytes()
            raw_md = (out_go / "dot59_waveb_go_packet.md").read_bytes()
            self.assertNotIn(b"\r", raw_json)
            self.assertNotIn(b"\r", raw_md)
            self.assertFalse(raw_json.startswith(b"\xef\xbb\xbf"))
            self.assertEqual(scan_privacy_and_hygiene_text(raw_json.decode("utf-8")), [])
            self.assertEqual(scan_privacy_and_hygiene_text(raw_md.decode("utf-8")), [])

            proc_hold = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-m",
                    "research.stage22_dot59_packet.build_dot59_packet",
                    "--repo-root",
                    str(root),
                    "--out-dir",
                    str(out_hold),
                    "--skip-live-checks",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_hold.returncode, 2)

            proc_allow = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-m",
                    "research.stage22_dot59_packet.build_dot59_packet",
                    "--repo-root",
                    str(root),
                    "--out-dir",
                    str(out_hold),
                    "--skip-live-checks",
                    "--allow-hold",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc_allow.returncode, 0)

    def test_lean_nested_comments_and_hygiene_scanners(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            clean_lean = Path(tmp) / "Clean.lean"
            _write_lf(
                clean_lean,
                "/- outer /- nested sorry bv_decide -/ native_decide -/\n"
                "-- admit\n"
                "theorem ok_thm : True := by trivial\n"
                "#print axioms ok_thm\n",
            )
            res_clean = inspect_lean_file_static(clean_lean)
            self.assertTrue(res_clean["static_clean"])
            self.assertEqual(res_clean["public_theorem_count"], 1)

            dirty_lean = Path(tmp) / "Dirty.lean"
            _write_lf(dirty_lean, "theorem bad_thm : True := by sorry\n")
            res_dirty = inspect_lean_file_static(dirty_lean)
            self.assertFalse(res_dirty["static_clean"])
            self.assertEqual(res_dirty["banned_code_tokens"], {"sorry": 1})

        self.assertIn("crlf_or_cr_detected", scan_privacy_and_hygiene_text("a\r\nb"))
        self.assertIn("utf8_bom_detected", scan_privacy_and_hygiene_text("\ufeffok"))
        self.assertIn("windows_absolute_path_detected", scan_privacy_and_hygiene_text(chr(67) + ":" + chr(92) + "foo" + chr(92) + "bar"))
        self.assertIn("posix_home_path_detected", scan_privacy_and_hygiene_text("see " + "/" + "home/alice/x"))
        self.assertIn("email_address_detected", scan_privacy_and_hygiene_text("mail a" + "@" + "b.co"))
        self.assertIn(
            "runtime_username_detected",
            scan_privacy_and_hygiene_text("user=testuser_xyz", extra_tokens=("testuser_xyz",)),
        )
        with self.assertRaises(ValueError):
            assert_finite_json({"x": float("nan")})
        with self.assertRaises(ValueError):
            assert_finite_json({"x": float("inf")})

        # Confirm env username isn't accidentally leaked in live markdown
        env_user = os.environ.get("USERNAME", "")
        if len(env_user) >= 3:
            self.assertIn(
                "runtime_username_detected",
                scan_privacy_and_hygiene_text(f"path {env_user}"),
            )

    def test_live_dot59_blocker_closures_lean193_q13_and_choice_a(self) -> None:
        closures = audit_dot59_blocker_closures(REPO_ROOT)
        self.assertTrue(closures["F1"]["closed"], msg=closures["F1"])
        self.assertTrue(closures["F2"]["closed"], msg=closures["F2"])
        self.assertTrue(closures["F3"]["closed"], msg=closures["F3"])
        self.assertTrue(closures["lean_193"]["closed"], msg=closures["lean_193"])
        self.assertTrue(closures["lean_193"]["upgraded_193"])
        self.assertEqual(
            closures["lean_193"]["theorem_count_display"],
            "193 (177 frozen + 16 Unwrap cert-verified)",
        )
        self.assertTrue(closures["q13_zero_ticket"]["closed"], msg=closures["q13_zero_ticket"])
        self.assertIn(closures["F4"]["status"], ("CLOSED", "PENDING_F4_MERGE"))

        pkt = build_dot59_packet(REPO_ROOT, run_live_checks=False)
        self.assertEqual(
            pkt["execution_choice"],
            "CHOICE_A_Q0_Q5_ONLY_STOP_L4_AFTER_Q5_NO_Q6_Q7_PIGGYBACKING",
        )
        self.assertEqual(
            pkt["artifacts"]["lean_ci_url"]["effective_verified_theorems"],
            193,
        )
        self.assertEqual(
            pkt["artifacts"]["lean_ci_url"]["theorem_count_display"],
            "193 (177 frozen + 16 Unwrap cert-verified)",
        )
        e1_map = {r["pack_id"]: r["pre_wave_b_state"] for r in pkt["checkpoint_e1_six_pack_status"]}
        self.assertEqual(e1_map["E1-1"], "READY_PREFLIGHT")
        self.assertEqual(e1_map["E1-5"], "READY_FOR_WAVE_B")
        self.assertEqual(pkt["blind64_status"], BLIND64_REQUIRED_STATUS)
        self.assertEqual(pkt["e1_status"], E1_STATUS_LOCK)
        self.assertEqual(pkt["blind_status"], BLIND_STATUS_LOCK)

        md = render_dot59_markdown(pkt)
        self.assertIn("193 (177 frozen + 16 Unwrap cert-verified)", md)
        self.assertIn("Choice A", md)
        self.assertIn("NO `Q6`/`Q7` piggybacking", md)
        self.assertIn("Dot #59 Blocker Resolution Audit", md)
        self.assertIn("LOCAL_PREFLIGHT_ONLY_NOT_SCIENTIFIC_SIGNOFF", md)
        self.assertEqual(pkt["self_check_note"], "LOCAL_PREFLIGHT_ONLY_NOT_SCIENTIFIC_SIGNOFF")
        self.assertTrue(pkt["dot60_blocker_closures"]["all_closed"], msg=pkt["dot60_blocker_closures"])
        self.assertTrue(pkt["dot61_blocker_closures"]["all_closed"], msg=pkt["dot61_blocker_closures"])
        self.assertIn("Dot #61 Blocker Closure Preflight", md)
        self.assertEqual(scan_privacy_and_hygiene_text(md), [])

        if not closures["F4"]["closed"]:
            self.assertIn("DOT59_F4_WAVEB_GLUE_PENDING", {b["id"] for b in pkt["blockers"]})

    def test_synthetic_dot59_closures_lean177_vs_193_and_require_flag(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            log_path = _build_complete_synthetic_repo(root)

            # Without FORMAL_THEOREM_MAP_V2.json, stays strictly at 177.
            pkt_base = build_dot59_packet(
                root,
                lean_ci_url=VALID_CI_URL,
                unit_test_log_path=log_path,
                run_live_checks=False,
            )
            self.assertEqual(pkt_base["verdict"], VERDICT_GO_WAVE_B_GPU)
            self.assertEqual(pkt_base["artifacts"]["lean_ci_url"]["effective_verified_theorems"], 177)
            self.assertEqual(pkt_base["artifacts"]["lean_ci_url"]["theorem_count_display"], "177")
            self.assertNotIn("193 (177 frozen + 16 Unwrap cert-verified)", render_dot59_markdown(pkt_base))

            # With require_dot59_closures=True, fails closed until F1/F2/F3/F4/Lean193/Q13 are closed.
            pkt_req = build_dot59_packet(
                root,
                lean_ci_url=VALID_CI_URL,
                unit_test_log_path=log_path,
                run_live_checks=False,
                require_dot59_closures=True,
            )
            self.assertEqual(pkt_req["verdict"], VERDICT_HOLD_WAVE_B_GPU)
            req_ids = {b["id"] for b in pkt_req["blockers"]}
            for cid in ("F1", "F2", "F3", "F4", "LEAN_193", "Q13"):
                self.assertIn(f"DOT59_{cid}_NOT_CLOSED", req_ids)

            # Unverified cert_verified=False stays at 177 even if count says 193.
            fm_path = root / "research/stage22_formal_sync/FORMAL_THEOREM_MAP_V2.json"
            _write_lf(
                fm_path,
                json.dumps(
                    {
                        "accounting": {"verified_public_declarations_count": 193},
                        "unwrap_ci_receipt": {"cert_verified": False, "run_id": 1},
                        "files": [
                            {
                                "file_path": "research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean",
                                "ci_provenance": {"cert_verified": False},
                            }
                        ],
                    }
                )
                + "\n",
            )
            pkt_uncert = build_dot59_packet(
                root, lean_ci_url=VALID_CI_URL, unit_test_log_path=log_path, run_live_checks=False
            )
            self.assertEqual(pkt_uncert["artifacts"]["lean_ci_url"]["effective_verified_theorems"], 177)
            self.assertFalse(pkt_uncert["dot59_blocker_closures"]["lean_193"]["closed"])

            # Populate all 6 closures -> GO_WAVE_B_GPU with require_dot59_closures=True and 193 display.
            _write_lf(
                root / "research/stage22_stats_v2/paired_nonzero_inference.py",
                "def exact_unconditional_p_value_certified():\n    return {'certified_global_supremum': True}\n"
                "def exact_unconditional_paired_diff_test():\n    return {'certified_global_supremum': True}\n"
                "def evaluate_hol_paired_root_family():\n    return {}\n"
                "def evaluate_independent_control_events():\n    return {}\n",
            )
            _write_lf(
                root / "research/stage22_host_1a_v2/train_eval_s22a_v2.py",
                "MARKERS = ('t12_independent_eval', 'power_68_eval', 'null_68_eval', "
                "'b_given_gold_a_binary_by_view_4view', 'FIXED_SINGLE_BRANCH_NOT_MULTI_BRANCH_SELECTION')\n",
            )
            _write_lf(
                root / "research/stage22_parity_strict/batch_gradient_cert.py",
                "def certify_live_host_batch_vs_serial_6criterion():\n    return {}\n",
            )
            _write_lf(
                root / "research/stage22_phys_1b_v2/eval_1bt_frozen_host_v2.py",
                "def evaluate_1bt_hol_on_frozen_host_v2():\n    return {'independent_control_event_summary': {}}\n",
            )
            _write_lf(
                root / "research/stage22_waveb_glue/waveb_q0_q5_pipeline.py",
                "def run_pipeline():\n"
                "    certify_live_host_batch_vs_serial_6criterion()\n"
                "    evaluate_1bt_hol_on_frozen_host_v2()\n",
            )
            _write_lf(
                fm_path,
                json.dumps(
                    {
                        "accounting": {
                            "verified_public_declarations_count": 193,
                            "verified_public_by_kind": {"theorem": 190, "lemma": 1, "proposition": 2},
                        },
                        "ci_gate_status": "UPGRADED_WITH_CLOUD_CI_RECEIPT",
                        "unwrap_ci_receipt": {
                            "cert_verified": True,
                            "run_id": 50444329180,
                            "url": VALID_CI_URL,
                        },
                        "files": [
                            {
                                "file_path": "research/stage22_phys_1b/formal/Stage22_CFO_Unwrap.lean",
                                "ci_provenance": {"cert_verified": True},
                            }
                        ],
                    }
                )
                + "\n",
            )
            _write_lf(
                root / "research/stage22_ticket_v2/gatekeeper_v2.py",
                "def issue_downstream_launch_ticket():\n    return {'total_launch_tickets_issued': 0, 'launch_ticket_issued': False}\n"
                "def verify_launch_ticket():\n    return True\n",
            )
            _write_lf(
                root / "research/stage22_ticket_v2/tests/test_ticket_v2.py",
                "def test_05_zero_tickets():\n    r = {'total_launch_tickets_issued': 0, 'launch_ticket_issued': False}\n    assert r['total_launch_tickets_issued'] == 0\n",
            )
            # Refresh SHA256SUMS for packages modified above
            for rel in (
                "research/stage22_stats_v2",
                "research/stage22_host_1a_v2",
                "research/stage22_parity_strict",
                "research/stage22_phys_1b_v2",
            ):
                _write_pkg_sums(root / rel)
            # Also keep synthetic Mod #1-#8 AST symbols present? Build fresh dot59 closures only + verify direct closure helper & 193 packet
            c_ok = audit_dot59_blocker_closures(root)
            self.assertTrue(c_ok["all_closed"], msg=c_ok)
            self.assertEqual(
                c_ok["lean_193"]["theorem_count_display"],
                "193 (177 frozen + 16 Unwrap cert-verified)",
            )
            # Test degraded F4 fails closed automatically even when require_dot59_closures=False
            _write_lf(
                root / "research/stage22_waveb_glue/waveb_q0_q5_pipeline.py",
                "def run_q0(verdict):\n"
                "    return {'passed': verdict in ('PASS', 'PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT')}\n"
                "def lock(q1):\n"
                "    return q1.get('execution_mode_locked', 'BATCHED_CACHED')\n"
                "def eval_q4(hits_by_snr):\n"
                "    return {'a_exact': float(hits_by_snr['10dB'])}\n",
            )
            c_bad = audit_dot59_blocker_closures(root)
            self.assertEqual(c_bad["F4"]["status"], "PENDING_F4_MERGE")
            self.assertEqual(len(c_bad["F4"]["open_defects"]), 5, msg=c_bad["F4"])
            pkt_f4 = build_dot59_packet(
                root, lean_ci_url=VALID_CI_URL, unit_test_log_path=log_path, run_live_checks=False
            )
            self.assertEqual(pkt_f4["verdict"], VERDICT_HOLD_WAVE_B_GPU)
            self.assertIn("DOT59_F4_WAVEB_GLUE_PENDING", {b["id"] for b in pkt_f4["blockers"]})
            self.assertEqual(pkt_f4["artifacts"]["lean_ci_url"]["effective_verified_theorems"], 193)


if __name__ == "__main__":
    unittest.main()
