"""Offline unit tests for the Choice-A single-Colab-L4 Wave-B driver."""
from __future__ import annotations

import ast
import contextlib
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

from research.stage22_colab_driver import (
    BLIND64_HOLD_STATUS,
    CHOICE_A_STAGE_ORDER,
    PINNED_QWEN35_REPO_ID,
    PINNED_QWEN35_REVISION,
    PROBE_BEGIN_MARKER,
    PROBE_END_MARKER,
    read_json_strict,
)
from research.stage22_colab_driver.colab_waveb_driver import (
    CUBudgetExceededError,
    ChoiceAViolationError,
    ColabWaveBDriver,
    DriverConfig,
    ReceiptVerificationError,
    StageExecutionError,
    main as driver_main,
    parse_colab_usage_output,
    parse_probe_output,
    safe_extract_receipt_tar,
    validate_choice_a_stages,
    validate_gpu_choice,
    verify_stage_receipt,
)
from research.stage22_colab_driver.remote_stage_templates import (
    TemplateValidationError,
    render_bootstrap_script,
    render_kernel_probe_script,
    render_stage_script,
    validate_extra_args,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
PKG_ROOT = Path(__file__).resolve().parents[1]
SAMPLE_SHA = "612a930c19b225578425fb02649225d3edf90ced"
SAMPLE_BT_SHA = "a" * 64
USAGE_ACTIVE_FMT = "Current balance: {bal:.2f} compute units\nUsage rate: 2.73/hr\nActive assignments: 1\n"
USAGE_RELEASED_FMT = "Current balance: {bal:.2f} compute units\nUsage rate: 0.00/hr\nActive assignments: 0\n"


def _make_receipt_tar(
    tar_path: Path,
    stage: str,
    *,
    commit_sha: str = SAMPLE_SHA,
    passed: bool = True,
    is_mock: bool = False,
    verdict: str = "PASS",
    backend_sha: str = SAMPLE_BT_SHA,
    winning_codec: str = "dense_signed_no_delim_155",
    q5_codec: str = "dense_signed_no_delim_155",
    downstream_ticket_issued: bool = True,
    include_pt: bool = False,
    blind64_status: str = BLIND64_HOLD_STATUS,
    blind64_auto_unseal_allowed: bool = False,
    peak_alloc_gib: float = 12.5,
    exec_mode_locked: str = "BATCHED_CACHED",
) -> None:
    tar_path.parent.mkdir(parents=True, exist_ok=True)
    files: dict[str, bytes] = {}
    if stage == "bootstrap":
        payload = {
            "stage": "bootstrap",
            "passed": passed,
            "verdict": "PASS" if passed else "FAIL_BOOTSTRAP",
            "cuda_available": True,
            "bf16_supported": True,
            "allow_tf32_matmul": False,
            "allow_tf32_cudnn": False,
            "vram_total_gib": 22.034,
            "commit_sha": commit_sha,
            "hf_revision": PINNED_QWEN35_REVISION,
            "qwen35_arch_available": True,
        }
        files["bootstrap/bootstrap_env_manifest.json"] = (
            json.dumps(payload, indent=2, sort_keys=True) + "\n"
        ).encode("utf-8")
    else:
        payload = {
            "stage": stage,
            "is_mock": is_mock,
            "passed": passed,
            "verdict": verdict,
            "backend_tuple_sha256": backend_sha,
        }
        if stage == "q1":
            payload["execution_mode_locked"] = exec_mode_locked
        elif stage == "q3":
            payload["downstream_ticket_issued"] = downstream_ticket_issued
        elif stage == "q4":
            payload["winning_codec"] = winning_codec
            payload["banned_alpha63_verified_disqualified"] = True
        elif stage == "q5":
            payload["codec_name"] = q5_codec
            payload["blind64_status"] = blind64_status
            payload["blind64_auto_unseal_allowed"] = blind64_auto_unseal_allowed
        files[f"{stage}/{stage}_receipt.json"] = (
            json.dumps(payload, indent=2, sort_keys=True) + "\n"
        ).encode("utf-8")

    files[f"{stage}/{stage}.log"] = f"[{stage}] ok\n".encode("utf-8")
    files[f"{stage}/{stage}.rc"] = b"0\n"
    digests = {k: hashlib.sha256(v).hexdigest() for k, v in sorted(files.items())}
    telemetry = {
        "stage": stage,
        "exit_code": 0,
        "wall_seconds": 12.34,
        "peak_cuda_allocated_gib": peak_alloc_gib,
        "peak_cuda_reserved_gib": peak_alloc_gib + 1.25,
        "receipt_files_sha256": digests,
    }
    files[f"{stage}/{stage}_telemetry.json"] = (
        json.dumps(telemetry, indent=2, sort_keys=True) + "\n"
    ).encode("utf-8")
    if include_pt:
        files[f"{stage}/checkpoints/leak.pt"] = b"FAKE_PT_WEIGHTS"

    with tarfile.open(tar_path, "w:gz") as tf:
        for name, data in sorted(files.items()):
            info = tarfile.TarInfo(name=name)
            info.size = len(data)
            tf.addfile(info, io.BytesIO(data))


def _stage_from_script_path(path_str: str) -> str:
    stem = Path(path_str).stem
    if stem == "bootstrap":
        return "bootstrap"
    if stem.startswith("stage_"):
        return stem[len("stage_") :]
    if stem.startswith("probe_"):
        return stem
    return stem


def _completed(argv: list[str], rc: int = 0, stdout: str = "", stderr: str = "") -> subprocess.CompletedProcess[str]:
    return subprocess.CompletedProcess(args=argv, returncode=rc, stdout=stdout, stderr=stderr)


class TestColabWaveBDriver(unittest.TestCase):
    def test_dry_run_generates_all_scripts_with_zero_colab_calls(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "dryrun"
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = driver_main(
                    [
                        "--dry-run",
                        "--out-dir",
                        str(out_dir),
                        "--commit-sha",
                        SAMPLE_SHA,
                        "--session-name",
                        "waveb-dryrun-test",
                    ]
                )
            self.assertEqual(rc, 0)
            self.assertTrue(json.loads(buf.getvalue())["passed"])
            summary = read_json_strict(out_dir / "driver_summary.json")
            plan = read_json_strict(out_dir / "execution_plan.json")
            self.assertEqual(summary["mode"], "dry_run")
            self.assertEqual(summary["colab_subprocess_calls"], 0)
            self.assertTrue(summary["choice_a_enforced"])
            self.assertTrue(summary["q6_q7_excluded"])
            self.assertEqual(summary["blind64_status"], BLIND64_HOLD_STATUS)
            self.assertEqual(tuple(plan["stage_order"]), CHOICE_A_STAGE_ORDER)
            self.assertIn("--gpu L4", plan["provision_cmd"])
            self.assertNotIn("q6", json.dumps(plan["stage_order"]).lower())
            self.assertNotIn("q7", json.dumps(plan["stage_order"]).lower())

            expected_scripts = [
                "bootstrap.py",
                "probe_kernel.py",
                "stage_q0.py",
                "stage_q1.py",
                "stage_q2.py",
                "stage_q3.py",
                "stage_q4.py",
                "stage_q5.py",
            ]
            for name in expected_scripts:
                sp = out_dir / "scripts" / name
                self.assertTrue(sp.is_file(), f"Missing generated script {name}")
                raw = sp.read_bytes()
                self.assertNotIn(b"\r", raw, f"CR found in {name}")
                self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM found in {name}")
                compile(raw.decode("utf-8"), name, "exec")

            # Also confirm DriverConfig blocks any accidental subprocess call in dry_run.
            cfg = DriverConfig(local_out_dir=out_dir, commit_sha=SAMPLE_SHA, dry_run=True)
            drv = ColabWaveBDriver(cfg)
            with self.assertRaises(ChoiceAViolationError):
                drv._exec_colab(["usage"], timeout_s=5.0)

    def test_choice_a_strictly_bans_q6_q7_blind64_all_and_non_l4(self) -> None:
        for bad_stage in ("q6", "q7", "blind64", "blind128_v2", "confirm128", "all", "q8"):
            with self.assertRaises(ChoiceAViolationError):
                validate_choice_a_stages(("bootstrap", "q0", bad_stage))
        with self.assertRaises(ChoiceAViolationError):
            validate_choice_a_stages(("q2", "q1"))
        with self.assertRaises(ChoiceAViolationError):
            validate_choice_a_stages(("q1", "q1"))
        for bad_gpu in ("T4", "A100", "H100", "CPU"):
            with self.assertRaises(ChoiceAViolationError):
                validate_gpu_choice(bad_gpu)
        for bad_stage in ("q6", "q7", "all", "bootstrap"):
            with self.assertRaises(TemplateValidationError):
                render_stage_script(bad_stage, "/content/out")
        with self.assertRaises(TemplateValidationError):
            validate_extra_args(["--mock"], stage="q1")
        with self.assertRaises(TemplateValidationError):
            validate_extra_args(["--stage", "q6"], stage="q5")
        with self.assertRaises(TemplateValidationError):
            validate_extra_args(["--q4-codecs", "base352,alpha63"], stage="q4")
        with self.assertRaises(TemplateValidationError):
            validate_extra_args(["--q4-codecs=space_alpha_bijective_63"], stage="q4")
        with self.assertRaises(TemplateValidationError):
            render_bootstrap_script(
                "https://github.com/org/repo.git",
                "main",
                SAMPLE_SHA,
                "/content/blind64_out",
            )
        with self.assertRaises(TemplateValidationError):
            validate_extra_args(["--q4-codecs", "--other-flag"], stage="q4")

    def test_bootstrap_script_contract_and_pinned_qwen35(self) -> None:
        src = render_bootstrap_script(
            "https://github.com/20171806011/EM-FloatFormer.git",
            "main",
            SAMPLE_SHA,
            "/content/waveb_out",
        )
        ast.parse(src)
        self.assertNotIn("\r", src)
        for needle in (
            "torch.backends.cuda.matmul.allow_tf32 = False",
            "torch.backends.cudnn.allow_tf32 = False",
            "flash-linear-attention",
            "--only-binary=:all:",
            "causal-conv1d",
            "Qwen3_5ForConditionalGeneration",
            PINNED_QWEN35_REPO_ID,
            PINNED_QWEN35_REVISION,
            "/content/hf_cache",
            "bootstrap_env_manifest.json",
            SAMPLE_SHA,
            "min_vram_gib",
        ):
            self.assertIn(needle, src)

    def test_stage_script_contract_and_child_trampoline_ast(self) -> None:
        src = render_stage_script(
            "q3",
            "/content/waveb_out",
            extra_args=("--q2-steps=16",),
            expected_commit_sha=SAMPLE_SHA,
        )
        tree = ast.parse(src)
        self.assertNotIn("\r", src)
        for needle in (
            "python -B -u -m research.stage22_waveb_glue.waveb_q0_q5_pipeline",
            "--stage q3",
            "--device cuda",
            "--dtype bfloat16",
            "--out-dir /content/waveb_out",
            "torch.cuda.max_memory_allocated",
            "torch.cuda.max_memory_reserved",
            ".pt",
            "{STAGE}_receipts.tar.gz",
            "HEARTBEAT",
        ):
            self.assertIn(needle, src)

        # Extract and compile CHILD_TRAMPOLINE_SOURCE to guarantee valid Python syntax.
        trampoline_src = None
        for node in tree.body:
            if isinstance(node, ast.Assign):
                for tgt in node.targets:
                    if isinstance(tgt, ast.Name) and tgt.id == "CHILD_TRAMPOLINE_SOURCE":
                        trampoline_src = ast.literal_eval(node.value)
        self.assertIsNotNone(trampoline_src)
        compile(trampoline_src, "child_trampoline.py", "exec")

    def test_finally_guarantees_gpu_stop_on_stage_failure(self) -> None:
        calls: list[list[str]] = []
        stopped = False

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stopped
            calls.append(list(argv))
            sub = argv[3]
            if sub == "usage":
                return _completed(argv, 0, USAGE_RELEASED_FMT.format(bal=2410.0) if stopped else USAGE_ACTIVE_FMT.format(bal=2410.5))
            if sub == "new":
                return _completed(argv, 0, "Created session")
            if sub == "stop":
                stopped = True
                return _completed(argv, 0, "Stopped session")
            if sub == "exec":
                st = _stage_from_script_path(argv[argv.index("-f") + 1])
                if st == "q2":
                    return _completed(argv, 1, "", "RuntimeError: Q2 anchor failed closed")
                return _completed(argv, 0, f"[{st}] done\n")
            if sub == "download":
                remote_p, local_p = argv[6], Path(argv[7])
                st = Path(remote_p).parent.name
                _make_receipt_tar(local_p, st)
                return _completed(argv, 0, "downloaded")
            raise AssertionError(f"Unexpected colab argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "live_fail"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-fail",
                dry_run=False,
                probe_base_backoff_s=0.0,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            with self.assertRaises(StageExecutionError):
                drv.run()

            self.assertTrue(stopped)
            stop_cmds = [c for c in calls if c[3] == "stop"]
            self.assertEqual(len(stop_cmds), 1)
            rel = read_json_strict(out_dir / "gpu_release_receipt.json")
            self.assertTrue(rel["stop_invoked"])
            self.assertTrue(rel["verified_released"])
            self.assertEqual(rel["parsed_active_assignments"], 0)
            self.assertEqual(rel["parsed_burn_rate_cu_per_hr"], 0.0)
            summary = read_json_strict(out_dir / "driver_summary.json")
            self.assertFalse(summary["passed"])
            self.assertEqual(summary["stages_completed"], ["bootstrap", "q0", "q1"])
            self.assertNotIn("q3", summary["stages_completed"])
            self.assertNotIn("q4", summary["stages_completed"])
            self.assertNotIn("q5", summary["stages_completed"])

    def test_finally_guarantees_gpu_stop_on_keyboard_interrupt(self) -> None:
        stopped = False

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stopped
            sub = argv[3]
            if sub == "usage":
                return _completed(argv, 0, USAGE_RELEASED_FMT.format(bal=2400.0) if stopped else USAGE_ACTIVE_FMT.format(bal=2400.2))
            if sub == "new":
                return _completed(argv, 0, "ok")
            if sub == "stop":
                stopped = True
                return _completed(argv, 0, "stopped")
            if sub == "exec":
                st = _stage_from_script_path(argv[argv.index("-f") + 1])
                if st == "q0":
                    raise KeyboardInterrupt("operator cancel")
                return _completed(argv, 0, "ok")
            if sub == "download":
                _make_receipt_tar(Path(argv[7]), Path(argv[6]).parent.name)
                return _completed(argv, 0, "ok")
            raise AssertionError(f"Unexpected argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "live_sigint"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-sigint",
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            with self.assertRaises(KeyboardInterrupt):
                drv.run()
            self.assertTrue(stopped)
            rel = read_json_strict(out_dir / "gpu_release_receipt.json")
            self.assertTrue(rel["verified_released"])
            self.assertEqual(rel["reason"], "ABORT:KeyboardInterrupt")

    def test_live_full_choice_a_success_releases_after_q5(self) -> None:
        calls: list[list[str]] = []
        stopped = False
        bal = 2428.76

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stopped, bal
            calls.append(list(argv))
            sub = argv[3]
            if sub == "usage":
                return _completed(argv, 0, USAGE_RELEASED_FMT.format(bal=bal) if stopped else USAGE_ACTIVE_FMT.format(bal=bal))
            if sub == "new":
                return _completed(argv, 0, "provisioned L4")
            if sub == "stop":
                stopped = True
                return _completed(argv, 0, "stopped L4")
            if sub == "exec":
                bal -= 0.4
                return _completed(argv, 0, "stage ok\n")
            if sub == "download":
                _make_receipt_tar(Path(argv[7]), Path(argv[6]).parent.name)
                return _completed(argv, 0, "downloaded")
            raise AssertionError(f"Unexpected argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "live_ok"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-ok",
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            summary = drv.run()
            self.assertTrue(summary["passed"])
            self.assertEqual(tuple(summary["stages_completed"]), CHOICE_A_STAGE_ORDER)
            self.assertEqual(summary["backend_tuple_lock_sha256"], SAMPLE_BT_SHA)
            self.assertEqual(summary["q4_winning_codec"], "dense_signed_no_delim_155")
            self.assertTrue(summary["release_receipt"]["verified_released"])
            self.assertTrue(stopped)
            flat = " ".join(" ".join(c) for c in calls).lower()
            self.assertNotIn("q6", flat)
            self.assertNotIn("q7", flat)
            self.assertNotIn("blind64", flat)

    def test_websocket_drop_recovers_via_kernel_probe_without_rerun(self) -> None:
        exec_counts: dict[str, int] = {}
        stopped = False

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stopped
            sub = argv[3]
            if sub == "usage":
                return _completed(argv, 0, USAGE_RELEASED_FMT.format(bal=2420.0) if stopped else USAGE_ACTIVE_FMT.format(bal=2420.5))
            if sub == "new":
                return _completed(argv, 0, "ok")
            if sub == "stop":
                stopped = True
                return _completed(argv, 0, "ok")
            if sub == "exec":
                st = _stage_from_script_path(argv[argv.index("-f") + 1])
                exec_counts[st] = exec_counts.get(st, 0) + 1
                if st == "q2":
                    raise ConnectionResetError("WebSocket 1006 connection reset by peer")
                if st == "probe_q2":
                    probe_payload = {
                        "ok": True,
                        "stage": "q2",
                        "rc_exists": True,
                        "rc_value": 0,
                        "pid_alive": False,
                        "tar_exists": True,
                        "tar_bytes": 1024,
                    }
                    return _completed(
                        argv,
                        0,
                        f"noise\n{PROBE_BEGIN_MARKER}\n{json.dumps(probe_payload)}\n{PROBE_END_MARKER}\n",
                    )
                return _completed(argv, 0, "ok")
            if sub == "download":
                _make_receipt_tar(Path(argv[7]), Path(argv[6]).parent.name)
                return _completed(argv, 0, "ok")
            raise AssertionError(f"Unexpected argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "live_ws_complete"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-ws1",
                stages=("q2",),
                dry_run=False,
                probe_base_backoff_s=0.0,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            summary = drv.run()
            self.assertTrue(summary["passed"])
            # q2 was NOT double-executed after WebSocket drop because probe saw rc=0 + tar!
            self.assertEqual(exec_counts["q2"], 1)
            self.assertEqual(exec_counts["probe_q2"], 1)
            self.assertEqual(len(summary["recovery_log"]), 1)
            self.assertTrue(stopped)

    def test_websocket_drop_waits_inflight_and_retries_cleanly(self) -> None:
        exec_counts: dict[str, int] = {}
        probe_seq = [
            {"ok": True, "stage": "q2", "rc_exists": False, "rc_value": None, "pid_alive": True, "tar_exists": False},
            {"ok": True, "stage": "q2", "rc_exists": False, "rc_value": None, "pid_alive": False, "tar_exists": False},
        ]
        stopped = False

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stopped
            sub = argv[3]
            if sub == "usage":
                return _completed(argv, 0, USAGE_RELEASED_FMT.format(bal=2420.0) if stopped else USAGE_ACTIVE_FMT.format(bal=2420.5))
            if sub == "new":
                return _completed(argv, 0, "ok")
            if sub == "stop":
                stopped = True
                return _completed(argv, 0, "ok")
            if sub == "exec":
                st = _stage_from_script_path(argv[argv.index("-f") + 1])
                exec_counts[st] = exec_counts.get(st, 0) + 1
                if st == "q2" and exec_counts["q2"] == 1:
                    return _completed(argv, 1, "", "WebSocket closed unexpectedly (1006)")
                if st == "probe_q2":
                    payload = probe_seq.pop(0)
                    return _completed(
                        argv,
                        0,
                        f"{PROBE_BEGIN_MARKER}\n{json.dumps(payload)}\n{PROBE_END_MARKER}\n",
                    )
                return _completed(argv, 0, "ok")
            if sub == "download":
                _make_receipt_tar(Path(argv[7]), Path(argv[6]).parent.name)
                return _completed(argv, 0, "ok")
            raise AssertionError(f"Unexpected argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "live_ws_retry"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-ws2",
                stages=("q2",),
                dry_run=False,
                probe_base_backoff_s=0.0,
                inflight_poll_sleep_s=0.0,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            summary = drv.run()
            self.assertTrue(summary["passed"])
            # Waited for live PID on probe #1, saw exit without rc on probe #2, then retried q2 once.
            self.assertEqual(exec_counts["probe_q2"], 2)
            self.assertEqual(exec_counts["q2"], 2)
            self.assertTrue(stopped)

    def test_receipt_and_tar_verification_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            # 1. Reject .pt checkpoint inside receipt archive
            bad_tar = td_p / "q3_pt.tar.gz"
            _make_receipt_tar(bad_tar, "q3", include_pt=True)
            with self.assertRaises(ReceiptVerificationError):
                safe_extract_receipt_tar(bad_tar, td_p / "ext_pt")

            # 2. Reject path traversal inside archive
            trav_tar = td_p / "trav.tar.gz"
            with tarfile.open(trav_tar, "w:gz") as tf:
                info = tarfile.TarInfo(name="../escape.json")
                data = b"{}\n"
                info.size = len(data)
                tf.addfile(info, io.BytesIO(data))
            with self.assertRaises(ReceiptVerificationError):
                safe_extract_receipt_tar(trav_tar, td_p / "ext_trav")

            # 3. Reject mock receipt, passed=False, alpha63 winner, backend mismatch, Q0 sign-probe-only default
            cases = [
                ("q1", {"is_mock": True}, {}),
                ("q2", {"passed": False}, {}),
                ("q2", {"backend_sha": "b" * 64}, {"expected_backend_tuple_sha256": SAMPLE_BT_SHA}),
                ("q3", {"downstream_ticket_issued": False}, {}),
                ("q4", {"winning_codec": "alpha63"}, {}),
                ("q5", {"q5_codec": "base352"}, {"expected_winning_codec": "dense_signed_no_delim_155"}),
                ("q0", {"verdict": "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT"}, {}),
            ]
            for idx, (st, tar_kw, ver_kw) in enumerate(cases):
                tp = td_p / f"case_{idx}.tar.gz"
                ed = td_p / f"ext_{idx}"
                _make_receipt_tar(tp, st, **tar_kw)
                safe_extract_receipt_tar(tp, ed)
                with self.assertRaises(ReceiptVerificationError, msg=f"case {idx} ({st}) did not fail"):
                    verify_stage_receipt(st, ed, expected_commit_sha=SAMPLE_SHA, **ver_kw)

            # 4. Explicitly allowed Q0 sign-probe-only marks diagnostic_only=True
            q0_tp = td_p / "q0_diag.tar.gz"
            q0_ed = td_p / "ext_q0_diag"
            _make_receipt_tar(q0_tp, "q0", verdict="PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT")
            safe_extract_receipt_tar(q0_tp, q0_ed)
            ver_ok = verify_stage_receipt(
                "q0",
                q0_ed,
                expected_commit_sha=SAMPLE_SHA,
                allow_q0_sign_probe_only=True,
            )
            self.assertTrue(ver_ok["passed"])
            self.assertTrue(ver_ok["diagnostic_only"])

    def test_usage_parser_and_cu_budget_guard_stops_gpu(self) -> None:
        good = parse_colab_usage_output(USAGE_RELEASED_FMT.format(bal=2428.76))
        self.assertTrue(good["fully_released"])
        self.assertEqual(good["remaining_cu"], 2428.76)

        for bad_txt in (
            "",
            "Current balance: 100.00 compute units\nUsage rate: 10.00/hr\nActive assignments: 0\n",
            "Current balance: 100.00 compute units\nUsage rate: 0.00/hr\nActive assignments: 10\n",
            "Current balance: 100.00 compute units\nUsage rate: 0.00/hr\nActive assignments: 0\nActive assignments: 1\n",
        ):
            self.assertFalse(parse_colab_usage_output(bad_txt)["fully_released"], bad_txt)

        stopped = False
        bal = 100.0

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stopped, bal
            sub = argv[3]
            if sub == "usage":
                return _completed(argv, 0, USAGE_RELEASED_FMT.format(bal=bal) if stopped else USAGE_ACTIVE_FMT.format(bal=bal))
            if sub == "new":
                return _completed(argv, 0, "ok")
            if sub == "stop":
                stopped = True
                return _completed(argv, 0, "ok")
            if sub == "exec":
                bal -= 12.0
                return _completed(argv, 0, "ok")
            if sub == "download":
                _make_receipt_tar(Path(argv[7]), Path(argv[6]).parent.name)
                return _completed(argv, 0, "ok")
            raise AssertionError(f"Unexpected argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "live_budget"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-budget",
                stages=("q0", "q1"),
                max_cu_budget=5.0,
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            with self.assertRaises(CUBudgetExceededError):
                drv.run()
            self.assertTrue(stopped)
            self.assertTrue(read_json_strict(out_dir / "gpu_release_receipt.json")["verified_released"])

    def test_probe_executes_locally_and_package_lf_hygiene(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            # Zero-arg probe executes cleanly locally.
            bare_probe = td_p / "probe_bare.py"
            bare_probe.write_bytes(render_kernel_probe_script().encode("utf-8"))
            bare_proc = subprocess.run(
                [sys.executable, "-B", str(bare_probe)],
                capture_output=True,
                text=True,
                timeout=60,
                check=True,
            )
            bare_parsed = parse_probe_output(bare_proc.stdout)
            self.assertTrue(bare_parsed["ok"])
            self.assertIsNone(bare_parsed["stage"])

            # Parameterized probe rejects Windows drive paths and reports rc/tar/log tail on remote POSIX paths.
            with self.assertRaises(TemplateValidationError):
                render_kernel_probe_script(stage="q1", out_root=td_p.as_posix())
            st_dir = td_p / "q1"
            st_dir.mkdir()
            (st_dir / "q1.rc").write_bytes(b"0\n")
            (st_dir / "q1.log").write_bytes(b"line1\nline2\n")
            _make_receipt_tar(st_dir / "q1_receipts.tar.gz", "q1")
            probe_src = render_kernel_probe_script(stage="q1", out_root="/content/waveb_probe_tmp")
            ast.parse(probe_src)
            probe_py = td_p / "probe_q1.py"
            # Override CFG["out_root"] only in the temp execution copy to exercise the live file inspection path.
            probe_exec = probe_src + f"\nCFG['out_root'] = {str(td_p)!r}\n"
            probe_py.write_bytes(
                probe_exec.replace('if __name__ == "__main__":\n    main()', "").encode("utf-8")
                + b"\nmain()\n"
            )
            proc = subprocess.run(
                [sys.executable, "-B", str(probe_py)],
                capture_output=True,
                text=True,
                timeout=60,
                check=True,
            )
            parsed = parse_probe_output(proc.stdout)
            self.assertTrue(parsed["ok"])
            self.assertTrue(parsed["rc_exists"])
            self.assertEqual(parsed["rc_value"], 0)
            self.assertTrue(parsed["tar_exists"])
            self.assertEqual(parsed["log_tail"], ["line1", "line2"])

        # Enforce pure-LF, UTF-8 no-BOM, zero double backslashes across package files.
        double_bs = chr(92) * 2
        for path in sorted(PKG_ROOT.rglob("*")):
            if not path.is_file() or "__pycache__" in path.parts:
                continue
            raw = path.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM in {path}")
            self.assertNotIn(b"\r", raw, f"CR found in {path}")
            text = raw.decode("utf-8")
            self.assertEqual(text.count(double_bs), 0, f"Literal double backslash in {path}")


if __name__ == "__main__":
    unittest.main()
