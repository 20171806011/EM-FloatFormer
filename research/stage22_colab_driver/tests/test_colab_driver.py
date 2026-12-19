"""Offline unit tests for the Choice-A single-Colab-L4 Wave-B driver."""
from __future__ import annotations

import ast
import contextlib
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import unittest

from research.stage22_colab_driver import (
    BLIND64_HOLD_STATUS,
    BUDGET_CONTROL_SEMANTICS,
    CHOICE_A_STAGE_ORDER,
    DEFAULT_CU_SAFETY_RESERVE,
    PINNED_QWEN35_REPO_ID,
    PINNED_QWEN35_REVISION,
    PROBE_BEGIN_MARKER,
    PROBE_END_MARKER,
    Q0_DIAGNOSTIC_OPT_IN_MODE,
    read_json_strict,
)
from research.stage22_colab_driver.colab_waveb_driver import (
    CUBudgetExceededError,
    ChoiceAViolationError,
    ColabWaveBDriver,
    DriverConfig,
    GpuReleaseVerificationError,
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
    downstream_ticket_issued: bool | None = True,
    is_diagnostic_only: bool | None = None,
    full_q0_qualification_proven: bool | None = None,
    authorized_to_advance: bool | None = None,
    sign_probe_sanity_passed: bool | None = None,
    include_pt: bool = False,
    blind64_status: str = BLIND64_HOLD_STATUS,
    blind64_auto_unseal_allowed: bool = False,
    peak_alloc_gib: float = 12.5,
    exec_mode_locked: str = "BATCHED_CACHED",
    extra_fields: dict[str, object] | None = None,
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
        if stage == "q0":
            is_diag_verdict = verdict in (
                "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT",
                "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT",
            )
            if is_diagnostic_only is not None:
                payload["is_diagnostic_only"] = is_diagnostic_only
            elif verdict == "PASS":
                payload["is_diagnostic_only"] = False
            elif is_diag_verdict:
                payload["is_diagnostic_only"] = True
            if full_q0_qualification_proven is not None:
                payload["full_q0_qualification_proven"] = full_q0_qualification_proven
            elif verdict == "PASS":
                payload["full_q0_qualification_proven"] = True
            elif is_diag_verdict:
                payload["full_q0_qualification_proven"] = False
            if downstream_ticket_issued is not None:
                payload["downstream_ticket_issued"] = (
                    False if (is_diag_verdict and downstream_ticket_issued is True) else downstream_ticket_issued
                )
            if authorized_to_advance is not None:
                payload["authorized_to_advance"] = authorized_to_advance
            elif verdict == "PASS":
                payload["authorized_to_advance"] = True
            if sign_probe_sanity_passed is not None:
                payload["sign_probe_sanity"] = {"passed": sign_probe_sanity_passed}
        else:
            if is_diagnostic_only is not None:
                payload["is_diagnostic_only"] = is_diagnostic_only
            if authorized_to_advance is not None:
                payload["authorized_to_advance"] = authorized_to_advance
            if stage == "q1":
                payload["execution_mode_locked"] = exec_mode_locked
            elif stage == "q3" and downstream_ticket_issued is not None:
                payload["downstream_ticket_issued"] = downstream_ticket_issued
            elif stage == "q4":
                payload["winning_codec"] = winning_codec
                payload["banned_alpha63_verified_disqualified"] = True
            elif stage == "q5":
                payload["codec_name"] = q5_codec
                payload["blind64_status"] = blind64_status
                payload["blind64_auto_unseal_allowed"] = blind64_auto_unseal_allowed
        if extra_fields:
            payload.update(extra_fields)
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
            self.assertFalse(plan["q0_has_archived_ckpt"])
            self.assertFalse(plan["q0_opt_in_diagnostic_only"])
            self.assertFalse(plan["q0_scientific_ticket_expected"])
            self.assertFalse(summary["q0_has_archived_ckpt"])
            self.assertFalse(summary["q0_opt_in_diagnostic_only"])
            self.assertFalse(summary["q0_scientific_ticket_expected"])
            self.assertEqual(plan["budget_control_semantics"], BUDGET_CONTROL_SEMANTICS)
            self.assertEqual(plan["cu_safety_reserve"], DEFAULT_CU_SAFETY_RESERVE)
            self.assertEqual(plan["effective_trigger_cu"], plan["max_cu_budget"] - DEFAULT_CU_SAFETY_RESERVE)
            self.assertFalse(plan["local_exit_equals_released_capacity"])
            self.assertTrue(plan["durable_stop_receipt_required"])
            self.assertEqual(summary["budget_control_semantics"], BUDGET_CONTROL_SEMANTICS)
            self.assertFalse(summary["local_exit_equals_released_capacity"])
            self.assertTrue(summary["durable_stop_receipt_required"])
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
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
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
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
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
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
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

            # 3. Reject mock receipt, passed=False, alpha63 winner, backend mismatch, Q0 diagnostic/unqualified cases, and q1..q5 non-advancing receipts
            cases = [
                ("q1", {"is_mock": True}, {}),
                ("q1", {"authorized_to_advance": False}, {}),
                ("q1", {"is_diagnostic_only": True}, {}),
                ("q2", {"passed": False}, {}),
                ("q2", {"backend_sha": "b" * 64}, {"expected_backend_tuple_sha256": SAMPLE_BT_SHA}),
                ("q2", {"authorized_to_advance": False}, {"allow_q0_sign_probe_only": True}),
                ("q3", {"downstream_ticket_issued": False}, {}),
                ("q3", {"is_diagnostic_only": True}, {"allow_q0_sign_probe_only": True}),
                ("q4", {"winning_codec": "alpha63"}, {}),
                ("q4", {"authorized_to_advance": False}, {}),
                ("q5", {"q5_codec": "base352"}, {"expected_winning_codec": "dense_signed_no_delim_155"}),
                ("q5", {"is_diagnostic_only": True}, {}),
                ("q5", {"verdict": "DIAGNOSTIC_ONLY_REDUCED_PANEL"}, {}),
                ("q5", {"verdict": "EXPLORATORY_ONLY_ROOT_OVERLAP"}, {}),
                ("q5", {"extra_fields": {"formal_pub128_support_verified": False}}, {}),
                ("q0", {"verdict": "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT"}, {}),
                ("q0", {"verdict": "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT"}, {}),
                ("q0", {"is_diagnostic_only": True}, {}),
                ("q0", {"full_q0_qualification_proven": False}, {}),
                ("q0", {"downstream_ticket_issued": False}, {}),
                ("q0", {"authorized_to_advance": False}, {}),
                ("q0", {"verdict": "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT", "sign_probe_sanity_passed": False}, {"allow_q0_sign_probe_only": True}),
                ("q0", {"verdict": "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT", "extra_fields": {"diagnostic_ok": False}}, {"allow_q0_sign_probe_only": True}),
                ("q0", {"verdict": "FAIL_SIGN_PROBE_DIAGNOSTIC"}, {"allow_q0_sign_probe_only": True}),
            ]
            for idx, (st, tar_kw, ver_kw) in enumerate(cases):
                tp = td_p / f"case_{idx}.tar.gz"
                ed = td_p / f"ext_{idx}"
                _make_receipt_tar(tp, st, **tar_kw)
                safe_extract_receipt_tar(tp, ed)
                with self.assertRaises(ReceiptVerificationError, msg=f"case {idx} ({st}) did not fail"):
                    verify_stage_receipt(st, ed, expected_commit_sha=SAMPLE_SHA, **ver_kw)

            # 4. Explicitly allowed Q0 sign-probe-only marks diagnostic_only=True, no scientific ticket
            for idx, diag_verdict in enumerate(
                ("PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT", "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT")
            ):
                q0_tp = td_p / f"q0_diag_{idx}.tar.gz"
                q0_ed = td_p / f"ext_q0_diag_{idx}"
                _make_receipt_tar(q0_tp, "q0", verdict=diag_verdict, sign_probe_sanity_passed=True)
                safe_extract_receipt_tar(q0_tp, q0_ed)
                ver_ok = verify_stage_receipt(
                    "q0",
                    q0_ed,
                    expected_commit_sha=SAMPLE_SHA,
                    allow_q0_sign_probe_only=True,
                )
                self.assertTrue(ver_ok["passed"])
                self.assertTrue(ver_ok["diagnostic_ok"])
                self.assertTrue(ver_ok["diagnostic_only"])
                self.assertFalse(ver_ok["q0_scientific_ticket_issued"])
                self.assertTrue(ver_ok["authorized_to_advance"])
                self.assertEqual(
                    ver_ok["advancement_mode"],
                    Q0_DIAGNOSTIC_OPT_IN_MODE,
                )
                self.assertEqual(
                    ver_ok["q0_advancement_mode"],
                    Q0_DIAGNOSTIC_OPT_IN_MODE,
                )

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
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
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

        # Enforce UTF-8 no-BOM, zero bare CR (and pure-LF outside Windows eol=crlf checkout),
        # and zero double backslashes across package files.
        double_bs = chr(92) * 2
        for path in sorted(PKG_ROOT.rglob("*")):
            if not path.is_file() or "__pycache__" in path.parts:
                continue
            raw = path.read_bytes()
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"), f"BOM in {path}")
            if sys.platform != "win32":
                self.assertNotIn(b"\r", raw, f"CR found in {path}")
            else:
                # Reject any lone CR not part of CRLF while git index remains pure LF (i/lf).
                self.assertNotIn(b"\r", raw.replace(b"\r\n", b"\n"), f"Bare CR found in {path}")
            text = raw.decode("utf-8")
            self.assertEqual(text.count(double_bs), 0, f"Literal double backslash in {path}")

    def test_counterexample_provision_timeout_remote_created_still_stops_and_verifies(self) -> None:
        calls: list[list[str]] = []
        remote_created = False
        stopped = False
        ledger_during_new: dict[str, object] = {}

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "live_prov_timeout"

            def fake_run(argv: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
                nonlocal remote_created, stopped, ledger_during_new
                calls.append(list(argv))
                sub = argv[3]
                if sub == "usage":
                    active = remote_created and not stopped
                    txt = USAGE_ACTIVE_FMT.format(bal=2410.0) if active else USAGE_RELEASED_FMT.format(bal=2410.0)
                    return _completed(argv, 0, txt)
                if sub == "new":
                    ledger_during_new = read_json_strict(out_dir / "allocation_attempt_ledger.json")
                    remote_created = True
                    raise subprocess.TimeoutExpired(argv, float(kwargs.get("timeout", 300.0)))
                if sub == "stop":
                    stopped = True
                    return _completed(argv, 0, "Stopped session")
                raise AssertionError(f"Unexpected colab argv after provision timeout: {argv}")

            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-prov-to",
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            with self.assertRaises(subprocess.TimeoutExpired):
                drv.run()

            self.assertTrue(ledger_during_new.get("allocation_attempted"))
            self.assertEqual(ledger_during_new.get("status"), "ALLOCATION_IN_FLIGHT")
            self.assertEqual(ledger_during_new.get("session_name"), "waveb-l4-prov-to")
            self.assertEqual(ledger_during_new.get("gpu_variant"), "L4")
            self.assertEqual(ledger_during_new.get("commit_sha"), SAMPLE_SHA)
            self.assertTrue(str(ledger_during_new.get("attempt_started_utc", "")).endswith("Z"))

            self.assertTrue(stopped)
            stop_cmds = [c for c in calls if c[3] == "stop" and c[4:6] == ["-s", "waveb-l4-prov-to"]]
            self.assertEqual(len(stop_cmds), 1)
            exec_cmds = [c for c in calls if c[3] == "exec"]
            self.assertEqual(len(exec_cmds), 0)
            usage_after_stop = [c for c in calls[calls.index(stop_cmds[0]) + 1 :] if c[3] == "usage"]
            self.assertGreaterEqual(len(usage_after_stop), 1)

            rel = read_json_strict(out_dir / "gpu_release_receipt.json")
            self.assertTrue(rel["stop_invoked"])
            self.assertTrue(rel["verified_released"])
            self.assertFalse(rel["cleanup_failure_alert"])
            ledger_final = read_json_strict(out_dir / "allocation_attempt_ledger.json")
            self.assertEqual(ledger_final["status"], "RELEASED_VERIFIED")
            self.assertFalse((out_dir / "CLEANUP_FAILURE_ALERT.json").exists())

    def test_counterexample_cleanup_failure_emits_alert_and_raises(self) -> None:
        for case_name, usage_after_stop in (
            ("active_still_1", USAGE_ACTIVE_FMT.format(bal=2405.0)),
            ("stop_rc_nonzero_even_zero_usage", USAGE_RELEASED_FMT.format(bal=2405.0)),
        ):
            with self.subTest(case=case_name), tempfile.TemporaryDirectory() as td:
                out_dir = Path(td) / f"live_cleanup_{case_name}"
                stop_calls = 0

                def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
                    nonlocal stop_calls
                    sub = argv[3]
                    if sub == "usage":
                        txt = usage_after_stop if stop_calls > 0 else USAGE_ACTIVE_FMT.format(bal=2405.0)
                        return _completed(argv, 0, txt)
                    if sub == "new":
                        return _completed(argv, 0, "provisioned")
                    if sub == "stop":
                        stop_calls += 1
                        return _completed(argv, 1, "", "HTTP 503 stop failed")
                    if sub == "exec":
                        return _completed(argv, 0, "ok\n")
                    if sub == "download":
                        _make_receipt_tar(Path(argv[7]), Path(argv[6]).parent.name)
                        return _completed(argv, 0, "ok")
                    raise AssertionError(f"Unexpected argv: {argv}")

                cfg = DriverConfig(
                    local_out_dir=out_dir,
                    commit_sha=SAMPLE_SHA,
                    session_name="waveb-l4-cleanup-fail",
                    stages=("q0",),
                    stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
                    dry_run=False,
                    max_stop_retries=2,
                    stop_retry_sleep_s=0.0,
                )
                drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
                err_buf = io.StringIO()
                with contextlib.redirect_stderr(err_buf):
                    with self.assertRaises(GpuReleaseVerificationError):
                        drv.run()

                self.assertEqual(stop_calls, 2)
                self.assertIn("CLEANUP_FAILURE_ALERT", err_buf.getvalue())
                alert = read_json_strict(out_dir / "CLEANUP_FAILURE_ALERT.json")
                self.assertEqual(alert["severity"], "CRITICAL")
                self.assertTrue(alert["cleanup_failure_alert"])
                self.assertFalse(alert["verified_released"])
                self.assertFalse(alert["stop_succeeded"])
                rel = read_json_strict(out_dir / "gpu_release_receipt.json")
                self.assertFalse(rel["verified_released"])
                self.assertTrue(rel["cleanup_failure_alert"])
                ledger = read_json_strict(out_dir / "allocation_attempt_ledger.json")
                self.assertEqual(ledger["status"], "RELEASE_FAILED_ALERT")
                summary = read_json_strict(out_dir / "driver_summary.json")
                self.assertFalse(summary["passed"])
                self.assertTrue(summary["cleanup_failure_alert"])
                self.assertTrue(any(ev["event"] == "CLEANUP_FAILURE_ALERT" for ev in summary["events"]))

    def test_counterexample_q0_diagnostic_only_new_enum_blocked_before_q1(self) -> None:
        exec_stages: list[str] = []
        stopped = False

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stopped
            sub = argv[3]
            if sub == "usage":
                return _completed(
                    argv,
                    0,
                    USAGE_RELEASED_FMT.format(bal=2420.0) if stopped else USAGE_ACTIVE_FMT.format(bal=2420.0),
                )
            if sub == "new":
                return _completed(argv, 0, "ok")
            if sub == "stop":
                stopped = True
                return _completed(argv, 0, "stopped")
            if sub == "exec":
                st = _stage_from_script_path(argv[argv.index("-f") + 1])
                exec_stages.append(st)
                if st in ("q1", "q2", "q3", "q4", "q5"):
                    raise AssertionError(f"Expensive stage {st} MUST NOT run after diagnostic-only Q0")
                return _completed(argv, 0, "ok\n")
            if sub == "download":
                remote_p, local_p = argv[6], Path(argv[7])
                st = Path(remote_p).parent.name
                if st == "q0":
                    _make_receipt_tar(
                        local_p,
                        "q0",
                        passed=True,
                        is_mock=False,
                        verdict="DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT",
                        is_diagnostic_only=True,
                        full_q0_qualification_proven=False,
                        downstream_ticket_issued=False,
                        sign_probe_sanity_passed=True,
                    )
                else:
                    _make_receipt_tar(local_p, st)
                return _completed(argv, 0, "downloaded")
            raise AssertionError(f"Unexpected argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "live_q0_diag_block"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-q0-diag",
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            with self.assertRaises(ReceiptVerificationError) as ctx:
                drv.run()

            self.assertIn("diagnostic_ok=True", str(ctx.exception))
            self.assertIn("authorized_to_advance=False", str(ctx.exception))
            self.assertEqual(exec_stages, ["bootstrap", "q0"])
            self.assertTrue(stopped)
            rel = read_json_strict(out_dir / "gpu_release_receipt.json")
            self.assertTrue(rel["verified_released"])
            summary = read_json_strict(out_dir / "driver_summary.json")
            self.assertFalse(summary["passed"])
            self.assertEqual(summary["stages_completed"], ["bootstrap"])

    def test_counterexample_in_stage_cu_budget_cutoff_aborts_and_stops(self) -> None:
        # Case A: CU-capped exec timeout immediately raises CUBudgetExceededError (no probe retry, no q1..q5).
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "cu_cap_timeout"
            exec_stages: list[str] = []
            seen_timeouts: list[float] = []
            stopped = False

            def fake_run_cap(argv: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
                nonlocal stopped
                sub = argv[3]
                if sub == "usage":
                    return _completed(
                        argv,
                        0,
                        USAGE_RELEASED_FMT.format(bal=100.0) if stopped else USAGE_ACTIVE_FMT.format(bal=100.0),
                    )
                if sub == "new":
                    return _completed(argv, 0, "ok")
                if sub == "stop":
                    stopped = True
                    return _completed(argv, 0, "stopped")
                if sub == "exec":
                    st = _stage_from_script_path(argv[argv.index("-f") + 1])
                    exec_stages.append(st)
                    to_val = float(kwargs["timeout"])
                    seen_timeouts.append(to_val)
                    if st in ("q1", "q2", "q3", "q4", "q5"):
                        raise AssertionError(f"Stage {st} must never launch after CU cutoff")
                    raise subprocess.TimeoutExpired(argv, to_val)
                raise AssertionError(f"Unexpected argv: {argv}")

            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-cu-cap",
                stages=("q0", "q1", "q2", "q3", "q4", "q5"),
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
                max_cu_budget=0.005,
                cu_safety_reserve=0.0,
                cu_per_hour=2.73,
                stage_process_timeout_s=14400.0,
                hard_cu_enforcement=True,
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run_cap, sleep_fn=lambda _s: None)
            with self.assertRaises(CUBudgetExceededError):
                drv.run()

            expected_cap_s = (0.005 / 2.73) * 3600.0
            self.assertEqual(exec_stages, ["q0"])
            self.assertLessEqual(seen_timeouts[0], expected_cap_s + 1e-6)
            self.assertTrue(stopped)
            self.assertTrue(read_json_strict(out_dir / "gpu_release_receipt.json")["verified_released"])
            self.assertIn(f"{expected_cap_s:.3f}"[:4], (out_dir / "scripts" / "stage_q0.py").read_text(encoding="utf-8"))

        # Case B: In-stage watcher thread polls usage mid-exec and aborts before q1..q5.
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "cu_watcher"
            exec_stages = []
            stopped = False
            bal = 100.0
            usage_mid_count = 0

            def fake_run_watch(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
                nonlocal stopped, bal, usage_mid_count
                sub = argv[3]
                if sub == "usage":
                    if exec_stages == ["q0"]:
                        usage_mid_count += 1
                        bal = 90.0
                    return _completed(
                        argv,
                        0,
                        USAGE_RELEASED_FMT.format(bal=bal) if stopped else USAGE_ACTIVE_FMT.format(bal=bal),
                    )
                if sub == "new":
                    return _completed(argv, 0, "ok")
                if sub == "stop":
                    stopped = True
                    return _completed(argv, 0, "stopped")
                if sub == "exec":
                    st = _stage_from_script_path(argv[argv.index("-f") + 1])
                    exec_stages.append(st)
                    if st == "q0":
                        time.sleep(0.12)
                        return _completed(argv, 0, "ok\n")
                    raise AssertionError(f"Stage {st} must never launch after watcher CU cutoff")
                raise AssertionError(f"Unexpected argv: {argv}")

            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-cu-watch",
                stages=("q0", "q1", "q2", "q3", "q4", "q5"),
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
                max_cu_budget=5.0,
                in_stage_cu_poll_interval_s=0.02,
                hard_cu_enforcement=True,
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run_watch, sleep_fn=lambda _s: None)
            with self.assertRaises(CUBudgetExceededError):
                drv.run()

            self.assertGreaterEqual(usage_mid_count, 1)
            self.assertEqual(exec_stages, ["q0"])
            self.assertTrue(stopped)
            self.assertTrue(read_json_strict(out_dir / "gpu_release_receipt.json")["verified_released"])

        # Case C: In-flight poll loop checks CU budget on every iteration and aborts before rerun/q1..q5.
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "cu_inflight"
            exec_stages = []
            stopped = False
            bal = 100.0

            def fake_run_inflight(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
                nonlocal stopped, bal
                sub = argv[3]
                if sub == "usage":
                    return _completed(
                        argv,
                        0,
                        USAGE_RELEASED_FMT.format(bal=bal) if stopped else USAGE_ACTIVE_FMT.format(bal=bal),
                    )
                if sub == "new":
                    return _completed(argv, 0, "ok")
                if sub == "stop":
                    stopped = True
                    return _completed(argv, 0, "stopped")
                if sub == "exec":
                    st = _stage_from_script_path(argv[argv.index("-f") + 1])
                    exec_stages.append(st)
                    if st == "q0":
                        raise ConnectionResetError("WebSocket 1006 reset")
                    if st == "probe_q0":
                        bal = 92.0
                        probe_payload = {
                            "ok": True,
                            "stage": "q0",
                            "rc_exists": False,
                            "rc_value": None,
                            "pid_alive": True,
                            "tar_exists": False,
                        }
                        return _completed(
                            argv,
                            0,
                            f"{PROBE_BEGIN_MARKER}\n{json.dumps(probe_payload)}\n{PROBE_END_MARKER}\n",
                        )
                    raise AssertionError(f"Stage {st} must never launch after inflight CU cutoff")
                raise AssertionError(f"Unexpected argv: {argv}")

            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-cu-inflight",
                stages=("q0", "q1", "q2", "q3", "q4", "q5"),
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
                max_cu_budget=5.0,
                hard_cu_enforcement=True,
                probe_base_backoff_s=0.0,
                inflight_poll_sleep_s=0.0,
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run_inflight, sleep_fn=lambda _s: None)
            with self.assertRaises(CUBudgetExceededError):
                drv.run()

            self.assertEqual(exec_stages, ["q0", "probe_q0"])
            self.assertTrue(stopped)
            self.assertTrue(read_json_strict(out_dir / "gpu_release_receipt.json")["verified_released"])

    def test_dot61_q0_default_no_ckpt_rejected_before_provisioning_l4(self) -> None:
        calls: list[list[str]] = []

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            calls.append(list(argv))
            raise AssertionError(f"colab MUST NOT be called before pre-provision Q0 gate rejects: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "dot61_q0_reject"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-q0-no-ckpt",
                stages=("bootstrap", "q0", "q1"),
                allow_q0_sign_probe_only=False,
                dry_run=False,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            with self.assertRaises(ChoiceAViolationError):
                drv.run()

            self.assertEqual(drv.colab_call_count, 0)
            self.assertEqual(calls, [])
            self.assertFalse((out_dir / "allocation_attempt_ledger.json").exists())
            self.assertFalse((out_dir / "gpu_release_receipt.json").exists())

            # Single end-to-end gate: smuggling opt-in flag in stage_extra_args["q1"] is also rejected.
            with self.assertRaises(ChoiceAViolationError):
                DriverConfig(
                    local_out_dir=out_dir,
                    commit_sha=SAMPLE_SHA,
                    session_name="waveb-l4-q0-smuggle",
                    stage_extra_args={"q1": ("--allow-diagnostic-q0-no-ckpt",)},
                    allow_q0_sign_probe_only=False,
                    dry_run=False,
                )

    def test_dot61_q0_opt_in_forwards_flag_to_remote_q1_and_records_no_sci_ticket(self) -> None:
        # Part A: Successful diagnostic Q0 opt-in forwards --allow-diagnostic-q0-no-ckpt to stage_q1.py
        # without mutating stage_extra_args, advances cleanly, and persists no scientific ticket.
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "dot61_q0_opt_in_ok"
            orig_extra: dict[str, tuple[str, ...]] = {"q1": ("--attempt-build-causal-conv1d",)}
            stopped = False
            exec_stages: list[str] = []

            def fake_run_ok(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
                nonlocal stopped
                sub = argv[3]
                if sub == "usage":
                    return _completed(
                        argv,
                        0,
                        USAGE_RELEASED_FMT.format(bal=2410.0) if stopped else USAGE_ACTIVE_FMT.format(bal=2410.0),
                    )
                if sub == "new":
                    return _completed(argv, 0, "ok")
                if sub == "stop":
                    stopped = True
                    return _completed(argv, 0, "stopped")
                if sub == "exec":
                    st = _stage_from_script_path(argv[argv.index("-f") + 1])
                    exec_stages.append(st)
                    return _completed(argv, 0, "ok\n")
                if sub == "download":
                    local_p = Path(argv[7])
                    st = Path(argv[6]).parent.name
                    if st == "q0":
                        _make_receipt_tar(
                            local_p,
                            "q0",
                            verdict="DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT",
                            is_diagnostic_only=True,
                            full_q0_qualification_proven=False,
                            downstream_ticket_issued=False,
                            sign_probe_sanity_passed=True,
                        )
                    elif st == "q1":
                        _make_receipt_tar(
                            local_p,
                            "q1",
                            extra_fields={
                                "q0_scientific_ticket_issued": False,
                                "q0_advancement_mode": Q0_DIAGNOSTIC_OPT_IN_MODE,
                            },
                        )
                    else:
                        _make_receipt_tar(local_p, st)
                    return _completed(argv, 0, "downloaded")
                raise AssertionError(f"Unexpected argv: {argv}")

            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-q0-optin",
                stages=("bootstrap", "q0", "q1"),
                stage_extra_args=orig_extra,
                allow_q0_sign_probe_only=True,
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run_ok, sleep_fn=lambda _s: None)
            summary = drv.run()

            self.assertTrue(summary["passed"])
            self.assertEqual(exec_stages, ["bootstrap", "q0", "q1"])
            self.assertTrue(stopped)
            # Caller stage_extra_args must NOT be mutated.
            self.assertEqual(cfg.stage_extra_args["q1"], ("--attempt-build-causal-conv1d",))
            q1_src = (out_dir / "scripts" / "stage_q1.py").read_text(encoding="utf-8")
            self.assertEqual(q1_src.count("--allow-diagnostic-q0-no-ckpt"), 2)  # extra_args + canonical_command
            plan = read_json_strict(out_dir / "execution_plan.json")
            self.assertFalse(plan["q0_has_archived_ckpt"])
            self.assertTrue(plan["q0_opt_in_diagnostic_only"])
            self.assertFalse(plan["q0_scientific_ticket_expected"])
            self.assertFalse(plan["q0_scientific_ticket_issued"])
            self.assertEqual(plan["q0_advancement_mode"], Q0_DIAGNOSTIC_OPT_IN_MODE)
            q1_step = [s for s in plan["steps"] if s["stage"] == "q1"][0]
            self.assertIn("--allow-diagnostic-q0-no-ckpt", q1_step["extra_args"])
            self.assertFalse(summary["q0_has_archived_ckpt"])
            self.assertTrue(summary["q0_opt_in_diagnostic_only"])
            self.assertFalse(summary["q0_scientific_ticket_expected"])
            self.assertFalse(summary["q0_scientific_ticket_issued"])
            self.assertEqual(summary["q0_advancement_mode"], Q0_DIAGNOSTIC_OPT_IN_MODE)
            self.assertFalse(summary["stage_reports"]["q1"]["q0_scientific_ticket_issued"])
            self.assertEqual(summary["stage_reports"]["q1"]["q0_advancement_mode"], Q0_DIAGNOSTIC_OPT_IN_MODE)

        # Part B: Failed diagnostic Q0 STILL fails closed even with allow_q0_sign_probe_only=True.
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "dot61_q0_opt_in_fail"
            stopped = False
            exec_stages = []

            def fake_run_fail(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
                nonlocal stopped
                sub = argv[3]
                if sub == "usage":
                    return _completed(
                        argv,
                        0,
                        USAGE_RELEASED_FMT.format(bal=2410.0) if stopped else USAGE_ACTIVE_FMT.format(bal=2410.0),
                    )
                if sub == "new":
                    return _completed(argv, 0, "ok")
                if sub == "stop":
                    stopped = True
                    return _completed(argv, 0, "stopped")
                if sub == "exec":
                    st = _stage_from_script_path(argv[argv.index("-f") + 1])
                    exec_stages.append(st)
                    if st == "q1":
                        raise AssertionError("q1 MUST NOT run after FAIL_SIGN_PROBE_DIAGNOSTIC")
                    return _completed(argv, 0, "ok\n")
                if sub == "download":
                    local_p = Path(argv[7])
                    st = Path(argv[6]).parent.name
                    if st == "q0":
                        _make_receipt_tar(
                            local_p,
                            "q0",
                            passed=True,
                            verdict="FAIL_SIGN_PROBE_DIAGNOSTIC",
                            is_diagnostic_only=True,
                            full_q0_qualification_proven=False,
                            downstream_ticket_issued=False,
                            sign_probe_sanity_passed=False,
                        )
                    else:
                        _make_receipt_tar(local_p, st)
                    return _completed(argv, 0, "downloaded")
                raise AssertionError(f"Unexpected argv: {argv}")

            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-q0-diag-fail",
                stages=("bootstrap", "q0", "q1"),
                allow_q0_sign_probe_only=True,
                dry_run=False,
                stop_retry_sleep_s=0.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run_fail, sleep_fn=lambda _s: None)
            with self.assertRaises(ReceiptVerificationError):
                drv.run()

            self.assertEqual(exec_stages, ["bootstrap", "q0"])
            self.assertTrue(stopped)
            self.assertTrue(read_json_strict(out_dir / "gpu_release_receipt.json")["verified_released"])
            summary = read_json_strict(out_dir / "driver_summary.json")
            self.assertFalse(summary["passed"])
            self.assertFalse(summary["q0_scientific_ticket_issued"])

        # Part C: Deduplication when --allow-diagnostic-q0-no-ckpt is already passed with opt-in enabled.
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "dot61_q0_dedup"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-q0-dedup",
                stages=("q1",),
                stage_extra_args={"q1": ("--allow-diagnostic-q0-no-ckpt",)},
                allow_q0_sign_probe_only=True,
                dry_run=True,
            )
            drv = ColabWaveBDriver(cfg)
            drv.run()
            q1_src = (out_dir / "scripts" / "stage_q1.py").read_text(encoding="utf-8")
            self.assertEqual(q1_src.count("--allow-diagnostic-q0-no-ckpt"), 2)  # once in extra_args, once in canonical_command

    def test_dot61_q5_downward_root_or_ctrl_flags_blocked_in_templates(self) -> None:
        blocked_cases = (
            ("q5", ["--q5-n-roots", "64"]),
            ("q5", ["--q5-n-roots=64"]),
            ("q5", ["--q5-ctrl-n", "32"]),
            ("q5", ["--q5-ctrl-n=32"]),
            ("q5", ["--n-roots", "32"]),
            ("q5", ["--n-roots=32"]),
            ("q5", ["--ctrl-n", "16"]),
            ("q5", ["--ctrl-n=16"]),
            ("q5", ["--base-split", "dev"]),
            ("q5", ["--base-split=dev"]),
            ("q5", ["--q5-base-split", "dev"]),
            ("q5", ["--q5-base-split=dev"]),
            ("q5", ["--allow-exploratory-root-overlap"]),
            ("q5", ["--allow-exploratory-root-overlap=true"]),
            ("q2", ["--q2-steps", "8"]),
            ("q2", ["--q2-steps=4"]),
            ("q2", ["--q2-steps=abc"]),
            ("q0", ["--allow-diagnostic-q0-no-ckpt"]),
            ("q2", ["--allow-diagnostic-q0-no-ckpt"]),
            ("q5", ["--allow-q0-sign-probe-only"]),
            ("q1", ["--allow-diagnostic-q0-no-ckpt=1"]),
            ("q5", ["--unknown-override-flag"]),
        )
        for st, bad_args in blocked_cases:
            with self.subTest(stage=st, args=bad_args):
                with self.assertRaises(TemplateValidationError):
                    validate_extra_args(bad_args, stage=st)

        # Explicitly permitted on q1 only.
        self.assertEqual(
            validate_extra_args(["--allow-diagnostic-q0-no-ckpt"], stage="q1"),
            ("--allow-diagnostic-q0-no-ckpt",),
        )
        self.assertEqual(
            validate_extra_args(["--allow-q0-sign-probe-only"], stage="q1"),
            ("--allow-q0-sign-probe-only",),
        )
        self.assertEqual(validate_extra_args(["--q2-steps=16"], stage="q2"), ("--q2-steps=16",))

    def test_dot61_blocked_usage_poll_still_triggers_deadline_independent_stop(self) -> None:
        # Validate cu_safety_reserve bounds strictly: 0.0 <= cu_safety_reserve < max_cu_budget.
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            for bad_res in (-0.1, 5.0, 6.0):
                with self.assertRaises(ChoiceAViolationError):
                    DriverConfig(
                        local_out_dir=td_p / "bad_res",
                        commit_sha=SAMPLE_SHA,
                        max_cu_budget=5.0,
                        cu_safety_reserve=bad_res,
                    )

            # Subtest A: Full driver run where in-stage `colab usage` blocks indefinitely far past deadline.
            out_dir_a = td_p / "blocked_usage_driver"
            unblock_a = threading.Event()
            exec_started_a = threading.Event()
            stopped_a = False
            usage_blocked_a = threading.Event()

            def fake_run_blocked(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
                nonlocal stopped_a
                sub = argv[3]
                if sub == "usage":
                    if exec_started_a.is_set() and not stopped_a:
                        usage_blocked_a.set()
                        unblock_a.wait(timeout=30.0)
                    return _completed(
                        argv,
                        0,
                        USAGE_RELEASED_FMT.format(bal=100.0) if stopped_a else USAGE_ACTIVE_FMT.format(bal=100.0),
                    )
                if sub == "new":
                    return _completed(argv, 0, "ok")
                if sub == "stop":
                    stopped_a = True
                    return _completed(argv, 0, "stopped")
                if sub == "exec":
                    exec_started_a.set()
                    unblock_a.wait(timeout=30.0)
                    return _completed(argv, 0, "late")
                raise AssertionError(f"Unexpected argv: {argv}")

            try:
                cfg_a = DriverConfig(
                    local_out_dir=out_dir_a,
                    commit_sha=SAMPLE_SHA,
                    session_name="waveb-l4-dead-indep",
                    stages=("q0",),
                    stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
                    max_cu_budget=1.0002,
                    cu_safety_reserve=1.0,
                    cu_per_hour=2.73,
                    in_stage_cu_poll_interval_s=0.02,
                    deadline_poll_tick_s=0.05,
                    usage_poll_timeout_s=0.5,
                    hard_cu_enforcement=True,
                    dry_run=False,
                    stop_retry_sleep_s=0.0,
                )
                drv_a = ColabWaveBDriver(cfg_a, command_runner=fake_run_blocked, sleep_fn=lambda _s: None)
                t0 = time.monotonic()
                with self.assertRaises(CUBudgetExceededError):
                    drv_a.run()
                elapsed_a = time.monotonic() - t0
            finally:
                unblock_a.set()

            self.assertTrue(usage_blocked_a.is_set())
            self.assertLess(elapsed_a, 2.5)
            self.assertTrue(stopped_a)
            rel_a = read_json_strict(out_dir_a / "gpu_release_receipt.json")
            self.assertTrue(rel_a["verified_released"])
            self.assertEqual(rel_a["budget_control_semantics"], BUDGET_CONTROL_SEMANTICS)
            self.assertEqual(rel_a["cu_safety_reserve"], 1.0)
            self.assertAlmostEqual(rel_a["effective_trigger_cu"], 0.0002, places=8)
            self.assertFalse(rel_a["local_exit_equals_released_capacity"])
            self.assertTrue(rel_a["durable_stop_receipt_required"])

            # Subtest B: Real subprocess.Popen child killed promptly even while _poll_usage blocks indefinitely.
            out_dir_b = td_p / "blocked_usage_popen"
            unblock_b = threading.Event()
            poll_entered_b = threading.Event()
            cfg_b = DriverConfig(
                local_out_dir=out_dir_b,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-popen-dl",
                stages=("q0",),
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
                max_cu_budget=1.00025,
                cu_safety_reserve=1.0,
                cu_per_hour=2.73,
                in_stage_cu_poll_interval_s=0.02,
                deadline_poll_tick_s=0.05,
                usage_poll_timeout_s=0.5,
                hard_cu_enforcement=True,
                dry_run=False,
            )
            drv_b = ColabWaveBDriver(cfg_b)
            drv_b._session_start_monotonic = time.monotonic()
            drv_b._colab_prefix = lambda: [sys.executable, "-B", "-c", "import time; time.sleep(30)"]  # type: ignore[method-assign]

            def _blocked_poll(_label: str, **_kwargs: object) -> dict[str, object]:
                poll_entered_b.set()
                unblock_b.wait(timeout=30.0)
                return parse_colab_usage_output("")

            drv_b._poll_usage = _blocked_poll  # type: ignore[method-assign]
            try:
                t1 = time.monotonic()
                with self.assertRaises(CUBudgetExceededError):
                    drv_b._exec_colab_monitored((), stage="q0", base_timeout_s=30.0)
                elapsed_b = time.monotonic() - t1
            finally:
                unblock_b.set()

            self.assertTrue(poll_entered_b.is_set())
            self.assertLess(elapsed_b, 2.5)
            self.assertTrue(
                any(
                    ev["event"] == "IN_STAGE_CU_BUDGET_EXCEEDED"
                    and ev["details"].get("trigger") == "deadline_independent_monitor"
                    for ev in drv_b.events
                )
            )

    def test_dot61_delayed_release_retries_and_verifies_zero_assignments(self) -> None:
        stop_calls = 0
        post_stop_polls = 0

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stop_calls, post_stop_polls
            sub = argv[3]
            if sub == "usage":
                if stop_calls == 0:
                    return _completed(argv, 0, USAGE_ACTIVE_FMT.format(bal=2400.0))
                post_stop_polls += 1
                if post_stop_polls == 1:
                    return _completed(argv, 0, USAGE_ACTIVE_FMT.format(bal=2400.0))
                return _completed(argv, 0, USAGE_RELEASED_FMT.format(bal=2400.0))
            if sub == "new":
                return _completed(argv, 0, "ok")
            if sub == "stop":
                stop_calls += 1
                return _completed(argv, 0, "stop acknowledged")
            if sub == "exec":
                return _completed(argv, 0, "ok\n")
            if sub == "download":
                _make_receipt_tar(Path(argv[7]), Path(argv[6]).parent.name)
                return _completed(argv, 0, "ok")
            raise AssertionError(f"Unexpected argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "dot61_delayed_release"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-delay-rel",
                stages=("q0",),
                stage_extra_args={"q0": ("--q0-ckpt", "/content/archived_a_d0r.pt")},
                max_stop_retries=3,
                stop_retry_sleep_s=0.0,
                dry_run=False,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            summary = drv.run()

            self.assertTrue(summary["passed"])
            self.assertEqual(stop_calls, 2)
            self.assertEqual(post_stop_polls, 2)
            rel = read_json_strict(out_dir / "gpu_release_receipt.json")
            self.assertEqual(rel["stop_attempts"], 2)
            self.assertTrue(rel["verified_released"])
            self.assertFalse(rel["cleanup_failure_alert"])
            self.assertEqual(rel["parsed_active_assignments"], 0)
            self.assertEqual(rel["parsed_burn_rate_cu_per_hr"], 0.0)
            self.assertFalse(rel["local_exit_equals_released_capacity"])
            self.assertTrue(rel["durable_stop_receipt_required"])
            self.assertEqual(rel["budget_control_semantics"], BUDGET_CONTROL_SEMANTICS)

    def test_dot62_q5_terminal_stops_before_after_q5_usage_and_extract(self) -> None:
        cli_trace: list[str] = []
        stopped = False

        def fake_run(argv: list[str], **_kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stopped
            sub = argv[3]
            if sub == "usage":
                cli_trace.append("usage_post_stop" if stopped else "usage_active")
                return _completed(
                    argv,
                    0,
                    USAGE_RELEASED_FMT.format(bal=2410.0) if stopped else USAGE_ACTIVE_FMT.format(bal=2410.0),
                )
            if sub == "new":
                cli_trace.append("new")
                return _completed(argv, 0, "ok")
            if sub == "stop":
                stopped = True
                cli_trace.append("stop")
                return _completed(argv, 0, "stopped")
            if sub == "exec":
                st_label = Path(argv[7]).stem
                cli_trace.append(f"exec:{st_label}")
                return _completed(argv, 0, "ok\n")
            if sub == "download":
                stage = Path(argv[6]).parent.name
                cli_trace.append(f"download:{stage}")
                _make_receipt_tar(Path(argv[7]), stage)
                return _completed(argv, 0, "ok")
            raise AssertionError(f"Unexpected argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "dot62_q5_terminal_stop"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-q5-term",
                stages=("q4", "q5"),
                dry_run=False,
                terminal_download_timeout_s=45.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            summary = drv.run()

            self.assertTrue(summary["passed"])
            self.assertTrue(summary["terminal_stop_before_offline_verify"])
            # After download:q5, the VERY NEXT Colab CLI call MUST be stop (NO after_q5 usage poll before stop!)
            dl_q5_idx = cli_trace.index("download:q5")
            self.assertEqual(cli_trace[dl_q5_idx + 1], "stop", f"Unexpected trace after q5 download: {cli_trace}")
            self.assertEqual(cli_trace[dl_q5_idx + 2], "usage_post_stop")
            self.assertEqual(cli_trace.count("stop"), 1)
            self.assertNotIn("after_q5", [u["label"] for u in summary["usage_polls"]])
            # Confirm offline extraction & receipt verification still ran and succeeded after stop!
            self.assertIn("q5", summary["stages_completed"])
            self.assertTrue((out_dir / "receipts" / "q5" / "q5_receipt.json").is_file())
            self.assertTrue(summary["release_receipt"]["verified_released"])

    def test_dot62_q5_terminal_download_timeout_triggers_immediate_stop(self) -> None:
        cli_trace: list[str] = []
        stopped = False

        def fake_run(argv: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
            nonlocal stopped
            sub = argv[3]
            if sub == "usage":
                cli_trace.append("usage_post_stop" if stopped else "usage_active")
                return _completed(
                    argv,
                    0,
                    USAGE_RELEASED_FMT.format(bal=2410.0) if stopped else USAGE_ACTIVE_FMT.format(bal=2410.0),
                )
            if sub == "new":
                cli_trace.append("new")
                return _completed(argv, 0, "ok")
            if sub == "stop":
                stopped = True
                cli_trace.append("stop")
                return _completed(argv, 0, "stopped")
            if sub == "exec":
                cli_trace.append("exec")
                return _completed(argv, 0, "ok\n")
            if sub == "download":
                cli_trace.append(f"download_timeout:{kwargs.get('timeout')}")
                raise subprocess.TimeoutExpired(argv, float(kwargs.get("timeout", 1.0)))
            raise AssertionError(f"Unexpected argv: {argv}")

        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "dot62_q5_dl_timeout"
            cfg = DriverConfig(
                local_out_dir=out_dir,
                commit_sha=SAMPLE_SHA,
                session_name="waveb-l4-q5-dlto",
                stages=("q5",),
                dry_run=False,
                cli_timeout_s=120.0,
                terminal_download_timeout_s=12.0,
            )
            drv = ColabWaveBDriver(cfg, command_runner=fake_run, sleep_fn=lambda _s: None)
            with self.assertRaises(ReceiptVerificationError):
                drv.run()

            self.assertIn("stop", cli_trace)
            dl_entries = [x for x in cli_trace if x.startswith("download_timeout:")]
            self.assertEqual(len(dl_entries), 1)
            self.assertLessEqual(float(dl_entries[0].split(":", 1)[1]), 12.0)
            rel = read_json_strict(out_dir / "gpu_release_receipt.json")
            self.assertTrue(rel["verified_released"])
            self.assertEqual(rel["parsed_active_assignments"], 0)
            self.assertEqual(rel["parsed_burn_rate_cu_per_hr"], 0.0)

    def test_stage_trampoline_imports_research_from_external_dir_via_real_subprocess(self) -> None:
        rendered = render_stage_script("q0", out_root="/content/waveb_q0_q5_out", expected_commit_sha=SAMPLE_SHA)
        self.assertIn('env["EMFF_REPO_DIR"] = str(repo_dir)', rendered)
        self.assertIn('env["PYTHONPATH"] =', rendered)

        mod_ast = ast.parse(rendered)
        trampoline_src: str | None = None
        for node in mod_ast.body:
            if isinstance(node, ast.Assign):
                for tgt in node.targets:
                    if isinstance(tgt, ast.Name) and tgt.id == "CHILD_TRAMPOLINE_SOURCE":
                        val = ast.literal_eval(node.value)
                        if isinstance(val, str):
                            trampoline_src = val
        self.assertIsNotNone(trampoline_src)
        assert trampoline_src is not None

        with tempfile.TemporaryDirectory() as td:
            ext_dir = Path(td) / "external_stage_q0"
            ext_dir.mkdir(parents=True, exist_ok=True)
            tramp_path = ext_dir / "_run_q0_trampoline.py"
            tramp_path.write_bytes(trampoline_src.encode("utf-8"))

            for case_idx, set_repo_env in enumerate((True, False)):
                vram_json = ext_dir / f"q0_vram_child_{case_idx}.json"
                env = {k: v for k, v in dict(os.environ).items() if k != "PYTHONPATH"}
                env["EMFF_VRAM_JSON"] = str(vram_json)
                env["EMFF_STAGE_ARGV"] = json.dumps(["--help"])
                env["PYTHONDONTWRITEBYTECODE"] = "1"
                if set_repo_env:
                    env["EMFF_REPO_DIR"] = str(REPO_ROOT)
                else:
                    env.pop("EMFF_REPO_DIR", None)

                proc = subprocess.run(
                    [sys.executable, "-B", "-u", str(tramp_path)],
                    cwd=str(REPO_ROOT),
                    env=env,
                    capture_output=True,
                    text=True,
                    timeout=60,
                    check=False,
                )
                self.assertEqual(
                    proc.returncode,
                    0,
                    f"External trampoline failed (set_repo_env={set_repo_env}):\nSTDOUT={proc.stdout}\nSTDERR={proc.stderr}",
                )
                self.assertIn("--stage", proc.stdout)
                vram = read_json_strict(vram_json)
                self.assertEqual(vram["child_exit_code"], 0)
                self.assertIsNone(vram["error"])


if __name__ == "__main__":
    unittest.main()
