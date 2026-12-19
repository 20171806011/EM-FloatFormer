"""Fast single-thread CPU unit tests for `research.stage22_cu_governor`."""
from __future__ import annotations

import ast
import json
import math
from pathlib import Path
import tempfile
import threading
import unittest

import torch

torch.set_num_threads(1)

from research.stage22_cu_governor import (
    DECISION_ALLOW,
    DECISION_REJECT_CU,
    DECISION_REJECT_GUARD,
    DECISION_REJECT_OOM,
    L4_CU_PER_HOUR,
    L4_PHYSICAL_VRAM_GIB,
    L4_VRAM_GUARD_LIMIT_GIB,
    QWEN35_4B_GDN_PAGE_BYTES,
    QWEN35_4B_GDN_PAGE_MIB,
    QWEN35_4B_INTERMEDIATE_SIZE,
    QWEN35_4B_S_SYS_TOTAL_MIB,
    REMAINING_CU_BALANCE,
)
from research.stage22_cu_governor.colab_session_watchdog import (
    ColabSessionWatchdog,
    KernelProbeResult,
    RELEASE_RECEIPT_FILENAME,
    WATCHDOG_SCHEMA_VERSION,
    WatchdogConfig,
    assert_gpu_release_receipt,
    parse_colab_usage_text,
    verify_gpu_release_receipt,
)
from research.stage22_cu_governor.l4_vram_and_cu_model import (
    GPUSpec,
    SimulationConfig,
    assert_finite_json,
    build_adapter_profiles,
    compute_b1c_dora_saved_fp32_breakdown,
    dumps_finite_json,
    evaluate_config_vram_and_roofline,
    fp32_fused_swiglu_buffer_gib,
    prove_b1c_dora_oom_on_l4,
    qwen35_4b_spec,
    simulate_batch_sweep_b4_b8_b16,
    simulate_q0_q7_campaign,
)

PKG_DIR = Path(__file__).resolve().parents[1]


class _FakeClock:
    def __init__(self, start: float = 0.0) -> None:
        self.t = float(start)
        self.sleeps: list[float] = []

    def monotonic(self) -> float:
        return self.t

    def wall(self) -> float:
        return 1797600000.0 + self.t

    def sleep(self, dt: float) -> None:
        self.sleeps.append(float(dt))
        self.t += float(dt)

    def advance(self, dt: float) -> None:
        self.t += float(dt)


class TestL4VRAMAndCUModel(unittest.TestCase):
    def test_qwen35_4b_exact_architecture_and_gdn_cache(self) -> None:
        m = qwen35_4b_spec("float32")
        self.assertEqual(m.total_params, 4_205_751_296)
        self.assertAlmostEqual(m.gdn_recurrent_bytes_per_page / (1024.0 ** 2), 48.00, places=6)
        self.assertAlmostEqual(m.gdn_conv_bytes_per_page / (1024.0 ** 2), 1.50, places=6)
        self.assertAlmostEqual(m.gdn_page_mib, QWEN35_4B_GDN_PAGE_MIB, places=6)
        self.assertEqual(m.gdn_page_bytes, QWEN35_4B_GDN_PAGE_BYTES)
        self.assertAlmostEqual(m.total_page_mib(187), QWEN35_4B_S_SYS_TOTAL_MIB, places=6)
        self.assertAlmostEqual(m.total_page_mib(187), 55.34375, places=5)
        self.assertAlmostEqual(m.linear_plus_gdn_flops_per_token() / 1e9, 7.2153, places=3)

        fwd_615 = m.forward_flops(seq_len_new=615, seq_len_prefix_cached=0, lm_head_tokens=10)
        self.assertLess(fwd_615["fa_qk_av_share"], 0.01)
        self.assertGreater(fwd_615["fa_qk_av_share"], 0.004)

        m_bf16 = qwen35_4b_spec("bfloat16")
        self.assertAlmostEqual(m_bf16.gdn_page_mib, 25.50, places=6)
        self.assertAlmostEqual(m.gdn_page_mib - m_bf16.gdn_page_mib, 24.00, places=6)

        gpu = GPUSpec()
        self.assertAlmostEqual(gpu.physical_vram_gib, L4_PHYSICAL_VRAM_GIB, places=6)
        self.assertAlmostEqual(gpu.ridge_flops_per_byte, 403.333, places=2)
        self.assertAlmostEqual(gpu.cu_per_hour, L4_CU_PER_HOUR, places=6)

    def test_adapter_param_counts_and_torch_byte_sanity(self) -> None:
        m = qwen35_4b_spec("float32")
        profs = build_adapter_profiles(m)
        self.assertEqual(profs["P0_act"].active_params, 2_621_440)
        self.assertEqual(profs["C-QGate"].active_params, 3_145_728)
        self.assertEqual(profs["C-QGate"].active_params - profs["P0_act"].active_params, 524_288)
        self.assertEqual(profs["M2-act"].active_params, 4_882_432)
        self.assertEqual(profs["M6-act"].active_params, 4_915_200)
        self.assertEqual(profs["P2_act"].active_params, 5_509_120)

        # Single-thread PyTorch tensor byte check: saved dead q_gate rows & FP32 SwiGLU delta buffer
        b_active = torch.zeros((4096, 16), dtype=torch.float32)
        b_dense = torch.zeros((8192, 16), dtype=torch.float32)
        saved_param_and_adam_mib = 8 * 3 * (b_dense.numel() - b_active.numel()) * 4 / (1024.0 ** 2)
        self.assertAlmostEqual(saved_param_and_adam_mib, 6.00, places=6)

        g0 = torch.ones((4, 63, 16), dtype=torch.bfloat16)
        u0 = torch.ones((4, 63, 16), dtype=torch.bfloat16)
        dg = torch.full((4, 63, 16), 1e-4, dtype=torch.float32, requires_grad=True)
        du = torch.full((4, 63, 16), 1e-4, dtype=torch.float32, requires_grad=True)
        delta_fp32 = torch.nn.functional.silu(g0.float() + dg) * (u0.float() + du) - torch.nn.functional.silu(g0.float()) * u0.float()
        self.assertEqual(delta_fp32.dtype, torch.float32)
        self.assertGreater(float(delta_fp32.abs().max().item()), 0.0)
        delta_fp32.sum().backward()
        self.assertIsNotNone(dg.grad)
        self.assertGreater(float(dg.grad.abs().max().item()), 0.0)

        # Analytical FP32 SwiGLU buffer scales strictly linearly with B
        sw4 = fp32_fused_swiglu_buffer_gib(batch_size=4, active_seq_len=63, swiglu_fp32_layers=8, intermediate_size=QWEN35_4B_INTERMEDIATE_SIZE)
        sw8 = fp32_fused_swiglu_buffer_gib(batch_size=8, active_seq_len=63, swiglu_fp32_layers=8, intermediate_size=QWEN35_4B_INTERMEDIATE_SIZE)
        sw16 = fp32_fused_swiglu_buffer_gib(batch_size=16, active_seq_len=63, swiglu_fp32_layers=8, intermediate_size=QWEN35_4B_INTERMEDIATE_SIZE)
        self.assertAlmostEqual(sw8, 2.0 * sw4, places=9)
        self.assertAlmostEqual(sw16, 4.0 * sw4, places=9)

    def test_b1c_dora_explicitly_blocked_reject_oom_guard(self) -> None:
        proof = prove_b1c_dora_oom_on_l4(batch_sizes=(1, 4, 8, 16))
        self.assertEqual(proof["decision"], DECISION_REJECT_OOM)
        self.assertTrue(proof["all_batch_sizes_oom_l4"])
        self.assertTrue(proof["conservative_exceeds_l4"])
        self.assertGreater(proof["conservative_plus_13_1_gib_peak_b1"], L4_PHYSICAL_VRAM_GIB)

        bd = compute_b1c_dora_saved_fp32_breakdown()
        self.assertAlmostEqual(bd["mlp_32_fp32_gb_decimal"], 9.0597, places=3)
        self.assertAlmostEqual(bd["gdn_24_fp32_gb_decimal"], 4.0422, places=3)
        self.assertAlmostEqual(bd["mlp_plus_gdn_fp32_gb_decimal"], 13.1019, places=3)
        self.assertGreater(bd["all_modules_fp32_gib"], 13.1)

        for row in proof["batch_evaluations"]:
            self.assertEqual(row["decision"], DECISION_REJECT_OOM)
            self.assertFalse(row["passed"])
            self.assertGreater(row["vram_breakdown_gib"]["peak_vram_gib"], L4_PHYSICAL_VRAM_GIB)
            self.assertLess(row["vram_breakdown_gib"]["headroom_to_physical_gib"], 0.0)

    def test_all_q0_q7_configs_pass_strict_19_5_gib_and_cu_balance(self) -> None:
        report = simulate_q0_q7_campaign(remaining_cu_balance=REMAINING_CU_BALANCE)
        self.assertTrue(report["all_stages_pass_vram_guard"])
        self.assertLess(report["max_peak_vram_gib"], L4_VRAM_GUARD_LIMIT_GIB)
        self.assertEqual(len(report["stages"]), 8)
        self.assertEqual([s["stage_id"] for s in report["stages"]], [f"Q{i}" for i in range(8)])

        for stage in report["stages"]:
            self.assertEqual(stage["decision"], DECISION_ALLOW, msg=f"{stage['stage_id']}: {stage['reasons']}")
            self.assertTrue(stage["passed"])
            self.assertLess(stage["vram_breakdown_gib"]["peak_vram_gib"], L4_VRAM_GUARD_LIMIT_GIB)
            self.assertGreater(stage["vram_breakdown_gib"]["headroom_to_guard_gib"], 0.0)

        budget = report["budget_summary"]
        self.assertAlmostEqual(budget["starting_remaining_cu"], 2428.76, places=2)
        self.assertTrue(budget["within_remaining_balance"])
        self.assertLess(budget["full_q0_q7_sim_cu"], REMAINING_CU_BALANCE)
        self.assertLess(budget["full_sim_pct_of_remaining_cu"], 1.5)
        self.assertGreater(budget["post_campaign_remaining_cu"], 2400.0)

        # Ensure serialized JSON is pure-LF and strictly finite
        text = dumps_finite_json(report)
        self.assertNotIn("\r", text)
        self.assertNotIn("NaN", text)
        self.assertNotIn("Infinity", text)
        json.loads(text)

    def test_batch_sweep_b4_b8_b16_and_guard_rejections(self) -> None:
        sweep = simulate_batch_sweep_b4_b8_b16(adapter_name="M2-act", seq_len_total=250, lru_pages=32)
        self.assertEqual([r["batch_size"] for r in sweep], [4, 8, 16])
        peaks = [r["vram_breakdown_gib"]["peak_vram_gib"] for r in sweep]
        self.assertTrue(peaks[0] < peaks[1] < peaks[2])
        self.assertTrue(all(r["decision"] == DECISION_ALLOW for r in sweep))

        # Trigger strict 19.5 GiB guard rejection (valid <22.034 GiB, blocked >=19.5 GiB)
        guard_hit = evaluate_config_vram_and_roofline(
            SimulationConfig(
                config_id="test_guard_hit",
                batch_size=8,
                seq_len_total=615,
                adapter_name="M2-act",
                is_training=True,
                s_sys_cached=False,
                lru_pages=32,
                live_graphs=1,
            ),
            require_strict_under_guard=True,
        )
        self.assertIn(guard_hit["decision"], (DECISION_REJECT_GUARD, DECISION_REJECT_OOM))
        self.assertFalse(guard_hit["passed"])

        # Trigger CU budget rejection
        cu_hit = evaluate_config_vram_and_roofline(
            SimulationConfig(
                config_id="test_cu_hit",
                batch_size=4,
                seq_len_total=472,
                adapter_name="P0_act",
                is_training=True,
                steps=500,
            ),
            remaining_cu_balance=0.01,
        )
        self.assertEqual(cu_hit["decision"], DECISION_REJECT_CU)
        self.assertFalse(cu_hit["passed"])

        # Reject non-finite values
        with self.assertRaises(ValueError):
            assert_finite_json({"bad": float("nan")})
        with self.assertRaises(ValueError):
            assert_finite_json({"bad": float("inf")})
        with self.assertRaises(ValueError):
            assert_finite_json([1.0, float("-inf")])


class TestColabSessionWatchdog(unittest.TestCase):
    def _make_cfg(self, **overrides: object) -> WatchdogConfig:
        base = {
            "session_name": "emff_waveb_l4_test",
            "probe_interval_s": 10.0,
            "probe_timeout_s": 5.0,
            "max_consecutive_probe_failures": 3,
            "max_restarts": 3,
            "restart_backoff_base_s": 5.0,
            "restart_backoff_cap_s": 20.0,
            "idle_timeout_s": 60.0,
            "idle_gpu_util_pct_threshold": 2.0,
            "treat_gpu_util_as_activity": True,
            "cu_per_hour": 2.73,
            "max_session_cu": 25.0,
            "stop_retries_on_release": 2,
            "stop_retry_sleep_s": 1.0,
        }
        base.update(overrides)
        return WatchdogConfig(**base)  # type: ignore[arg-type]

    def test_kernel_probe_normalization_and_errors(self) -> None:
        clk = _FakeClock()
        responses: list[object] = [
            True,
            {"healthy": True, "gpu_util_pct": 87.5, "gpu_mem_used_gib": 16.2},
            KernelProbeResult(healthy=True, status="OK", latency_s=0.1, gpu_util_pct=50.0),
            {"healthy": True, "gpu_util_pct": float("nan")},
            TimeoutError("probe hung"),
            ConnectionError("connection reset by peer"),
            False,
        ]
        idx = {"i": 0}

        def probe_fn(_timeout: float) -> object:
            r = responses[idx["i"]]
            idx["i"] += 1
            if isinstance(r, BaseException):
                raise r
            return r

        wd = ColabSessionWatchdog(self._make_cfg(), probe_fn=probe_fn, clock_fn=clk.monotonic, wall_clock_fn=clk.wall, sleep_fn=clk.sleep)
        self.assertTrue(wd._kernel_probe().healthy)
        self.assertEqual(wd._kernel_probe().gpu_util_pct, 87.5)
        self.assertTrue(wd._kernel_probe().healthy)
        bad_nan = wd._kernel_probe()
        self.assertFalse(bad_nan.healthy)
        self.assertEqual(bad_nan.status, "ERROR")
        t_out = wd._kernel_probe()
        self.assertFalse(t_out.healthy)
        self.assertEqual(t_out.status, "TIMEOUT")
        c_lost = wd._kernel_probe()
        self.assertFalse(c_lost.healthy)
        self.assertTrue(c_lost.is_conn_lost)
        f_bool = wd._kernel_probe()
        self.assertFalse(f_bool.healthy)
        self.assertTrue(f_bool.is_conn_lost)
        self.assertEqual(wd.stats.total_probes, 7)
        self.assertEqual(wd.stats.healthy_probes, 3)
        self.assertEqual(wd.stats.failed_probes, 4)
        self.assertEqual(wd.stats.conn_lost_events, 2)

    def test_conn_lost_auto_restart_recovery_and_backoff(self) -> None:
        clk = _FakeClock()
        restarts: list[tuple[str, int]] = []
        seq = iter([
            ConnectionError("conn_lost on ws"),
            {"healthy": False, "status": "CONN_LOST", "detail": "transport closed"},
            {"healthy": True, "status": "OK", "gpu_util_pct": 72.0},
        ])

        def probe_fn(_t: float) -> object:
            v = next(seq)
            if isinstance(v, BaseException):
                raise v
            return v

        def restart_fn(session: str, attempt: int) -> bool:
            restarts.append((session, attempt))
            return True

        wd = ColabSessionWatchdog(
            self._make_cfg(),
            probe_fn=probe_fn,
            restart_fn=restart_fn,
            stop_fn=lambda _s, _r: True,
            usage_fn=lambda: "Active assignments: 0\nCurrent balance: 2,428.76 CU\n0.00/hr\n",
            clock_fn=clk.monotonic,
            wall_clock_fn=clk.wall,
            sleep_fn=clk.sleep,
        )
        t1 = wd.poll_once()
        self.assertEqual(t1["action"], "RESTARTED")
        self.assertEqual(t1["attempt"], 1)
        t2 = wd.poll_once()
        self.assertEqual(t2["action"], "RESTARTED")
        self.assertEqual(t2["attempt"], 2)
        t3 = wd.poll_once()
        self.assertEqual(t3["action"], "OK")
        self.assertEqual(wd.status, "RUNNING")
        self.assertEqual(restarts, [("emff_waveb_l4_test", 1), ("emff_waveb_l4_test", 2)])
        self.assertEqual(clk.sleeps, [5.0, 10.0])

    def test_conn_lost_restart_exhausted_triggers_stop_and_verified_receipt(self) -> None:
        clk = _FakeClock()
        stop_calls: list[tuple[str, str]] = []
        with tempfile.TemporaryDirectory() as td:
            rpath = Path(td) / RELEASE_RECEIPT_FILENAME
            wd = ColabSessionWatchdog(
                self._make_cfg(max_restarts=2),
                probe_fn=lambda _t: KernelProbeResult(healthy=False, status="CONN_LOST", latency_s=0.1, detail="conn_lost"),
                restart_fn=lambda _s, _a: False,
                stop_fn=lambda s, r: (stop_calls.append((s, r)), True)[1],
                usage_fn=lambda: "Active assignments: 0\nCurrent balance: 2428.76\n0.00/hr\n",
                clock_fn=clk.monotonic,
                wall_clock_fn=clk.wall,
                sleep_fn=clk.sleep,
                receipt_path=rpath,
            )
            t1 = wd.poll_once()
            self.assertEqual(t1["action"], "RESTART_FAILED")
            t2 = wd.poll_once()
            self.assertEqual(t2["action"], "STOP_PROBE_FAILED")
            self.assertEqual(wd.status, "PROBE_FAILED_STOPPED")
            self.assertTrue(wd.released)
            self.assertEqual(len(stop_calls), 1)
            self.assertTrue(rpath.is_file())
            ver = assert_gpu_release_receipt(
                rpath,
                require_schema_version=True,
                require_sha256=True,
                expected_session_name="emff_waveb_l4_test",
            )
            self.assertTrue(ver["passed"])
            self.assertEqual(ver["active_assignments"], 0)
            self.assertEqual(ver["burn_rate_cu_per_hr"], 0.0)
            self.assertAlmostEqual(ver["remaining_cu"], 2428.76, places=2)

    def test_idle_gpu_auto_stop_guard_and_activity_reset(self) -> None:
        clk = _FakeClock()
        stop_calls: list[str] = []
        util = {"v": 85.0}
        with tempfile.TemporaryDirectory() as td:
            rpath = Path(td) / RELEASE_RECEIPT_FILENAME
            wd = ColabSessionWatchdog(
                self._make_cfg(idle_timeout_s=60.0),
                probe_fn=lambda _t: {"healthy": True, "gpu_util_pct": util["v"], "gpu_mem_used_gib": 14.2},
                stop_fn=lambda _s, r: (stop_calls.append(r), True)[1],
                usage_fn=lambda: "Active assignments: 0\n0.00/hr\n",
                clock_fn=clk.monotonic,
                wall_clock_fn=clk.wall,
                sleep_fn=clk.sleep,
                receipt_path=rpath,
            )
            clk.advance(50.0)
            self.assertEqual(wd.poll_once()["action"], "OK")
            # Active GPU utilization reset timer; 50s more at 0% is still < 60s
            util["v"] = 0.5
            clk.advance(50.0)
            self.assertEqual(wd.poll_once()["action"], "OK")
            # Explicit progress resets idle clock again
            wd.record_activity("step_32")
            clk.advance(40.0)
            self.assertEqual(wd.poll_once()["action"], "OK")
            # Cross 60s idle threshold -> automatic stop & release receipt
            clk.advance(25.0)
            res = wd.poll_once()
            self.assertEqual(res["action"], "STOP_IDLE")
            self.assertEqual(wd.status, "IDLE_STOPPED")
            self.assertTrue(wd.stats.idle_stop_triggered)
            self.assertEqual(len(stop_calls), 1)
            self.assertIn("IDLE_GPU_AUTO_STOP", stop_calls[0])
            self.assertTrue(verify_gpu_release_receipt(rpath, require_sha256=True)["passed"])

    def test_cu_budget_stop_and_release_retry_and_context_manager(self) -> None:
        clk = _FakeClock()
        usage_seq = iter([
            "Active assignments: 1\n2.73/hr\n",
            "Active assignments: 0\n0.00/hr\n",
        ])
        wd = ColabSessionWatchdog(
            self._make_cfg(max_session_cu=1.0, cu_per_hour=2.0),
            probe_fn=lambda _t: True,
            stop_fn=lambda _s, _r: True,
            usage_fn=lambda: next(usage_seq),
            clock_fn=clk.monotonic,
            wall_clock_fn=clk.wall,
            sleep_fn=clk.sleep,
        )
        clk.advance(1800.0)  # 0.5 hr * 2.0 CU/hr = 1.0 CU -> triggers budget stop
        res = wd.poll_once()
        self.assertEqual(res["action"], "STOP_BUDGET")
        self.assertEqual(wd.status, "BUDGET_STOPPED")
        self.assertEqual(wd.stats.stop_calls, 2)
        self.assertTrue(wd.released)

        # Persistent non-zero assignment fails closed with RuntimeError
        wd_fail = ColabSessionWatchdog(
            self._make_cfg(stop_retries_on_release=2, strict_verify_release=True),
            stop_fn=lambda _s, _r: True,
            usage_fn=lambda: "Active assignments: 1\n2.73/hr\n",
            clock_fn=clk.monotonic,
            wall_clock_fn=clk.wall,
            sleep_fn=clk.sleep,
        )
        with self.assertRaises(RuntimeError):
            wd_fail.stop_and_release("TEST_FAIL_CLOSED")
        self.assertEqual(wd_fail.status, "RELEASE_FAILED")

        # Context manager always calls stop_and_release on unhandled exception
        stopped = {"flag": False}
        with self.assertRaises(ValueError):
            with ColabSessionWatchdog(
                self._make_cfg(),
                stop_fn=lambda _s, _r: (stopped.__setitem__("flag", True), True)[1],
                usage_fn=lambda: "Active assignments: 0\n0.00/hr\n",
                clock_fn=clk.monotonic,
                wall_clock_fn=clk.wall,
                sleep_fn=clk.sleep,
            ) as _wd:
                raise ValueError("boom")
        self.assertTrue(stopped["flag"])

    def test_run_until_stopped_with_event(self) -> None:
        clk = _FakeClock()
        ev = threading.Event()
        with tempfile.TemporaryDirectory() as td:
            rpath = Path(td) / RELEASE_RECEIPT_FILENAME
            wd = ColabSessionWatchdog(
                self._make_cfg(probe_interval_s=0.0),
                probe_fn=lambda _t: {"healthy": True, "gpu_util_pct": 60.0},
                stop_fn=lambda _s, _r: True,
                usage_fn=lambda: "Active assignments: 0\n0.00/hr\n",
                clock_fn=clk.monotonic,
                wall_clock_fn=clk.wall,
                sleep_fn=clk.sleep,
                receipt_path=rpath,
            )
            out = wd.run_until_stopped(stop_event=ev, max_polls=3, release_on_exit=True)
            self.assertEqual(out["polls"], 3)
            self.assertEqual(out["status"], "RELEASED")
            raw = rpath.read_bytes()
            self.assertNotIn(b"\r\n", raw)
            self.assertFalse(raw.startswith(b"\xef\xbb\xbf"))
            self.assertTrue(verify_gpu_release_receipt(rpath, require_schema_version=True, require_sha256=True)["passed"])

    def test_verify_gpu_release_receipt_poison_pills(self) -> None:
        bad_usages = [
            "",
            "Active assignments: 1\n0.00/hr\n",
            "Active assignments: 10\n0.00/hr\n",
            "Active assignments: 00\n0.00/hr\n",
            "Active assignments: 0\n2.73/hr\n",
            "Active assignments: 0\n10.00/hr\n",
            "Active assignments: 0\n0.000/hr\n",
            "Active assignments: 0\n-0.00/hr\n",
            "Active assignments: 0\n",
            "0.00/hr\n",
            "Active assignments: 0\nActive assignments: 0\n0.00/hr\n",
        ]
        for txt in bad_usages:
            snap = parse_colab_usage_text(txt)
            self.assertFalse(snap.is_fully_released, msg=f"Should reject {txt!r}")
            rep = verify_gpu_release_receipt({"usage_raw_text": txt})
            self.assertFalse(rep["passed"], msg=f"Should reject {txt!r}")

        # Contradictory forged fields
        forged = {
            "schema_version": WATCHDOG_SCHEMA_VERSION,
            "session_name": "s1",
            "usage_raw_text": "Active assignments: 1\n2.73/hr\n",
            "parsed_active_assignments": 0,
            "parsed_burn_rate_cu_per_hr": 0.0,
            "active_assignments_zero_verified": True,
            "zero_burn_rate_verified": True,
            "verified_released": True,
        }
        self.assertFalse(verify_gpu_release_receipt(forged)["passed"])

        # Tampered SHA-256, CRLF, BOM, and NaN files
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / RELEASE_RECEIPT_FILENAME
            wd = ColabSessionWatchdog(
                self._make_cfg(session_name="s_ok"),
                stop_fn=lambda _s, _r: True,
                usage_fn=lambda: "Active assignments: 0\nCurrent balance: 2,428.76 CU\n0.00/hr\n",
                receipt_path=p,
            )
            good = wd.stop_and_release("OK")
            self.assertTrue(verify_gpu_release_receipt(p, require_schema_version=True, require_sha256=True)["passed"])

            tampered = dict(good)
            tampered["reason"] = "TAMPERED"
            self.assertFalse(verify_gpu_release_receipt(tampered, require_sha256=True)["passed"])

            p_crlf = Path(td) / "crlf.json"
            p_crlf.write_bytes(p.read_bytes().replace(b"\n", b"\r\n"))
            self.assertFalse(verify_gpu_release_receipt(p_crlf)["passed"])

            p_bom = Path(td) / "bom.json"
            p_bom.write_bytes(b"\xef\xbb\xbf" + p.read_bytes())
            self.assertFalse(verify_gpu_release_receipt(p_bom)["passed"])

            p_nan = Path(td) / "nan.json"
            p_nan.write_text('{"usage_raw_text":"Active assignments: 0\\n0.00/hr","x":NaN}\n', encoding="utf-8")
            self.assertFalse(verify_gpu_release_receipt(p_nan)["passed"])

            self.assertFalse(verify_gpu_release_receipt(Path(td) / "missing.json")["passed"])
            self.assertFalse(verify_gpu_release_receipt(p, expected_session_name="wrong_session")["passed"])

    def test_zero_network_subprocess_colab_imports(self) -> None:
        forbidden = {"subprocess", "socket", "urllib", "http", "requests", "httpx", "colab", "google"}
        for fname in ("__init__.py", "l4_vram_and_cu_model.py", "colab_session_watchdog.py"):
            src = (PKG_DIR / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        top = alias.name.split(".")[0]
                        self.assertNotIn(top, forbidden, msg=f"Forbidden import {alias.name} in {fname}")
                elif isinstance(node, ast.ImportFrom) and node.module:
                    top = node.module.split(".")[0]
                    self.assertNotIn(top, forbidden, msg=f"Forbidden import from {node.module} in {fname}")


if __name__ == "__main__":
    unittest.main()
