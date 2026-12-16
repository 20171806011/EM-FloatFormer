"""4-process OS-isolated orchestrator running LV5 Track 3 via real subprocess.run boundaries."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any

PKG_DIR = Path(__file__).resolve().parent
PROC_TX_TRUTH = PKG_DIR / "proc_tx_truth.py"
PROC_PHASE1_SEAL = PKG_DIR / "proc_phase1_seal.py"
PROC_PHASE2_DECISION = PKG_DIR / "proc_phase2_decision.py"
PROC_AUDIT_SCORER = PKG_DIR / "proc_audit_scorer.py"

DEFAULT_ARMS: tuple[str, ...] = (
    "strict_2b_R0",
    "strict_2b_plus_1_fresh",
    "strict_3b_R0",
)


def _run_worker(cmd: list[str], *, cwd: Path | None = None, step_name: str) -> dict[str, Any]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=120,
        check=False,
    )
    stdout = (proc.stdout or "").strip()
    stderr = (proc.stderr or "").strip()
    if proc.returncode != 0:
        raise RuntimeError(
            f"Worker {step_name} failed (rc={proc.returncode}): stdout={stdout!r} stderr={stderr!r}"
        )
    last_line = stdout.splitlines()[-1] if stdout else "{}"
    return {
        "step": step_name,
        "returncode": proc.returncode,
        "output": json.loads(last_line),
    }


def run_isolated_regime(
    *,
    n_roots: int,
    p_old: float = 0.10,
    q_late: float = 0.10,
    seed: int = 16301,
    cross_carrier_corr: float = 0.0,
    temporal_corr: float = 0.0,
    session_drift_sigma_scale: float = 0.0,
    arms: tuple[str, ...] = DEFAULT_ARMS,
) -> dict[str, Any]:
    """Run one full regime across 4 genuine OS-isolated CLI subprocesses."""
    arms_csv = ",".join(arms)
    with tempfile.TemporaryDirectory(prefix="lv5_t3_") as tmp:
        root_dir = Path(tmp)
        truth_dir = root_dir / "truth"
        phase1_dir = root_dir / "phase1"
        seal_dir = root_dir / "seal"
        archive_dir = root_dir / "audit_archive"
        arms_root_dir = root_dir / "arms"
        report_path = root_dir / "audit_report.json"

        steps: list[dict[str, Any]] = []

        # Process 1 (Phase 1): TX & Truth Authority
        steps.append(
            _run_worker(
                [
                    sys.executable,
                    "-B",
                    str(PROC_TX_TRUTH),
                    "phase1",
                    "--n-roots",
                    str(n_roots),
                    "--p-old",
                    str(p_old),
                    "--q-late",
                    str(q_late),
                    "--seed",
                    str(seed),
                    "--arms",
                    arms_csv,
                    "--cross-carrier-corr",
                    str(cross_carrier_corr),
                    "--temporal-corr",
                    str(temporal_corr),
                    "--session-drift-sigma-scale",
                    str(session_drift_sigma_scale),
                    "--truth-dir",
                    str(truth_dir),
                    "--phase1-dir",
                    str(phase1_dir),
                ],
                step_name="proc_tx_truth_phase1",
            )
        )

        # Process 2: Phase-1 Demodulator & State Sealer
        steps.append(
            _run_worker(
                [
                    sys.executable,
                    "-B",
                    str(PROC_PHASE1_SEAL),
                    "--phase1-dir",
                    str(phase1_dir),
                    "--seal-dir",
                    str(seal_dir),
                    "--archive-dir",
                    str(archive_dir),
                ],
                step_name="proc_phase1_seal",
            )
        )

        # Process 1 (Phase 2): Post-Seal TX2/RX2 & Hard-Bit Packet Delivery
        steps.append(
            _run_worker(
                [
                    sys.executable,
                    "-B",
                    str(PROC_TX_TRUTH),
                    "phase2",
                    "--truth-dir",
                    str(truth_dir),
                    "--seal-dir",
                    str(seal_dir),
                    "--archive-dir",
                    str(archive_dir),
                    "--arms-root-dir",
                    str(arms_root_dir),
                ],
                step_name="proc_tx_truth_phase2",
            )
        )

        # Process 3 (1 isolated OS subprocess per arm with strictly scoped cwd & allowed-dir)
        for arm in arms:
            arm_dir = arms_root_dir / arm
            cmd = [
                sys.executable,
                "-B",
                str(PROC_PHASE2_DECISION),
                "--arm",
                arm,
                "--allowed-dir",
                str(arm_dir),
                "--seal-receipts",
                str(arm_dir / "seal_receipts.jsonl"),
                "--ack-in",
                str(arm_dir / "ack_in.jsonl"),
                "--out-decisions",
                str(arm_dir / "decision_packets.jsonl"),
                "--out-ack",
                str(arm_dir / "ack_out.jsonl"),
            ]
            p2_pkt_path = arm_dir / "phase2_packets.jsonl"
            if p2_pkt_path.exists():
                cmd.extend(["--phase2-packets", str(p2_pkt_path)])
            steps.append(
                _run_worker(cmd, cwd=arm_dir, step_name=f"proc_phase2_decision[{arm}]")
            )

        # Process 4: Offline Causal & Statistical Auditor
        steps.append(
            _run_worker(
                [
                    sys.executable,
                    "-B",
                    str(PROC_AUDIT_SCORER),
                    "--truth-dir",
                    str(truth_dir),
                    "--seal-dir",
                    str(seal_dir),
                    "--archive-dir",
                    str(archive_dir),
                    "--arms-root-dir",
                    str(arms_root_dir),
                    "--arms",
                    arms_csv,
                    "--out-report",
                    str(report_path),
                ],
                step_name="proc_audit_scorer",
            )
        )

        report = json.loads(report_path.read_text(encoding="utf-8"))

    report["os_isolation_metadata"] = {
        "execution_mode": "4_process_os_subprocess_isolated",
        "subprocess_invocations": len(steps),
        "all_subprocesses_zero_exit": all(s["returncode"] == 0 for s in steps),
        "per_arm_scoped_workdir_enforced": True,
        "steps_executed": [s["step"] for s in steps],
    }
    return report
