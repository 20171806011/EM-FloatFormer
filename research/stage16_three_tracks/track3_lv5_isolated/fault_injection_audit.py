"""Automated fail-closed fault-injection audit suite for the 6 LV5 Track 3 fault modes."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
from typing import Any

from .ipc_contracts import (
    AUDIT_FAIL_BAD_FRAME,
    AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
    AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
    AUDIT_FAIL_OUT_OF_ORDER_ACK,
    AUDIT_FAIL_RETRIGGER_VIOLATION,
    AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS,
    AckRecord,
    compute_crc32,
    read_jsonl,
    write_jsonl,
)
from .orchestrator import (
    DEFAULT_ARMS,
    PROC_AUDIT_SCORER,
    PROC_PHASE1_SEAL,
    PROC_PHASE2_DECISION,
    PROC_TX_TRUTH,
)
from .proc_audit_scorer import audit_and_score


def _run_raw(cmd: list[str], *, cwd: Path | None = None) -> tuple[int, dict[str, Any]]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd) if cwd is not None else None,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        timeout=60,
        check=False,
    )
    stdout = (proc.stdout or "").strip()
    last_line = stdout.splitlines()[-1] if stdout else "{}"
    try:
        parsed = json.loads(last_line)
    except json.JSONDecodeError:
        parsed = {"raw_stdout": stdout, "raw_stderr": (proc.stderr or "").strip()}
    return proc.returncode, parsed


def _build_clean_baseline(root_dir: Path, n_roots: int = 8) -> dict[str, Path]:
    truth_dir = root_dir / "truth"
    phase1_dir = root_dir / "phase1"
    seal_dir = root_dir / "seal"
    archive_dir = root_dir / "audit_archive"
    arms_root_dir = root_dir / "arms"
    report_path = root_dir / "audit_report.json"
    arms_csv = ",".join(DEFAULT_ARMS)

    rc1, out1 = _run_raw(
        [
            sys.executable,
            "-B",
            str(PROC_TX_TRUTH),
            "phase1",
            "--n-roots",
            str(n_roots),
            "--p-old",
            "0.10",
            "--q-late",
            "0.10",
            "--seed",
            "16399",
            "--arms",
            arms_csv,
            "--truth-dir",
            str(truth_dir),
            "--phase1-dir",
            str(phase1_dir),
        ]
    )
    assert rc1 == 0, out1

    rc2, out2 = _run_raw(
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
        ]
    )
    assert rc2 == 0, out2

    rc3, out3 = _run_raw(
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
        ]
    )
    assert rc3 == 0, out3

    for arm in DEFAULT_ARMS:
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
        if (arm_dir / "phase2_packets.jsonl").exists():
            cmd.extend(["--phase2-packets", str(arm_dir / "phase2_packets.jsonl")])
        rc4, out4 = _run_raw(cmd, cwd=arm_dir)
        assert rc4 == 0, out4

    return {
        "truth_dir": truth_dir,
        "phase1_dir": phase1_dir,
        "seal_dir": seal_dir,
        "archive_dir": archive_dir,
        "arms_root_dir": arms_root_dir,
        "report_path": report_path,
    }


def _fault_missing_or_late_seal_ack() -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="lv5_f1_") as tmp:
        root_dir = Path(tmp)
        truth_dir = root_dir / "truth"
        phase1_dir = root_dir / "phase1"
        seal_dir = root_dir / "seal"
        archive_dir = root_dir / "audit_archive"
        arms_root_dir = root_dir / "arms"
        arms_csv = ",".join(DEFAULT_ARMS)

        rc1, _ = _run_raw(
            [
                sys.executable,
                "-B",
                str(PROC_TX_TRUTH),
                "phase1",
                "--n-roots",
                "4",
                "--arms",
                arms_csv,
                "--truth-dir",
                str(truth_dir),
                "--phase1-dir",
                str(phase1_dir),
            ]
        )
        assert rc1 == 0
        rc2, _ = _run_raw(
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
            ]
        )
        assert rc2 == 0

        # Strip seal_ack for root 0 of strict_2b_plus_1_fresh before Phase-2 trigger
        acks = read_jsonl(seal_dir / "seal_ack.jsonl")
        filtered = [
            a
            for a in acks
            if not (a["root_id"] == 0 and a["arm"] == "strict_2b_plus_1_fresh" and a["event"] == "seal_ack")
        ]
        write_jsonl(seal_dir / "seal_ack.jsonl", filtered)

        rc3, out3 = _run_raw(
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
            ]
        )
        passed = rc3 != 0 and out3.get("code") == AUDIT_FAIL_OUT_OF_ORDER_ACK
        return {
            "fault_mode": "missing_or_late_seal_ack",
            "expected_code": AUDIT_FAIL_OUT_OF_ORDER_ACK,
            "observed_code": out3.get("code"),
            "returncode": rc3,
            "rejected_fail_closed": bool(passed),
        }


def _fault_bit_budget_overrun() -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="lv5_f2_") as tmp:
        dirs = _build_clean_baseline(Path(tmp), n_roots=4)
        arm = "strict_2b_plus_1_fresh"
        arm_dir = dirs["arms_root_dir"] / arm

        # Sub-case A: Inject soft float LLR into Phase-2 hard_bit
        p2_rows = read_jsonl(arm_dir / "phase2_packets.jsonl")
        p2_rows[0]["hard_bit"] = 0.73  # soft float LLR violation
        p2_rows[0]["crc32"] = compute_crc32(p2_rows[0])
        write_jsonl(arm_dir / "phase2_packets.jsonl", p2_rows)

        rc_soft, out_soft = _run_raw(
            [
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
                "--phase2-packets",
                str(arm_dir / "phase2_packets.jsonl"),
                "--out-decisions",
                str(arm_dir / "decision_packets.jsonl"),
                "--out-ack",
                str(arm_dir / "ack_out.jsonl"),
            ],
            cwd=arm_dir,
        )

        # Sub-case B: 2b controller receives max_bits=3 seal receipt
        arm2 = "strict_2b_R0"
        arm2_dir = dirs["arms_root_dir"] / arm2
        rec_rows = read_jsonl(arm2_dir / "seal_receipts.jsonl")
        rec_rows[0]["max_bits"] = 3
        rec_rows[0]["crc32"] = compute_crc32(rec_rows[0])
        write_jsonl(arm2_dir / "seal_receipts.jsonl", rec_rows)

        rc_3b, out_3b = _run_raw(
            [
                sys.executable,
                "-B",
                str(PROC_PHASE2_DECISION),
                "--arm",
                arm2,
                "--allowed-dir",
                str(arm2_dir),
                "--seal-receipts",
                str(arm2_dir / "seal_receipts.jsonl"),
                "--ack-in",
                str(arm2_dir / "ack_in.jsonl"),
                "--out-decisions",
                str(arm2_dir / "decision_packets.jsonl"),
                "--out-ack",
                str(arm2_dir / "ack_out.jsonl"),
            ],
            cwd=arm2_dir,
        )

        passed = (
            rc_soft != 0
            and out_soft.get("code") == AUDIT_FAIL_BIT_BUDGET_EXCEEDED
            and rc_3b != 0
            and out_3b.get("code") == AUDIT_FAIL_BIT_BUDGET_EXCEEDED
        )
        return {
            "fault_mode": "bit_budget_overrun",
            "expected_code": AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
            "observed_soft_llr_code": out_soft.get("code"),
            "observed_3bit_on_2b_code": out_3b.get("code"),
            "rejected_fail_closed": bool(passed),
        }


def _fault_frame_crc_or_drop() -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="lv5_f3_") as tmp:
        dirs = _build_clean_baseline(Path(tmp), n_roots=8)
        arm_dir = dirs["arms_root_dir"] / "strict_2b_plus_1_fresh"
        dec_rows = read_jsonl(arm_dir / "decision_packets.jsonl")
        # Drop root 0 decision packet AND corrupt CRC on root 1
        dec_rows = dec_rows[1:]
        dec_rows[0]["crc32"] = "deadbeef"
        write_jsonl(arm_dir / "decision_packets.jsonl", dec_rows)

        # Fail-closed subprocess scorer check
        rc, out = _run_raw(
            [
                sys.executable,
                "-B",
                str(PROC_AUDIT_SCORER),
                "--truth-dir",
                str(dirs["truth_dir"]),
                "--seal-dir",
                str(dirs["seal_dir"]),
                "--archive-dir",
                str(dirs["archive_dir"]),
                "--arms-root-dir",
                str(dirs["arms_root_dir"]),
                "--arms",
                ",".join(DEFAULT_ARMS),
                "--out-report",
                str(dirs["report_path"]),
            ]
        )

        # Also verify main denominator retains all 8 started roots when accounting drops
        acct = audit_and_score(
            truth_dir=dirs["truth_dir"],
            seal_dir=dirs["seal_dir"],
            archive_dir=dirs["archive_dir"],
            arms_root_dir=dirs["arms_root_dir"],
            arms=list(DEFAULT_ARMS),
            raise_on_bad_frame=False,
        )
        arm_stat = acct["arms"]["strict_2b_plus_1_fresh"]
        denominator_ok = (
            arm_stat["n_started_roots"] == 8
            and arm_stat["bad_frames"] >= 2
            and acct["status"] == AUDIT_FAIL_BAD_FRAME
        )
        passed = rc != 0 and out.get("code") == AUDIT_FAIL_BAD_FRAME and denominator_ok
        return {
            "fault_mode": "frame_crc_or_drop",
            "expected_code": AUDIT_FAIL_BAD_FRAME,
            "observed_code": out.get("code"),
            "n_started_roots_preserved": arm_stat["n_started_roots"],
            "bad_frames_accounted_in_denominator": arm_stat["bad_frames"],
            "rejected_fail_closed": bool(passed),
        }


def _fault_duplicate_root_retrigger() -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="lv5_f4_") as tmp:
        dirs = _build_clean_baseline(Path(tmp), n_roots=4)
        arm = "strict_2b_plus_1_fresh"
        arm_dir = dirs["arms_root_dir"] / arm

        acks = read_jsonl(arm_dir / "ack_in.jsonl")
        # Duplicate the tx2_trigger ACK for root 0
        dup_src = next(a for a in acks if a["root_id"] == 0 and a["event"] == "tx2_trigger")
        dup = AckRecord.create(
            root_id=0,
            arm=arm,
            event="tx2_trigger",
            seq_no=dup_src["seq_no"] + 1,
            timebase_ns=dup_src["timebase_ns"] + 100,
            state_sha256=dup_src["state_sha256"],
            prev_ack_sha256=dup_src["prev_ack_sha256"],
            buffer_digest=dup_src["buffer_digest"],
        ).to_dict()
        acks.append(dup)
        write_jsonl(arm_dir / "ack_in.jsonl", acks)

        rc, out = _run_raw(
            [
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
                "--phase2-packets",
                str(arm_dir / "phase2_packets.jsonl"),
                "--out-decisions",
                str(arm_dir / "decision_packets.jsonl"),
                "--out-ack",
                str(arm_dir / "ack_out.jsonl"),
            ],
            cwd=arm_dir,
        )
        passed = rc != 0 and out.get("code") == AUDIT_FAIL_RETRIGGER_VIOLATION
        return {
            "fault_mode": "duplicate_root_retrigger",
            "expected_code": AUDIT_FAIL_RETRIGGER_VIOLATION,
            "observed_code": out.get("code"),
            "returncode": rc,
            "rejected_fail_closed": bool(passed),
        }


def _fault_old_tape_smuggle() -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="lv5_f5_") as tmp:
        dirs = _build_clean_baseline(Path(tmp), n_roots=4)
        arm = "strict_2b_plus_1_fresh"
        arm_dir = dirs["arms_root_dir"] / arm

        receipts = read_jsonl(arm_dir / "seal_receipts.jsonl")
        cap1_digest_0 = receipts[0]["cap1_buffer_digest"]

        p2_rows = read_jsonl(arm_dir / "phase2_packets.jsonl")
        p2_rows[0]["buffer_digest"] = cap1_digest_0  # smuggle Capture-1 buffer digest!
        p2_rows[0]["crc32"] = compute_crc32(p2_rows[0])
        write_jsonl(arm_dir / "phase2_packets.jsonl", p2_rows)

        rc, out = _run_raw(
            [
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
                "--phase2-packets",
                str(arm_dir / "phase2_packets.jsonl"),
                "--out-decisions",
                str(arm_dir / "decision_packets.jsonl"),
                "--out-ack",
                str(arm_dir / "ack_out.jsonl"),
            ],
            cwd=arm_dir,
        )
        passed = rc != 0 and out.get("code") == AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE
        return {
            "fault_mode": "old_tape_smuggle",
            "expected_code": AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
            "observed_code": out.get("code"),
            "returncode": rc,
            "rejected_fail_closed": bool(passed),
        }


def _fault_unauthorized_path_access() -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="lv5_f6_") as tmp:
        dirs = _build_clean_baseline(Path(tmp), n_roots=4)
        arm = "strict_2b_R0"
        arm_dir = dirs["arms_root_dir"] / arm

        # Attempt to point controller at truth_ledger.jsonl
        rc_truth, out_truth = _run_raw(
            [
                sys.executable,
                "-B",
                str(PROC_PHASE2_DECISION),
                "--arm",
                arm,
                "--allowed-dir",
                str(arm_dir),
                "--seal-receipts",
                str(dirs["truth_dir"] / "truth_ledger.jsonl"),
                "--ack-in",
                str(arm_dir / "ack_in.jsonl"),
                "--out-decisions",
                str(arm_dir / "decision_packets.jsonl"),
                "--out-ack",
                str(arm_dir / "ack_out.jsonl"),
            ],
            cwd=arm_dir,
        )

        # Attempt to point controller at audit_archive/cap1_iq_archive.jsonl
        rc_arch, out_arch = _run_raw(
            [
                sys.executable,
                "-B",
                str(PROC_PHASE2_DECISION),
                "--arm",
                arm,
                "--allowed-dir",
                str(arm_dir),
                "--seal-receipts",
                str(dirs["archive_dir"] / "cap1_iq_archive.jsonl"),
                "--ack-in",
                str(arm_dir / "ack_in.jsonl"),
                "--out-decisions",
                str(arm_dir / "decision_packets.jsonl"),
                "--out-ack",
                str(arm_dir / "ack_out.jsonl"),
            ],
            cwd=arm_dir,
        )

        # Attempt to point 2b controller at 3b sibling arm register
        rc_sib, out_sib = _run_raw(
            [
                sys.executable,
                "-B",
                str(PROC_PHASE2_DECISION),
                "--arm",
                arm,
                "--allowed-dir",
                str(arm_dir),
                "--seal-receipts",
                str(dirs["arms_root_dir"] / "strict_3b_R0" / "seal_receipts.jsonl"),
                "--ack-in",
                str(arm_dir / "ack_in.jsonl"),
                "--out-decisions",
                str(arm_dir / "decision_packets.jsonl"),
                "--out-ack",
                str(arm_dir / "ack_out.jsonl"),
            ],
            cwd=arm_dir,
        )

        passed = (
            rc_truth != 0
            and out_truth.get("code") == AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS
            and rc_arch != 0
            and out_arch.get("code") == AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS
            and rc_sib != 0
            and out_sib.get("code") == AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS
        )
        return {
            "fault_mode": "unauthorized_path_access",
            "expected_code": AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS,
            "observed_truth_code": out_truth.get("code"),
            "observed_archive_code": out_arch.get("code"),
            "observed_sibling_arm_code": out_sib.get("code"),
            "rejected_fail_closed": bool(passed),
        }


def run_all_fault_injection_audits() -> dict[str, Any]:
    """Run all 6 fail-closed fault-injection audits and return structured summary."""
    results = [
        _fault_missing_or_late_seal_ack(),
        _fault_bit_budget_overrun(),
        _fault_frame_crc_or_drop(),
        _fault_duplicate_root_retrigger(),
        _fault_old_tape_smuggle(),
        _fault_unauthorized_path_access(),
    ]
    by_mode = {r["fault_mode"]: r for r in results}
    all_passed = all(r["rejected_fail_closed"] for r in results)
    return {
        "suite": "track3_lv5_6mode_fault_injection_audit",
        "fault_modes_tested": len(results),
        "all_6_fault_modes_passed": all_passed,
        "modes": by_mode,
    }
