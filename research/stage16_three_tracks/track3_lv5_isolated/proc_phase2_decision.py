"""Process 3 (Phase-2 Late-Read Controller & Decision Emitter) OS-isolated worker per arm."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage15_track_ca.track_c.lv5_rf_budget_bridge import _truth_answers_for_h  # noqa: E402
from research.stage16_three_tracks.track3_lv5_isolated.ipc_contracts import (  # noqa: E402
    ARM_SPECS,
    AUDIT_FAIL_BAD_FRAME,
    AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
    AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
    AUDIT_FAIL_OUT_OF_ORDER_ACK,
    AUDIT_FAIL_RETRIGGER_VIOLATION,
    GENESIS_ACK_SHA256,
    PHASE2_ONLY_EVENTS,
    AckRecord,
    AuditViolationError,
    DecisionPacket,
    MonotonicTimebase,
    Phase2ReadPacket,
    SealReceiptRecord,
    read_jsonl,
    sha256_json,
    validate_scoped_path,
    verify_crc32,
    write_jsonl,
)


def _unpack_code(code: int, max_bits: int) -> tuple[int, ...]:
    return tuple((code >> k) & 1 for k in range(max_bits))


def run_phase2_decision(
    *,
    arm: str,
    allowed_dir: Path,
    seal_receipts_path: Path,
    ack_in_path: Path,
    phase2_packets_path: Path | None,
    out_decisions_path: Path,
    out_ack_path: Path,
) -> dict[str, Any]:
    """Execute strictly scoped per-arm decision generation."""
    if arm not in ARM_SPECS:
        raise ValueError(f"Unknown arm: {arm}")
    spec = ARM_SPECS[arm]

    # Enforce strict OS/directory boundary: reject any truth_ledger / audit_archive / cross-arm path
    seal_receipts_path = validate_scoped_path(seal_receipts_path, allowed_dir)
    ack_in_path = validate_scoped_path(ack_in_path, allowed_dir)
    out_decisions_path = validate_scoped_path(out_decisions_path, allowed_dir)
    out_ack_path = validate_scoped_path(out_ack_path, allowed_dir)
    if phase2_packets_path is not None:
        phase2_packets_path = validate_scoped_path(phase2_packets_path, allowed_dir)

    if spec.rereads == 0 and phase2_packets_path is not None and phase2_packets_path.exists():
        raise AuditViolationError(
            AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
            f"R=0 arm {arm} must not receive phase2_packets",
        )

    receipts_raw = read_jsonl(seal_receipts_path)
    acks_raw = read_jsonl(ack_in_path)

    receipts_by_root: dict[int, SealReceiptRecord] = {}
    max_ns = 0
    for row in receipts_raw:
        rec = SealReceiptRecord.from_dict(row)
        if rec.arm != arm:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Cross-arm receipt leak: expected arm={arm}, got {rec.arm}",
            )
        if rec.max_bits != spec.max_bits:
            raise AuditViolationError(
                AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                f"Arm {arm} bit-budget violation: expected B={spec.max_bits}, got {rec.max_bits}",
            )
        if rec.root_id in receipts_by_root:
            raise AuditViolationError(
                AUDIT_FAIL_RETRIGGER_VIOLATION,
                f"Duplicate seal receipt for root={rec.root_id}, arm={arm}",
            )
        receipts_by_root[rec.root_id] = rec
        max_ns = max(max_ns, rec.timebase_ns)

    acks_by_root: dict[int, list[AckRecord]] = {}
    for row in acks_raw:
        ack = AckRecord.from_dict(row)
        if ack.arm != arm:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Cross-arm ACK leak: expected arm={arm}, got {ack.arm}",
            )
        if spec.rereads == 0 and ack.event in PHASE2_ONLY_EVENTS:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"R=0 arm {arm} received forbidden Phase-2 event {ack.event!r}",
            )
        acks_by_root.setdefault(ack.root_id, []).append(ack)
        max_ns = max(max_ns, ack.timebase_ns)

    p2_by_root: dict[int, Phase2ReadPacket] = {}
    if spec.rereads == 1:
        if phase2_packets_path is None or not phase2_packets_path.exists():
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"R=1 arm {arm} missing phase2_packets",
            )
        for row in read_jsonl(phase2_packets_path):
            pkt = Phase2ReadPacket.from_dict(row)
            if pkt.arm != arm:
                raise AuditViolationError(
                    AUDIT_FAIL_OUT_OF_ORDER_ACK,
                    f"Cross-arm Phase-2 packet: expected={arm}, got={pkt.arm}",
                )
            if pkt.root_id in p2_by_root:
                raise AuditViolationError(
                    AUDIT_FAIL_RETRIGGER_VIOLATION,
                    f"Duplicate Phase-2 packet for root={pkt.root_id}, arm={arm}",
                )
            p2_by_root[pkt.root_id] = pkt
            max_ns = max(max_ns, pkt.timebase_ns)

    tb = MonotonicTimebase(max_ns)
    decisions_out: list[dict[str, Any]] = []
    acks_out: list[dict[str, Any]] = []

    expected_pre_events = (
        ["cap1_done", "seal_ack"]
        if spec.rereads == 0
        else ["cap1_done", "seal_ack", "tx2_trigger", "adc2_receipt"]
    )

    for rid in sorted(receipts_by_root):
        receipt = receipts_by_root[rid]
        root_acks = acks_by_root.get(rid, [])
        seen_ev: set[str] = set()
        for a in root_acks:
            if a.event in seen_ev:
                raise AuditViolationError(
                    AUDIT_FAIL_RETRIGGER_VIOLATION,
                    f"Duplicate ACK event {a.event!r} for root={rid}, arm={arm}",
                )
            seen_ev.add(a.event)
        if [a.event for a in root_acks] != expected_pre_events:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Pre-decision ACK mismatch on root={rid}, arm={arm}: "
                f"expected={expected_pre_events}, got={[a.event for a in root_acks]}",
            )

        # Verify chain linkage prior to decision_done
        prev_sha = GENESIS_ACK_SHA256
        prev_seq = 0
        prev_ns = 0
        for a in root_acks:
            verify_crc32(a.to_dict(), context=f"AckRecord[{arm}:{a.event}]")
            if a.seq_no != prev_seq + 1 or a.timebase_ns <= prev_ns or a.prev_ack_sha256 != prev_sha:
                raise AuditViolationError(
                    AUDIT_FAIL_OUT_OF_ORDER_ACK,
                    f"Broken ACK linkage before decision on root={rid}, arm={arm}, event={a.event}",
                )
            prev_sha = a.ack_sha256()
            prev_seq = a.seq_no
            prev_ns = a.timebase_ns

        bits = _unpack_code(receipt.code, receipt.max_bits)
        frame_ok = True
        read_count = 0
        p2_digest = ""

        if arm == "strict_2b_R0" or arm == "sealed_old_recording_replay":
            ya, ys = bits[0], bits[1]
            pred_answers = _truth_answers_for_h(ya, 0, ys)
            coord_a_est = ya
        elif arm == "strict_3b_R0":
            ya, yb, ys = bits[0], bits[1], bits[2]
            pred_answers = _truth_answers_for_h(ya, yb, ys)
            coord_a_est = ya
        elif arm == "strict_2b_plus_1_fresh":
            if rid not in p2_by_root:
                raise AuditViolationError(
                    AUDIT_FAIL_BAD_FRAME,
                    f"Missing Phase-2 packet for root={rid}, arm={arm}",
                )
            pkt = p2_by_root[rid]
            if pkt.seal_sha256 != receipt.seal_sha256:
                raise AuditViolationError(
                    AUDIT_FAIL_OUT_OF_ORDER_ACK,
                    f"seal_sha256 mismatch between receipt and Phase-2 packet on root={rid}",
                )
            if pkt.buffer_digest == receipt.cap1_buffer_digest:
                raise AuditViolationError(
                    AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
                    f"Phase-2 packet reused cap1 buffer_digest on root={rid}",
                )
            ya, yb = bits[0], bits[1]
            xs = pkt.hard_bit
            pred_answers = _truth_answers_for_h(ya, yb, xs)
            coord_a_est = ya
            read_count = pkt.read_count
            p2_digest = pkt.buffer_digest
            frame_ok = pkt.frame_ok
        else:
            raise ValueError(f"Unsupported arm in decision worker: {arm}")

        t_dec = tb.tick()
        dec = DecisionPacket.create(
            root_id=rid,
            arm=arm,
            pred_answers=pred_answers,
            coord_a_est=coord_a_est,
            seal_sha256=receipt.seal_sha256,
            read_count=read_count,
            phase2_buffer_digest=p2_digest,
            timebase_ns=t_dec,
            frame_ok=frame_ok,
        )
        dec_sha = sha256_json(dec.to_dict())
        last_ack = root_acks[-1]
        dec_ack = AckRecord.create(
            root_id=rid,
            arm=arm,
            event="decision_done",
            seq_no=last_ack.seq_no + 1,
            timebase_ns=t_dec,
            state_sha256=dec_sha,
            prev_ack_sha256=last_ack.ack_sha256(),
            buffer_digest=p2_digest or receipt.cap1_buffer_digest,
        )
        decisions_out.append(dec.to_dict())
        for a in root_acks:
            acks_out.append(a.to_dict())
        acks_out.append(dec_ack.to_dict())

    write_jsonl(out_decisions_path, decisions_out)
    write_jsonl(out_ack_path, acks_out)
    return {
        "status": "PHASE2_DECISION_OK",
        "arm": arm,
        "decision_count": len(decisions_out),
        "last_timebase_ns": tb.last_ns,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm", type=str, required=True)
    parser.add_argument("--allowed-dir", type=Path, required=True)
    parser.add_argument("--seal-receipts", type=Path, required=True)
    parser.add_argument("--ack-in", type=Path, required=True)
    parser.add_argument("--phase2-packets", type=Path, default=None)
    parser.add_argument("--out-decisions", type=Path, required=True)
    parser.add_argument("--out-ack", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        res = run_phase2_decision(
            arm=args.arm,
            allowed_dir=args.allowed_dir,
            seal_receipts_path=args.seal_receipts,
            ack_in_path=args.ack_in,
            phase2_packets_path=args.phase2_packets,
            out_decisions_path=args.out_decisions,
            out_ack_path=args.out_ack,
        )
        print(json.dumps(res, sort_keys=True, allow_nan=False))
        return 0
    except AuditViolationError as exc:
        print(json.dumps({"status": "AUDIT_VIOLATION", "code": exc.code, "detail": exc.detail}, sort_keys=True))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
