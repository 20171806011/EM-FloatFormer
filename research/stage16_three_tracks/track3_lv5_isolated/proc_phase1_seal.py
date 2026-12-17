"""Process 2 (Phase-1 Demodulator & State Sealer) OS-isolated CLI worker for LV5 Track 3."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage16_three_tracks.track3_lv5_isolated.ipc_contracts import (  # noqa: E402
    ARM_SPECS,
    AUDIT_FAIL_OUT_OF_ORDER_ACK,
    AckRecord,
    AuditViolationError,
    MonotonicTimebase,
    SealReceiptRecord,
    read_jsonl,
    verify_crc32,
    write_jsonl,
)


def run_phase1_seal(
    *,
    phase1_dir: Path,
    seal_dir: Path,
    archive_dir: Path,
) -> dict[str, Any]:
    """Read cap1_iq, seal B-bit hard states, archive cap1_iq, and emit seal_ack."""
    cap1_rows = read_jsonl(phase1_dir / "cap1_iq.jsonl")
    cap1_ack_rows = read_jsonl(phase1_dir / "cap1_ack.jsonl")

    cap1_by_root: dict[int, dict[str, Any]] = {}
    max_ns = 0
    for row in cap1_rows:
        verify_crc32(row, context="cap1_iq")
        rid = int(row["root_id"])
        cap1_by_root[rid] = row
        max_ns = max(max_ns, int(row["timebase_ns"]))

    cap1_acks: list[AckRecord] = []
    for row in cap1_ack_rows:
        ack = AckRecord.from_dict(row)
        if ack.event != "cap1_done":
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Expected cap1_done in phase1_ack, got {ack.event!r}",
            )
        cap1_acks.append(ack)
        max_ns = max(max_ns, ack.timebase_ns)

    tb = MonotonicTimebase(max_ns)
    seal_receipts: list[dict[str, Any]] = []
    seal_acks_out: list[dict[str, Any]] = []

    for cap1_ack in cap1_acks:
        rid = cap1_ack.root_id
        arm = cap1_ack.arm
        if rid not in cap1_by_root:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Missing cap1_iq for root_id={rid}",
            )
        if arm not in ARM_SPECS:
            raise ValueError(f"Unknown arm in cap1_ack: {arm}")
        spec = ARM_SPECS[arm]
        y_rf = cap1_by_root[rid]["y_rf"]
        y_hat = [int(float(v) >= 0.0) for v in y_rf]
        cap1_digest = str(cap1_by_root[rid]["buffer_digest"])

        code = 0
        for bit_pos, coord_idx in enumerate(spec.coord_indices):
            code |= (y_hat[coord_idx] & 1) << bit_pos

        t_seal = tb.tick()
        receipt = SealReceiptRecord.create(
            root_id=rid,
            arm=arm,
            max_bits=spec.max_bits,
            code=code,
            cap1_buffer_digest=cap1_digest,
            timebase_ns=t_seal,
        )
        seal_ack = AckRecord.create(
            root_id=rid,
            arm=arm,
            event="seal_ack",
            seq_no=cap1_ack.seq_no + 1,
            timebase_ns=t_seal,
            state_sha256=receipt.seal_sha256,
            prev_ack_sha256=cap1_ack.ack_sha256(),
            buffer_digest=cap1_digest,
        )
        seal_receipts.append(receipt.to_dict())
        seal_acks_out.append(cap1_ack.to_dict())
        seal_acks_out.append(seal_ack.to_dict())

    seal_dir.mkdir(parents=True, exist_ok=True)
    archive_dir.mkdir(parents=True, exist_ok=True)
    write_jsonl(seal_dir / "seal_receipts.jsonl", seal_receipts)
    write_jsonl(seal_dir / "seal_ack.jsonl", seal_acks_out)
    # Archive raw cap1_iq strictly into audit_archive/ (never readable by phase2_decision)
    write_jsonl(archive_dir / "cap1_iq_archive.jsonl", cap1_rows)

    return {
        "status": "PHASE1_SEAL_OK",
        "sealed_count": len(seal_receipts),
        "last_timebase_ns": tb.last_ns,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase1-dir", type=Path, required=True)
    parser.add_argument("--seal-dir", type=Path, required=True)
    parser.add_argument("--archive-dir", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        res = run_phase1_seal(
            phase1_dir=args.phase1_dir,
            seal_dir=args.seal_dir,
            archive_dir=args.archive_dir,
        )
        print(json.dumps(res, sort_keys=True, allow_nan=False))
        return 0
    except AuditViolationError as exc:
        print(json.dumps({"status": "AUDIT_VIOLATION", "code": exc.code, "detail": exc.detail}, sort_keys=True))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
