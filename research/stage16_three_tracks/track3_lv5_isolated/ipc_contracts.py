"""IPC contracts, canonical ACK chains, CRC32 framing, and path-isolation guards for LV5 Track 3."""
from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path
import time
from typing import Any, Iterable
import zlib

AUDIT_FAIL_OUT_OF_ORDER_ACK = "AUDIT_FAIL_OUT_OF_ORDER_ACK"
AUDIT_FAIL_BIT_BUDGET_EXCEEDED = "AUDIT_FAIL_BIT_BUDGET_EXCEEDED"
AUDIT_FAIL_BAD_FRAME = "AUDIT_FAIL_BAD_FRAME"
AUDIT_FAIL_RETRIGGER_VIOLATION = "AUDIT_FAIL_RETRIGGER_VIOLATION"
AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE = "AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE"
AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS = "AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS"

GENESIS_ACK_SHA256 = "0" * 64

EXPECTED_EVENTS_R0: tuple[str, ...] = ("cap1_done", "seal_ack", "decision_done")
EXPECTED_EVENTS_R1: tuple[str, ...] = (
    "cap1_done",
    "seal_ack",
    "tx2_trigger",
    "adc2_receipt",
    "decision_done",
)
PHASE2_ONLY_EVENTS: frozenset[str] = frozenset({"tx2_trigger", "adc2_receipt"})
FORBIDDEN_CONTROLLER_PATH_TOKENS: tuple[str, ...] = (
    "truth_ledger",
    "audit_archive",
    "cap1_iq",
    "cap2_iq",
)


class AuditViolationError(RuntimeError):
    """Fail-closed exception carrying a canonical LV5 audit failure code."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


@dataclass(frozen=True)
class ArmSpec:
    name: str
    max_bits: int
    rereads: int
    coord_indices: tuple[int, ...]
    phase2_coord: int | None
    strict_bit_compliant: bool
    quarantined: bool = False


ARM_SPECS: dict[str, ArmSpec] = {
    "strict_2b_R0": ArmSpec(
        name="strict_2b_R0",
        max_bits=2,
        rereads=0,
        coord_indices=(0, 2),  # (ya, ys)
        phase2_coord=None,
        strict_bit_compliant=True,
        quarantined=False,
    ),
    "strict_2b_plus_1_fresh": ArmSpec(
        name="strict_2b_plus_1_fresh",
        max_bits=2,
        rereads=1,
        coord_indices=(0, 1),  # (ya, yb)
        phase2_coord=2,  # late read s
        strict_bit_compliant=True,
        quarantined=False,
    ),
    "strict_3b_R0": ArmSpec(
        name="strict_3b_R0",
        max_bits=3,
        rereads=0,
        coord_indices=(0, 1, 2),  # (ya, yb, ys)
        phase2_coord=None,
        strict_bit_compliant=True,
        quarantined=False,
    ),
    "sealed_old_recording_replay": ArmSpec(
        name="sealed_old_recording_replay",
        max_bits=2,
        rereads=0,
        coord_indices=(0, 2),
        phase2_coord=None,
        strict_bit_compliant=True,
        quarantined=True,
    ),
    "external_soft_archive_mrc": ArmSpec(
        name="external_soft_archive_mrc",
        max_bits=-1,
        rereads=1,
        coord_indices=(0, 1, 2),
        phase2_coord=0,
        strict_bit_compliant=False,
        quarantined=True,
    ),
}


def expected_events_for_r(rereads: int) -> tuple[str, ...]:
    if rereads == 0:
        return EXPECTED_EVENTS_R0
    if rereads == 1:
        return EXPECTED_EVENTS_R1
    raise ValueError(f"Unsupported R={rereads}; expected 0 or 1")


def canonical_json_bytes(payload: dict[str, Any]) -> bytes:
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")


def sha256_json(payload: dict[str, Any]) -> str:
    return hashlib.sha256(canonical_json_bytes(payload)).hexdigest()


def compute_crc32(payload: dict[str, Any]) -> str:
    body = {k: v for k, v in payload.items() if k != "crc32"}
    crc = zlib.crc32(canonical_json_bytes(body)) & 0xFFFFFFFF
    return f"{crc:08x}"


def verify_crc32(payload: dict[str, Any], *, context: str = "record") -> None:
    expected = compute_crc32(payload)
    got = str(payload.get("crc32", ""))
    if got != expected:
        raise AuditViolationError(
            AUDIT_FAIL_BAD_FRAME,
            f"CRC32 mismatch in {context}: expected={expected}, got={got}",
        )


def compute_buffer_digest(tag: str, root_id: int, samples: Iterable[float]) -> str:
    rounded = [f"{float(v):.12g}" for v in samples]
    blob = canonical_json_bytes({"tag": tag, "root_id": int(root_id), "samples": rounded})
    return hashlib.sha256(blob).hexdigest()


class MonotonicTimebase:
    """Single shared monotonic nanosecond clock reference across processes."""

    def __init__(self, start_ns: int | None = None) -> None:
        base = time.monotonic_ns() if start_ns is None else int(start_ns)
        self._last_ns = base

    def tick(self, min_step_ns: int = 1000) -> int:
        now = time.monotonic_ns()
        nxt = max(now, self._last_ns + int(min_step_ns))
        self._last_ns = nxt
        return nxt

    @property
    def last_ns(self) -> int:
        return self._last_ns


@dataclass(frozen=True)
class AckRecord:
    root_id: int
    arm: str
    event: str
    seq_no: int
    timebase_ns: int
    state_sha256: str
    prev_ack_sha256: str
    buffer_digest: str
    crc32: str

    @classmethod
    def create(
        cls,
        *,
        root_id: int,
        arm: str,
        event: str,
        seq_no: int,
        timebase_ns: int,
        state_sha256: str,
        prev_ack_sha256: str,
        buffer_digest: str,
    ) -> "AckRecord":
        body = {
            "root_id": int(root_id),
            "arm": str(arm),
            "event": str(event),
            "seq_no": int(seq_no),
            "timebase_ns": int(timebase_ns),
            "state_sha256": str(state_sha256),
            "prev_ack_sha256": str(prev_ack_sha256),
            "buffer_digest": str(buffer_digest),
        }
        return cls(**body, crc32=compute_crc32(body))

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    def ack_sha256(self) -> str:
        return sha256_json(self.to_dict())

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "AckRecord":
        verify_crc32(data, context="AckRecord")
        return cls(
            root_id=int(data["root_id"]),
            arm=str(data["arm"]),
            event=str(data["event"]),
            seq_no=int(data["seq_no"]),
            timebase_ns=int(data["timebase_ns"]),
            state_sha256=str(data["state_sha256"]),
            prev_ack_sha256=str(data["prev_ack_sha256"]),
            buffer_digest=str(data["buffer_digest"]),
            crc32=str(data["crc32"]),
        )


@dataclass(frozen=True)
class SealReceiptRecord:
    root_id: int
    arm: str
    max_bits: int
    code: int
    seal_sha256: str
    cap1_buffer_digest: str
    timebase_ns: int
    crc32: str

    @classmethod
    def create(
        cls,
        *,
        root_id: int,
        arm: str,
        max_bits: int,
        code: int,
        cap1_buffer_digest: str,
        timebase_ns: int,
    ) -> "SealReceiptRecord":
        if max_bits not in (2, 3):
            raise AuditViolationError(
                AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                f"max_bits must be 2 or 3 for strict seal, got {max_bits}",
            )
        if not (0 <= code < (1 << max_bits)):
            raise AuditViolationError(
                AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                f"code {code} exceeds {max_bits}-bit range [0, {(1 << max_bits) - 1}]",
            )
        seal_payload = {
            "arm": str(arm),
            "root_id": int(root_id),
            "max_bits": int(max_bits),
            "code": int(code),
            "cap1_buffer_digest": str(cap1_buffer_digest),
        }
        seal_sha256 = sha256_json(seal_payload)
        body = {
            "root_id": int(root_id),
            "arm": str(arm),
            "max_bits": int(max_bits),
            "code": int(code),
            "seal_sha256": seal_sha256,
            "cap1_buffer_digest": str(cap1_buffer_digest),
            "timebase_ns": int(timebase_ns),
        }
        return cls(**body, crc32=compute_crc32(body))

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "SealReceiptRecord":
        verify_crc32(data, context="SealReceiptRecord")
        max_bits = int(data["max_bits"])
        code = int(data["code"])
        if max_bits not in (2, 3) or not (0 <= code < (1 << max_bits)):
            raise AuditViolationError(
                AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                f"Invalid sealed bit budget max_bits={max_bits}, code={code}",
            )
        return cls(
            root_id=int(data["root_id"]),
            arm=str(data["arm"]),
            max_bits=max_bits,
            code=code,
            seal_sha256=str(data["seal_sha256"]),
            cap1_buffer_digest=str(data["cap1_buffer_digest"]),
            timebase_ns=int(data["timebase_ns"]),
            crc32=str(data["crc32"]),
        )


@dataclass(frozen=True)
class Phase2ReadPacket:
    root_id: int
    arm: str
    coord: int
    hard_bit: int
    read_count: int
    buffer_digest: str
    seal_sha256: str
    timebase_ns: int
    crc32: str
    frame_ok: bool = True

    @classmethod
    def create(
        cls,
        *,
        root_id: int,
        arm: str,
        coord: int,
        hard_bit: int,
        read_count: int,
        buffer_digest: str,
        seal_sha256: str,
        timebase_ns: int,
        frame_ok: bool = True,
    ) -> "Phase2ReadPacket":
        if not isinstance(hard_bit, int) or isinstance(hard_bit, bool) or hard_bit not in (0, 1):
            raise AuditViolationError(
                AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                f"Phase-2 hard_bit must be integer in {{0, 1}}, got {hard_bit!r}",
            )
        if read_count != 1:
            raise AuditViolationError(
                AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                f"Phase-2 read_count must be 1 for R=1 arm, got {read_count}",
            )
        body = {
            "root_id": int(root_id),
            "arm": str(arm),
            "coord": int(coord),
            "hard_bit": int(hard_bit),
            "read_count": int(read_count),
            "buffer_digest": str(buffer_digest),
            "seal_sha256": str(seal_sha256),
            "timebase_ns": int(timebase_ns),
            "frame_ok": bool(frame_ok),
        }
        return cls(**body, crc32=compute_crc32(body))

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "Phase2ReadPacket":
        verify_crc32(data, context="Phase2ReadPacket")
        hard_bit = data["hard_bit"]
        if isinstance(hard_bit, float) or isinstance(hard_bit, bool) or hard_bit not in (0, 1):
            raise AuditViolationError(
                AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                f"Phase-2 hard_bit must be binary {{0, 1}}, got {hard_bit!r}",
            )
        read_count = int(data["read_count"])
        if read_count != 1:
            raise AuditViolationError(
                AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
                f"Phase-2 read_count must be 1, got {read_count}",
            )
        return cls(
            root_id=int(data["root_id"]),
            arm=str(data["arm"]),
            coord=int(data["coord"]),
            hard_bit=int(hard_bit),
            read_count=read_count,
            buffer_digest=str(data["buffer_digest"]),
            seal_sha256=str(data["seal_sha256"]),
            timebase_ns=int(data["timebase_ns"]),
            frame_ok=bool(data.get("frame_ok", True)),
            crc32=str(data["crc32"]),
        )


@dataclass(frozen=True)
class DecisionPacket:
    root_id: int
    arm: str
    pred_answers: tuple[int, int, int, int]
    coord_a_est: int
    seal_sha256: str
    read_count: int
    phase2_buffer_digest: str
    timebase_ns: int
    frame_ok: bool
    crc32: str

    @classmethod
    def create(
        cls,
        *,
        root_id: int,
        arm: str,
        pred_answers: tuple[int, int, int, int],
        coord_a_est: int,
        seal_sha256: str,
        read_count: int,
        phase2_buffer_digest: str,
        timebase_ns: int,
        frame_ok: bool = True,
    ) -> "DecisionPacket":
        body = {
            "root_id": int(root_id),
            "arm": str(arm),
            "pred_answers": [int(x) for x in pred_answers],
            "coord_a_est": int(coord_a_est),
            "seal_sha256": str(seal_sha256),
            "read_count": int(read_count),
            "phase2_buffer_digest": str(phase2_buffer_digest),
            "timebase_ns": int(timebase_ns),
            "frame_ok": bool(frame_ok),
        }
        return cls(
            root_id=int(root_id),
            arm=str(arm),
            pred_answers=tuple(int(x) for x in pred_answers),  # type: ignore[arg-type]
            coord_a_est=int(coord_a_est),
            seal_sha256=str(seal_sha256),
            read_count=int(read_count),
            phase2_buffer_digest=str(phase2_buffer_digest),
            timebase_ns=int(timebase_ns),
            frame_ok=bool(frame_ok),
            crc32=compute_crc32(body),
        )

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["pred_answers"] = list(self.pred_answers)
        return d

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "DecisionPacket":
        verify_crc32(data, context="DecisionPacket")
        pa = tuple(int(x) for x in data["pred_answers"])
        if len(pa) != 4:
            raise AuditViolationError(AUDIT_FAIL_BAD_FRAME, "pred_answers must have length 4")
        return cls(
            root_id=int(data["root_id"]),
            arm=str(data["arm"]),
            pred_answers=pa,  # type: ignore[arg-type]
            coord_a_est=int(data["coord_a_est"]),
            seal_sha256=str(data["seal_sha256"]),
            read_count=int(data["read_count"]),
            phase2_buffer_digest=str(data["phase2_buffer_digest"]),
            timebase_ns=int(data["timebase_ns"]),
            frame_ok=bool(data.get("frame_ok", True)),
            crc32=str(data["crc32"]),
        )


def validate_ack_chain(
    records: list[AckRecord],
    *,
    arm: str,
    rereads: int,
) -> dict[str, Any]:
    """Validate canonical ACK transition chain for a single (root_id, arm)."""
    expected_events = expected_events_for_r(rereads)
    if not records:
        raise AuditViolationError(AUDIT_FAIL_OUT_OF_ORDER_ACK, f"Empty ACK chain for arm={arm}")

    seen_events: set[str] = set()
    root_id = records[0].root_id
    prev_seq: int | None = None
    prev_ns: int | None = None
    prev_sha = GENESIS_ACK_SHA256
    cap1_digest: str | None = None
    adc2_digest: str | None = None

    for idx, rec in enumerate(records):
        verify_crc32(rec.to_dict(), context=f"AckRecord[{arm}:{rec.event}]")
        if rec.root_id != root_id or rec.arm != arm:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Mismatched root/arm in ACK chain: expected=({root_id},{arm}), got=({rec.root_id},{rec.arm})",
            )
        if rec.event in seen_events:
            raise AuditViolationError(
                AUDIT_FAIL_RETRIGGER_VIOLATION,
                f"Duplicate ACK event {rec.event!r} for root={root_id}, arm={arm}",
            )
        seen_events.add(rec.event)

        if rereads == 0 and rec.event in PHASE2_ONLY_EVENTS:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"R=0 arm {arm} emitted forbidden Phase-2 event {rec.event!r}",
            )

        if prev_seq is not None and rec.seq_no != prev_seq + 1:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Non-monotonic seq_no at {rec.event}: prev={prev_seq}, got={rec.seq_no}",
            )
        if prev_ns is not None and rec.timebase_ns <= prev_ns:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Non-monotonic timebase_ns at {rec.event}: prev={prev_ns}, got={rec.timebase_ns}",
            )
        if rec.prev_ack_sha256 != prev_sha:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Broken prev_ack_sha256 at {rec.event}: expected={prev_sha}, got={rec.prev_ack_sha256}",
            )

        if rec.event == "cap1_done":
            cap1_digest = rec.buffer_digest
        elif rec.event == "adc2_receipt":
            adc2_digest = rec.buffer_digest
            if cap1_digest and adc2_digest == cap1_digest:
                raise AuditViolationError(
                    AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
                    f"Phase-2 adc2_receipt reused Phase-1 buffer_digest={adc2_digest} on root={root_id}",
                )

        if idx < len(expected_events) and rec.event != expected_events[idx]:
            raise AuditViolationError(
                AUDIT_FAIL_OUT_OF_ORDER_ACK,
                f"Out-of-order ACK for arm={arm} R={rereads}: expected {expected_events[idx]!r}, got {rec.event!r}",
            )

        prev_seq = rec.seq_no
        prev_ns = rec.timebase_ns
        prev_sha = rec.ack_sha256()

    actual_events = tuple(r.event for r in records)
    if actual_events != expected_events:
        raise AuditViolationError(
            AUDIT_FAIL_OUT_OF_ORDER_ACK,
            f"Incomplete/invalid ACK chain for arm={arm} R={rereads}: expected={expected_events}, got={actual_events}",
        )

    return {
        "root_id": root_id,
        "arm": arm,
        "events": list(actual_events),
        "cap1_buffer_digest": cap1_digest or "",
        "adc2_buffer_digest": adc2_digest or "",
        "terminal_ack_sha256": prev_sha,
    }


def validate_scoped_path(
    target: Path,
    allowed_dir: Path,
    *,
    forbidden_tokens: tuple[str, ...] = FORBIDDEN_CONTROLLER_PATH_TOKENS,
) -> Path:
    """Enforce strict directory scoping and block forbidden truth/archive paths."""
    resolved_allowed = allowed_dir.resolve()
    resolved_target = target.resolve()
    norm_lower = resolved_target.as_posix().lower()
    for tok in forbidden_tokens:
        if tok in norm_lower:
            raise AuditViolationError(
                AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS,
                f"Forbidden path token {tok!r} in controller path",
            )
    try:
        resolved_target.relative_to(resolved_allowed)
    except ValueError as exc:
        raise AuditViolationError(
            AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS,
            f"Path escapes scoped controller directory: {resolved_target.name}",
        ) from exc
    return resolved_target


def write_jsonl(path: Path, records: Iterable[dict[str, Any]]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = [
        json.dumps(rec, sort_keys=True, separators=(",", ":"), allow_nan=False)
        for rec in records
    ]
    text = ("\n".join(lines) + "\n") if lines else ""
    path.write_text(text, encoding="utf-8", newline="\n")


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    if not path.exists():
        raise FileNotFoundError(f"Missing JSONL file: {path.name}")
    out: list[dict[str, Any]] = []
    for line_no, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        s = raw.strip()
        if not s:
            continue
        try:
            out.append(json.loads(s))
        except json.JSONDecodeError as exc:
            raise AuditViolationError(
                AUDIT_FAIL_BAD_FRAME,
                f"Malformed JSONL at {path.name}:{line_no}: {exc}",
            ) from exc
    return out
