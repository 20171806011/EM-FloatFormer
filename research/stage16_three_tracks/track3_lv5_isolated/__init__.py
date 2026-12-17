"""Track 3: LV5 4-Process OS-Isolated Bench & High-Power Hardware Protocol."""
from __future__ import annotations

from .ipc_contracts import (
    ARM_SPECS,
    AUDIT_FAIL_BAD_FRAME,
    AUDIT_FAIL_BIT_BUDGET_EXCEEDED,
    AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE,
    AUDIT_FAIL_OUT_OF_ORDER_ACK,
    AUDIT_FAIL_RETRIGGER_VIOLATION,
    AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS,
    EXPECTED_EVENTS_R0,
    EXPECTED_EVENTS_R1,
    AckRecord,
    ArmSpec,
    AuditViolationError,
    DecisionPacket,
    MonotonicTimebase,
    Phase2ReadPacket,
    SealReceiptRecord,
    validate_ack_chain,
)

__all__ = [
    "ARM_SPECS",
    "AUDIT_FAIL_BAD_FRAME",
    "AUDIT_FAIL_BIT_BUDGET_EXCEEDED",
    "AUDIT_FAIL_BUFFER_LINEAGE_SMUGGLE",
    "AUDIT_FAIL_OUT_OF_ORDER_ACK",
    "AUDIT_FAIL_RETRIGGER_VIOLATION",
    "AUDIT_FAIL_UNAUTHORIZED_PATH_ACCESS",
    "EXPECTED_EVENTS_R0",
    "EXPECTED_EVENTS_R1",
    "AckRecord",
    "ArmSpec",
    "AuditViolationError",
    "DecisionPacket",
    "MonotonicTimebase",
    "Phase2ReadPacket",
    "SealReceiptRecord",
    "validate_ack_chain",
]
