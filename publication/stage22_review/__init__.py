"""Stage 22 Wave-2 Fleet-R independent referee audit and cross-paper consistency package."""

from __future__ import annotations

PACKAGE_ID = "EMFF-S22-FLEET-R-REVIEW-V1"
BASE_COMMIT = "bfcb035b"
UPSTREAM_LEDGER_COMMIT = "dad4d52c"
AUDIT_SCHEMA_VERSION = "stage22_cross_paper_audit_v1"

ALLOWED_LEAN_AXIOMS: tuple[str, ...] = (
    "Classical.choice",
    "Quot.sound",
    "propext",
)

STAGE22_PENDING_CLAIM_IDS: tuple[str, ...] = (
    "Stage22A_D0R",
    "Stage22A_B2_COMP",
    "Stage22A_NONDEG64",
    "Stage22A_CF64",
    "Stage22A_ENG8",
    "Stage22A_BLIND64",
    "Stage22B_PHYS_HOST",
    "Stage22C_C1_C2",
    "Stage22C_ATOMIC_CONFIRM",
    "Stage22C_COMPOSITION",
)
