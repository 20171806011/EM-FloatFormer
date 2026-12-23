"""Stage 22 Fleet-R independent referee audit and Wave-4 cross-paper consistency package."""

from __future__ import annotations

PACKAGE_ID = "EMFF-S22-FLEET-R-REVIEW-V2"
BASE_COMMIT = "d0978363"
LEAN_STAGE22_COMMIT = "ea054e42"
UPSTREAM_LEDGER_COMMIT = "d0978363"
HISTORICAL_ANCHOR_COMMIT = "dad4d52c"
AUDIT_SCHEMA_VERSION = "stage22_cross_paper_audit_v2"

ALLOWED_LEAN_AXIOMS: tuple[str, ...] = (
    "Classical.choice",
    "Quot.sound",
    "propext",
)

STAGE22_PHASE1_OBSERVED_CLAIM_IDS: tuple[str, ...] = (
    "Stage22A_AS1",
    "Stage22A_AD0R",
    "Stage22B_1BT_S1_WEAK_HOST",
    "Stage22C_FROZEN_EARLY_PROBES",
    "Stage22C_C1",
    "Stage22C_C2",
    "Stage22C_C3",
    "Stage22C_C4",
    "Stage22C_C5",
    "Stage22_PHASE1_COLAB_L4_CU",
)

STAGE22_PENDING_CLAIM_IDS: tuple[str, ...] = (
    "Stage22A_AS2_DEV64",
    "Stage22A_B2_NONDEG64",
    "Stage22A_CF64",
    "Stage22A_ENG8",
    "Stage22B_1BT_2HOP_FROZEN_HOST",
    "Stage22C_COMPOSITION",
    "Stage22_BLIND64",
)
