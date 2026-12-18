"""Stage 22 Fleet-E canonical evidence source, manifests, and audit utilities."""
from __future__ import annotations

BASE_COMMIT = "ea054e42"
BASE_COMMIT_FULL = "ea054e4268fa4391f0ef6ac6d2a1adc9a676f6e3"
HISTORICAL_ANCHOR_COMMIT = "dad4d52c"
HISTORICAL_ANCHOR_COMMIT_FULL = "dad4d52cc301e2cb288dadebe894aa4a3dbc91d2"
SPEC_ID = "EMFF-S22-FLEET-E-LEDGER-V1"
FROZEN_HOST_REPO = "Qwen/Qwen3.5-4B"
FROZEN_HOST_REV = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
FROZEN_HOST_REV_SHORT = "851bf6e8"

VALID_STATUSES = frozenset(
    {
        "OBSERVED",
        "DERIVED",
        "FORMALLY_PROVED",
        "CI_RUN_RECORDED_NO_INREPO_CERT",
        "HYPOTHESIS",
        "PROPOSED",
        "PENDING",
    }
)

REQUIRED_RECORD_FIELDS = (
    "claim_id",
    "status",
    "base_commit",
    "source_artifact",
    "source_sha256",
    "split",
    "unit",
    "numerator",
    "denominator",
    "value",
    "metric",
    "scope",
    "notes",
)

STAGE22_PENDING_CLAIM_IDS = (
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

__all__ = [
    "BASE_COMMIT",
    "BASE_COMMIT_FULL",
    "FROZEN_HOST_REPO",
    "FROZEN_HOST_REV",
    "FROZEN_HOST_REV_SHORT",
    "HISTORICAL_ANCHOR_COMMIT",
    "HISTORICAL_ANCHOR_COMMIT_FULL",
    "REQUIRED_RECORD_FIELDS",
    "SPEC_ID",
    "STAGE22_PENDING_CLAIM_IDS",
    "VALID_STATUSES",
]
