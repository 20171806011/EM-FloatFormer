"""Stage 22 Publication Consistency & Epistemic Verifier v3.1 + Portfolio Scaffold."""

from __future__ import annotations

from enum import Enum

PACKAGE_ID = "EMFF-S22-W09-VERIFIER-V31"
VERIFIER_SCHEMA_VERSION = "stage22_cross_paper_audit_v31"
BASE_CI_VERIFIED_THEOREM_COUNT = 177
UNWRAP_MODULE_THEOREM_COUNT = 8
MAX_CI_VERIFIED_WITH_UNWRAP = BASE_CI_VERIFIED_THEOREM_COUNT + UNWRAP_MODULE_THEOREM_COUNT
MIN_BIB_MAX_EXT_YEAR = 2022
MIN_BIB_EXTERNAL_RATIO = 0.65
MIN_BASELINE_BLOCKERS = 6


class CIStatus(str, Enum):
    """Strict formal verification status enum for Lean modules and Cloud-CI registries."""

    VERIFIED_IN_CLOUD_CI = "VERIFIED_IN_CLOUD_CI"
    CLOUD_CI_UNWRAP_GREEN = "CLOUD_CI_UNWRAP_GREEN"
    CI_RUN_RECORDED_NO_INREPO_CERT = "CI_RUN_RECORDED_NO_INREPO_CERT"
    STATIC_ONLY_NEEDS_CI_CHECK = "STATIC_ONLY_NEEDS_CI_CHECK"
    ARCHIVED_STANDALONE_LEAN_PACKAGE = "ARCHIVED_STANDALONE_LEAN_PACKAGE"


GREEN_CI_STATUSES: frozenset[str] = frozenset(
    {
        CIStatus.VERIFIED_IN_CLOUD_CI.value,
        CIStatus.CLOUD_CI_UNWRAP_GREEN.value,
    }
)

ALLOWED_LEAN_AXIOMS: tuple[str, ...] = (
    "Classical.choice",
    "Quot.sound",
    "propext",
)

MANDATORY_RULE_HOST_SYMBOL = "solve_sealed_table_rule_host"

PORTFOLIO_ROLES: tuple[str, ...] = (
    "paper_a_formal",
    "companion_frozen_note",
    "paper_b_real_rf",
    "main_ml_paper",
)

PRIOR_ZENODO_PREPRINTS: tuple[str, ...] = (
    "01-online-memory",
    "02-active-evidence",
    "03-freshness-budgets",
    "04-causal-composition",
    "05-safe-revision",
)
