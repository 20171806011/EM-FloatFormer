"""M01 v2.0 Unified Safe Inverse Parameter Editing Theory package."""
from __future__ import annotations

import importlib
from typing import Any

from .common import (
    EvidenceTier,
    audit_lean_static,
    check_memory_budget,
    get_process_rss_mb,
    json_sanitize,
    orthonormal_nullspace_basis,
    sha256_file,
    whiten_conic_problem,
)

_TRACK_SUBMODULES = frozenset(
    {
        "track1_conic_saddle",
        "track2_matrix_pep",
        "track3_anytime_socp",
        "track4_trajectory_lora",
        "track6_sparse_farkas",
    }
)

__all__ = [
    "EvidenceTier",
    "get_process_rss_mb",
    "check_memory_budget",
    "whiten_conic_problem",
    "orthonormal_nullspace_basis",
    "audit_lean_static",
    "sha256_file",
    "json_sanitize",
]


def __getattr__(name: str) -> Any:
    if name in _TRACK_SUBMODULES:
        return importlib.import_module(f"{__name__}.{name}")
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(__all__) | _TRACK_SUBMODULES)
