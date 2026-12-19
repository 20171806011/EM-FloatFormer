"""Stage 23 BiPrefix-GDN & Symplectic Attention Deep-Dive Study.

Strictly scoped synthetic CPU micro-benchmark and mathematical analysis tagged
`STAGE23_SYNTHETIC_MICROBENCH_NOT_STAGE22_CLAIM`. Non-comparable to frozen
Stage 20/22 baselines, does not touch sealed `blind64`, and does not claim
Stage 22 Wave-B or E1 outcomes.
"""
from __future__ import annotations

from importlib import import_module
from typing import Any

STUDY_TAG: str = "STAGE23_SYNTHETIC_MICROBENCH_NOT_STAGE22_CLAIM"
STUDY_SCHEMA_VERSION: str = "stage23_biprefix_study_v1"
STUDY_PACKAGE_NAME: str = "research.stage23_biprefix_study"

_LAZY_EXPORTS: dict[str, tuple[str, str]] = {
    "BiPrefixSymplecticGDN": (".symplectic_chirality_bench", "BiPrefixSymplecticGDN"),
    "RealLinearGDNModel": (".symplectic_chirality_bench", "RealLinearGDNModel"),
    "StandardRealAttentionModel": (".symplectic_chirality_bench", "StandardRealAttentionModel"),
    "SymplecticAttentionLayer": (".symplectic_chirality_bench", "SymplecticAttentionLayer"),
    "TaskBConfig": (".symplectic_chirality_bench", "TaskBConfig"),
    "build_canonical_symplectic_j": (".symplectic_chirality_bench", "build_canonical_symplectic_j"),
    "build_task_a_3blk_qpsk_batch": (".symplectic_chirality_bench", "build_task_a_3blk_qpsk_batch"),
    "build_task_b_pool": (".symplectic_chirality_bench", "build_task_b_pool"),
    "complex_conjugate_task_a_embeddings": (
        ".symplectic_chirality_bench",
        "complex_conjugate_task_a_embeddings",
    ),
    "complex_conjugate_task_b_tokens": (
        ".symplectic_chirality_bench",
        "complex_conjugate_task_b_tokens",
    ),
    "parallel_delta_net_solve": (".symplectic_chirality_bench", "parallel_delta_net_solve"),
    "run_full_study": (".symplectic_chirality_bench", "run_full_study"),
    "run_task_a_benchmark": (".symplectic_chirality_bench", "run_task_a_benchmark"),
    "run_task_b_benchmark": (".symplectic_chirality_bench", "run_task_b_benchmark"),
    "sequential_delta_net_recurrence": (
        ".symplectic_chirality_bench",
        "sequential_delta_net_recurrence",
    ),
}

__all__ = [
    "STUDY_PACKAGE_NAME",
    "STUDY_SCHEMA_VERSION",
    "STUDY_TAG",
    *sorted(_LAZY_EXPORTS.keys()),
]


def __getattr__(name: str) -> Any:
    target = _LAZY_EXPORTS.get(name)
    if target is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    mod_name, attr_name = target
    mod = import_module(mod_name, __name__)
    val = getattr(mod, attr_name)
    globals()[name] = val
    return val
