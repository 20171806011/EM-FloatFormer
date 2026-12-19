"""Stage 23 Next-Generation Architecture Prototype (`research.stage23_nextgen_proto`).

Strictly scoped R&D prototype tagged `STAGE23_NEW_ARCH` (non-comparable to frozen
Stage 20/22 `B-Struct`, `B-Cont`, or `Z_corr` Track 1C benchmarks):
- `biprefix_gdn_emff.py`: Minimal modular `BiPrefix-GDN-v1` block combining
  `L0-L2` bidirectional signal-prefix attention (query-blind, `S_sys`-immutable),
  `L3` NoPE `[64:128]` explicit antisymmetric skew-bilinear attention (`q^T J k`
  with `J = [[0, I], [-I, 0]]` directly computing `x1*y2 - y1*x2`), `L4+`
  streaming `O(L)` causal Gated DeltaNet (`GDN`) layers, universal
  `EMFFBypassLatch` (`max_abs_diff == 0.0`), and an un-sliced
  `(1 - |W_c|, Re W_c, Im W_c)` holonomy feature injector (forbids `dd_unit`
  and `atan2` branch cuts).
- `track1c_raw_karatsuba.py`: `Track 1C-Raw` raw un-correlated complex I/Q pair
  conjugation benchmark (distinct from pre-correlated `Z_corr` `Track 1C`) with
  matched power-control twins (`POWER_68`, `NULL_68`) and symmetric-only control
  comparison on CPU.

Does NOT modify any Stage 8-22 files, Lean proofs, or sealed `blind64` splits.
"""
from __future__ import annotations

from importlib import import_module
from typing import Any

STAGE23_ARCH_TAG: str = "STAGE23_NEW_ARCH"
STAGE23_BLOCK_NAME: str = "BiPrefix-GDN-v1"
STAGE23_BENCHMARK_NAME: str = "Track 1C-Raw"
STAGE23_SCHEMA_VERSION: str = "stage23_proto_v1"

DEFAULT_NOPE_SKEW_START: int = 64
DEFAULT_NOPE_SKEW_END: int = 128

_LAZY_EXPORTS: dict[str, tuple[str, str]] = {
    "BiPrefixAttentionLayer": (".biprefix_gdn_emff", "BiPrefixAttentionLayer"),
    "BiPrefixGDNConfig": (".biprefix_gdn_emff", "BiPrefixGDNConfig"),
    "BiPrefixGDNEMFF": (".biprefix_gdn_emff", "BiPrefixGDNEMFF"),
    "EMFFBypassLatch": (".biprefix_gdn_emff", "EMFFBypassLatch"),
    "SkewBilinearNoPEAttention": (".biprefix_gdn_emff", "SkewBilinearNoPEAttention"),
    "StreamingCausalGDNLayer": (".biprefix_gdn_emff", "StreamingCausalGDNLayer"),
    "UnslicedHolonomyInjector": (".biprefix_gdn_emff", "UnslicedHolonomyInjector"),
    "build_biprefix_attention_mask": (".biprefix_gdn_emff", "build_biprefix_attention_mask"),
    "build_symplectic_j_matrix": (".biprefix_gdn_emff", "build_symplectic_j_matrix"),
    "compute_3point_wilson_loop": (".biprefix_gdn_emff", "compute_3point_wilson_loop"),
    "compute_unsliced_holonomy_features": (
        ".biprefix_gdn_emff",
        "compute_unsliced_holonomy_features",
    ),
    "validate_contiguous_sig_mask": (".biprefix_gdn_emff", "validate_contiguous_sig_mask"),
    "Track1CRawBatch": (".track1c_raw_karatsuba", "Track1CRawBatch"),
    "Track1CRawClassifier": (".track1c_raw_karatsuba", "Track1CRawClassifier"),
    "Track1CRawConfig": (".track1c_raw_karatsuba", "Track1CRawConfig"),
    "build_track1c_raw_split": (".track1c_raw_karatsuba", "build_track1c_raw_split"),
    "evaluate_track1c_raw": (".track1c_raw_karatsuba", "evaluate_track1c_raw"),
    "karatsuba_conj_mul": (".track1c_raw_karatsuba", "karatsuba_conj_mul"),
    "run_track1c_raw_comparison": (".track1c_raw_karatsuba", "run_track1c_raw_comparison"),
    "train_track1c_raw_arm": (".track1c_raw_karatsuba", "train_track1c_raw_arm"),
}

__all__ = [
    "DEFAULT_NOPE_SKEW_END",
    "DEFAULT_NOPE_SKEW_START",
    "STAGE23_ARCH_TAG",
    "STAGE23_BENCHMARK_NAME",
    "STAGE23_BLOCK_NAME",
    "STAGE23_SCHEMA_VERSION",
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
