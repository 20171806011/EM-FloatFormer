"""Stage 22 Track 1A Mechanistic Interpretability & Causal Circuit Probing Suite.

Provides Qwen3.5-4B (hybrid 24 GatedDeltaNet + 8 Full-Attention, L0..L31)
2-hop addressing circuit probes for:
  (a) Per-layer L0..L31 gradient energy & L7/L31 RMS ratio profiling (GDN vs FA).
  (b) Attention-head retrieval attribution on hop-1 (a) vs hop-2 (b) positions.
  (c) Causal activation patching / interchange intervention (T1, T2, T1&T2 -> CLEAN)
      measuring targeted causal flip rates of a, b, s, r, L and chain consistency.
  (d) Effective GDN recurrent state rank & singular value spectrum probing
      (Shannon eRank, stable rank, participation ratio, energy ranks, perturbation
      orthogonality across T1 vs T2 counterfactuals).
  (e) Deterministic CPU ``--mock`` verification harness with positive (grounded)
      and negative (memorizer, suffix-shortcut) circuit controls.
"""
from __future__ import annotations

CIRCUIT_PROBE_SPEC_ID: str = "EMFF-S22A-CIRCUIT-PROBE-V1"
CIRCUIT_PROBE_SCHEMA_VERSION: str = "1.0"

# Frozen Qwen3.5-4B hybrid topology constants (3:1 GDN:Full-Attention interleave)
QWEN35_4B_NUM_LAYERS: int = 32
QWEN35_4B_HIDDEN_SIZE: int = 2560
QWEN35_4B_FULL_ATTN_LAYERS: tuple[int, ...] = (3, 7, 11, 15, 19, 23, 27, 31)
QWEN35_4B_FULL_ATTN_LAYER_SET: frozenset[int] = frozenset(QWEN35_4B_FULL_ATTN_LAYERS)
QWEN35_4B_GDN_LAYERS: tuple[int, ...] = tuple(
    idx for idx in range(QWEN35_4B_NUM_LAYERS) if idx not in QWEN35_4B_FULL_ATTN_LAYER_SET
)
QWEN35_4B_GDN_LAYER_SET: frozenset[int] = frozenset(QWEN35_4B_GDN_LAYERS)
QWEN35_4B_PARTIAL_ROTARY_FACTOR: float = 0.25
QWEN35_4B_MAMBA_SSM_DTYPE: str = "float32"

# Counterfactual & variable taxonomy aligned with Track 1A Stack v2
CF_VIEWS: tuple[str, ...] = ("CLEAN", "T1", "T2", "T1&T2")
CF_DONOR_VIEWS: tuple[str, ...] = ("T1", "T2", "T1&T2")
TWO_HOP_VARS: tuple[str, ...] = ("a", "b", "s", "r", "L")
OPTION_LETTERS: tuple[str, ...] = ("A", "B", "C", "D")

__all__ = [
    "CIRCUIT_PROBE_SCHEMA_VERSION",
    "CIRCUIT_PROBE_SPEC_ID",
    "QWEN35_4B_NUM_LAYERS",
    "QWEN35_4B_HIDDEN_SIZE",
    "QWEN35_4B_FULL_ATTN_LAYERS",
    "QWEN35_4B_FULL_ATTN_LAYER_SET",
    "QWEN35_4B_GDN_LAYERS",
    "QWEN35_4B_GDN_LAYER_SET",
    "QWEN35_4B_PARTIAL_ROTARY_FACTOR",
    "QWEN35_4B_MAMBA_SSM_DTYPE",
    "CF_VIEWS",
    "CF_DONOR_VIEWS",
    "TWO_HOP_VARS",
    "OPTION_LETTERS",
]
