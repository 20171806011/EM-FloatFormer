"""Stage 22 Dot2API #58 strict numerical, gradient, clip-order, and dtype parity suite.

Implements Amendments #2 and #5 of the Stage 22 Round-2 joint review strictly
inside `research/stage22_parity_strict/` with zero mutations to frozen historical
directories or GPU/network/Lean state.
"""
from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
from typing import Any

PARITY_STRICT_SPEC_ID: str = "EMFF-S22-PARITY-STRICT-v1"
DOT58_AMENDMENTS: tuple[int, ...] = (2, 5)

# Locked defaults from Dot2API #58 / Round-3 Council consensus
LOCKED_PER_FLOW_CLIP_NORM: float = 0.50
LOCKED_GLOBAL_CLIP_NORM: float = 1.00
LOCKED_BETA2: float = 0.98
LOCKED_WSD_PEAK_LR: float = 2e-4
LOCKED_WSD_END_LR: float = 2e-5
LOCKED_WSD_WARMUP_STEPS: int = 16
LOCKED_WSD_DECAY_FRAC: float = 0.20
LOCKED_RSLORA_ALPHA: float = 16.0
LOCKED_TRAIN_COS_MIN_BF16: float = 0.9999
LOCKED_TRAIN_COS_MIN_FP32: float = 0.99999

# Canonical Stage 22A W_10 field ordering matching `compute_tf_weighted_ce_and_fields`
# in `research/stage22_host_1a/train_eval_s22a.py` and `W_10_SUM_FRAME` in
# `research/stage20_rcg_rnd/losses_rollin_s20.py`:
#   [a, pipe_0, b, pipe_1, s, pipe_2, r, pipe_3, L, eos]
W10_FIELD_NAMES: tuple[str, ...] = (
    "a",
    "pipe_0",
    "b",
    "pipe_1",
    "s",
    "pipe_2",
    "r",
    "pipe_3",
    "L",
    "eos",
)
W10_STATIC_BASELINE: tuple[float, ...] = tuple(
    w / 24.0 for w in (4, 1, 4, 1, 3, 1, 3, 1, 4, 2)
)
W10_ADDR_PHASE0_RAW: tuple[float, ...] = (4.0, 1.0, 4.0, 1.0, 3.0, 1.0, 3.0, 1.0, 4.0, 2.0)
W10_ADDR_PHASE1_RAW: tuple[float, ...] = (
    1.0,
    0.02,
    1.0,
    0.02,
    0.05,
    0.02,
    0.05,
    0.02,
    0.05,
    0.02,
)
W2_S2_DEFAULT: tuple[float, float] = (0.5, 0.5)
W2_S1_ONLY: tuple[float, float] = (0.95, 0.05)


def sha256_bytes(data: bytes) -> str:
    """Return lowercase hexadecimal SHA-256 digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def assert_finite_json(obj: Any, context: str = "root") -> None:
    """Fail-closed recursive finiteness check forbidding NaN/Infinity."""
    if isinstance(obj, bool) or obj is None or isinstance(obj, (int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite JSON float at {context}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise TypeError(f"JSON key must be str at {context}, got {type(k).__name__}")
            assert_finite_json(v, f"{context}.{k}")
        return
    if isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_finite_json(v, f"{context}[{i}]")
        return
    raise TypeError(f"Unsupported JSON type at {context}: {type(obj).__name__}")


def canonical_json_bytes(payload: Any) -> bytes:
    """Serialize payload as canonical UTF-8 LF-only finite JSON bytes."""
    assert_finite_json(payload)
    text = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False, ensure_ascii=True)
    return (text + "\n").encode("utf-8")


def write_finite_json(path: Path, payload: Any) -> str:
    """Write canonical UTF-8 (no BOM) pure-LF finite JSON and return its SHA-256."""
    path.parent.mkdir(parents=True, exist_ok=True)
    data = canonical_json_bytes(payload)
    path.write_bytes(data)
    return sha256_bytes(data)


__all__ = [
    "DOT58_AMENDMENTS",
    "LOCKED_BETA2",
    "LOCKED_GLOBAL_CLIP_NORM",
    "LOCKED_PER_FLOW_CLIP_NORM",
    "LOCKED_RSLORA_ALPHA",
    "LOCKED_TRAIN_COS_MIN_BF16",
    "LOCKED_TRAIN_COS_MIN_FP32",
    "LOCKED_WSD_DECAY_FRAC",
    "LOCKED_WSD_END_LR",
    "LOCKED_WSD_PEAK_LR",
    "LOCKED_WSD_WARMUP_STEPS",
    "PARITY_STRICT_SPEC_ID",
    "W10_ADDR_PHASE0_RAW",
    "W10_ADDR_PHASE1_RAW",
    "W10_FIELD_NAMES",
    "W10_STATIC_BASELINE",
    "W2_S1_ONLY",
    "W2_S2_DEFAULT",
    "assert_finite_json",
    "canonical_json_bytes",
    "sha256_bytes",
    "write_finite_json",
]
