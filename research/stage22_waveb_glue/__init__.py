"""Stage 22 Unified Colab L4 Wave-B Q0-Q5 Execution Glue (`stage22_waveb_glue`).

Wires the six merged Stage 22 packages into a single fail-closed, resumable,
manifest-verified Q0-Q5 execution pipeline without modifying any frozen
historical directory or opening `blind64`:
- `research.stage22_host_1a_v2` (Track 1A Stack v2 pure-TF engine & anti-memorizer data)
- `research.stage22_codecs_v2` (signed-decimal codec matrix, SNR OOD audit, render hook)
- `research.stage22_phys_1b_v2` (GLRT 1B-T frontend, 1B-T-HOL suite, frozen-host evaluator)
- `research.stage22_l4_engine` (backend tuple lock, P0_act, parity microbench, Wave-B manifest)
- `research.stage22_stats_v2` (non-zero paired margin inversion & multi-seed calibration)
- `research.stage22_parity_strict` (6-criterion batch/cache parity cert & per-flow clip order)
"""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
from typing import Any

from research.stage22_phys_1b_v2 import COPRIMARY_FRONTENDS_V2
from research.stage22_phys_1b_v2.panels_1bt_hol import ALL_PANELS_1BT_V2

WAVEB_GLUE_SPEC_ID: str = "EMFF-STAGE22-WAVEB-GLUE-V1"
WAVEB_GLUE_SCHEMA_VERSION: str = "stage22_waveb_q0_q5_v1"

# Ordered Q0-Q5 execution stages & 3-state execution mode lock
WAVEB_STAGES: tuple[str, ...] = ("q0", "q1", "q2", "q3", "q4", "q5")
WAVEB_CLI_STAGE_CHOICES: tuple[str, ...] = ("q0", "q1", "q2", "q3", "q4", "q5", "all")
WAVEB_EXECUTION_MODES: tuple[str, ...] = (
    "BATCHED_CACHED",
    "BATCHED_B4_UNCACHED",
    "SERIAL_B1_UNCACHED",
)

# Q0 thresholds (Step-0 archived 352 5-replay + M16 16-step SIGN probe)
Q0_MIN_RESCUE_A_FRAC: float = 0.50
Q0_MAX_B_GOLD_A_T2_COUNT_32: int = 26
Q0_MIN_LEGAL_WRONG_A_COUNT_32: int = 30
Q0_SIGN_PROBE_STEPS: int = 16

# Q3 thresholds (Stack v2 A-S1 strict 6-condition intersection -> 3-seed A-D0R -> WSD-512 A-S2)
Q3_AS1_MIN_DROP: float = 0.30
Q3_AS1_MIN_GOLD_LOGIT_DELTA: float = 1.0
Q3_AS1_MAX_SAME_PRED_RATE: float = 0.50
Q3_AS1_MIN_PHASE_NUM: int = 5
Q3_AS1_MIN_PHASE_DEN: int = 8
Q3_AS1_MIN_STRICT_NUM: int = 10
Q3_AS1_MIN_STRICT_DEN: int = 40
Q3_AS1_MAX_TAIL16_SINGLE_ANS: float = 0.45
Q3_AD0R_SEEDS: tuple[int, int, int] = (22100, 22101, 22102)
Q3_AD0R_MIN_SUM_48: int = 44
Q3_AD0R_MIN_SEED_16: int = 13
Q3_AD0R_MIN_B_PER_VIEW_16: int = 15
Q3_AD0R_MAX_CE_GAP: float = 0.25
Q3_AD0R_EXPECTED_N_ROOTS: int = 16
Q3_AS2_EXPECTED_B2_N: int = 64
Q3_AS2_EXPECTED_CF64_N: int = 64
Q3_AS2_EXPECTED_NONDEG64_N: int = 64
Q3_AS2_EXPECTED_T12_N: int = 16
Q3_AS2_EXPECTED_CTRL_N: int = 64

# Q0 diagnostic-only verdicts (never auto-authorize live advancement)
Q0_DIAGNOSTIC_VERDICTS: frozenset[str] = frozenset(
    {
        "DIAGNOSTIC_ONLY_NO_ARCHIVED_CKPT",
        "PASS_SIGN_PROBE_ONLY_NO_ARCHIVED_CKPT",
        "PASS_MOCK_DIAGNOSTIC",
    }
)
Q0_DIAGNOSTIC_OPT_IN_MODE: str = "EXPLICIT_DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT"

# Q5 control modes locked by eval_1bt_frozen_host_v2
Q5_EXPECTED_CONTROL_MODES: tuple[str, ...] = (
    "power_68",
    "null_68",
    "text_struct",
    "power_ood_perturb",
)

# Q4 locked 3-arm signed-decimal codec matrix & Dot #58 dual T_ORACLE gate
Q4_ALLOWED_CODECS_3ARM: tuple[str, ...] = (
    "base352",
    "dense_signed_no_delim_155",
    "arrow_colon_209",
)
Q4_BANNED_CODEC_ALIASES: frozenset[str] = frozenset(
    {
        "space_alpha_bijective_63",
        "space_alpha_bijective_63_archived_negctrl",
        "alpha63",
        "compact63",
    }
)
Q4_TORACLE_MIN_HITS_64: int = 58
Q4_TORACLE_MAX_DROP_VS_10DB_64: int = 3
Q4_COMPACT_PARITY_MAX_DROP_VS_BASE352_64: int = 2
Q4_TORACLE_SNR_GRID_DB: tuple[float, ...] = (0.0, 5.0, 10.0, 20.0)
Q4_COLON_PROMOTE_A_DELTA_PP: float = 0.03
Q4_COLON_PROMOTE_ERR_A_REL_DROP: float = 0.30

# Q5 locked 1B-T pub128 + Q12 non-zero margin thresholds (Dot #58 #4 & Dot #61 #4)
Q5_PREREGISTERED_LIVE_N_ROOTS: int = 128
Q5_PREREGISTERED_LIVE_CTRL_N: int = 128
Q5_PREREGISTERED_LIVE_PANELS: tuple[str, ...] = tuple(ALL_PANELS_1BT_V2)
Q5_PREREGISTERED_LIVE_FRONTENDS: tuple[str, ...] = tuple(COPRIMARY_FRONTENDS_V2)
Q5_DELTA_MIN_DEGRADED: float = 0.20
Q5_DELTA_NI_PUB128: float = -0.05
Q5_DELTA_NI_BLIND64: float = -0.08
Q5_CLEAN_G_RAD: float = 0.0
Q5_CLEAN_SNR_DB: float = 10.0
Q5_DEGRADED_G_RAD: float = 4.0
Q5_DEGRADED_SNR_DB: float = 5.0
Q5_BLIND64_STATUS: str = "HOLD_BLIND_SEALED_UNTOUCHED"


def sha256_bytes(data: bytes) -> str:
    """Return lowercase hex SHA-256 digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of a file."""
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def assert_finite_json(obj: Any, context: str = "root") -> None:
    """Recursively reject NaN/Infinity and non-JSON-safe types."""
    if obj is None or isinstance(obj, (bool, int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {context}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise TypeError(f"JSON dict key must be str at {context}, got {type(k).__name__}")
            assert_finite_json(v, f"{context}.{k}")
        return
    if isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_finite_json(v, f"{context}[{idx}]")
        return
    raise TypeError(f"Unsupported JSON value type at {context}: {type(obj).__name__}")


def write_finite_json_lf(path: Path, payload: Any) -> str:
    """Atomically write UTF-8 (no BOM) pure-LF canonical finite JSON and return SHA-256."""
    assert_finite_json(payload, path.name)
    text = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False, ensure_ascii=True) + "\n"
    raw = text.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return sha256_bytes(raw)


def read_json(path: Path) -> dict[str, Any]:
    """Read UTF-8 JSON dict and verify finiteness."""
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {path.name}, got {type(data).__name__}")
    assert_finite_json(data, path.name)
    return data


__all__ = [
    "Q0_DIAGNOSTIC_OPT_IN_MODE",
    "Q0_DIAGNOSTIC_VERDICTS",
    "Q0_MAX_B_GOLD_A_T2_COUNT_32",
    "Q0_MIN_LEGAL_WRONG_A_COUNT_32",
    "Q0_MIN_RESCUE_A_FRAC",
    "Q0_SIGN_PROBE_STEPS",
    "Q3_AD0R_EXPECTED_N_ROOTS",
    "Q3_AD0R_MAX_CE_GAP",
    "Q3_AD0R_MIN_B_PER_VIEW_16",
    "Q3_AD0R_MIN_SEED_16",
    "Q3_AD0R_MIN_SUM_48",
    "Q3_AD0R_SEEDS",
    "Q3_AS2_EXPECTED_B2_N",
    "Q3_AS2_EXPECTED_CF64_N",
    "Q3_AS2_EXPECTED_CTRL_N",
    "Q3_AS2_EXPECTED_NONDEG64_N",
    "Q3_AS2_EXPECTED_T12_N",
    "Q3_AS1_MAX_SAME_PRED_RATE",
    "Q3_AS1_MAX_TAIL16_SINGLE_ANS",
    "Q3_AS1_MIN_DROP",
    "Q3_AS1_MIN_GOLD_LOGIT_DELTA",
    "Q3_AS1_MIN_PHASE_DEN",
    "Q3_AS1_MIN_PHASE_NUM",
    "Q3_AS1_MIN_STRICT_DEN",
    "Q3_AS1_MIN_STRICT_NUM",
    "Q4_ALLOWED_CODECS_3ARM",
    "Q4_BANNED_CODEC_ALIASES",
    "Q4_COLON_PROMOTE_A_DELTA_PP",
    "Q4_COLON_PROMOTE_ERR_A_REL_DROP",
    "Q4_COMPACT_PARITY_MAX_DROP_VS_BASE352_64",
    "Q4_TORACLE_MAX_DROP_VS_10DB_64",
    "Q4_TORACLE_MIN_HITS_64",
    "Q4_TORACLE_SNR_GRID_DB",
    "Q5_BLIND64_STATUS",
    "Q5_CLEAN_G_RAD",
    "Q5_CLEAN_SNR_DB",
    "Q5_DEGRADED_G_RAD",
    "Q5_DEGRADED_SNR_DB",
    "Q5_DELTA_MIN_DEGRADED",
    "Q5_DELTA_NI_BLIND64",
    "Q5_DELTA_NI_PUB128",
    "Q5_EXPECTED_CONTROL_MODES",
    "Q5_PREREGISTERED_LIVE_CTRL_N",
    "Q5_PREREGISTERED_LIVE_FRONTENDS",
    "Q5_PREREGISTERED_LIVE_N_ROOTS",
    "Q5_PREREGISTERED_LIVE_PANELS",
    "WAVEB_CLI_STAGE_CHOICES",
    "WAVEB_EXECUTION_MODES",
    "WAVEB_GLUE_SCHEMA_VERSION",
    "WAVEB_GLUE_SPEC_ID",
    "WAVEB_STAGES",
    "assert_finite_json",
    "read_json",
    "sha256_bytes",
    "sha256_file",
    "write_finite_json_lf",
]
