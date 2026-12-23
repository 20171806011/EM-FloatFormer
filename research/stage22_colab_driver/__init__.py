"""Stage 22 Choice-A Single-Colab-L4 Wave-B Driver (`stage22_colab_driver`).

Self-contained, disconnect-proof launcher and telemetry driver executing ONLY
`bootstrap -> q0 -> q1 -> q2 -> q3 -> q4 -> q5` serially on a single Google Colab
L4 (`--gpu L4`) runtime, strictly enforcing Dot2API #59 Choice A:
- Never bundles `q6` or `q7` into the Q0-Q5 session.
- Never opens, reads, mounts, or unseals `blind64` (`HOLD_BLIND_SEALED_UNTOUCHED`).
- Never runs `alpha63` in Q4/Q5/1B-T.
- Releases the L4 unconditionally inside `try ... finally` and verifies both
  `Active assignments: 0` and `0.00/hr` via `colab usage`.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
from typing import Any

COLAB_DRIVER_SPEC_ID: str = "EMFF-STAGE22-COLAB-WAVEB-DRIVER-V2"
COLAB_DRIVER_SCHEMA_VERSION: str = "stage22_colab_waveb_driver_v2"

# Dot2API #59 Choice A: strictly Q0 -> Q5 on one L4, never Q6/Q7.
CHOICE_A_STAGE_ORDER: tuple[str, ...] = (
    "bootstrap",
    "q0",
    "q1",
    "q2",
    "q3",
    "q4",
    "q5",
)
WAVEB_COMPUTE_STAGES: tuple[str, ...] = ("q0", "q1", "q2", "q3", "q4", "q5")
FORBIDDEN_SESSION_TOKENS: frozenset[str] = frozenset(
    {
        "q6",
        "q7",
        "blind64",
        "blind128",
        "blind128_v2",
        "confirm128",
        "stage22_r2_atomic_confirm128",
    }
)
BANNED_CODEC_ALIASES: frozenset[str] = frozenset(
    {
        "space_alpha_bijective_63",
        "space_alpha_bijective_63_archived_negctrl",
        "alpha63",
        "compact63",
    }
)

# Pinned runtime and model defaults matching Stage 20 / Stage 22 contracts.
DEFAULT_REPO_URL: str = "https://github.com/20171806011/EM-FloatFormer.git"
DEFAULT_REMOTE_REPO_DIR: str = "/content/EM-FloatFormer"
DEFAULT_REMOTE_OUT_ROOT: str = "/content/waveb_q0_q5_out"
DEFAULT_HF_CACHE_DIR: str = "/content/hf_cache"
PINNED_QWEN35_REPO_ID: str = "Qwen/Qwen3.5-4B"
PINNED_QWEN35_REVISION: str = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
LOCKED_GPU_VARIANT: str = "L4"
MIN_L4_VRAM_GIB: float = 20.0
VRAM_SOFT_LIMIT_GIB: float = 19.5
L4_CU_PER_HOUR: float = 2.73
DEFAULT_MAX_SESSION_CU: float = 25.0
DEFAULT_CU_SAFETY_RESERVE: float = 1.0
BUDGET_CONTROL_SEMANTICS: str = (
    "BEST_EFFORT_CLIENT_STOP_TRIGGER_WITH_SAFETY_RESERVE_NOT_PROVIDER_HARD_CAP"
)
Q0_DIAGNOSTIC_OPT_IN_MODE: str = "EXPLICIT_DIAGNOSTIC_OPT_IN_NO_ARCHIVED_CKPT"
Q2_FROZEN_LIVE_MIN_STEPS: int = 16
Q5_PREREG_N_ROOTS: int = 128
Q5_PREREG_CTRL_N: int = 128
BLIND64_HOLD_STATUS: str = "HOLD_BLIND_SEALED_UNTOUCHED"
PROBE_BEGIN_MARKER: str = "<<<EMFF_PROBE_JSON>>>"
PROBE_END_MARKER: str = "<<<END_EMFF_PROBE_JSON>>>"
DETACHED_LAUNCH_BEGIN_MARKER: str = "<<<EMFF_DETACHED_LAUNCH_JSON>>>"
DETACHED_LAUNCH_END_MARKER: str = "<<<END_EMFF_DETACHED_LAUNCH_JSON>>>"
STAGE_STATUS_SCHEMA_VERSION: str = "emff_stage_status_v1"
CHAMPION_VAULT_MANIFEST_SCHEMA_VERSION: str = "emff_champion_vault_manifest_v1"
CHAMPION_LORA_VAULT_TAR_NAME: str = "champion_lora_vault.tar.gz"
CHAMPION_LORA_ONLY_FILENAME: str = "a_s2_lora_only.pt"
DEFAULT_VAULT_MAX_CHUNK_MIB: int = 8
HARD_VAULT_MAX_CHUNK_MIB: int = 16
DEFAULT_VAULT_DOWNLOAD_TIMEOUT_S: float = 45.0
DEFAULT_RELEASE_SETTLE_TIMEOUT_S: float = 60.0
DEFAULT_RELEASE_SETTLE_INTERVAL_S: float = 10.0
DEFAULT_OOB_POLL_INTERVAL_S: float = 20.0
VALID_Q1_EXEC_MODES: frozenset[str] = frozenset(
    {
        "BATCHED_CACHED",
        "BATCHED_B4_UNCACHED",
        "SERIAL_B1_UNCACHED",
    }
)
TRAINING_ABI_RESUME_STAGES: frozenset[str] = frozenset({"q3", "q4"})
CONFIRMATORY_EXACT_TUPLE_STAGES: frozenset[str] = frozenset({"q5"})


def sha256_bytes(data: bytes) -> str:
    """Return lowercase SHA-256 hex digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    """Return lowercase SHA-256 hex digest of a file."""
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def _reject_non_finite_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def _unique_object_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON key rejected: {key!r}")
        obj[key] = value
    return obj


def assert_finite_json(obj: Any, context: str = "root") -> None:
    """Recursively reject NaN/Infinity and non-JSON-compatible values."""
    if obj is None or isinstance(obj, (bool, int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {context}: {obj!r}")
        return
    if isinstance(obj, dict):
        for key, value in obj.items():
            if not isinstance(key, str):
                raise TypeError(f"JSON dict key must be str at {context}, got {type(key).__name__}")
            assert_finite_json(value, f"{context}.{key}")
        return
    if isinstance(obj, (list, tuple)):
        for idx, value in enumerate(obj):
            assert_finite_json(value, f"{context}[{idx}]")
        return
    raise TypeError(f"Unsupported JSON value type at {context}: {type(obj).__name__}")


def write_text_lf_atomic(path: Path, text: str) -> str:
    """Atomically write UTF-8 (no BOM) pure-LF text and return SHA-256."""
    normalized = text.replace("\r\n", "\n").replace("\r", "\n")
    raw = normalized.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return sha256_bytes(raw)


def write_finite_json_lf_atomic(path: Path, payload: Any) -> str:
    """Atomically write UTF-8 (no BOM) pure-LF canonical finite JSON and return SHA-256."""
    assert_finite_json(payload, path.name)
    text = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    return write_text_lf_atomic(path, text)


def read_json_strict(path: Path) -> dict[str, Any]:
    """Read UTF-8 (no BOM) finite JSON object, rejecting duplicate keys and NaN/Inf."""
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM rejected in {path.name}")
    parsed = json.loads(
        raw.decode("utf-8"),
        parse_constant=_reject_non_finite_constant,
        object_pairs_hook=_unique_object_hook,
    )
    if not isinstance(parsed, dict):
        raise ValueError(f"Expected top-level JSON object in {path.name}, got {type(parsed).__name__}")
    assert_finite_json(parsed, path.name)
    return parsed


__all__ = [
    "BANNED_CODEC_ALIASES",
    "BLIND64_HOLD_STATUS",
    "BUDGET_CONTROL_SEMANTICS",
    "CHAMPION_LORA_ONLY_FILENAME",
    "CHAMPION_LORA_VAULT_TAR_NAME",
    "CHAMPION_VAULT_MANIFEST_SCHEMA_VERSION",
    "CHOICE_A_STAGE_ORDER",
    "COLAB_DRIVER_SCHEMA_VERSION",
    "COLAB_DRIVER_SPEC_ID",
    "CONFIRMATORY_EXACT_TUPLE_STAGES",
    "DEFAULT_CU_SAFETY_RESERVE",
    "DEFAULT_HF_CACHE_DIR",
    "DEFAULT_MAX_SESSION_CU",
    "DEFAULT_OOB_POLL_INTERVAL_S",
    "DEFAULT_RELEASE_SETTLE_INTERVAL_S",
    "DEFAULT_RELEASE_SETTLE_TIMEOUT_S",
    "DEFAULT_REMOTE_OUT_ROOT",
    "DEFAULT_REMOTE_REPO_DIR",
    "DEFAULT_REPO_URL",
    "DEFAULT_VAULT_DOWNLOAD_TIMEOUT_S",
    "DEFAULT_VAULT_MAX_CHUNK_MIB",
    "DETACHED_LAUNCH_BEGIN_MARKER",
    "DETACHED_LAUNCH_END_MARKER",
    "FORBIDDEN_SESSION_TOKENS",
    "HARD_VAULT_MAX_CHUNK_MIB",
    "L4_CU_PER_HOUR",
    "LOCKED_GPU_VARIANT",
    "MIN_L4_VRAM_GIB",
    "PINNED_QWEN35_REPO_ID",
    "PINNED_QWEN35_REVISION",
    "PROBE_BEGIN_MARKER",
    "PROBE_END_MARKER",
    "Q0_DIAGNOSTIC_OPT_IN_MODE",
    "Q2_FROZEN_LIVE_MIN_STEPS",
    "Q5_PREREG_CTRL_N",
    "Q5_PREREG_N_ROOTS",
    "STAGE_STATUS_SCHEMA_VERSION",
    "TRAINING_ABI_RESUME_STAGES",
    "VALID_Q1_EXEC_MODES",
    "VRAM_SOFT_LIMIT_GIB",
    "WAVEB_COMPUTE_STAGES",
    "assert_finite_json",
    "read_json_strict",
    "sha256_bytes",
    "sha256_file",
    "write_finite_json_lf_atomic",
    "write_text_lf_atomic",
]
