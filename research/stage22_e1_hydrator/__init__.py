"""Post-Q5 Checkpoint E1 Six-Package Assembler & One-Shot Blind Dry-Run Harness.

Self-contained fail-closed package under `research/stage22_e1_hydrator/`:
- Strictly validates all 6 Dot #58 + Dot #59 Checkpoint E1 packages (`E1-1..E1-6`).
- Emits `READY_FOR_E1_SIGNOFF` iff all 6 packages pass with live non-mock evidence;
  otherwise emits `HOLD_E1` with an exact missing-evidence / defect table.
- Keeps `blind64_status = "SEALED_UNTOUCHED"` unconditionally and never accesses
  real `stage22_blind64` or mints `stage22_blind128_v2`.
- Never invokes local Lean (`lean`/`lake`/`elan`), GPU, or network APIs.
"""
from __future__ import annotations

import hashlib
import json
import math
import os
from pathlib import Path
from typing import Any, Mapping

E1_HYDRATOR_SPEC_ID: str = "EMFF-STAGE22-E1-HYDRATOR-V1"
E1_MANIFEST_SCHEMA: str = "stage22_e1_sixpack_manifest_v1"
E1_DRYRUN_SCHEMA: str = "stage22_oneshot_blind_dryrun_v1"

VERDICT_READY: str = "READY_FOR_E1_SIGNOFF"
VERDICT_HOLD: str = "HOLD_E1"
BLIND64_STATUS_LOCKED: str = "SEALED_UNTOUCHED"
PB_V2_HONEST_TAG: str = "CACHE_ABSENT_ARCHIVE_FORENSICS_ONLY"

CLOUD_LEAN_RUN_ID: int = 50444329180
CLOUD_LEAN_RUN_URL: str = (
    "https://github.com/20171806011/EM-FloatFormer/actions/runs/50444329180"
)
LEAN_BASELINE_PUBLIC: int = 177
LEAN_UNWRAP_DELTA_PUBLIC: int = 16
LEAN_VERIFIED_TOTAL_PUBLIC: int = 193
LEAN_ROLE_THEOREM_COUNT: int = 190
LEAN_ROLE_LEMMA_COUNT: int = 1
LEAN_ROLE_PROPOSITION_COUNT: int = 2
LEAN_HW_ASSUMPTIONS_EXCLUDED: int = 6
ALLOWED_LEAN_AXIOMS: frozenset[str] = frozenset(
    {"Classical.choice", "Quot.sound", "propext"}
)

CERTIFIED_BNB_METHOD: str = "exact_trinomial_monotone_interval_enclosure_bnb"
Q3_PREREG_SEEDS: tuple[int, int, int] = (22100, 22101, 22102)
BANNED_CODEC_ALIASES: frozenset[str] = frozenset(
    {
        "space_alpha_bijective_63",
        "space_alpha_bijective_63_archived_negctrl",
        "alpha63",
        "compact63",
    }
)
FORBIDDEN_BLIND_TOKENS: tuple[str, ...] = (
    "stage22_blind64",
    "stage22_blind128_v2",
    "blind128_v2",
    "blind64_escrow",
    "blind64_keys",
)
PACKAGE_IDS: tuple[str, ...] = ("E1-1", "E1-2", "E1-3", "E1-4", "E1-5", "E1-6")


def is_strict_int(value: Any) -> bool:
    """Return True iff value is an int and not a bool."""
    return isinstance(value, int) and not isinstance(value, bool)


def is_strict_bool(value: Any) -> bool:
    """Return True iff value is a literal bool."""
    return isinstance(value, bool)


def is_finite_num(value: Any) -> bool:
    """Return True iff value is a finite int/float (and not a bool)."""
    return (
        isinstance(value, (int, float))
        and not isinstance(value, bool)
        and math.isfinite(float(value))
    )


def is_valid_sha256_hex(value: Any) -> bool:
    """Return True iff value is a 64-char lowercase hexadecimal digest."""
    if not isinstance(value, str) or len(value) != 64:
        return False
    return all(ch in "0123456789abcdef" for ch in value)


def sha256_bytes(data: bytes) -> str:
    """Compute lowercase SHA-256 hex digest of raw bytes."""
    return hashlib.sha256(data).hexdigest()


def sha256_file_lf(path: Path) -> str:
    """Compute LF-normalized SHA-256 hex digest (immune to Windows CRLF checkouts)."""
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    return sha256_bytes(raw)


def sha256_file_raw(path: Path) -> str:
    """Compute raw-byte SHA-256 hex digest."""
    return sha256_bytes(path.read_bytes())


def assert_finite_json(obj: Any, context: str = "root") -> None:
    """Recursively reject NaN, Infinity, non-string dict keys, and unsupported types."""
    if obj is None or isinstance(obj, (bool, int, str)):
        return
    if isinstance(obj, float):
        if not math.isfinite(obj):
            raise ValueError(f"Non-finite float at {context}: {obj!r}")
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            if not isinstance(k, str):
                raise TypeError(
                    f"JSON dict key must be str at {context}, got {type(k).__name__}"
                )
            assert_finite_json(v, f"{context}.{k}")
        return
    if isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_finite_json(v, f"{context}[{idx}]")
        return
    raise TypeError(f"Unsupported JSON value type at {context}: {type(obj).__name__}")


def _unique_object_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key detected: {k!r}")
        out[k] = v
    return out


def _reject_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def load_json_strict(path: Path) -> dict[str, Any]:
    """Read UTF-8 JSON rejecting BOM, duplicate keys, NaN/Infinity, and non-object roots."""
    raw = path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"UTF-8 BOM rejected in {path.name}")
    text = raw.decode("utf-8")
    obj = json.loads(
        text,
        object_pairs_hook=_unique_object_hook,
        parse_constant=_reject_constant,
    )
    if not isinstance(obj, dict):
        raise ValueError(f"Expected JSON object root in {path.name}, got {type(obj).__name__}")
    assert_finite_json(obj, path.name)
    return obj


def canonical_json_bytes(obj: Mapping[str, Any] | list[Any]) -> bytes:
    """Serialize canonical UTF-8 JSON bytes (sorted keys, compact, finite-only)."""
    assert_finite_json(obj, "canonical_json")
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def write_json_lf_atomic(path: Path, payload: Mapping[str, Any]) -> str:
    """Atomically write UTF-8 (no BOM), pure-LF, strictly finite JSON and return raw SHA-256."""
    assert_finite_json(payload, path.name)
    text = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    data = text.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    tmp.write_bytes(data)
    os.replace(tmp, path)
    return sha256_bytes(data)


def write_text_lf_atomic(path: Path, text: str) -> str:
    """Atomically write UTF-8 (no BOM), pure-LF text and return raw SHA-256."""
    lf_text = text.replace("\r\n", "\n").replace("\r", "\n")
    if not lf_text.endswith("\n"):
        lf_text += "\n"
    data = lf_text.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp.{os.getpid()}")
    tmp.write_bytes(data)
    os.replace(tmp, path)
    return sha256_bytes(data)


__all__ = [
    "ALLOWED_LEAN_AXIOMS",
    "BANNED_CODEC_ALIASES",
    "BLIND64_STATUS_LOCKED",
    "CERTIFIED_BNB_METHOD",
    "CLOUD_LEAN_RUN_ID",
    "CLOUD_LEAN_RUN_URL",
    "E1_DRYRUN_SCHEMA",
    "E1_HYDRATOR_SPEC_ID",
    "E1_MANIFEST_SCHEMA",
    "FORBIDDEN_BLIND_TOKENS",
    "LEAN_BASELINE_PUBLIC",
    "LEAN_HW_ASSUMPTIONS_EXCLUDED",
    "LEAN_ROLE_LEMMA_COUNT",
    "LEAN_ROLE_PROPOSITION_COUNT",
    "LEAN_ROLE_THEOREM_COUNT",
    "LEAN_UNWRAP_DELTA_PUBLIC",
    "LEAN_VERIFIED_TOTAL_PUBLIC",
    "PACKAGE_IDS",
    "PB_V2_HONEST_TAG",
    "Q3_PREREG_SEEDS",
    "VERDICT_HOLD",
    "VERDICT_READY",
    "assert_finite_json",
    "canonical_json_bytes",
    "is_finite_num",
    "is_strict_bool",
    "is_strict_int",
    "is_valid_sha256_hex",
    "load_json_strict",
    "sha256_bytes",
    "sha256_file_lf",
    "sha256_file_raw",
    "write_json_lf_atomic",
    "write_text_lf_atomic",
]
