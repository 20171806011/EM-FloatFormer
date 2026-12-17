"""Canonical Stage 10 shared contracts, codecs, hashing, and integrity guards.

Zero third-party dependencies beyond Python stdlib and NumPy.
Shared by CSI, SDR, Qwen, Formalization, and Blind Auditor tracks.

Canonical 34-Byte Physical Record Packet Layout
-----------------------------------------------
All fields are 1-byte signed/unsigned integers (endianness-invariant):

- Bytes  0..15 (16 x int8):  old-window U3 quotient coordinates ``q_old`` (J = 8 complex),
                             interleaved as ``[re0, im0, re1, im1, ..., re7, im7]``.
- Bytes 16..31 (16 x int8):  safe/new-window U3 quotient coordinates ``q_safe`` (J = 8 complex),
                             interleaved as ``[re0, im0, re1, im1, ..., re7, im7]``.
- Byte  32     (1 x uint8):  ``flags_0`` public availability/gating bitfield:
                             - bit 0 (0x01): ``valid_old``
                             - bit 1 (0x02): ``valid_new``
                             - bit 2 (0x04): ``cone_pass``
                             - bit 3 (0x08): ``residual_pass``
                             - bit 4 (0x10): ``update_accepted``
                             - bit 5 (0x20): ``fallback_used``
                             - bit 6 (0x40): ``low_anchor_flag``
                             - bit 7 (0x80): ``reserved`` (must be 0 in v1)
- Byte  33     (1 x uint8):  ``flags_1`` quantized ``alpha_safe`` + public mode byte:
                             - bits 0..3 (mask 0x0F): ``alpha_level`` in ``0..15``,
                               representing ``alpha_safe_quantized = alpha_level / 15.0`` in ``[0, 1]``.
                             - bits 4..7 (shift 4, mask 0x0F): ``mode`` in ``0..15``:
                               0 = standard/unspecified,
                               1 = fallback_only,
                               2 = shape_update,
                               3 = scalar_shrink,
                               4 = erased_content,
                               5 = swapped_record,
                               6..15 = reserved/domain-specific.

Quantization Contract (Dev-Calibrated & Frozen)
-----------------------------------------------
- ``QUANT_SCALE = 32.0``
- Encode: ``int8(clip(rint(x * 32.0), -127, 127))`` (symmetric range ``[-3.96875, +3.96875]``;
  value ``-128`` is unused so quantization is symmetric and idempotent under round-trip).
- Decode: ``float64(raw_int8) / 32.0`` (exact dyadic binary representation in IEEE-754).
"""
from __future__ import annotations

import datetime as _dt
import hashlib
import json
import math
import os
import re
import subprocess
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np

# ---------------------------------------------------------------------------
# Frozen Stage 10 constants
# ---------------------------------------------------------------------------

STAGE10_SCHEMA_VERSION = "stage10.emit.v1"
STAGE10_LOCKFILE_REL = "research/stage10/LOCKFILE.json"
STAGE9_BASE_COMMIT = "9a5e05c5da2464c98fa47371024408b27bb398bc"
STAGE9A_IMMUTABLE_REL = "research/stage9a"
STAGE9A_FROZEN_TREE_OID = "3ea7965fe6fc6add59525401cccd5c1f39ff05e5"
OBSERVATION_TO_OPERATOR_COMMIT = "330c452f9d0c7e4f237b981796f853c7df2bf5af"

NUM_COMPLEX_COORDS = 8
COORD_INT8_BYTES = NUM_COMPLEX_COORDS * 2  # 16 bytes per 8-complex window
PACKET_BYTES = 34
QUANT_SCALE = 32.0
QUANT_INT8_MIN = -127
QUANT_INT8_MAX = 127
QUANT_FLOAT_MAX = QUANT_INT8_MAX / QUANT_SCALE  # 3.96875
DEFAULT_EPS_ANCHOR = 1e-3

# flags_0 bit definitions
FLAG_VALID_OLD = 1 << 0
FLAG_VALID_NEW = 1 << 1
FLAG_CONE_PASS = 1 << 2
FLAG_RESIDUAL_PASS = 1 << 3
FLAG_UPDATE_ACCEPTED = 1 << 4
FLAG_FALLBACK_USED = 1 << 5
FLAG_LOW_ANCHOR = 1 << 6
FLAG_RESERVED = 1 << 7

# flags_1 bit layout
ALPHA_LEVEL_MASK = 0x0F
ALPHA_LEVEL_MAX = 15
MODE_BITS_SHIFT = 4
MODE_BITS_MASK = 0x0F

MODE_STANDARD = 0
MODE_FALLBACK_ONLY = 1
MODE_SHAPE_UPDATE = 2
MODE_SCALAR_SHRINK = 3
MODE_ERASED_CONTENT = 4
MODE_SWAPPED_RECORD = 5

ALLOWED_TRACKS = frozenset({"csi", "sdr", "qwen", "formal"})
FORBIDDEN_EMIT_KEYS = frozenset(
    {"truth", "ground_truth", "payoff", "labels_truth", "truth_labels", "secret_key"}
)
FORBIDDEN_EMIT_ROLES = frozenset(
    {"truth", "ground_truth", "payoff", "labels_truth", "truth_labels"}
)

_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
_BINARY_SUFFIXES = frozenset({".png", ".npz", ".npy", ".pt", ".pth", ".pdf", ".bin"})
_GENERIC_SYSTEM_USERS = frozenset(
    {
        "runner",
        "root",
        "ubuntu",
        "github",
        "actions",
        "vscode",
        "codespace",
        "admin",
        "administrator",
        "user",
        "docker",
        "circleci",
        "jenkins",
        "build",
        "ci",
    }
)

HYGIENE_PATTERNS: dict[str, re.Pattern[str]] = {
    "drive_path": re.compile(r"(?i)(?<![A-Za-z0-9])[A-Z]:[/\\]"),
    "private_directory": re.compile(r"(?i)/(?:users|home|private/var|mnt/data|windows/temp)/"),
    "network_share": re.compile(r"(?m)(?:^|[\s'\"])//[a-zA-Z0-9._-]+/"),
    "email": re.compile(r"[\w.%+-]+@[\w.-]+\.[A-Za-z]{2,}"),
    "credential": re.compile(
        r"(?:gh[pousr]_|github_pat_|sk-proj-|hf_|AIza|xox[baprs]-)[A-Za-z0-9_-]{16,}"
    ),
    "private_key": re.compile(r"-----BEGIN (?:[A-Z0-9 ]+ )?PRIVATE KEY-----"),
    "chat_archive": re.compile(r"<(?:USER_REQUEST|conversation_history)>"),
}


# ---------------------------------------------------------------------------
# Flag helpers
# ---------------------------------------------------------------------------


def encode_flags_0(
    *,
    valid_old: bool = False,
    valid_new: bool = False,
    cone_pass: bool = False,
    residual_pass: bool = False,
    update_accepted: bool = False,
    fallback_used: bool = False,
    low_anchor_flag: bool = False,
    reserved: bool = False,
) -> int:
    """Encode public boolean status flags into the ``flags_0`` uint8 byte."""
    val = 0
    if valid_old:
        val |= FLAG_VALID_OLD
    if valid_new:
        val |= FLAG_VALID_NEW
    if cone_pass:
        val |= FLAG_CONE_PASS
    if residual_pass:
        val |= FLAG_RESIDUAL_PASS
    if update_accepted:
        val |= FLAG_UPDATE_ACCEPTED
    if fallback_used:
        val |= FLAG_FALLBACK_USED
    if low_anchor_flag:
        val |= FLAG_LOW_ANCHOR
    if reserved:
        val |= FLAG_RESERVED
    return val


def decode_flags_0(flags_0: int) -> dict[str, bool]:
    """Decode the ``flags_0`` uint8 byte into named boolean fields."""
    if not isinstance(flags_0, (int, np.integer)) or not (0 <= int(flags_0) <= 255):
        raise ValueError(f"flags_0 must be an int in [0, 255], got {flags_0!r}")
    b = int(flags_0)
    return {
        "valid_old": bool(b & FLAG_VALID_OLD),
        "valid_new": bool(b & FLAG_VALID_NEW),
        "cone_pass": bool(b & FLAG_CONE_PASS),
        "residual_pass": bool(b & FLAG_RESIDUAL_PASS),
        "update_accepted": bool(b & FLAG_UPDATE_ACCEPTED),
        "fallback_used": bool(b & FLAG_FALLBACK_USED),
        "low_anchor_flag": bool(b & FLAG_LOW_ANCHOR),
        "reserved": bool(b & FLAG_RESERVED),
    }


def encode_flags_1(*, alpha_safe: float = 0.0, mode: int = MODE_STANDARD) -> int:
    """Encode ``alpha_safe`` in ``[0, 1]`` (4-bit quantized) and 4-bit ``mode`` into ``flags_1``."""
    alpha_f = float(alpha_safe)
    if not math.isfinite(alpha_f):
        raise ValueError(f"alpha_safe must be finite, got {alpha_safe!r}")
    if not isinstance(mode, (int, np.integer)) or not (0 <= int(mode) <= MODE_BITS_MASK):
        raise ValueError(f"mode must be an int in [0, {MODE_BITS_MASK}], got {mode!r}")
    clipped = min(1.0, max(0.0, alpha_f))
    alpha_level = int(np.rint(clipped * ALPHA_LEVEL_MAX))
    alpha_level = min(ALPHA_LEVEL_MAX, max(0, alpha_level))
    return ((int(mode) & MODE_BITS_MASK) << MODE_BITS_SHIFT) | (alpha_level & ALPHA_LEVEL_MASK)


def decode_flags_1(flags_1: int) -> dict[str, int | float]:
    """Decode ``flags_1`` uint8 byte into ``alpha_level``, ``alpha_safe``, and ``mode``."""
    if not isinstance(flags_1, (int, np.integer)) or not (0 <= int(flags_1) <= 255):
        raise ValueError(f"flags_1 must be an int in [0, 255], got {flags_1!r}")
    b = int(flags_1)
    alpha_level = b & ALPHA_LEVEL_MASK
    mode = (b >> MODE_BITS_SHIFT) & MODE_BITS_MASK
    return {
        "alpha_level": alpha_level,
        "alpha_safe": alpha_level / float(ALPHA_LEVEL_MAX),
        "mode": mode,
    }


# ---------------------------------------------------------------------------
# U3 quotient & 34-byte physical record packet codec
# ---------------------------------------------------------------------------


def compute_u3_quotient(
    h: np.ndarray | Sequence[complex],
    anchor_idx: int = 0,
    eps_anchor: float = DEFAULT_EPS_ANCHOR,
) -> tuple[np.ndarray, bool]:
    """Compute U3 gauge-invariant quotient coordinates ``q[j] = h[j] / h[anchor_idx]``.

    Parameters
    ----------
    h:
        1-D array-like of complex (or real) channel/observation coordinates.
    anchor_idx:
        Zero-based index of the visible non-zero reference anchor.
    eps_anchor:
        Minimum anchor magnitude required for a valid quotient.

    Returns
    -------
    (q, valid_flag):
        ``q`` is a 1-D ``np.complex128`` array of the same length as ``h`` with
        ``q[anchor_idx] == 1 + 0j`` when ``valid_flag`` is ``True``. If any entry
        of ``h`` is non-finite or ``|h[anchor_idx]| < eps_anchor`` (or ``== 0``),
        returns ``(zeros, False)``.
    """
    arr = np.asarray(h, dtype=np.complex128)
    if arr.ndim != 1 or arr.shape[0] == 0:
        raise ValueError(f"h must be a non-empty 1-D vector, got shape {arr.shape}")
    n = arr.shape[0]
    if not isinstance(anchor_idx, (int, np.integer)) or not (0 <= int(anchor_idx) < n):
        raise ValueError(f"anchor_idx={anchor_idx} out of bounds for length {n}")
    eps = float(eps_anchor)
    if not math.isfinite(eps) or eps < 0.0:
        raise ValueError(f"eps_anchor must be finite and >= 0, got {eps_anchor!r}")

    if not (np.all(np.isfinite(arr.real)) and np.all(np.isfinite(arr.imag))):
        return np.zeros(n, dtype=np.complex128), False

    idx = int(anchor_idx)
    anchor = arr[idx]
    abs_anchor = float(np.abs(anchor))
    if not math.isfinite(abs_anchor) or abs_anchor == 0.0 or abs_anchor < eps:
        return np.zeros(n, dtype=np.complex128), False

    q = arr / anchor
    q[idx] = 1.0 + 0.0j
    if not (np.all(np.isfinite(q.real)) and np.all(np.isfinite(q.imag))):
        return np.zeros(n, dtype=np.complex128), False
    return q, True


def quantize_complex8(
    z: np.ndarray | Sequence[complex],
    *,
    quant_scale: float = QUANT_SCALE,
) -> np.ndarray:
    """Quantize 8 complex coordinates into 16 interleaved ``int8`` values ``[re0, im0, ...]``."""
    arr = np.asarray(z, dtype=np.complex128)
    if arr.shape != (NUM_COMPLEX_COORDS,):
        raise ValueError(f"Expected shape ({NUM_COMPLEX_COORDS},), got {arr.shape}")
    if not (np.all(np.isfinite(arr.real)) and np.all(np.isfinite(arr.imag))):
        raise ValueError("Complex coordinates contain non-finite values (NaN or Inf)")
    scale = float(quant_scale)
    if not math.isfinite(scale) or scale <= 0.0:
        raise ValueError(f"quant_scale must be finite and > 0, got {quant_scale!r}")

    interleaved = np.empty(COORD_INT8_BYTES, dtype=np.float64)
    interleaved[0::2] = arr.real
    interleaved[1::2] = arr.imag
    scaled = np.rint(interleaved * scale)
    clipped = np.clip(scaled, QUANT_INT8_MIN, QUANT_INT8_MAX)
    return clipped.astype(np.int8)


def dequantize_complex8(
    raw_int8: np.ndarray | Sequence[int],
    *,
    quant_scale: float = QUANT_SCALE,
    strict: bool = False,
) -> np.ndarray:
    """Dequantize 16 interleaved ``int8`` values into 8 ``complex128`` coordinates."""
    arr = np.asarray(raw_int8, dtype=np.int8)
    if arr.shape != (COORD_INT8_BYTES,):
        raise ValueError(f"Expected shape ({COORD_INT8_BYTES},), got {arr.shape}")
    if strict and np.any(arr < QUANT_INT8_MIN):
        raise ValueError("Strict decode rejected out-of-range int8 value (-128)")
    scale = float(quant_scale)
    if not math.isfinite(scale) or scale <= 0.0:
        raise ValueError(f"quant_scale must be finite and > 0, got {quant_scale!r}")

    floats = arr.astype(np.float64) / scale
    return floats[0::2] + 1j * floats[1::2]


def pack_record_packet(
    q_old: np.ndarray | Sequence[complex],
    q_safe: np.ndarray | Sequence[complex],
    flags_0: int = 0,
    flags_1: int = 0,
    *,
    quant_scale: float = QUANT_SCALE,
) -> bytes:
    """Serialize old/safe 8-complex U3 quotients + 2 flag bytes into exact 34 bytes."""
    if not isinstance(flags_0, (int, np.integer)) or not (0 <= int(flags_0) <= 255):
        raise ValueError(f"flags_0 must be an int in [0, 255], got {flags_0!r}")
    if not isinstance(flags_1, (int, np.integer)) or not (0 <= int(flags_1) <= 255):
        raise ValueError(f"flags_1 must be an int in [0, 255], got {flags_1!r}")

    old_i8 = quantize_complex8(q_old, quant_scale=quant_scale)
    safe_i8 = quantize_complex8(q_safe, quant_scale=quant_scale)
    packet = old_i8.tobytes() + safe_i8.tobytes() + bytes((int(flags_0), int(flags_1)))
    assert len(packet) == PACKET_BYTES
    return packet


def unpack_record_packet(
    packet: bytes | bytearray | memoryview,
    *,
    quant_scale: float = QUANT_SCALE,
    strict: bool = False,
) -> dict[str, Any]:
    """Deserialize an exact 34-byte physical record packet into decoded coordinates and flags."""
    raw = bytes(packet)
    if len(raw) != PACKET_BYTES:
        raise ValueError(f"Record packet must be exactly {PACKET_BYTES} bytes, got {len(raw)}")

    old_i8 = np.frombuffer(raw[0:16], dtype=np.int8).copy()
    safe_i8 = np.frombuffer(raw[16:32], dtype=np.int8).copy()
    flags_0 = raw[32]
    flags_1 = raw[33]

    if strict and (flags_0 & FLAG_RESERVED):
        raise ValueError("Strict decode rejected non-zero reserved bit 7 in flags_0")

    q_old = dequantize_complex8(old_i8, quant_scale=quant_scale, strict=strict)
    q_safe = dequantize_complex8(safe_i8, quant_scale=quant_scale, strict=strict)
    f0_decoded = decode_flags_0(flags_0)
    f1_decoded = decode_flags_1(flags_1)

    return {
        "q_old": q_old,
        "q_safe": q_safe,
        "q_old_int8": old_i8,
        "q_safe_int8": safe_i8,
        "flags_0": flags_0,
        "flags_1": flags_1,
        "flags": f0_decoded,
        "alpha_level": f1_decoded["alpha_level"],
        "alpha_safe": f1_decoded["alpha_safe"],
        "mode": f1_decoded["mode"],
        "public_flags_u8": (flags_0, flags_1),
        "packet_bytes": PACKET_BYTES,
    }


def erase_record_packet(
    packet: bytes | bytearray | memoryview,
    *,
    keep_public_flags: bool = False,
) -> bytes:
    """Produce an ``A5_erased`` 34-byte packet with zeroed physical coordinates.

    When ``keep_public_flags=False`` (default), all 34 bytes are zeroed so zero
    record-specific bits remain. When ``keep_public_flags=True``, bytes 0..31 are
    zeroed while bytes 32..33 are retained to audit public-flag leakage.
    """
    raw = bytes(packet)
    if len(raw) != PACKET_BYTES:
        raise ValueError(f"Record packet must be exactly {PACKET_BYTES} bytes, got {len(raw)}")
    if keep_public_flags:
        return bytes(32) + raw[32:34]
    return bytes(PACKET_BYTES)


def apply_diagonal_operator(
    packet: bytes | bytearray | memoryview,
    q_query: np.ndarray | Sequence[complex],
    *,
    quant_scale: float = QUANT_SCALE,
) -> dict[str, np.ndarray]:
    """Reference numerical kernel computing ``u_t = (W_old * q_query, W_safe * q_query)``.

    Returns complex outputs ``u_old`` / ``u_safe`` (shape ``(8,)``), the 32-element
    interleaved real projection ``u_real_32``, and the 34-element gate input vector
    ``gate_input_34 = [u_real_32, flags_0 / 255.0, flags_1 / 255.0]``.
    """
    unpacked = unpack_record_packet(packet, quant_scale=quant_scale)
    q = np.asarray(q_query, dtype=np.complex128)
    if q.shape != (NUM_COMPLEX_COORDS,):
        raise ValueError(f"q_query must have shape ({NUM_COMPLEX_COORDS},), got {q.shape}")
    if not (np.all(np.isfinite(q.real)) and np.all(np.isfinite(q.imag))):
        raise ValueError("q_query contains non-finite values")

    u_old = unpacked["q_old"] * q
    u_safe = unpacked["q_safe"] * q
    u_real_32 = np.empty(32, dtype=np.float64)
    u_real_32[0:16:2] = u_old.real
    u_real_32[1:16:2] = u_old.imag
    u_real_32[16:32:2] = u_safe.real
    u_real_32[17:32:2] = u_safe.imag

    gate_input_34 = np.empty(34, dtype=np.float64)
    gate_input_34[:32] = u_real_32
    gate_input_34[32] = unpacked["flags_0"] / 255.0
    gate_input_34[33] = unpacked["flags_1"] / 255.0
    return {
        "u_old": u_old,
        "u_safe": u_safe,
        "u_real_32": u_real_32,
        "gate_input_34": gate_input_34,
    }


# ---------------------------------------------------------------------------
# Canonical JSON & SHA-256 helpers
# ---------------------------------------------------------------------------


def check_finite_json(obj: Any, context: str = "json") -> None:
    """Recursively verify that a JSON-compatible structure contains only finite numbers."""
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            check_finite_json(v, f"{context}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            check_finite_json(v, f"{context}[{idx}]")
    elif isinstance(obj, (float, np.floating)):
        if not math.isfinite(float(obj)):
            raise ValueError(f"Non-finite floating-point value at {context}: {obj!r}")


def _to_json_native(obj: Any) -> Any:
    """Convert NumPy scalars/arrays to native Python JSON-safe types."""
    if isinstance(obj, Mapping):
        return {str(k): _to_json_native(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_to_json_native(v) for v in obj]
    if isinstance(obj, np.ndarray):
        if np.iscomplexobj(obj):
            raise TypeError("Complex NumPy arrays cannot be serialized directly to canonical JSON")
        return _to_json_native(obj.tolist())
    if isinstance(obj, np.bool_):
        return bool(obj)
    if isinstance(obj, np.integer):
        return int(obj)
    if isinstance(obj, np.floating):
        return float(obj)
    return obj


def canonical_json_bytes(obj: Any) -> bytes:
    """Serialize ``obj`` deterministically as compact sorted-key UTF-8 JSON bytes."""
    native = _to_json_native(obj)
    check_finite_json(native)
    text = json.dumps(
        native,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    )
    return text.encode("utf-8")


def file_sha256(path: str | os.PathLike[str]) -> str:
    """Return lowercase hex SHA-256 digest of a file's raw bytes."""
    p = Path(path)
    h = hashlib.sha256()
    with p.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def json_sha256(obj: Any) -> str:
    """Return lowercase hex SHA-256 digest of an object's canonical JSON representation."""
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def canonical_sha256(data: Any) -> str:
    """Compute canonical SHA-256 hex digest for a ``Path``, raw bytes, or JSON object.

    Dispatch rule (unambiguous):
    - ``os.PathLike`` (e.g. ``Path``): hashes the raw file bytes at that path.
    - ``bytes`` / ``bytearray`` / ``memoryview``: hashes the raw bytes directly.
    - Any other JSON-serializable object (including ``dict``, ``list``, ``str``):
      hashes ``canonical_json_bytes(data)``.
    """
    if isinstance(data, os.PathLike):
        return file_sha256(data)
    if isinstance(data, (bytes, bytearray, memoryview)):
        return hashlib.sha256(bytes(data)).hexdigest()
    return json_sha256(data)


# ---------------------------------------------------------------------------
# Emit manifest construction & validation
# ---------------------------------------------------------------------------


def _assert_safe_rel_posix_path(rel_path: Any, context: str) -> str:
    if not isinstance(rel_path, str) or not rel_path.strip():
        raise ValueError(f"{context} must be a non-empty relative POSIX path")
    if "\\" in rel_path or rel_path.startswith("/") or ":" in rel_path:
        raise ValueError(f"{context} must be a relative POSIX path without drive or backslash: {rel_path!r}")
    parts = rel_path.split("/")
    if any(p in ("", ".", "..") for p in parts):
        raise ValueError(f"{context} contains invalid path segment: {rel_path!r}")
    return rel_path


def _check_no_forbidden_keys(obj: Any, context: str = "manifest") -> None:
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            k_str = str(k)
            if k_str.lower() in FORBIDDEN_EMIT_KEYS:
                raise ValueError(f"Forbidden truth/secret key `{k_str}` found at {context}")
            _check_no_forbidden_keys(v, f"{context}.{k_str}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _check_no_forbidden_keys(v, f"{context}[{idx}]")


def build_emit_manifest(
    *,
    track: str,
    run_id: str,
    artifacts: Sequence[Mapping[str, Any]],
    repo_root: str | Path | None = None,
    git_commit: str | None = None,
    created_utc: str | None = None,
    lockfile_sha256: str | None = None,
    stage9a_tree_oid: str = STAGE9A_FROZEN_TREE_OID,
    metadata: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Construct and validate a Stage 10 emit manifest ready for Blind Auditor sign-off."""
    if repo_root is not None:
        root = Path(repo_root).resolve()
        if lockfile_sha256 is None:
            lock_path = root / STAGE10_LOCKFILE_REL
            if lock_path.is_file():
                lockfile_sha256 = file_sha256(lock_path)
        if git_commit is None:
            proc = subprocess.run(
                ["git", "-C", str(root), "rev-parse", "HEAD"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
            if proc.returncode == 0:
                git_commit = proc.stdout.strip()

    if created_utc is None:
        created_utc = _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    manifest: dict[str, Any] = {
        "schema_version": STAGE10_SCHEMA_VERSION,
        "stage": "stage10",
        "track": track,
        "run_id": run_id,
        "created_utc": created_utc,
        "git_commit": git_commit or "UNCOMMITTED",
        "lockfile_sha256": lockfile_sha256 or "",
        "stage9a_tree_oid": stage9a_tree_oid,
        "artifacts": [dict(a) for a in artifacts],
    }
    if metadata is not None:
        manifest["metadata"] = dict(metadata)

    # Compute deterministic emit digest excluding the digest field itself.
    manifest["emit_digest_sha256"] = json_sha256(manifest)
    validate_emit_manifest(
        manifest,
        expected_lockfile_sha256=lockfile_sha256,
        expected_stage9a_tree_oid=stage9a_tree_oid,
    )
    return manifest


def validate_emit_manifest(
    manifest: Mapping[str, Any],
    *,
    base_dir: str | Path | None = None,
    check_hashes: bool = False,
    expected_lockfile_sha256: str | None = None,
    expected_stage9a_tree_oid: str = STAGE9A_FROZEN_TREE_OID,
) -> dict[str, Any]:
    """Validate a Stage 10 emit manifest schema, purity (no truth leakage), and optional file digests."""
    if not isinstance(manifest, Mapping):
        raise ValueError("Emit manifest must be a JSON object / mapping")
    check_finite_json(manifest, "manifest")
    _check_no_forbidden_keys(manifest, "manifest")

    required_str = (
        "schema_version",
        "stage",
        "track",
        "run_id",
        "created_utc",
        "git_commit",
        "lockfile_sha256",
        "stage9a_tree_oid",
    )
    for key in required_str:
        val = manifest.get(key)
        if not isinstance(val, str) or not val.strip():
            raise ValueError(f"Manifest field `{key}` must be a non-empty string")

    if manifest["schema_version"] != STAGE10_SCHEMA_VERSION:
        raise ValueError(
            f"Unsupported schema_version: {manifest['schema_version']!r} "
            f"(expected {STAGE10_SCHEMA_VERSION!r})"
        )
    if manifest["stage"] != "stage10":
        raise ValueError(f"Manifest `stage` must be 'stage10', got {manifest['stage']!r}")
    if manifest["track"] not in ALLOWED_TRACKS:
        raise ValueError(f"Manifest `track` must be one of {sorted(ALLOWED_TRACKS)}, got {manifest['track']!r}")
    if not _HEX64_RE.match(manifest["lockfile_sha256"]):
        raise ValueError(f"Manifest `lockfile_sha256` must be 64 lowercase hex chars: {manifest['lockfile_sha256']!r}")
    if expected_lockfile_sha256 is not None and manifest["lockfile_sha256"] != expected_lockfile_sha256:
        raise ValueError(
            f"Manifest `lockfile_sha256` mismatch: got {manifest['lockfile_sha256']}, "
            f"expected {expected_lockfile_sha256}"
        )
    if not _HEX40_RE.match(manifest["stage9a_tree_oid"]):
        raise ValueError(f"Manifest `stage9a_tree_oid` must be 40 lowercase hex chars: {manifest['stage9a_tree_oid']!r}")
    if manifest["stage9a_tree_oid"] != expected_stage9a_tree_oid:
        raise ValueError(
            f"Manifest `stage9a_tree_oid` mismatch: got {manifest['stage9a_tree_oid']}, "
            f"expected {expected_stage9a_tree_oid}"
        )

    artifacts = manifest.get("artifacts")
    if not isinstance(artifacts, list) or len(artifacts) == 0:
        raise ValueError("Manifest `artifacts` must be a non-empty list")

    seen_paths: set[str] = set()
    root = Path(base_dir).resolve() if base_dir is not None else None
    for idx, entry in enumerate(artifacts):
        ctx = f"artifacts[{idx}]"
        if not isinstance(entry, Mapping):
            raise ValueError(f"{ctx} must be an object")
        rel = _assert_safe_rel_posix_path(entry.get("path"), f"{ctx}.path")
        if rel in seen_paths:
            raise ValueError(f"Duplicate artifact path in manifest: {rel}")
        seen_paths.add(rel)

        sha = entry.get("sha256")
        if not isinstance(sha, str) or not _HEX64_RE.match(sha):
            raise ValueError(f"{ctx}.sha256 must be 64 lowercase hex chars")

        size = entry.get("bytes")
        if not isinstance(size, int) or isinstance(size, bool) or size < 0:
            raise ValueError(f"{ctx}.bytes must be a non-negative integer")

        role = entry.get("role")
        if not isinstance(role, str) or not role.strip():
            raise ValueError(f"{ctx}.role must be a non-empty string")
        if role.lower() in FORBIDDEN_EMIT_ROLES:
            raise ValueError(f"{ctx}.role `{role}` is forbidden in an emit manifest")

        if check_hashes:
            if root is None:
                raise ValueError("base_dir is required when check_hashes=True")
            fpath = (root / rel).resolve()
            try:
                fpath.relative_to(root)
            except ValueError as exc:
                raise ValueError(f"{ctx}.path escapes base_dir: {rel}") from exc
            if not fpath.is_file():
                raise FileNotFoundError(f"Missing emit artifact: {rel}")
            actual_size = fpath.stat().st_size
            if actual_size != size:
                raise ValueError(f"Size mismatch for {rel}: expected {size}, got {actual_size}")
            actual_sha = file_sha256(fpath)
            if actual_sha != sha:
                raise ValueError(f"SHA-256 mismatch for {rel}: expected {sha}, got {actual_sha}")

    if "emit_digest_sha256" in manifest:
        digest = manifest["emit_digest_sha256"]
        if not isinstance(digest, str) or not _HEX64_RE.match(digest):
            raise ValueError("Manifest `emit_digest_sha256` must be 64 lowercase hex chars")
        without_digest = {k: v for k, v in manifest.items() if k != "emit_digest_sha256"}
        computed = json_sha256(without_digest)
        if digest != computed:
            raise ValueError(f"Manifest `emit_digest_sha256` mismatch: got {digest}, computed {computed}")
    else:
        computed = json_sha256(dict(manifest))

    return {
        "ok": True,
        "track": manifest["track"],
        "run_id": manifest["run_id"],
        "artifact_count": len(artifacts),
        "hashes_checked": bool(check_hashes),
        "emit_digest_sha256": computed,
    }


# ---------------------------------------------------------------------------
# Stage 9A immutability guard
# ---------------------------------------------------------------------------


def _git_output(repo_root: Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo_root), *args],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed ({proc.returncode}): {proc.stderr.strip()}")
    return proc.stdout.strip()


def verify_stage9a_frozen(
    repo_root: str | Path,
    *,
    expected_tree_oid: str | None = None,
) -> dict[str, Any]:
    """Assert that ``research/stage9a`` matches the frozen ``9a5e05c`` tree OID and is clean."""
    root = Path(repo_root).resolve()
    if expected_tree_oid is None:
        lock_path = root / STAGE10_LOCKFILE_REL
        if lock_path.is_file():
            lock_data = json.loads(lock_path.read_text(encoding="utf-8"))
            expected_tree_oid = str(lock_data.get("stage9a_frozen_tree_oid", STAGE9A_FROZEN_TREE_OID))
        else:
            expected_tree_oid = STAGE9A_FROZEN_TREE_OID

    head_oid = _git_output(root, "rev-parse", f"HEAD:{STAGE9A_IMMUTABLE_REL}")
    if head_oid != expected_tree_oid:
        raise RuntimeError(
            f"IMMUTABILITY VIOLATION: HEAD:{STAGE9A_IMMUTABLE_REL} = {head_oid} "
            f"!= frozen {expected_tree_oid}"
        )

    base_oid: str | None = None
    has_base = (
        subprocess.run(
            ["git", "-C", str(root), "cat-file", "-e", f"{STAGE9_BASE_COMMIT}^{{commit}}"],
            capture_output=True,
            check=False,
        ).returncode
        == 0
    )
    if has_base:
        base_oid = _git_output(root, "rev-parse", f"{STAGE9_BASE_COMMIT}:{STAGE9A_IMMUTABLE_REL}")
        if base_oid != expected_tree_oid:
            raise RuntimeError(
                f"IMMUTABILITY VIOLATION: {STAGE9_BASE_COMMIT}:{STAGE9A_IMMUTABLE_REL} = {base_oid} "
                f"!= expected {expected_tree_oid}"
            )

    status_out = _git_output(root, "status", "--porcelain", "--", STAGE9A_IMMUTABLE_REL)
    if status_out:
        raise RuntimeError(
            f"IMMUTABILITY VIOLATION: working tree or index modified under {STAGE9A_IMMUTABLE_REL}:\n"
            f"{status_out}"
        )

    return {
        "ok": True,
        "expected_tree_oid": expected_tree_oid,
        "head_tree_oid": head_oid,
        "base_tree_oid": base_oid,
        "working_tree_clean": True,
    }


# ---------------------------------------------------------------------------
# Zero-leak hygiene scanner
# ---------------------------------------------------------------------------


def _unique_object_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON key detected")
    return obj


def _expand_hygiene_paths(
    paths: Sequence[str | Path] | str | Path,
    repo_root: Path | None,
) -> list[Path]:
    raw_items: list[str | Path] = [paths] if isinstance(paths, (str, os.PathLike)) else list(paths)
    files: list[Path] = []
    seen: set[Path] = set()

    for item in raw_items:
        p = Path(item)
        if not p.is_absolute() and repo_root is not None:
            p = repo_root / p
        p_resolved = p.resolve() if not p.is_symlink() else p
        if p.is_symlink():
            if p not in seen:
                seen.add(p)
                files.append(p)
        elif p_resolved.is_dir():
            for child in sorted(p_resolved.rglob("*")):
                if child.is_symlink() or child.is_file():
                    if child not in seen:
                        seen.add(child)
                        files.append(child)
        elif p_resolved.is_file():
            if p_resolved not in seen:
                seen.add(p_resolved)
                files.append(p_resolved)
    return files


def check_hygiene(
    paths: Sequence[str | Path] | str | Path,
    *,
    repo_root: str | Path | None = None,
    extra_forbidden_terms: Sequence[str] = (),
    max_file_bytes: int = 25 * 1024 * 1024,
) -> dict[str, Any]:
    """Scan files or directories for local paths, personal identifiers, credentials, and bad JSON.

    Returns ``{"hygiene_hits": int, "files_scanned": int, "hits": list[dict]}``.
    """
    root = Path(repo_root).resolve() if repo_root is not None else None
    files = _expand_hygiene_paths(paths, root)

    env_users: list[str] = []
    for env_key in ("USERNAME", "USER"):
        val = os.environ.get(env_key, "").strip()
        if val and val not in env_users:
            if val.lower() in _GENERIC_SYSTEM_USERS:
                continue
            if len(val) >= 4 or not val.isascii():
                env_users.append(val)
    forbidden_terms = list(env_users) + [t for t in extra_forbidden_terms if t]

    hits: list[dict[str, Any]] = []
    scanned = 0

    for fpath in files:
        scanned += 1
        rel_display = (
            fpath.relative_to(root).as_posix()
            if (root is not None and not fpath.is_symlink() and root in fpath.parents)
            else fpath.name
        )

        if fpath.is_symlink():
            hits.append({"path": rel_display, "rule": "symlink", "line": 0})
            continue

        if fpath.stat().st_size > max_file_bytes:
            hits.append({"path": rel_display, "rule": "max_file_bytes", "line": 0})
            continue

        if fpath.suffix.lower() in _BINARY_SUFFIXES:
            continue

        raw = fpath.read_bytes()
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            hits.append({"path": rel_display, "rule": "non_utf8", "line": 0})
            continue

        for line_no, line in enumerate(text.splitlines(), start=1):
            norm_line = line.replace("\\", "/")
            for rule_name, pattern in HYGIENE_PATTERNS.items():
                if pattern.search(norm_line) or pattern.search(line):
                    hits.append({"path": rel_display, "rule": rule_name, "line": line_no})

            for term in forbidden_terms:
                if not term.isascii():
                    matched = term in line
                else:
                    matched = bool(re.search(r"(?<!\w)" + re.escape(term) + r"(?!\w)", line, re.I))
                if matched:
                    hits.append({"path": rel_display, "rule": "local_user_identifier", "line": line_no})

        if fpath.suffix.lower() == ".json":
            try:
                parsed = json.loads(text, object_pairs_hook=_unique_object_hook)
                check_finite_json(parsed, rel_display)
            except Exception as exc:
                hits.append({"path": rel_display, "rule": f"invalid_json:{type(exc).__name__}", "line": 0})
        elif fpath.suffix.lower() == ".jsonl":
            for line_no, line in enumerate(text.splitlines(), start=1):
                if not line.strip():
                    continue
                try:
                    parsed = json.loads(line, object_pairs_hook=_unique_object_hook)
                    check_finite_json(parsed, f"{rel_display}:{line_no}")
                except Exception as exc:
                    hits.append(
                        {"path": rel_display, "rule": f"invalid_jsonl:{type(exc).__name__}", "line": line_no}
                    )

    return {
        "hygiene_hits": len(hits),
        "files_scanned": scanned,
        "hits": hits,
    }
