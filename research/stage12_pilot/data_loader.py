"""Stage 12 Pilot Strict Allowlist Data Loader, Packet Codec, Oracle Extractor & Formatter.

Covers Features F1 and F2:
  - F1: Strict allowlist path + SHA-256 + symlink validation for ONLY
        ``train_atomic.jsonl``, ``dev_atomic.jsonl``, and ``gate0_pure_text_128.jsonl``;
        34-byte physical record packet codec helpers (``QUANT_SCALE = 32.0``);
        train-only mode energy & flag statistics (``mu_old, sigma_old, mu_safe, sigma_safe, s_0, s_1``);
        positive allowlist projection ``sanitize_rows_for_neural_worker``.
  - F2: General algebraic probe simplex extractor ``extract_true_queries_from_prompt``
        (NEVER imported by ``neural_worker.py``); Stage 11/12 prompt wrapper
        ``format_physical_prompt``; adaptive ``Decimal``-safe text-numerical
        diagnostic formatter ``format_text_numerical_prompt``.

Zero ``transformers`` imports.
"""
from __future__ import annotations

import json
import math
import os
import re
import sys
from decimal import Decimal
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np

_THIS_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _THIS_DIR.parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from research.stage10.common import contracts  # noqa: E402

# ---------------------------------------------------------------------------
# Frozen Allowlist & Prompt Wrapper Constants
# ---------------------------------------------------------------------------

ALLOWED_INPUT_FILES: dict[str, dict[str, Any]] = {
    "train_atomic.jsonl": {
        "rel_path": "research/stage10/qwen/blind_inputs/train_atomic.jsonl",
        "sha256": "209b4b488aa46a7f0b2e34b5aa42e6fce776433ac2d30d3ca167d270046b4077",
        "expected_rows": 2048,
    },
    "dev_atomic.jsonl": {
        "rel_path": "research/stage10/qwen/blind_inputs/dev_atomic.jsonl",
        "sha256": "e9c454e1eb5c39bc361619d0bd3a5f99199de3a98d57b596d11006354d803e1e",
        "expected_rows": 256,
    },
    "gate0_pure_text_128.jsonl": {
        "rel_path": "research/stage10/qwen/blind_inputs/gate0_pure_text_128.jsonl",
        "sha256": "96122a559f2db96248efdb97baa1f7f7d0f9af6a564f2076579fa604dc7d7fa9",
        "expected_rows": 128,
    },
}

QUANT_SCALE: float = contracts.QUANT_SCALE
QUANT_INT8_MIN: int = contracts.QUANT_INT8_MIN
QUANT_INT8_MAX: int = contracts.QUANT_INT8_MAX
PACKET_BYTES: int = contracts.PACKET_BYTES
ERASED_PACKET_HEX: str = "00" * PACKET_BYTES

dequantize_complex8 = contracts.dequantize_complex8
quantize_complex8 = contracts.quantize_complex8
pack_record_packet = contracts.pack_record_packet
unpack_record_packet = contracts.unpack_record_packet

ALLOWED_WORKER_KEYS: frozenset[str] = frozenset({"example_id", "prompt", "packet_hex"})

PROMPT_WRAPPER_SUFFIX: str = (
    "\nReply ONLY two tokens: S1:value ANS:value "
    "(HI LO A B SAFE OLD; YES NO A B).<|im_end|>\n"
    "<|im_start|>assistant\n<think>\n\n</think>\n"
)


def format_physical_prompt(raw_prompt: str) -> str:
    """Wrap a raw task prompt with the exact Stage 11/12 physical chat template."""
    return f"<|im_start|>user\n{str(raw_prompt).strip()}{PROMPT_WRAPPER_SUFFIX}"


# ---------------------------------------------------------------------------
# Strict Allowlist JSONL Loader (Path + Symlink + SHA-256)
# ---------------------------------------------------------------------------


def _unique_object_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key detected: {k!r}")
        out[k] = v
    return out


def _is_link_or_junction(path: Path) -> bool:
    is_junc = getattr(os.path, "isjunction", None)
    return bool(
        os.path.islink(path)
        or path.is_symlink()
        or (callable(is_junc) and is_junc(path))
    )


def _assert_no_symlink_components(path: Path, stop_at: Path | None = None) -> None:
    """Reject symlinks and NTFS junctions on ``path`` and parent segments down to ``stop_at``."""
    cur = path
    while True:
        if _is_link_or_junction(cur):
            raise PermissionError(f"Symlink or junction rejected in allowlisted loader: {cur}")
        if stop_at is not None and cur == stop_at:
            break
        parent = cur.parent
        if parent == cur:
            break
        if stop_at is not None:
            try:
                cur.relative_to(stop_at)
            except ValueError:
                break
        cur = parent

    if stop_at is not None:
        try:
            rel = path.relative_to(stop_at)
        except ValueError:
            rel = None
        if rel is not None:
            cur_prefix = stop_at
            for part in rel.parts:
                cur_prefix = cur_prefix / part
                if _is_link_or_junction(cur_prefix):
                    raise PermissionError(
                        f"Symlink or junction rejected in allowlisted loader: {cur_prefix}"
                    )


def load_allowed_jsonl(
    path_or_name: str | Path,
    repo_root: Path | None = None,
) -> list[dict[str, Any]]:
    """Load one of the 3 allowlisted JSONL files after path, symlink, and SHA-256 verification.

    Parameters
    ----------
    path_or_name:
        Canonical allowlisted basename (e.g. ``"train_atomic.jsonl"``), repo-relative path,
        or absolute path pointing directly to the allowlisted file under ``repo_root``.
    repo_root:
        Repository root directory. Defaults to the root derived from ``__file__``.
    """
    root_in = _REPO_ROOT if repo_root is None else Path(repo_root)
    if _is_link_or_junction(root_in):
        raise PermissionError(f"Repository root cannot be a symlink or junction: {root_in}")
    root_resolved = root_in.resolve()

    raw_str = str(path_or_name)
    if not raw_str or not raw_str.strip():
        raise ValueError("path_or_name must be a non-empty string or Path")
    if raw_str != raw_str.strip():
        raise ValueError(
            f"Leading/trailing whitespace rejected in allowlisted path_or_name: {raw_str!r}"
        )

    raw_path = Path(raw_str)
    is_bare_name = (
        len(raw_path.parts) == 1
        and "/" not in raw_str
        and "\\" not in raw_str
        and not raw_path.is_absolute()
    )

    if is_bare_name:
        basename = raw_str
        if basename not in ALLOWED_INPUT_FILES:
            raise ValueError(
                f"Filename {basename!r} is not in ALLOWED_INPUT_FILES: "
                f"{sorted(ALLOWED_INPUT_FILES)}"
            )
        entry = ALLOWED_INPUT_FILES[basename]
        cand_abs = root_resolved / entry["rel_path"]
    else:
        basename = raw_path.name
        if basename not in ALLOWED_INPUT_FILES:
            raise ValueError(
                f"Filename {basename!r} is not in ALLOWED_INPUT_FILES: "
                f"{sorted(ALLOWED_INPUT_FILES)}"
            )
        entry = ALLOWED_INPUT_FILES[basename]
        cand_abs = raw_path if raw_path.is_absolute() else (root_resolved / raw_path)

    _assert_no_symlink_components(cand_abs, stop_at=root_resolved)

    expected_raw = root_resolved / entry["rel_path"]
    _assert_no_symlink_components(expected_raw, stop_at=root_resolved)

    expected_resolved = expected_raw.resolve()
    cand_resolved = cand_abs.resolve()

    if cand_resolved != expected_resolved:
        raise PermissionError(
            f"Resolved path {cand_resolved} is outside or differs from allowlisted path "
            f"{expected_resolved}"
        )
    if not cand_resolved.is_file():
        raise FileNotFoundError(f"Allowlisted input file does not exist: {cand_resolved}")

    actual_sha256 = contracts.file_sha256(cand_resolved).lower()
    expected_sha256 = str(entry["sha256"]).lower()
    if actual_sha256 != expected_sha256:
        raise ValueError(
            f"SHA-256 mismatch for {cand_resolved}: "
            f"got {actual_sha256}, expected {expected_sha256}"
        )

    rows: list[dict[str, Any]] = []
    with cand_resolved.open("r", encoding="utf-8") as fh:
        for line_no, raw_line in enumerate(fh, start=1):
            stripped = raw_line.strip()
            if not stripped:
                continue
            obj = json.loads(stripped, object_pairs_hook=_unique_object_hook)
            if not isinstance(obj, dict):
                raise ValueError(
                    f"Line {line_no} in {cand_resolved} must be a JSON object, got {type(obj).__name__}"
                )
            contracts.check_finite_json(obj, context=f"{basename}:{line_no}")
            rows.append(obj)

    return rows


# ---------------------------------------------------------------------------
# Packet Helpers & Train-Only Normalization Statistics
# ---------------------------------------------------------------------------


def erase_record_packet(
    packet: bytes | bytearray | memoryview,
    *,
    keep_public_flags: bool = False,
    keep_flags: bool | None = None,
) -> bytes:
    """Erase physical coordinates in a 34-byte packet (full zero or keeping flags bytes 32..33)."""
    keep = bool(keep_public_flags) if keep_flags is None else bool(keep_flags)
    return contracts.erase_record_packet(packet, keep_public_flags=keep)


def erase_packet_hex(packet_hex: str, *, keep_flags: bool = False) -> str:
    """Hex-level wrapper around ``erase_record_packet``."""
    raw = bytes.fromhex(str(packet_hex))
    return erase_record_packet(raw, keep_public_flags=bool(keep_flags)).hex()


def unpack_packet_hex(packet_hex: str, *, strict: bool = False) -> dict[str, Any]:
    """Unpack a 68-hex-char physical packet string using ``QUANT_SCALE = 32.0``."""
    return contracts.unpack_record_packet(bytes.fromhex(str(packet_hex)), strict=strict)


def compute_train_stats(
    train_rows: Sequence[Mapping[str, Any]],
    train_sha256: str | None = None,
) -> dict[str, Any]:
    """Compute train-only mode energy stats (N x 8, ddof=0) and flag RMS denominators.

    Computes ``m_b = |w_b|^2`` across all 8 modes of every decoded training packet
    for ``b in {"old", "safe"}`` without per-packet centering, plus
    ``s_0, s_1 = max(1.0, sqrt(mean(flags_k^2)))``.
    """
    n = len(train_rows)
    if n == 0:
        raise ValueError("train_rows must be non-empty")

    m_old = np.empty((n, contracts.NUM_COMPLEX_COORDS), dtype=np.float64)
    m_safe = np.empty((n, contracts.NUM_COMPLEX_COORDS), dtype=np.float64)
    f0s = np.empty(n, dtype=np.float64)
    f1s = np.empty(n, dtype=np.float64)

    for i, row in enumerate(train_rows):
        unp = unpack_packet_hex(str(row["packet_hex"]))
        qo = unp["q_old"]
        qs = unp["q_safe"]
        m_old[i] = qo.real * qo.real + qo.imag * qo.imag
        m_safe[i] = qs.real * qs.real + qs.imag * qs.imag
        f0s[i] = float(unp["flags_0"])
        f1s[i] = float(unp["flags_1"])

    mu_old = float(np.mean(m_old))
    sigma_old = float(np.std(m_old, ddof=0))
    mu_safe = float(np.mean(m_safe))
    sigma_safe = float(np.std(m_safe, ddof=0))
    s_0 = max(1.0, float(math.sqrt(float(np.mean(f0s * f0s)))))
    s_1 = max(1.0, float(math.sqrt(float(np.mean(f1s * f1s)))))

    if train_sha256 is not None:
        sha = str(train_sha256).lower()
    else:
        sha = contracts.json_sha256(list(train_rows))

    return {
        "mu_old": mu_old,
        "sigma_old": sigma_old,
        "mu_safe": mu_safe,
        "sigma_safe": sigma_safe,
        "s_0": s_0,
        "s_1": s_1,
        "train_sha256": sha,
        "num_train_rows": n,
    }


def sanitize_rows_for_neural_worker(rows: Sequence[Mapping[str, Any]]) -> list[dict[str, str]]:
    """Positive allowlist projection keeping ONLY ``{'example_id', 'prompt', 'packet_hex'}``."""
    sanitized: list[dict[str, str]] = []
    for idx, row in enumerate(rows):
        missing = [k for k in ("example_id", "prompt", "packet_hex") if k not in row]
        if missing:
            raise KeyError(f"Row {idx} missing required neural-worker keys {missing}")
        sanitized.append(
            {
                "example_id": str(row["example_id"]),
                "prompt": str(row["prompt"]),
                "packet_hex": str(row["packet_hex"]),
            }
        )
    return sanitized


# ---------------------------------------------------------------------------
# General Algebraic Probe Extractor (F2 — NEVER imported by neural_worker.py)
# ---------------------------------------------------------------------------

_WRAPPER_PREFIX = "<|im_start|>user\n"
_WRAPPER_TAIL_RE = re.compile(r"\nReply ONLY two tokens:.*$", re.DOTALL)

_ASSIGN_START_RE = re.compile(
    r"(?<![A-Za-z0-9_])(?P<name>[PABC])\s*(?P<op>:=|=|:|\bis\b|\bto\b)\s*"
    r"(?=[+-]?\s*(?:\(|\d|\.|[ij]\s*\*?\s*(?:\d|\.|e)|e(?:_|\[\s*)?[0-7]))"
)

_BASIS_RE = re.compile(r"e(?:_([0-7])(?![0-9])|\[\s*([0-7])\s*\]|([0-7])(?![0-9]))")
_FRAC_RE = re.compile(r"(\d+(?:\.\d+)?)\s*/\s*(\d+(?:\.\d+)?)")
_PCT_RE = re.compile(r"(\d+(?:\.\d+)?|\.\d+)\s*%")
_NUM_BASE_RE = re.compile(r"(\d+(?:\.\d*)?|\.\d+)")
_SCI_SIGNED_RE = re.compile(r"[eE][+-]\d+")
_SCI_UNSIGNED_BEFORE_BASIS_RE = re.compile(
    r"([eE]\d+)\s*\*?\s*(?:[ij]\s*\*?\s*)?e(?:_|\[\s*)?[0-7](?![0-9])"
)
_SCI_UNSIGNED_RE = re.compile(r"[eE]\d+")
_TRAILING_IMAG_RE = re.compile(r"\s*\*?\s*[ij](?![A-Za-z0-9_])")
_RESIDUAL_SCALAR_RE = re.compile(
    r"(?<![A-Za-z0-9_])"
    r"(?P<frac>\d+(?:\.\d+)?\s*/\s*\d+(?:\.\d+)?|"
    r"(?:\d+(?:\.\d+)?|\.\d+)\s*%|"
    r"(?:\d+\.\d+|\d+|\.\d+)(?:[eE][+-]?\d+)?)"
    r"(?![A-Za-z0-9_])"
)
_INT_ONLY_RE = re.compile(r"\d+")


def strip_physical_wrapper(prompt: str) -> str:
    """Remove Stage 11/12 chat wrapper if present, returning raw prompt text."""
    text = str(prompt)
    if text.startswith(_WRAPPER_PREFIX):
        text = text[len(_WRAPPER_PREFIX) :]
    text = _WRAPPER_TAIL_RE.sub("", text)
    return text.strip()


def _skip_ws(s: str, pos: int) -> int:
    n = len(s)
    while pos < n and s[pos].isspace():
        pos += 1
    return pos


def _parse_real_scalar(s: str, pos: int, *, allow_unsigned_sci: bool = False) -> tuple[float, int] | None:
    """Parse a positive real scalar (fraction, percentage, sci-notation, float, or int)."""
    pos = _skip_ws(s, pos)
    if pos >= len(s):
        return None

    m_frac = _FRAC_RE.match(s, pos)
    if m_frac:
        num = float(m_frac.group(1))
        den = float(m_frac.group(2))
        if den == 0.0:
            raise ValueError(f"Zero denominator in fraction at {s[pos:pos+24]!r}")
        return num / den, m_frac.end()

    m_pct = _PCT_RE.match(s, pos)
    if m_pct:
        return float(m_pct.group(1)) / 100.0, m_pct.end()

    m_num = _NUM_BASE_RE.match(s, pos)
    if not m_num:
        return None

    end = m_num.end()
    m_sci_signed = _SCI_SIGNED_RE.match(s, end)
    if m_sci_signed:
        end = m_sci_signed.end()
        return float(s[m_num.start() : end]), end

    if allow_unsigned_sci:
        m_sci_uns_any = _SCI_UNSIGNED_RE.match(s, end)
        if m_sci_uns_any:
            end = m_sci_uns_any.end()
            return float(s[m_num.start() : end]), end
    else:
        m_sci_uns = _SCI_UNSIGNED_BEFORE_BASIS_RE.match(s, end)
        if m_sci_uns:
            end = end + len(m_sci_uns.group(1))
            return float(s[m_num.start() : end]), end

    return float(m_num.group(1)), end


def _parse_complex_paren(inner: str) -> complex:
    """Parse a complex number expression inside parentheses like '0.6 + 0.8i' or '-3/5j + 4/5'."""
    pos = 0
    n = len(inner)
    total = 0.0 + 0.0j
    first = True
    while True:
        pos = _skip_ws(inner, pos)
        if pos >= n:
            break
        sign = 1.0
        if inner[pos] in "+-":
            sign = -1.0 if inner[pos] == "-" else 1.0
            pos = _skip_ws(inner, pos + 1)
        elif not first:
            raise ValueError(f"Expected +/- between parenthesized complex terms in {inner!r}")
        first = False

        # Parse scalar and/or imaginary unit i/j
        is_imag = False
        mag = 1.0
        if pos < n and inner[pos] in "ij":
            is_imag = True
            pos = _skip_ws(inner, pos + 1)
            if pos < n and inner[pos] == "*":
                pos = _skip_ws(inner, pos + 1)
            sc = _parse_real_scalar(inner, pos, allow_unsigned_sci=True)
            if sc is not None:
                mag, pos = sc
        else:
            sc = _parse_real_scalar(inner, pos, allow_unsigned_sci=True)
            if sc is None:
                raise ValueError(f"Malformed term inside parenthesized complex coeff: {inner!r}")
            mag, pos = sc
            pos2 = _skip_ws(inner, pos)
            if pos2 < n and inner[pos2] == "*":
                pos2 = _skip_ws(inner, pos2 + 1)
            if pos2 < n and inner[pos2] in "ij" and (pos2 + 1 == n or not inner[pos2 + 1].isalnum()):
                is_imag = True
                pos = pos2 + 1

        total += sign * (1j * mag if is_imag else mag)
    if first:
        raise ValueError(f"Empty parenthesized complex coefficient: {inner!r}")
    return total


def _parse_basis(s: str, pos: int) -> tuple[int, int] | None:
    pos = _skip_ws(s, pos)
    m = _BASIS_RE.match(s, pos)
    if not m:
        return None
    idx_str = m.group(1) or m.group(2) or m.group(3)
    return int(idx_str), m.end()


def _parse_single_term(s: str, pos: int, *, require_sign: bool) -> tuple[int, complex, int] | None:
    pos0 = _skip_ws(s, pos)
    if pos0 >= len(s):
        return None

    sign = 1.0
    if s[pos0] in "+-":
        sign = -1.0 if s[pos0] == "-" else 1.0
        pos1 = _skip_ws(s, pos0 + 1)
    else:
        if require_sign:
            return None
        pos1 = pos0

    if pos1 >= len(s):
        return None

    # Branch A: Parenthesized complex coefficient: (re +/- im*i)*e_k
    if s[pos1] == "(":
        close_idx = s.find(")", pos1 + 1)
        if close_idx == -1:
            return None
        coeff = sign * _parse_complex_paren(s[pos1 + 1 : close_idx])
        pos2 = _skip_ws(s, close_idx + 1)
        if pos2 < len(s) and s[pos2] == "*":
            pos2 = _skip_ws(s, pos2 + 1)
        bas = _parse_basis(s, pos2)
        if bas is None:
            return None
        idx, pos_end = bas
        m_tr_ij = _TRAILING_IMAG_RE.match(s, pos_end)
        if m_tr_ij:
            coeff = coeff * 1j
            pos_end = m_tr_ij.end()
        return idx, coeff, pos_end

    # Branch B: Monomial
    coeff_val: complex | None = None
    cur = pos1

    # B1: Leading i/j (e.g. ie2, i*e2, i*0.5*e2, j*3/4*e_1)
    if s[cur] in "ij":
        after_ij = _skip_ws(s, cur + 1)
        if after_ij < len(s) and s[after_ij] == "*":
            after_ij = _skip_ws(s, after_ij + 1)
        sc = _parse_real_scalar(s, after_ij)
        if sc is not None:
            mag, after_sc = sc
            pos_b = _skip_ws(s, after_sc)
            if pos_b < len(s) and s[pos_b] == "*":
                pos_b = _skip_ws(s, pos_b + 1)
            bas = _parse_basis(s, pos_b)
            if bas is not None:
                idx, pos_end = bas
                return idx, sign * 1j * mag, pos_end
        bas = _parse_basis(s, after_ij)
        if bas is not None:
            idx, pos_end = bas
            return idx, sign * 1j, pos_end
        return None

    # B2: Leading scalar (e.g. 0.82e2, 0.68ie6, 0.5*e3*i, 1.5e-2*e4, 3/4*e_1, 60%*e[2])
    sc = _parse_real_scalar(s, cur)
    if sc is not None:
        mag, after_sc = sc
        pos_b = _skip_ws(s, after_sc)
        if pos_b < len(s) and s[pos_b] == "*":
            pos_b = _skip_ws(s, pos_b + 1)
        is_imag = False
        if pos_b < len(s) and s[pos_b] in "ij":
            after_ij = _skip_ws(s, pos_b + 1)
            if after_ij < len(s) and s[after_ij] == "*":
                after_ij = _skip_ws(s, after_ij + 1)
            bas_after_ij = _parse_basis(s, after_ij)
            if bas_after_ij is not None:
                is_imag = True
                pos_b = after_ij
            else:
                return None
        bas = _parse_basis(s, pos_b)
        if bas is None:
            return None
        idx, pos_end = bas
        if not is_imag:
            m_tr_ij = _TRAILING_IMAG_RE.match(s, pos_end)
            if m_tr_ij:
                is_imag = True
                pos_end = m_tr_ij.end()
        coeff_val = sign * (1j * mag if is_imag else mag)
        return idx, coeff_val, pos_end

    # B3: Unit basis vector alone (e.g. e2, e_2, e[2], or e2*i)
    bas = _parse_basis(s, cur)
    if bas is not None:
        idx, pos_end = bas
        is_imag = False
        m_tr_ij = _TRAILING_IMAG_RE.match(s, pos_end)
        if m_tr_ij:
            is_imag = True
            pos_end = m_tr_ij.end()
        coeff_val = sign * (1j if is_imag else 1.0)
        return idx, coeff_val, pos_end

    return None


def extract_named_waveforms_and_residual(prompt: str) -> tuple[dict[str, np.ndarray], str]:
    """Extract named complex waveforms ``P, A, B, C`` in ``C^8`` and return stripped residual."""
    clean_prompt = strip_physical_wrapper(prompt)
    waves: dict[str, np.ndarray] = {}
    spans: list[tuple[int, int, str]] = []

    search_pos = 0
    while search_pos < len(clean_prompt):
        m = _ASSIGN_START_RE.search(clean_prompt, search_pos)
        if not m:
            break
        name = m.group("name")
        op = m.group("op")
        if name in waves and op == ":":
            search_pos = m.end()
            continue
        vec = np.zeros(contracts.NUM_COMPLEX_COORDS, dtype=np.complex128)
        cursor = m.end()
        matched_terms = 0
        while True:
            term = _parse_single_term(clean_prompt, cursor, require_sign=(matched_terms > 0))
            if term is None:
                break
            idx, coeff, next_cursor = term
            vec[idx] += coeff
            cursor = next_cursor
            matched_terms += 1

        if matched_terms == 0:
            search_pos = m.end()
            continue

        waves[name] = vec
        spans.append((m.start(), cursor, name))
        search_pos = cursor

    pieces: list[str] = []
    pos = 0
    for s0, s1, name in spans:
        pieces.append(clean_prompt[pos:s0])
        pieces.append(f" {name} ")
        pos = s1
    pieces.append(clean_prompt[pos:])
    residual = "".join(pieces)
    return waves, residual


def _wave_to_simplex(vec: np.ndarray) -> np.ndarray:
    powers = (vec.real * vec.real + vec.imag * vec.imag).astype(np.float64)
    total = float(np.sum(powers))
    if not math.isfinite(total) or total <= 0.0:
        raise ValueError(f"Waveform vector has non-positive or non-finite norm^2: {total!r}")
    return powers / total


def extract_true_queries_from_prompt(
    prompt: str,
    primitive: str | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Parse normalized simplex probe weights ``(p1_star, p2_star)`` strictly from prompt text.

    Returns ``(p_P, p_P)`` for ``P1``/``P3`` and ``(p_A, p_B)`` for ``P2``, each shape ``(8,)`` in ``Delta^7``.
    """
    waves, _ = extract_named_waveforms_and_residual(prompt)

    if primitive is None:
        if "A" in waves and "B" in waves and "P" not in waves:
            eff_prim = "P2"
        elif "P" in waves or ("A" in waves and len(waves) == 1):
            eff_prim = "P1"
        else:
            raise ValueError(f"Unable to infer primitive from extracted waveforms {sorted(waves)}")
    else:
        eff_prim = str(primitive).upper()

    if eff_prim in ("P1", "P3"):
        key = "P" if "P" in waves else ("A" if "A" in waves and len(waves) == 1 else "")
        if not key:
            raise ValueError(f"Expected probe P for {eff_prim}, found waveforms {sorted(waves)}")
        p = _wave_to_simplex(waves[key])
        return p.copy(), p.copy()

    if eff_prim == "P2":
        if "A" not in waves or "B" not in waves:
            raise ValueError(f"Expected probes A and B for P2, found waveforms {sorted(waves)}")
        return _wave_to_simplex(waves["A"]), _wave_to_simplex(waves["B"])

    raise ValueError(f"Unsupported primitive {primitive!r}")


# ---------------------------------------------------------------------------
# Adaptive Equal-Precision Text-Numerical Diagnostic Formatter (F2)
# ---------------------------------------------------------------------------


def _parse_scalar_token(tok: str) -> tuple[float, Decimal]:
    s = tok.strip()
    if "/" in s:
        a, b = [x.strip() for x in s.split("/", 1)]
        val = float(a) / float(b)
        dec = Decimal(a) / Decimal(b)
        return val, dec
    if s.endswith("%"):
        num_s = s[:-1].strip()
        return float(num_s) / 100.0, Decimal(num_s) / Decimal("100")
    return float(s), Decimal(s)


def _detect_window_choice(text_lower: str) -> str:
    has_safe = bool(re.search(r"\bsafe\b", text_lower))
    has_old = bool(re.search(r"\bold\b", text_lower))
    if has_safe and not has_old:
        return "safe"
    if has_old and not has_safe:
        return "old"
    if has_safe and has_old:
        pos_safe = re.search(r"\bsafe\b", text_lower).start()  # type: ignore[union-attr]
        pos_old = re.search(r"\bold\b", text_lower).start()  # type: ignore[union-attr]
        return "safe" if pos_safe < pos_old else "old"
    return "old"


def format_text_numerical_prompt(
    row: Mapping[str, Any],
    precision: int = 4,
    *,
    max_precision: int = 14,
) -> tuple[str, dict[str, Any]]:
    """Format zero-training text-numerical diagnostic prompt with Decimal-exact rounding safety.

    Exposes BOTH ``old`` and ``safe`` equal-precision decimal amplitudes (``P1/P3``) or
    powers (``P2``), plus public ``update_accepted`` / ``fallback_used`` flags for ``P3``,
    while preserving exact threshold, window, and direction wording. Escalates decimal
    precision from ``precision`` up to ``max_precision`` so rounding never flips the
    ground-truth decision or creates artificial ties.
    """
    if int(precision) < 1 or int(precision) > int(max_precision):
        raise ValueError(f"precision={precision} must be in [1, {max_precision}]")

    raw_body = strip_physical_wrapper(str(row["prompt"]))
    unpacked = unpack_packet_hex(str(row["packet_hex"]))
    qo = unpacked["q_old"]
    qs = unpacked["q_safe"]
    m_old = (qo.real * qo.real + qo.imag * qo.imag).astype(np.float64)
    m_safe = (qs.real * qs.real + qs.imag * qs.imag).astype(np.float64)
    trusted = bool(unpacked["flags"]["update_accepted"])
    fallback_used = bool(unpacked["flags"]["fallback_used"])

    waves, residual = extract_named_waveforms_and_residual(raw_body)
    res_low = residual.lower()
    scalar_tokens = [m.group("frac") for m in _RESIDUAL_SCALAR_RE.finditer(residual)]
    non_int_scalar_tokens = [t for t in scalar_tokens if not _INT_ONLY_RE.fullmatch(t)]

    prim_raw = row.get("primitive")
    if prim_raw is not None:
        prim = str(prim_raw).upper()
    elif "A" in waves and "B" in waves and "P" not in waves and len(non_int_scalar_tokens) == 0:
        prim = "P2"
    else:
        is_trust = bool(
            re.search(r"\b(?:trust|trusted|fallback|accepted|safety\s+gat|gate|update_accepted)\b", res_low)
            or (bool(re.search(r"\bsafe\b", res_low)) and bool(re.search(r"\bold\b", res_low)))
        )
        prim = "P3" if is_trust else "P1"

    p1_star, p2_star = extract_true_queries_from_prompt(raw_body, primitive=prim)

    if prim in ("P1", "P3"):
        if not scalar_tokens:
            raise ValueError(f"No threshold scalar found in {prim} residual: {residual!r}")
        thresh_tok = non_int_scalar_tokens[-1] if non_int_scalar_tokens else scalar_tokens[-1]
        thresh_val, thresh_dec = _parse_scalar_token(thresh_tok)
        amp_old = math.sqrt(max(0.0, float(np.dot(m_old, p1_star))))
        amp_safe = math.sqrt(max(0.0, float(np.dot(m_safe, p1_star))))
        active_win = ("safe" if trusted else "old") if prim == "P3" else _detect_window_choice(res_low)
        amp_active = amp_safe if active_win == "safe" else amp_old
        margin = abs(amp_active - thresh_val)

        used_p = int(precision)
        rounding_safe = False
        s_old = f"{amp_old:.{used_p}f}"
        s_safe = f"{amp_safe:.{used_p}f}"

        for p in range(int(precision), int(max_precision) + 1):
            cand_old = f"{amp_old:.{p}f}"
            cand_safe = f"{amp_safe:.{p}f}"
            d_old = Decimal(cand_old)
            d_safe = Decimal(cand_safe)
            safe_old = ((d_old >= thresh_dec) == (amp_old >= thresh_val)) and (
                (d_old <= thresh_dec) == (amp_old <= thresh_val)
            )
            safe_safe = ((d_safe >= thresh_dec) == (amp_safe >= thresh_val)) and (
                (d_safe <= thresh_dec) == (amp_safe <= thresh_val)
            )
            used_p = p
            s_old = cand_old
            s_safe = cand_safe
            if safe_old and safe_safe:
                rounding_safe = True
                break

        if prim == "P1":
            suffix = (
                "\nMeasured normalized response amplitudes (equal-precision decimal):\n"
                f"- old window normalized amplitude = {s_old}\n"
                f"- safe window normalized amplitude = {s_safe}"
            )
        else:
            suffix = (
                "\nPublic trust status and measured normalized response amplitudes "
                "(equal-precision decimal):\n"
                f"- update_accepted = {str(trusted).lower()}, fallback_used = {str(fallback_used).lower()}\n"
                f"- old window normalized amplitude = {s_old}\n"
                f"- safe window normalized amplitude = {s_safe}"
            )
        body = f"{raw_body}{suffix}"
        meta: dict[str, Any] = {
            "primitive": prim,
            "requested_precision": int(precision),
            "used_precision": int(used_p),
            "rounding_safe": bool(rounding_safe),
            "margin": float(margin),
            "active_window": active_win,
            "threshold": float(thresh_val),
            "exact_values": {
                "amp_old": float(amp_old),
                "amp_safe": float(amp_safe),
                "update_accepted": trusted,
                "fallback_used": fallback_used,
            },
            "formatted_values": {
                "amp_old": s_old,
                "amp_safe": s_safe,
            },
        }
        return format_physical_prompt(body), meta

    if prim == "P2":
        e_a_old = float(np.dot(m_old, p1_star))
        e_b_old = float(np.dot(m_old, p2_star))
        e_a_safe = float(np.dot(m_safe, p1_star))
        e_b_safe = float(np.dot(m_safe, p2_star))
        active_win = _detect_window_choice(res_low)
        margin = abs(e_a_safe - e_b_safe) if active_win == "safe" else abs(e_a_old - e_b_old)

        used_p = int(precision)
        rounding_safe = False
        sa_o = f"{e_a_old:.{used_p}f}"
        sb_o = f"{e_b_old:.{used_p}f}"
        sa_s = f"{e_a_safe:.{used_p}f}"
        sb_s = f"{e_b_safe:.{used_p}f}"

        for p in range(int(precision), int(max_precision) + 1):
            c_ao = f"{e_a_old:.{p}f}"
            c_bo = f"{e_b_old:.{p}f}"
            c_as = f"{e_a_safe:.{p}f}"
            c_bs = f"{e_b_safe:.{p}f}"
            da_o, db_o = Decimal(c_ao), Decimal(c_bo)
            da_s, db_s = Decimal(c_as), Decimal(c_bs)
            ok_o = (
                ((da_o > db_o) == (e_a_old > e_b_old))
                and ((da_o < db_o) == (e_a_old < e_b_old))
                and ((da_o == db_o) == (e_a_old == e_b_old))
            )
            ok_s = (
                ((da_s > db_s) == (e_a_safe > e_b_safe))
                and ((da_s < db_s) == (e_a_safe < e_b_safe))
                and ((da_s == db_s) == (e_a_safe == e_b_safe))
            )
            used_p = p
            sa_o, sb_o, sa_s, sb_s = c_ao, c_bo, c_as, c_bs
            if ok_o and ok_s:
                rounding_safe = True
                break

        suffix = (
            "\nMeasured normalized output powers (equal-precision decimal):\n"
            f"- old window: A power = {sa_o}, B power = {sb_o}\n"
            f"- safe window: A power = {sa_s}, B power = {sb_s}"
        )
        body = f"{raw_body}{suffix}"
        meta = {
            "primitive": "P2",
            "requested_precision": int(precision),
            "used_precision": int(used_p),
            "rounding_safe": bool(rounding_safe),
            "margin": float(margin),
            "active_window": active_win,
            "exact_values": {
                "E_A_old": e_a_old,
                "E_B_old": e_b_old,
                "E_A_safe": e_a_safe,
                "E_B_safe": e_b_safe,
            },
            "formatted_values": {
                "E_A_old": sa_o,
                "E_B_old": sb_o,
                "E_A_safe": sa_s,
                "E_B_safe": sb_s,
            },
        }
        return format_physical_prompt(body), meta

    raise ValueError(f"Unsupported primitive {prim!r}")


__all__ = [
    "ALLOWED_INPUT_FILES",
    "ALLOWED_WORKER_KEYS",
    "ERASED_PACKET_HEX",
    "PACKET_BYTES",
    "PROMPT_WRAPPER_SUFFIX",
    "QUANT_INT8_MAX",
    "QUANT_INT8_MIN",
    "QUANT_SCALE",
    "compute_train_stats",
    "dequantize_complex8",
    "erase_packet_hex",
    "erase_record_packet",
    "extract_named_waveforms_and_residual",
    "extract_true_queries_from_prompt",
    "format_physical_prompt",
    "format_text_numerical_prompt",
    "load_allowed_jsonl",
    "pack_record_packet",
    "quantize_complex8",
    "sanitize_rows_for_neural_worker",
    "strip_physical_wrapper",
    "unpack_packet_hex",
    "unpack_record_packet",
]
