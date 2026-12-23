"""Signed-Decimal Codec Matrix, SNR OOD Audit, SUFFIX-CANON-v1 & PromptBlind Render Hook.

Implements the complete Stage 22 Wave-0 codec engineering contract without modifying any
frozen historical package:
1. Lossless bijective round-trip codecs with decoupled pre-render `canonical_table_sha256`
   vs `rendered_table_sha256` / `rendered_prompt_sha256`:
     (a) `base352`                                     (352 tok, canonical baseline wrapper)
     (b) `dense_signed_no_delim_155`                   (155 tok, bare & \\n-wrapped safe)
     (c) `arrow_colon_209`                             (209 tok, `S{a}:S{b}=`, \\n-wrap asserted, zero `>S`/`>`)
     (d) `leadspace_canon_219`                         (219 tok, dormant Path B fallback, `' S{a} S{b} ='`, bare+\\n safe)
     (e) `arrow_signed_aligned_209`                    (209 tok, `S{a}>S{b}=`, diagnostic clash control only)
     (f) `bang_signed_decimal_191`                     (191 tok, replaces broken `piped_signed_decimal_186`)
     (g) `space_alpha_bijective_63_archived_negctrl`   (63 tok, `OOD_CLIFF_DISQUALIFIED_FOR_1BT`)
2. Fail-closed target gating enforcing `allow_for_1bt`, `allow_for_blind64`, `allow_for_blind128_v2`,
   `DIAGNOSTIC_CLASH_CONTROL_ONLY`, and `OOD_CLIFF_DISQUALIFIED_FOR_1BT` across `1B-T`, `blind64`,
   and `blind128_v2` unless explicitly authorized via `allow_disqualified_negctrl=True`.
3. `audit_codec_merges(...)` with both real local-cache `Qwen/Qwen3.5-4B` tokenizer loader
   (`local_files_only=True`, zero network) and deterministic `MockQwen35CodecTokenizer`.
4. `audit_snr_shift_token_coverage(...)` across synthetic `0 / 5 / 10 / 20 dB` physical
   frontend coordinate distributions (unseen-token rate + `' A'..' E'` collision rate).
5. Versioned `EMFF-S22A-SUFFIX-CANON-v1` (`" {alias} = S{i}"`, eliminating `16/16` BPE
   alias mismatches across `Bindings:`/`Task:`/`JUMP`) strictly isolated from V1
   (`EMFF_STAGE22_HOST_1A_V1` immutable).
6. Shared `PromptBlindCodecRenderHook` cleanly compatible with `frontend_1bt.py`,
   eliminating the monkeypatch blocker in frozen `stage22_host_1a_compact`.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
from typing import Any, Callable, Literal, Mapping, Sequence

import numpy as np

from research.stage20_rcg_rnd.data_s20 import (
    PAIR_INDICES,
    PUBLIC_ALIAS_FAMILIES,
    QuantizedOperatorState,
    S20_SIGNAL_CLOSE,
    S20_USER_PREFIX,
    SEALED_ALIAS_FAMILIES,
    _hash_state_rows,
    format_s20_user_suffix,
    render_s20_struct_table,
)
from research.stage22_host_1a import S22A_HOST_REPO, S22A_HOST_REV
from research.stage22_host_1a.compact_bpe_audit import (
    FIELD_VALUE_COUNTS,
    build_piped_signed_decimal_186_codec,
    build_space_alpha_bijective_63_codec,
)
from research.stage22_host_1a.data_s22a import FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS
from research.stage22_host_1a_compact import S22C_CERTIFIED_SPACE_ALPHA_255_SHA256
from research.stage22_host_1a_compact.compact_codec_s22c import CERTIFIED_SPACE_ALPHA_255

from . import (
    S22V2_BASELINE_TABLE_TOKENS,
    S22V2_CLASH_CTRL_CODEC,
    S22V2_DEFAULT_SNR_GRID_DB,
    S22V2_DISQUALIFICATION_TAG_ALPHA63,
    S22V2_DORMANT_PATH_B_CODEC,
    S22V2_EXPECTED_TOKENS,
    S22V2_NEGCTRL_CODEC,
    S22V2_OPTION_LETTERS,
    S22V2_SUFFIX_CANON_SPEC_ID,
    S22V2_SUFFIX_V1_SPEC_ID,
    S22V2_SUFFIX_V1_TICKET_ALIAS,
    S22V2_SUPPORTED_CODECS,
    S22V2_VALID_STATUS_HEADERS,
)

# Canonical row type aliases matching QuantizedOperatorState
SlotRow = tuple[int, int, int, int]
PairRow = tuple[int, int, int, int, int]
DecodedState = tuple[tuple[SlotRow, ...], tuple[PairRow, ...]]

# Exact Base352 header strings emitted by `render_s20_struct_table`
_BASE352_SLOT_HEADER = "SLOTS (slot | valid | start_blk | p0_x100 | p1_x100):"
_BASE352_PAIR_HEADER = (
    "PAIRS G(i,j)=conj(Si)*Sj (pair | valid | re_h0 | im_h0 | re_h1 | im_h1; "
    "scale=127, G(j,i)=conj(G(i,j))):"
)
_BASE352_SLOT_RE = re.compile(r"^  S([0-3]) \| ([01]) \| (-01|[0-9]{2}) \| ([0-9]{4}) \| ([0-9]{4})$")
_BASE352_PAIR_RE = re.compile(
    r"^  \(S([0-3]),S([0-3])\) \| ([01]) \| ([+-][0-9]{3}) \| ([+-][0-9]{3}) \| "
    r"([+-][0-9]{3}) \| ([+-][0-9]{3})$"
)
_SIGNED_COORD_RE = re.compile(r"^[+-][0-9]{3}$")
_ARROW_SLOT_RE = re.compile(r"^S([0-3])=([01]) ([0-9]{2}) ([0-9]{4}) ([0-9]{4})$")
_ARROW_PAIR_RE_TEMPLATE = r"^S([0-3]){sep}S([0-3])=([01]) ([+-][0-9]{{3}}) ([+-][0-9]{{3}}) ([+-][0-9]{{3}}) ([+-][0-9]{{3}})$"
_ARROW_COLON_PAIR_RE = re.compile(_ARROW_PAIR_RE_TEMPLATE.format(sep=":"))
_ARROW_GT_PAIR_RE = re.compile(_ARROW_PAIR_RE_TEMPLATE.format(sep=">"))
_LEADSPACE_SLOT_RE = re.compile(r"^ S([0-3]) = ([01]) ([0-9]{2}) ([0-9]{4}) ([0-9]{4})$")
_LEADSPACE_PAIR_RE = re.compile(
    r"^ S([0-3]) S([0-3]) = ([01]) ([+-][0-9]{3}) ([+-][0-9]{3}) ([+-][0-9]{3}) ([+-][0-9]{3})$"
)
_EXPR_ARROW_RE = re.compile(r"([A-Za-z0-9_]+)\s*>\s*([A-Za-z0-9_]+)")
_UNSPACED_EXPR_ARROW_RE = re.compile(r"[A-Za-z0-9_]>|>[A-Za-z0-9_]")

# Targets where per-target codec gates MUST be enforced fail-closed
_RESTRICTED_TARGET_PATTERNS: tuple[str, ...] = (
    "1b-t",
    "1bt",
    "blind64",
    "blind_64",
    "blind128",
    "blind_128",
)

# Canonical codec & suffix alias tables unifying runtime and governance/ticket namespaces
CANONICAL_CODEC_ALIASES: dict[str, str] = {
    "base352": "base352",
    "base_352": "base352",
    "legacy_352": "base352",
    "table_352": "base352",
    "dense_signed_no_delim_155": "dense_signed_no_delim_155",
    "arrow_colon_209": "arrow_colon_209",
    "leadspace_canon_219": "leadspace_canon_219",
    "arrow_signed_aligned_209": "arrow_signed_aligned_209",
    "bang_signed_decimal_191": "bang_signed_decimal_191",
    "space_alpha_bijective_63_archived_negctrl": S22V2_NEGCTRL_CODEC,
    "space_alpha_bijective_63": S22V2_NEGCTRL_CODEC,
    "alpha63": S22V2_NEGCTRL_CODEC,
    "compact63": S22V2_NEGCTRL_CODEC,
}
RUNTIME_TO_TICKET_CODEC_NAMES: dict[str, str] = {
    "base352": "table_352",
    "dense_signed_no_delim_155": "dense_signed_no_delim_155",
    "arrow_colon_209": "arrow_colon_209",
    "leadspace_canon_219": "leadspace_canon_219",
    "arrow_signed_aligned_209": "arrow_signed_aligned_209",
    "bang_signed_decimal_191": "bang_signed_decimal_191",
    S22V2_NEGCTRL_CODEC: "space_alpha_bijective_63",
}
CANONICAL_SUFFIX_ALIASES: dict[str, str] = {
    S22V2_SUFFIX_V1_SPEC_ID: S22V2_SUFFIX_V1_SPEC_ID,
    S22V2_SUFFIX_V1_TICKET_ALIAS: S22V2_SUFFIX_V1_SPEC_ID,
    "SUFFIX-V1": S22V2_SUFFIX_V1_SPEC_ID,
    "suffix_v1": S22V2_SUFFIX_V1_SPEC_ID,
    S22V2_SUFFIX_CANON_SPEC_ID: S22V2_SUFFIX_CANON_SPEC_ID,
    "CANON-v1": S22V2_SUFFIX_CANON_SPEC_ID,
    "canon_v1": S22V2_SUFFIX_CANON_SPEC_ID,
    "SUFFIX-CANON-v1": S22V2_SUFFIX_CANON_SPEC_ID,
}

# Certified empirical token IDs on `Qwen/Qwen3.5-4B @ 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a`
QWEN35_KNOWN_MERGED_IDS: dict[str, int] = {
    "|-": 49143,
    ">S": 25013,
    ":S": 72799,
    " S": 326,
    " =": 283,
    " +": 478,
    " -": 471,
    "++": 992,
    "+-": 20815,
    "--": 312,
    "!!": 2834,
    "||": 8224,
}


def resolve_canonical_codec_name(
    codec_name: str,
    *,
    domain: Literal["runtime", "ticket"] = "runtime",
) -> str:
    """Resolve codec aliases (`base352`/`table_352`/`legacy_352`/`base_352`) deterministically."""
    raw = str(codec_name).strip()
    runtime_name = CANONICAL_CODEC_ALIASES.get(raw)
    if runtime_name is None:
        runtime_name = CANONICAL_CODEC_ALIASES.get(raw.lower())
    if runtime_name is None:
        raise ValueError(
            f"Unknown codec {codec_name!r}; expected one of {S22V2_SUPPORTED_CODECS} "
            f"or canonical aliases {sorted(CANONICAL_CODEC_ALIASES)}"
        )
    if domain == "runtime":
        return runtime_name
    if domain == "ticket":
        return RUNTIME_TO_TICKET_CODEC_NAMES[runtime_name]
    raise ValueError(f"Unsupported alias domain={domain!r}; expected 'runtime' or 'ticket'")


def resolve_canonical_suffix_id(
    suffix_id: str,
    *,
    domain: Literal["runtime", "ticket"] = "runtime",
) -> str:
    """Resolve suffix spec aliases between runtime (`EMFF_STAGE22_HOST_1A_V1`) and ticket (`EMFF-S22A-SUFFIX-V1`)."""
    raw = str(suffix_id).strip()
    runtime_id = CANONICAL_SUFFIX_ALIASES.get(raw)
    if runtime_id is None:
        raise ValueError(
            f"Unsupported suffix_spec_id={suffix_id!r}; expected {S22V2_SUFFIX_V1_SPEC_ID!r}, "
            f"{S22V2_SUFFIX_V1_TICKET_ALIAS!r}, or {S22V2_SUFFIX_CANON_SPEC_ID!r}"
        )
    if domain == "runtime":
        return runtime_id
    if domain == "ticket":
        return S22V2_SUFFIX_V1_TICKET_ALIAS if runtime_id == S22V2_SUFFIX_V1_SPEC_ID else runtime_id
    raise ValueError(f"Unsupported alias domain={domain!r}; expected 'runtime' or 'ticket'")


def default_suffix_for_codec(
    codec_name: str,
    *,
    domain: Literal["runtime", "ticket"] = "runtime",
) -> str:
    """Return canonical default suffix for a codec (`SUFFIX-V1` for `base352`, `CANON-v1` for V2 compact codecs)."""
    runtime_codec = resolve_canonical_codec_name(codec_name, domain="runtime")
    if runtime_codec == "base352":
        return resolve_canonical_suffix_id(S22V2_SUFFIX_V1_SPEC_ID, domain=domain)
    return resolve_canonical_suffix_id(S22V2_SUFFIX_CANON_SPEC_ID, domain=domain)


# ---------------------------------------------------------------------------
# Strict Scalar Formatting & Range Validation Helpers
# ---------------------------------------------------------------------------

def _sha256_utf8(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def _alphabet_token_ids_sha256(alphabet: Sequence[tuple[int, str]]) -> str:
    return hashlib.sha256(",".join(str(int(tid)) for tid, _ in alphabet).encode("ascii")).hexdigest()


def _validate_state_fields(state: QuantizedOperatorState) -> tuple[tuple[SlotRow, ...], tuple[PairRow, ...]]:
    if len(state.slot_rows) != 4:
        raise ValueError(f"Expected 4 slot_rows, got {len(state.slot_rows)}")
    if len(state.pair_rows) != 6:
        raise ValueError(f"Expected 6 pair_rows, got {len(state.pair_rows)}")
    slots: list[SlotRow] = []
    for idx, row in enumerate(state.slot_rows):
        if len(row) != 4:
            raise ValueError(f"slot_rows[{idx}] expected 4 fields, got {len(row)}")
        v, sb, p0, p1 = int(row[0]), int(row[1]), int(row[2]), int(row[3])
        if v not in (0, 1):
            raise ValueError(f"slot_rows[{idx}].valid must be 0 or 1, got {v}")
        if not (-1 <= sb <= 63):
            raise ValueError(f"slot_rows[{idx}].start_blk out of [-1, 63]: {sb}")
        if not (0 <= p0 <= 9999) or not (0 <= p1 <= 9999):
            raise ValueError(f"slot_rows[{idx}] power out of [0, 9999]: p0={p0}, p1={p1}")
        slots.append((v, sb, p0, p1))
    pairs: list[PairRow] = []
    for idx, row in enumerate(state.pair_rows):
        if len(row) != 5:
            raise ValueError(f"pair_rows[{idx}] expected 5 fields, got {len(row)}")
        v, r0, m0, r1, m1 = int(row[0]), int(row[1]), int(row[2]), int(row[3]), int(row[4])
        if v not in (0, 1):
            raise ValueError(f"pair_rows[{idx}].valid must be 0 or 1, got {v}")
        for cname, cval in (("re_h0", r0), ("im_h0", m0), ("re_h1", r1), ("im_h1", m1)):
            if not (-127 <= cval <= 127):
                raise ValueError(f"pair_rows[{idx}].{cname} out of [-127, 127]: {cval}")
        pairs.append((v, r0, m0, r1, m1))
    return tuple(slots), tuple(pairs)


def _fmt_coord_s4(val: int) -> str:
    """Canonical explicit-sign 4-char decimal (`+000` for zero, `-127..+127`)."""
    iv = int(val)
    if not (-127 <= iv <= 127):
        raise ValueError(f"Coordinate out of [-127, 127]: {iv}")
    if iv == 0:
        return "+000"
    return f"{iv:+04d}"


def _parse_coord_s4(token: str) -> int:
    if not _SIGNED_COORD_RE.match(token):
        raise ValueError(f"Malformed signed 4-char coordinate: {token!r}")
    if token == "-000":
        raise ValueError("Non-canonical negative zero '-000' rejected")
    val = int(token)
    if not (-127 <= val <= 127):
        raise ValueError(f"Decoded coordinate out of [-127, 127]: {val}")
    return val


def _parse_uint_digits(token: str, width: int, lo: int, hi: int, name: str) -> int:
    if len(token) != width or not (token.isascii() and token.isdigit()):
        raise ValueError(f"Malformed {name} field (expected {width} ASCII digits): {token!r}")
    val = int(token)
    if not (lo <= val <= hi):
        raise ValueError(f"Decoded {name} out of [{lo}, {hi}]: {val}")
    return val


def _fmt_sb_offset(sb: int) -> str:
    iv = int(sb)
    if not (-1 <= iv <= 63):
        raise ValueError(f"start_blk out of [-1, 63]: {iv}")
    return f"{iv + 1:02d}"


def _parse_sb_offset(token: str) -> int:
    return _parse_uint_digits(token, 2, 0, 64, "sb_offset") - 1


def make_operator_state(
    slot_rows: Sequence[SlotRow],
    pair_rows: Sequence[PairRow],
    *,
    mode: str = "full",
    detection_status: str = "OK",
) -> QuantizedOperatorState:
    """Construct a validated `QuantizedOperatorState` with canonical `state_sha256`."""
    s_t = tuple((int(a), int(b), int(c), int(d)) for a, b, c, d in slot_rows)
    p_t = tuple((int(a), int(b), int(c), int(d), int(e)) for a, b, c, d, e in pair_rows)
    st = QuantizedOperatorState(
        mode=mode,  # type: ignore[arg-type]
        detection_status=detection_status,  # type: ignore[arg-type]
        num_detected=sum(1 for row in s_t if row[0] == 1),
        slot_rows=s_t,
        pair_rows=p_t,
        state_sha256=_hash_state_rows(s_t, p_t),
    )
    _validate_state_fields(st)
    return st


# ---------------------------------------------------------------------------
# Pre-Render Canonical Hashing (Decoupled from Codec Rendering)
# ---------------------------------------------------------------------------

def compute_canonical_table_sha256(state: QuantizedOperatorState) -> str:
    """SHA-256 of the canonical `base352` table representation, invariant across all codecs."""
    _validate_state_fields(state)
    canonical_text = render_s20_struct_table(state)
    return _sha256_utf8(canonical_text)


def compute_rendered_sha256(text: str) -> str:
    return _sha256_utf8(text)


@dataclass(frozen=True)
class RenderedSignalTable:
    """Decoupled codec rendering record carrying pre-render and post-render digests separately."""

    codec_name: str
    table_text: str
    canonical_table_sha256: str
    state_sha256: str
    rendered_table_sha256: str
    rendered_prompt_sha256: str | None
    expected_signal_tokens: int
    newline_wrapped: bool
    status_header: str | None = None
    disqualification_tag: str | None = None
    diagnostic_role: str = ""

    def verify_hashes(self) -> bool:
        return _sha256_utf8(self.table_text) == self.rendered_table_sha256


# ---------------------------------------------------------------------------
# Codec Specification & Implementations (a)-(f)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SignedCodecSpec:
    """Immutable codec specification compatible with `CompactCodecSpec` plus V2 safety metadata."""

    name: str
    description: str
    expected_signal_tokens: int
    baseline_signal_tokens: int
    signal_compression_ratio: float
    field_token_width: dict[str, int]
    encode_state: Callable[[QuantizedOperatorState], str]
    decode_state: Callable[[str], DecodedState]
    encode_fields_exhaustive: Callable[[], dict[str, list[str]]]
    diagnostic_role: str
    alphabet_kind: str
    requires_newline_wrap: bool = False
    allow_for_1bt: bool = True
    allow_for_blind64: bool = False
    allow_for_blind128_v2: bool = False
    disqualification_tag: str | None = None
    uses_gt_char: bool = False
    uses_pipe_char: bool = False
    replaces_codec: str | None = None
    conv1d_pure_signed_4tok: bool = False
    pair_row_stride_dp: int | None = None
    alphabet_sha256: str | None = None
    pairwise_alphabet_merge_failures: int = 0
    notes: str = ""


def _build_exhaustive_signed_fields(*, include_space_prefix: bool = False) -> dict[str, list[str]]:
    sign_prefix = " " if include_space_prefix else ""
    return {
        "v_slot": [f"{v:1d}" for v in (0, 1)],
        "sb": [_fmt_sb_offset(sb) for sb in range(-1, 64)],
        "p0": [f"{p:04d}" for p in range(10000)],
        "p1": [f"{p:04d}" for p in range(10000)],
        "v_pair": [f"{v:1d}" for v in (0, 1)],
        "re_h0": [f"{sign_prefix}{_fmt_coord_s4(c)}" for c in range(-127, 128)],
        "im_h0": [f"{sign_prefix}{_fmt_coord_s4(c)}" for c in range(-127, 128)],
        "re_h1": [f"{sign_prefix}{_fmt_coord_s4(c)}" for c in range(-127, 128)],
        "im_h1": [f"{sign_prefix}{_fmt_coord_s4(c)}" for c in range(-127, 128)],
    }


def _build_base352_codec() -> SignedCodecSpec:
    """(a) Canonical Stage 20/22A `352`-token baseline wrapper."""

    def _enc(state: QuantizedOperatorState) -> str:
        _validate_state_fields(state)
        return render_s20_struct_table(state)

    def _dec(text: str) -> DecodedState:
        lines = text.split("\n")
        if len(lines) != 12:
            raise ValueError(f"base352 expected 12 lines, got {len(lines)}")
        if lines[0] != _BASE352_SLOT_HEADER:
            raise ValueError(f"base352 bad slot header: {lines[0]!r}")
        if lines[5] != _BASE352_PAIR_HEADER:
            raise ValueError(f"base352 bad pair header: {lines[5]!r}")
        slots: list[SlotRow] = []
        for idx, line in enumerate(lines[1:5]):
            m = _BASE352_SLOT_RE.match(line)
            if not m or int(m.group(1)) != idx:
                raise ValueError(f"base352 malformed slot row {idx}: {line!r}")
            v = int(m.group(2))
            sb_raw = m.group(3)
            sb = -1 if sb_raw == "-01" else _parse_uint_digits(sb_raw, 2, 0, 63, "sb")
            p0 = _parse_uint_digits(m.group(4), 4, 0, 9999, "p0")
            p1 = _parse_uint_digits(m.group(5), 4, 0, 9999, "p1")
            slots.append((v, sb, p0, p1))
        pairs: list[PairRow] = []
        for idx, (line, (ei, ej)) in enumerate(zip(lines[6:12], PAIR_INDICES)):
            m = _BASE352_PAIR_RE.match(line)
            if not m or (int(m.group(1)), int(m.group(2))) != (ei, ej):
                raise ValueError(f"base352 malformed pair row {idx}: {line!r}")
            v = int(m.group(3))
            r0 = _parse_coord_s4(m.group(4))
            m0 = _parse_coord_s4(m.group(5))
            r1 = _parse_coord_s4(m.group(6))
            m1 = _parse_coord_s4(m.group(7))
            pairs.append((v, r0, m0, r1, m1))
        return tuple(slots), tuple(pairs)

    def _exhaustive_fields() -> dict[str, list[str]]:
        return {
            "v_slot": [f"{v:1d}" for v in (0, 1)],
            "sb": ["-01"] + [f"{sb:02d}" for sb in range(64)],
            "p0": [f"{p:04d}" for p in range(10000)],
            "p1": [f"{p:04d}" for p in range(10000)],
            "v_pair": [f"{v:1d}" for v in (0, 1)],
            "re_h0": [_fmt_coord_s4(c) for c in range(-127, 128)],
            "im_h0": [_fmt_coord_s4(c) for c in range(-127, 128)],
            "re_h1": [_fmt_coord_s4(c) for c in range(-127, 128)],
            "im_h1": [_fmt_coord_s4(c) for c in range(-127, 128)],
        }

    return SignedCodecSpec(
        name="base352",
        description="Canonical Stage 20/22A 12-line symbolic B-Struct baseline wrapper (352 tokens)",
        expected_signal_tokens=352,
        baseline_signal_tokens=S22V2_BASELINE_TABLE_TOKENS,
        signal_compression_ratio=1.0,
        field_token_width={
            "v_slot": 1, "sb": 2, "p0": 4, "p1": 4,
            "v_pair": 1, "re_h0": 4, "im_h0": 4, "re_h1": 4, "im_h1": 4,
        },
        encode_state=_enc,
        decode_state=_dec,
        encode_fields_exhaustive=_exhaustive_fields,
        diagnostic_role="canonical_baseline",
        alphabet_kind="signed_decimal",
        requires_newline_wrap=False,
        allow_for_1bt=True,
        allow_for_blind64=True,
        allow_for_blind128_v2=False,
        uses_gt_char=False,
        uses_pipe_char=True,
        conv1d_pure_signed_4tok=False,
        notes="Uses spaced ' | ' delimiters so '|' never collides with '-'; wraps render_s20_struct_table verbatim.",
    )


def _build_dense_signed_no_delim_155_codec() -> SignedCodecSpec:
    """(b) Minimum lossless explicit-sign decimal codec: 155 tokens (`legal_bad=0`, bare+\\n safe)."""

    def _enc(state: QuantizedOperatorState) -> str:
        slots, pairs = _validate_state_fields(state)
        lines: list[str] = []
        for v, sb, p0, p1 in slots:
            lines.append(f"{v:1d}{_fmt_sb_offset(sb)}{p0:04d}{p1:04d}")
        for v, r0, m0, r1, m1 in pairs:
            lines.append(
                f"{v:1d}{_fmt_coord_s4(r0)}{_fmt_coord_s4(m0)}{_fmt_coord_s4(r1)}{_fmt_coord_s4(m1)}"
            )
        return "\n".join(lines)

    def _dec(text: str) -> DecodedState:
        lines = text.split("\n")
        if len(lines) != 10:
            raise ValueError(f"dense_signed_no_delim_155 expected 10 lines, got {len(lines)}")
        slots: list[SlotRow] = []
        for idx, ln in enumerate(lines[:4]):
            if len(ln) != 11:
                raise ValueError(f"dense_signed_no_delim_155 slot row {idx} expected 11 chars, got {len(ln)}: {ln!r}")
            v = _parse_uint_digits(ln[0:1], 1, 0, 1, "v_slot")
            sb = _parse_sb_offset(ln[1:3])
            p0 = _parse_uint_digits(ln[3:7], 4, 0, 9999, "p0")
            p1 = _parse_uint_digits(ln[7:11], 4, 0, 9999, "p1")
            slots.append((v, sb, p0, p1))
        pairs: list[PairRow] = []
        for idx, ln in enumerate(lines[4:]):
            if len(ln) != 17:
                raise ValueError(f"dense_signed_no_delim_155 pair row {idx} expected 17 chars, got {len(ln)}: {ln!r}")
            v = _parse_uint_digits(ln[0:1], 1, 0, 1, "v_pair")
            r0 = _parse_coord_s4(ln[1:5])
            m0 = _parse_coord_s4(ln[5:9])
            r1 = _parse_coord_s4(ln[9:13])
            m1 = _parse_coord_s4(ln[13:17])
            pairs.append((v, r0, m0, r1, m1))
        return tuple(slots), tuple(pairs)

    return SignedCodecSpec(
        name="dense_signed_no_delim_155",
        description="10-row delimiter-free explicit-sign decimal layout (155 tokens, conv1d(4)-pure, bare+\\n safe)",
        expected_signal_tokens=155,
        baseline_signal_tokens=S22V2_BASELINE_TABLE_TOKENS,
        signal_compression_ratio=round(float(S22V2_BASELINE_TABLE_TOKENS) / 155.0, 6),
        field_token_width={
            "v_slot": 1, "sb": 2, "p0": 4, "p1": 4,
            "v_pair": 1, "re_h0": 4, "im_h0": 4, "re_h1": 4, "im_h1": 4,
        },
        encode_state=_enc,
        decode_state=_dec,
        encode_fields_exhaustive=lambda: _build_exhaustive_signed_fields(include_space_prefix=False),
        diagnostic_role="primary_candidate",
        alphabet_kind="signed_decimal",
        requires_newline_wrap=False,
        allow_for_1bt=True,
        allow_for_blind64=False,
        allow_for_blind128_v2=True,
        uses_gt_char=False,
        uses_pipe_char=False,
        conv1d_pure_signed_4tok=True,
        pair_row_stride_dp=18,
        notes="12-token fixed numeric alphabet {'0'..'9','+','-'} + '\\n'; legal_bad=0, zero '|-' or '>S' merges.",
    )


def _build_arrow_keyed_209_codec(
    *,
    name: str,
    pair_sep: str,
    diagnostic_role: str,
    uses_gt_char: bool,
    allow_for_1bt: bool,
    allow_for_blind64: bool,
    allow_for_blind128_v2: bool,
    notes: str,
) -> SignedCodecSpec:
    pair_re = _ARROW_COLON_PAIR_RE if pair_sep == ":" else _ARROW_GT_PAIR_RE

    def _enc(state: QuantizedOperatorState) -> str:
        slots, pairs = _validate_state_fields(state)
        lines: list[str] = []
        for s_idx, (v, sb, p0, p1) in enumerate(slots):
            lines.append(f"S{s_idx}={v:1d} {_fmt_sb_offset(sb)} {p0:04d} {p1:04d}")
        for (a, b), (v, r0, m0, r1, m1) in zip(PAIR_INDICES, pairs):
            lines.append(
                f"S{a}{pair_sep}S{b}={v:1d} "
                f"{_fmt_coord_s4(r0)} {_fmt_coord_s4(m0)} {_fmt_coord_s4(r1)} {_fmt_coord_s4(m1)}"
            )
        return "\n".join(lines)

    def _dec(text: str) -> DecodedState:
        lines = text.split("\n")
        if len(lines) != 10:
            raise ValueError(f"{name} expected 10 lines, got {len(lines)}")
        slots: list[SlotRow] = []
        for idx, ln in enumerate(lines[:4]):
            m = _ARROW_SLOT_RE.match(ln)
            if not m or int(m.group(1)) != idx:
                raise ValueError(f"{name} malformed slot row {idx}: {ln!r}")
            v = int(m.group(2))
            sb = _parse_sb_offset(m.group(3))
            p0 = _parse_uint_digits(m.group(4), 4, 0, 9999, "p0")
            p1 = _parse_uint_digits(m.group(5), 4, 0, 9999, "p1")
            slots.append((v, sb, p0, p1))
        pairs: list[PairRow] = []
        for idx, (ln, (ei, ej)) in enumerate(zip(lines[4:], PAIR_INDICES)):
            m = pair_re.match(ln)
            if not m or (int(m.group(1)), int(m.group(2))) != (ei, ej):
                raise ValueError(f"{name} malformed pair row {idx}: {ln!r}")
            v = int(m.group(3))
            r0 = _parse_coord_s4(m.group(4))
            m0 = _parse_coord_s4(m.group(5))
            r1 = _parse_coord_s4(m.group(6))
            m1 = _parse_coord_s4(m.group(7))
            pairs.append((v, r0, m0, r1, m1))
        return tuple(slots), tuple(pairs)

    return SignedCodecSpec(
        name=name,
        description=(
            f"10-row keyed explicit-sign decimal layout `S{{a}}{pair_sep}S{{b}}=` "
            "(209 tokens, dp=23 stride, \\n-wrap required)"
        ),
        expected_signal_tokens=209,
        baseline_signal_tokens=S22V2_BASELINE_TABLE_TOKENS,
        signal_compression_ratio=round(float(S22V2_BASELINE_TABLE_TOKENS) / 209.0, 6),
        field_token_width={
            "v_slot": 1, "sb": 2, "p0": 4, "p1": 4,
            "v_pair": 1, "re_h0": 4, "im_h0": 4, "re_h1": 4, "im_h1": 4,
        },
        encode_state=_enc,
        decode_state=_dec,
        encode_fields_exhaustive=lambda: _build_exhaustive_signed_fields(include_space_prefix=True),
        diagnostic_role=diagnostic_role,
        alphabet_kind="signed_decimal",
        requires_newline_wrap=True,
        allow_for_1bt=allow_for_1bt,
        allow_for_blind64=allow_for_blind64,
        allow_for_blind128_v2=allow_for_blind128_v2,
        uses_gt_char=uses_gt_char,
        uses_pipe_char=False,
        conv1d_pure_signed_4tok=True,
        pair_row_stride_dp=23,
        notes=notes,
    )


def _build_leadspace_canon_219_codec() -> SignedCodecSpec:
    """(d) Dormant Path B fallback `leadspace_canon_219`: 219 tok, 16/16 `(326, ' S')` match to CANON-v1."""

    def _enc(state: QuantizedOperatorState) -> str:
        slots, pairs = _validate_state_fields(state)
        lines: list[str] = []
        for s_idx, (v, sb, p0, p1) in enumerate(slots):
            lines.append(f" S{s_idx} = {v:1d} {_fmt_sb_offset(sb)} {p0:04d} {p1:04d}")
        for (a, b), (v, r0, m0, r1, m1) in zip(PAIR_INDICES, pairs):
            lines.append(
                f" S{a} S{b} = {v:1d} "
                f"{_fmt_coord_s4(r0)} {_fmt_coord_s4(m0)} {_fmt_coord_s4(r1)} {_fmt_coord_s4(m1)}"
            )
        return "\n".join(lines)

    def _dec(text: str) -> DecodedState:
        lines = text.split("\n")
        if len(lines) != 10:
            raise ValueError(f"{S22V2_DORMANT_PATH_B_CODEC} expected 10 lines, got {len(lines)}")
        slots: list[SlotRow] = []
        for idx, ln in enumerate(lines[:4]):
            m = _LEADSPACE_SLOT_RE.match(ln)
            if not m or int(m.group(1)) != idx:
                raise ValueError(f"{S22V2_DORMANT_PATH_B_CODEC} malformed slot row {idx}: {ln!r}")
            v = int(m.group(2))
            sb = _parse_sb_offset(m.group(3))
            p0 = _parse_uint_digits(m.group(4), 4, 0, 9999, "p0")
            p1 = _parse_uint_digits(m.group(5), 4, 0, 9999, "p1")
            slots.append((v, sb, p0, p1))
        pairs: list[PairRow] = []
        for idx, (ln, (ei, ej)) in enumerate(zip(lines[4:], PAIR_INDICES)):
            m = _LEADSPACE_PAIR_RE.match(ln)
            if not m or (int(m.group(1)), int(m.group(2))) != (ei, ej):
                raise ValueError(f"{S22V2_DORMANT_PATH_B_CODEC} malformed pair row {idx}: {ln!r}")
            v = int(m.group(3))
            r0 = _parse_coord_s4(m.group(4))
            m0 = _parse_coord_s4(m.group(5))
            r1 = _parse_coord_s4(m.group(6))
            m1 = _parse_coord_s4(m.group(7))
            pairs.append((v, r0, m0, r1, m1))
        return tuple(slots), tuple(pairs)

    return SignedCodecSpec(
        name=S22V2_DORMANT_PATH_B_CODEC,
        description=(
            "Dormant Path B fallback 10-row leading-space keyed explicit-sign decimal layout "
            "` S{a} S{b} =` (219 tokens, s_len=18, p_len=23, dp=24, 16/16 (326,' S') match to CANON-v1, bare+\\n safe)"
        ),
        expected_signal_tokens=219,
        baseline_signal_tokens=S22V2_BASELINE_TABLE_TOKENS,
        signal_compression_ratio=round(float(S22V2_BASELINE_TABLE_TOKENS) / 219.0, 6),
        field_token_width={
            "v_slot": 1, "sb": 2, "p0": 4, "p1": 4,
            "v_pair": 1, "re_h0": 4, "im_h0": 4, "re_h1": 4, "im_h1": 4,
        },
        encode_state=_enc,
        decode_state=_dec,
        encode_fields_exhaustive=lambda: _build_exhaustive_signed_fields(include_space_prefix=True),
        diagnostic_role="dormant_v2_1_fallback_candidate",
        alphabet_kind="signed_decimal",
        requires_newline_wrap=False,
        allow_for_1bt=True,
        allow_for_blind64=False,
        allow_for_blind128_v2=True,
        uses_gt_char=False,
        uses_pipe_char=False,
        conv1d_pure_signed_4tok=True,
        pair_row_stride_dp=24,
        notes=(
            "Dormant Path B fallback if dense_signed_no_delim_155 and arrow_colon_209 both fail Q4 at 10 dB. "
            "Uses leading space on every row (' S' id=326, ' =' id=283) for 16/16 BPE identity with "
            "EMFF-S22A-SUFFIX-CANON-v1, zero '>S' (25013) merges, zero ':S' (72799) merges, and zero bare splice."
        ),
    )


def _build_bang_signed_decimal_191_codec() -> SignedCodecSpec:
    """(e) `!`-delimited explicit-sign decimal codec (191 tok), replacing broken `piped_signed_decimal_186`."""

    def _enc(state: QuantizedOperatorState) -> str:
        slots, pairs = _validate_state_fields(state)
        lines: list[str] = []
        for v, sb, p0, p1 in slots:
            lines.append(f"{v:1d}!{_fmt_sb_offset(sb)}!{p0:04d}!{p1:04d}")
        for v, r0, m0, r1, m1 in pairs:
            lines.append(
                f"{v:1d}!{_fmt_coord_s4(r0)}!{_fmt_coord_s4(m0)}!{_fmt_coord_s4(r1)}!{_fmt_coord_s4(m1)}"
            )
        return "\n".join(lines)

    def _dec(text: str) -> DecodedState:
        lines = text.split("\n")
        if len(lines) != 10:
            raise ValueError(f"bang_signed_decimal_191 expected 10 lines, got {len(lines)}")
        slots: list[SlotRow] = []
        for idx, ln in enumerate(lines[:4]):
            parts = ln.split("!")
            if len(parts) != 4:
                raise ValueError(f"bang_signed_decimal_191 slot row {idx} expected 4 fields: {ln!r}")
            v = _parse_uint_digits(parts[0], 1, 0, 1, "v_slot")
            sb = _parse_sb_offset(parts[1])
            p0 = _parse_uint_digits(parts[2], 4, 0, 9999, "p0")
            p1 = _parse_uint_digits(parts[3], 4, 0, 9999, "p1")
            slots.append((v, sb, p0, p1))
        pairs: list[PairRow] = []
        for idx, ln in enumerate(lines[4:]):
            parts = ln.split("!")
            if len(parts) != 5:
                raise ValueError(f"bang_signed_decimal_191 pair row {idx} expected 5 fields: {ln!r}")
            v = _parse_uint_digits(parts[0], 1, 0, 1, "v_pair")
            r0 = _parse_coord_s4(parts[1])
            m0 = _parse_coord_s4(parts[2])
            r1 = _parse_coord_s4(parts[3])
            m1 = _parse_coord_s4(parts[4])
            pairs.append((v, r0, m0, r1, m1))
        return tuple(slots), tuple(pairs)

    return SignedCodecSpec(
        name="bang_signed_decimal_191",
        description="10-row '!' delimited explicit-sign decimal codec (191 tokens; replaces broken piped186)",
        expected_signal_tokens=191,
        baseline_signal_tokens=S22V2_BASELINE_TABLE_TOKENS,
        signal_compression_ratio=round(float(S22V2_BASELINE_TABLE_TOKENS) / 191.0, 6),
        field_token_width={
            "v_slot": 1, "sb": 2, "p0": 4, "p1": 4,
            "v_pair": 1, "re_h0": 4, "im_h0": 4, "re_h1": 4, "im_h1": 4,
        },
        encode_state=_enc,
        decode_state=_dec,
        encode_fields_exhaustive=lambda: _build_exhaustive_signed_fields(include_space_prefix=False),
        diagnostic_role="replacement_for_piped186",
        alphabet_kind="signed_decimal",
        requires_newline_wrap=False,
        allow_for_1bt=True,
        allow_for_blind64=False,
        allow_for_blind128_v2=False,
        uses_gt_char=False,
        uses_pipe_char=False,
        replaces_codec="piped_signed_decimal_186",
        conv1d_pure_signed_4tok=True,
        pair_row_stride_dp=22,
        notes="Fixes piped_signed_decimal_186's 24-token '|'+'-'->'|-' (id 49143) merge leak; legal_bad=0, bare+\\n safe.",
    )


def _build_alpha63_archived_negctrl_codec() -> SignedCodecSpec:
    """(f) Archived `space_alpha_bijective_63` wrapper tagged `OOD_CLIFF_DISQUALIFIED_FOR_1BT`."""
    if _alphabet_token_ids_sha256(CERTIFIED_SPACE_ALPHA_255) != S22C_CERTIFIED_SPACE_ALPHA_255_SHA256:
        raise RuntimeError("CERTIFIED_SPACE_ALPHA_255 failed SHA-256 self-check")
    base = build_space_alpha_bijective_63_codec(CERTIFIED_SPACE_ALPHA_255, pairwise_merge_failures=0)

    def _enc(state: QuantizedOperatorState) -> str:
        _validate_state_fields(state)
        return base.encode_state(state)

    def _dec(text: str) -> DecodedState:
        slots, pairs = base.decode_state(text)
        return tuple(slots), tuple(pairs)

    return SignedCodecSpec(
        name=S22V2_NEGCTRL_CODEC,
        description=(
            "Archived 63-token space-alpha cipher codec wrapped strictly as a disqualified "
            "negative control (OOD_CLIFF_DISQUALIFIED_FOR_1BT)"
        ),
        expected_signal_tokens=63,
        baseline_signal_tokens=S22V2_BASELINE_TABLE_TOKENS,
        signal_compression_ratio=round(float(S22V2_BASELINE_TABLE_TOKENS) / 63.0, 6),
        field_token_width=dict(base.field_token_width),
        encode_state=_enc,
        decode_state=_dec,
        encode_fields_exhaustive=base.encode_fields_exhaustive,
        diagnostic_role="archived_negctrl_disqualified",
        alphabet_kind="space_alpha_cipher",
        requires_newline_wrap=False,
        allow_for_1bt=False,
        allow_for_blind64=False,
        allow_for_blind128_v2=False,
        disqualification_tag=S22V2_DISQUALIFICATION_TAG_ALPHA63,
        uses_gt_char=False,
        uses_pipe_char=False,
        conv1d_pure_signed_4tok=False,
        alphabet_sha256=S22C_CERTIFIED_SPACE_ALPHA_255_SHA256,
        pairwise_alphabet_merge_failures=0,
        notes=(
            "DISQUALIFIED FOR 1B-T & blind64: 100% unseen major-axis cipher tokens across "
            "0/5/20 dB SNR shifts and ' A'..' E' option-letter collisions near 5 dB."
        ),
    )


def build_codec_registry() -> dict[str, SignedCodecSpec]:
    """Build the complete immutable registry of Stage 22 V2 codecs (a)-(g)."""
    specs = (
        _build_base352_codec(),
        _build_dense_signed_no_delim_155_codec(),
        _build_arrow_keyed_209_codec(
            name="arrow_colon_209",
            pair_sep=":",
            diagnostic_role="primary_candidate",
            uses_gt_char=False,
            allow_for_1bt=True,
            allow_for_blind64=False,
            allow_for_blind128_v2=True,
            notes=(
                "Requires '\\n' wrapper before S0 to prevent '<iq_signal>S0' -> '>S' merge. "
                "Zero '>S' (id 25013) merges and zero '>' query collisions. Note empirical "
                "Qwen3.5 vocab fact: ':'+'S' tokenizes as constant pair separator ':S' (id 72799), "
                "yielding exact 209 tokens (slot=17, pair=22, stride dp=23) with 0 colon-digit merges."
            ),
        ),
        _build_leadspace_canon_219_codec(),
        _build_arrow_keyed_209_codec(
            name=S22V2_CLASH_CTRL_CODEC,
            pair_sep=">",
            diagnostic_role="DIAGNOSTIC_CLASH_CONTROL_ONLY",
            uses_gt_char=True,
            allow_for_1bt=False,
            allow_for_blind64=False,
            allow_for_blind128_v2=False,
            notes=(
                "DIAGNOSTIC_CLASH_CONTROL_ONLY: uses 'S{a}>S{b}=' which emits '>S' (id 25013) "
                "and shares '>' with query 'alias1>alias2'. Blocked on 1B-T/blind64/blind128_v2."
            ),
        ),
        _build_bang_signed_decimal_191_codec(),
        _build_alpha63_archived_negctrl_codec(),
    )
    registry = {spec.name: spec for spec in specs}
    assert tuple(registry.keys()) == S22V2_SUPPORTED_CODECS
    for name, exp in S22V2_EXPECTED_TOKENS.items():
        assert registry[name].expected_signal_tokens == exp
    return registry


CODEC_REGISTRY: dict[str, SignedCodecSpec] = build_codec_registry()


def get_broken_piped_signed_decimal_186_control() -> Any:
    """Read-only accessor to legacy broken `piped_signed_decimal_186` for regression tests ONLY."""
    return build_piped_signed_decimal_186_codec()


def _normalize_target_name(target: str | None) -> str:
    return "" if target is None else str(target).strip().lower()


def is_restricted_target(target: str | None) -> bool:
    t = _normalize_target_name(target)
    if not t:
        return False
    return any(pat in t for pat in _RESTRICTED_TARGET_PATTERNS)


def validate_codec_for_target(
    codec_name: str,
    *,
    target: str | None = None,
    allow_disqualified_negctrl: bool = False,
) -> SignedCodecSpec:
    """Fail-closed codec lookup enforcing target gates (`1B-T`, `blind64`, `blind128_v2`)."""
    canonical_name = resolve_canonical_codec_name(codec_name, domain="runtime")
    spec = CODEC_REGISTRY[canonical_name]
    if is_restricted_target(target) and not allow_disqualified_negctrl:
        t = _normalize_target_name(target)
        if spec.disqualification_tag is not None:
            raise ValueError(
                f"Codec {spec.name!r} is tagged {spec.disqualification_tag} and is blocked "
                f"for target={target!r}. Pass allow_disqualified_negctrl=True only for explicit "
                "negative-control diagnostics."
            )
        if spec.diagnostic_role == "DIAGNOSTIC_CLASH_CONTROL_ONLY":
            raise ValueError(
                f"Codec {spec.name!r} has diagnostic_role=DIAGNOSTIC_CLASH_CONTROL_ONLY and is "
                f"blocked for target={target!r}. Pass allow_disqualified_negctrl=True only for "
                "explicit clash-control diagnostics."
            )
        if ("blind64" in t or "blind_64" in t) and not spec.allow_for_blind64:
            raise ValueError(
                f"Codec {spec.name!r} has allow_for_blind64=False and is blocked for target={target!r} "
                "(stage22_blind64 is locked strictly to base352/table_352)."
            )
        if ("blind128" in t or "blind_128" in t) and not spec.allow_for_blind128_v2:
            raise ValueError(
                f"Codec {spec.name!r} has allow_for_blind128_v2=False and is blocked for target={target!r}."
            )
        if ("1b-t" in t or "1bt" in t) and not spec.allow_for_1bt:
            raise ValueError(
                f"Codec {spec.name!r} has allow_for_1bt=False and is blocked for target={target!r}."
            )
    return spec


def get_signed_codec(
    codec_name: str,
    *,
    target: str | None = None,
    allow_disqualified_negctrl: bool = False,
) -> SignedCodecSpec:
    return validate_codec_for_target(
        codec_name, target=target, allow_disqualified_negctrl=allow_disqualified_negctrl
    )


def assert_roundtrip(spec: SignedCodecSpec, state: QuantizedOperatorState) -> str:
    """Encode `state` and assert exact bijective round-trip `decode(encode(state)) == state`."""
    exp_slots, exp_pairs = _validate_state_fields(state)
    encoded = spec.encode_state(state)
    dec_slots, dec_pairs = spec.decode_state(encoded)
    if dec_slots != exp_slots or dec_pairs != exp_pairs:
        raise RuntimeError(
            f"Bijective round-trip failure for codec={spec.name} state={state.state_sha256}: "
            f"decoded=({dec_slots}, {dec_pairs}) != expected=({exp_slots}, {exp_pairs})"
        )
    return encoded


def wrap_signal_table_for_prompt(
    spec: SignedCodecSpec,
    table_text: str,
    *,
    prefix_text: str = S20_USER_PREFIX,
    suffix_text: str = S20_SIGNAL_CLOSE,
    newline_wrapped: bool = True,
    status_header: str | None = None,
) -> str:
    """Compose prefix + (optional status header) + table + suffix while enforcing \\n-wrap rules."""
    if status_header is not None and status_header not in S22V2_VALID_STATUS_HEADERS:
        raise ValueError(
            f"Invalid status_header={status_header!r}; expected one of {S22V2_VALID_STATUS_HEADERS}"
        )
    if spec.requires_newline_wrap:
        if not newline_wrapped:
            raise ValueError(f"Codec {spec.name!r} requires newline_wrapped=True to prevent tag splice merges")
        if prefix_text and not prefix_text.endswith("\n"):
            raise ValueError(
                f"Codec {spec.name!r} requires prefix_text ending with '\\n' (got {prefix_text[-16:]!r}) "
                "to prevent '<iq_signal>S0' -> '>S' boundary merge"
            )
        if suffix_text and not suffix_text.startswith("\n"):
            raise ValueError(
                f"Codec {spec.name!r} requires suffix_text starting with '\\n' (got {suffix_text[:16]!r})"
            )
    body = f"{status_header}\n{table_text}" if status_header is not None else table_text
    return f"{prefix_text}{body}{suffix_text}"


def build_codec_binding_probe_text(
    spec: SignedCodecSpec,
    table_text: str,
    *,
    status_header: str | None = None,
    suffix_text: str = "\n</iq_signal>",
) -> str:
    """Build a binding-probe wrapped table preserving explicit `\\n` boundaries (zero `>S` splice)."""
    if not suffix_text.startswith("\n"):
        raise ValueError(
            f"Binding probe suffix_text must start with '\\n' to preserve boundary safety; got {suffix_text[:16]!r}"
        )
    return wrap_signal_table_for_prompt(
        spec,
        table_text,
        prefix_text="<iq_signal>\n",
        suffix_text=suffix_text,
        newline_wrapped=True,
        status_header=status_header,
    )


def render_signal_table(
    codec_name: str,
    state: QuantizedOperatorState,
    *,
    target: str | None = None,
    allow_disqualified_negctrl: bool = False,
    prefix_text: str = "",
    late_query_suffix: str | None = None,
    newline_wrapped: bool = True,
    status_header: str | None = None,
) -> RenderedSignalTable:
    """Encode `state` with decoupled pre-render `canonical_table_sha256` and rendered digests."""
    spec = validate_codec_for_target(
        codec_name, target=target, allow_disqualified_negctrl=allow_disqualified_negctrl
    )
    canon_sha = compute_canonical_table_sha256(state)
    encoded = assert_roundtrip(spec, state)
    if status_header is not None and status_header not in S22V2_VALID_STATUS_HEADERS:
        raise ValueError(
            f"Invalid status_header={status_header!r}; expected one of {S22V2_VALID_STATUS_HEADERS}"
        )
    body = f"{status_header}\n{encoded}" if status_header is not None else encoded
    prompt_sha: str | None = None
    if late_query_suffix is not None:
        full_prompt = wrap_signal_table_for_prompt(
            spec,
            encoded,
            prefix_text=prefix_text,
            suffix_text=late_query_suffix,
            newline_wrapped=newline_wrapped,
            status_header=status_header,
        )
        prompt_sha = _sha256_utf8(full_prompt)
    elif spec.requires_newline_wrap and not newline_wrapped:
        raise ValueError(f"Codec {spec.name!r} requires newline_wrapped=True")

    return RenderedSignalTable(
        codec_name=spec.name,
        table_text=body,
        canonical_table_sha256=canon_sha,
        state_sha256=state.state_sha256,
        rendered_table_sha256=_sha256_utf8(body),
        rendered_prompt_sha256=prompt_sha,
        expected_signal_tokens=spec.expected_signal_tokens,
        newline_wrapped=bool(newline_wrapped),
        status_header=status_header,
        disqualification_tag=spec.disqualification_tag,
        diagnostic_role=spec.diagnostic_role,
    )


# ---------------------------------------------------------------------------
# Fast Offline Real Tokenizer Loader & Deterministic Qwen3.5 Mock Tokenizer
# ---------------------------------------------------------------------------

def _encode_ids(tokenizer: Any, text: str) -> list[int]:
    """Unified ID extractor supporting `tokenizers.Tokenizer`, HF `AutoTokenizer`, and mock."""
    out = tokenizer.encode(text, add_special_tokens=False)
    if hasattr(out, "ids"):
        return [int(x) for x in out.ids]
    return [int(x) for x in out]


def _decode_single_token(tokenizer: Any, tid: int) -> str:
    return str(tokenizer.decode([int(tid)]))


def try_load_local_qwen35_tokenizer(
    repo_id: str = S22A_HOST_REPO,
    revision: str = S22A_HOST_REV,
) -> tuple[Any | None, dict[str, Any]]:
    """Load locally cached `Qwen/Qwen3.5-4B` `tokenizer.json` strictly offline (`local_files_only=True`)."""
    try:
        from huggingface_hub import snapshot_download
        from tokenizers import Tokenizer

        tok_dir = Path(
            snapshot_download(
                repo_id=repo_id,
                revision=revision,
                allow_patterns=["tokenizer.json", "tokenizer_config.json"],
                local_files_only=True,
            )
        )
        tok_json = tok_dir / "tokenizer.json"
        if not tok_json.is_file():
            return None, {"available": False, "reason": "tokenizer.json missing"}
        tok = Tokenizer.from_file(str(tok_json))
        return tok, {
            "available": True,
            "is_real_qwen_tokenizer": True,
            "repo_id": repo_id,
            "revision": revision,
            "tokenizer_json_sha256": hashlib.sha256(tok_json.read_bytes()).hexdigest(),
            "vocab_size": int(tok.get_vocab_size()),
        }
    except Exception as exc:
        return None, {
            "available": False,
            "is_real_qwen_tokenizer": False,
            "reason": f"{type(exc).__name__}: {exc}",
        }


class MockQwen35CodecTokenizer:
    """Deterministic regex/BPE-merge mock replicating Qwen3.5-4B's exact codec token behavior.

    Models single-digit `\\p{N}` isolation, exact `CERTIFIED_SPACE_ALPHA_255` IDs, and the
    verified Qwen3.5 symbol merges (`|-`, `>S`, `:S`, ` +`, ` -`, `++`, `+-`, `--`, `!!`, `||`,
    `=S`, `,F`, `>F`, etc.) so CPU-only CI without HF cache still catches real merge bugs.
    """

    is_real_qwen_tokenizer: bool = False

    def __init__(self) -> None:
        self._str_to_id: dict[str, int] = {}
        self._id_to_str: dict[int, str] = {}
        next_id = 100000

        def _reg(s: str, tid: int | None = None) -> int:
            nonlocal next_id
            if s in self._str_to_id:
                return self._str_to_id[s]
            assigned = int(tid) if tid is not None else next_id
            if tid is None:
                while assigned in self._id_to_str:
                    assigned += 1
                next_id = assigned + 1
            self._str_to_id[s] = assigned
            self._id_to_str[assigned] = s
            return assigned

        # Certified Qwen3.5 space-alpha 255 alphabet
        for tid, s in CERTIFIED_SPACE_ALPHA_255:
            _reg(s, tid)

        # Core single-char numeric/symbol tokens (matching Qwen3.5 IDs where known)
        fixed_singles = [
            ("!", 0), ("+", 10), ("-", 12), (":", 25), ("=", 28), (">", 29),
            ("S", 50), ("|", 91), ("\n", 198), (" ", 220),
        ]
        for s, tid in fixed_singles:
            _reg(s, tid)
        for d in range(10):
            _reg(str(d), 15 + d)

        # Known real Qwen3.5 BPE merges (ordered longest-first in greedy scan)
        for s, tid in QWEN35_KNOWN_MERGED_IDS.items():
            _reg(s, tid)

        # Known structural/alias merges relevant to suffix V1 vs SUFFIX-CANON-v1
        for s in (
            "<iq_signal>", "</iq_signal>",
            "Bindings", "Registry", "Task", "Evaluate", "Reply", "Output",
            "SIGN", "AXIS", "JUMP", "PHASE", "SUM", "CLEAN", "POS", "NEG", "NON_ORTHO",
            "Digit", " =", " >", " S",
            "=S", "=C", "=F", "=M", "=R", "=O", "=J", "=H", "=L", "=D", "=K",
            ",F", ",M", ",R", ",O", ",J", ",H", ",L", ",D", ",K", ",S",
            ">F", ">M", ">C", ">O", ">J", ">H", ">L", ">D", ">K", ">R",
            " -", " +", " !", " :", " |",
        ):
            _reg(s)

        # Common alias words (matching real split behavior for V1 bare/post-punct forms)
        for fam in PUBLIC_ALIAS_FAMILIES + SEALED_ALIAS_FAMILIES:
            for a in fam:
                _reg(" " + a)
                _reg(a)

        # Match longest tokens first; single chars fallback dynamically
        self._merged_tokens = sorted(
            (k for k in self._str_to_id if len(k) > 1),
            key=len,
            reverse=True,
        )

    def _intern(self, s: str) -> int:
        if s in self._str_to_id:
            return self._str_to_id[s]
        # Deterministic fallback ID in private range [180000, 240000)
        h = int.from_bytes(hashlib.sha256(s.encode("utf-8")).digest()[:4], "big")
        tid = 180000 + (h % 60000)
        while tid in self._id_to_str and self._id_to_str[tid] != s:
            tid += 1
        self._str_to_id[s] = tid
        self._id_to_str[tid] = s
        return tid

    def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
        del add_special_tokens
        out: list[int] = []
        i = 0
        n = len(text)
        # Replicate Qwen3.5 key merge behaviors cleanly & deterministically
        while i < n:
            matched: str | None = None
            # Check exact tag boundaries first (allow trailing 'S' after '>' to merge into '>S'!)
            if text.startswith("<iq_signal>", i):
                if i + len("<iq_signal>") < n and text[i + len("<iq_signal>")] == "S":
                    # Mirror real Qwen3.5: `<iq_signal>` splits as ['<i','q','_signal','>'], then '>S' merges!
                    out.append(self._intern("<i"))
                    out.append(self._intern("q"))
                    out.append(self._intern("_signal"))
                    out.append(self._intern(">S"))
                    i += len("<iq_signal>") + 1
                    continue
                out.append(self._intern("<i"))
                out.append(self._intern("q"))
                out.append(self._intern("_signal"))
                out.append(self._intern(">"))
                i += len("<iq_signal>")
                continue
            if text.startswith("</iq_signal>", i):
                out.append(self._intern("</"))
                out.append(self._intern("iq"))
                out.append(self._intern("_signal"))
                out.append(self._intern(">"))
                i += len("</iq_signal>")
                continue

            # Explicit certified multi-char tokens (space-alpha, ':S', '>S', '|-', ' +', ' -', etc.)
            for tok_s in self._merged_tokens:
                if tok_s.startswith("<"):
                    continue
                if text.startswith(tok_s, i):
                    # Mirror real Qwen3.5 rule: space-alpha tokens require word boundary (not mid-word)
                    if tok_s.startswith(" ") and tok_s[1:].isalpha():
                        end = i + len(tok_s)
                        if end < n and text[end].isalpha():
                            continue
                    # Mirror V1 split for '=Cedar' / ',Fern' / '>Fern' (e.g. '=C' + 'edar')
                    if tok_s in ("=C", "=F", "=M", "=R", "=O", "=J", "=H", "=L", "=D", "=K",
                                 ",F", ",M", ",R", ",O", ",J", ",H", ",L", ",D", ",K", ",S",
                                 ">F", ">M", ">C", ">O", ">J", ">H", ">L", ">D", ">K", ">R"):
                        out.append(self._intern(tok_s))
                        i += len(tok_s)
                        matched = ""
                        break
                    out.append(self._intern(tok_s))
                    i += len(tok_s)
                    matched = tok_s
                    break
            if matched is not None:
                continue

            # Mirror Qwen3.5 single-digit \p{N} isolation & char fallback
            ch = text[i]
            if ch.isalpha() and ch.isascii():
                # Read maximal ASCII alpha run (unspaced word/subword)
                j = i + 1
                while j < n and text[j].isalpha() and text[j].isascii():
                    j += 1
                out.append(self._intern(text[i:j]))
                i = j
            else:
                out.append(self._intern(ch))
                i += 1
        return out

    def decode(self, ids: Sequence[int], skip_special_tokens: bool = False) -> str:
        del skip_special_tokens
        return "".join(self._id_to_str.get(int(tid), f"<unk:{tid}>") for tid in ids)

    def get_vocab_size(self) -> int:
        return len(self._str_to_id)


# ---------------------------------------------------------------------------
# Pairwise / Boundary Merge & Token-Width Audit
# ---------------------------------------------------------------------------

def audit_codec_merges(
    spec: SignedCodecSpec,
    tokenizer: Any,
    *,
    sample_states: Sequence[QuantizedOperatorState] = (),
) -> dict[str, Any]:
    """Audit legal token widths, pairwise merges, `|-` / `>S` / `:S` leaks, and tag splices."""
    is_real = bool(getattr(tokenizer, "is_real_qwen_tokenizer", False)) or (
        hasattr(tokenizer, "get_vocab_size") and int(tokenizer.get_vocab_size()) >= 100000
    )

    states = list(sample_states) if sample_states else [
        make_operator_state(
            ((1, 0, 100, 100), (1, 14, 150, 200), (1, 32, 9999, 0), (0, -1, 0, 0)),
            (
                (1, -127, 127, 0, -1), (1, 127, -127, 1, 0), (0, 0, 0, 0, 0),
                (1, -64, 64, -32, 32), (1, -99, -85, -102, -73), (1, 126, -126, 97, -97),
            ),
        ),
        make_operator_state(
            ((0, -1, 0, 0),) * 4,
            ((0, 0, 0, 0, 0),) * 6,
            mode="null_68",
        ),
        make_operator_state(
            ((1, 0, 100, 100), (1, 14, 100, 100), (1, 28, 100, 100), (1, 42, 100, 100)),
            ((1, -1, -2, -3, -4),) * 6,
        ),
    ]

    pipe_minus_id = QWEN35_KNOWN_MERGED_IDS["|-"]
    gt_s_id = QWEN35_KNOWN_MERGED_IDS[">S"]
    colon_s_id = QWEN35_KNOWN_MERGED_IDS[":S"]

    pipe_minus_merges = 0
    gt_s_merges = 0
    colon_s_merges = 0
    gt_char_count = 0
    pipe_char_count = 0
    inter_row_merge_failures = 0
    roundtrip_failures = 0
    forbidden_hits = 0
    observed_lens: list[int] = []

    nl_ids = _encode_ids(tokenizer, "\n")
    bare_open = "<iq_signal>"
    nl_open = "<iq_signal>\n"
    nl_close = "\n</iq_signal>"
    bare_open_ids = _encode_ids(tokenizer, bare_open)
    nl_open_ids = _encode_ids(tokenizer, nl_open)
    nl_close_ids = _encode_ids(tokenizer, nl_close)
    bare_prefix_splice_merges = 0
    nl_prefix_splice_merges = 0
    nl_suffix_splice_merges = 0

    for st in states:
        try:
            enc = assert_roundtrip(spec, st)
        except Exception:
            roundtrip_failures += 1
            continue
        gt_char_count += enc.count(">")
        pipe_char_count += enc.count("|")
        if any(bad in enc for bad in FORBIDDEN_SIGNAL_TABLE_COMPOSITE_TOKENS):
            forbidden_hits += 1

        ids = _encode_ids(tokenizer, enc)
        observed_lens.append(len(ids))
        decoded_toks = [_decode_single_token(tokenizer, tid) for tid in ids]
        pipe_minus_merges += sum(1 for tid, t in zip(ids, decoded_toks) if tid == pipe_minus_id or t == "|-")
        gt_s_merges += sum(1 for tid, t in zip(ids, decoded_toks) if tid == gt_s_id or t == ">S")
        colon_s_merges += sum(1 for tid, t in zip(ids, decoded_toks) if tid == colon_s_id or t == ":S")

        rebuilt: list[int] = []
        rows = enc.split("\n")
        for ri, row in enumerate(rows):
            rebuilt.extend(_encode_ids(tokenizer, row))
            if ri + 1 < len(rows):
                rebuilt.extend(nl_ids)
        if rebuilt != ids:
            inter_row_merge_failures += 1

        if _encode_ids(tokenizer, bare_open + enc) != bare_open_ids + ids:
            bare_prefix_splice_merges += 1
        if _encode_ids(tokenizer, nl_open + enc) != nl_open_ids + ids:
            nl_prefix_splice_merges += 1
        if _encode_ids(tokenizer, enc + nl_close) != ids + nl_close_ids:
            nl_suffix_splice_merges += 1

    # Explicit legal character-level adjacency checks for signed-decimal codecs
    legal_char_merge_failures = 0
    if spec.name in ("dense_signed_no_delim_155", "bang_signed_decimal_191"):
        digits = "0123456789"
        legal_pairs: set[tuple[str, str]] = set()
        for d1 in digits:
            for d2 in digits:
                legal_pairs.add((d1, d2))
            for sgn in ("+", "-"):
                legal_pairs.add((d1, sgn))
                legal_pairs.add((sgn, d1))
            legal_pairs.add((d1, "\n"))
            legal_pairs.add(("\n", d1))
            if spec.name == "bang_signed_decimal_191":
                legal_pairs.add((d1, "!"))
                legal_pairs.add(("!", d1))
        if spec.name == "bang_signed_decimal_191":
            for sgn in ("+", "-"):
                legal_pairs.add(("!", sgn))
        for a, b in sorted(legal_pairs):
            if _encode_ids(tokenizer, a + b) != _encode_ids(tokenizer, a) + _encode_ids(tokenizer, b):
                legal_char_merge_failures += 1
    elif spec.name in ("arrow_colon_209", S22V2_CLASH_CTRL_CODEC):
        # Verify delimiter never merges with digits 0..3 or '\n' (atomic sep+S token tracked separately)
        sep = ":" if spec.name == "arrow_colon_209" else ">"
        for d in "0123":
            if _encode_ids(tokenizer, d + sep) != _encode_ids(tokenizer, d) + _encode_ids(tokenizer, sep):
                legal_char_merge_failures += 1
        for d in "0123456789":
            if _encode_ids(tokenizer, d + "\n") != _encode_ids(tokenizer, d) + _encode_ids(tokenizer, "\n"):
                legal_char_merge_failures += 1
        if _encode_ids(tokenizer, "\nS") != _encode_ids(tokenizer, "\n") + _encode_ids(tokenizer, "S"):
            legal_char_merge_failures += 1
        # Verify atomic token units (' +', ' -', f'{sep}S') do not merge with neighbors 0..3
        sep_s = f"{sep}S"
        sep_s_ids = _encode_ids(tokenizer, sep_s)
        for d in "0123":
            if _encode_ids(tokenizer, d + sep_s + d) != _encode_ids(tokenizer, d) + sep_s_ids + _encode_ids(tokenizer, d):
                legal_char_merge_failures += 1
        for sp_sgn in (" +", " -"):
            sp_sgn_ids = _encode_ids(tokenizer, sp_sgn)
            for d in "01":
                if _encode_ids(tokenizer, sp_sgn + d) != sp_sgn_ids + _encode_ids(tokenizer, d):
                    legal_char_merge_failures += 1
    elif spec.name == S22V2_DORMANT_PATH_B_CODEC:
        sp_s_ids = _encode_ids(tokenizer, " S")
        sp_eq_ids = _encode_ids(tokenizer, " =")
        for d in "0123":
            if _encode_ids(tokenizer, " S" + d) != sp_s_ids + _encode_ids(tokenizer, d):
                legal_char_merge_failures += 1
            if _encode_ids(tokenizer, d + " =") != _encode_ids(tokenizer, d) + sp_eq_ids:
                legal_char_merge_failures += 1
            if _encode_ids(tokenizer, d + " S") != _encode_ids(tokenizer, d) + sp_s_ids:
                legal_char_merge_failures += 1
        if _encode_ids(tokenizer, "\n S") != _encode_ids(tokenizer, "\n") + sp_s_ids:
            legal_char_merge_failures += 1
        for sp_sgn in (" +", " -"):
            sp_sgn_ids = _encode_ids(tokenizer, sp_sgn)
            for d in "01":
                if _encode_ids(tokenizer, sp_sgn + d) != sp_sgn_ids + _encode_ids(tokenizer, d):
                    legal_char_merge_failures += 1

    const_width_ok = bool(observed_lens) and set(observed_lens) == {spec.expected_signal_tokens}
    return {
        "codec_name": spec.name,
        "is_real_qwen_tokenizer": is_real,
        "expected_signal_tokens": spec.expected_signal_tokens,
        "observed_signal_lens": sorted(set(observed_lens)),
        "constant_expected_width": const_width_ok,
        "roundtrip_exact": (roundtrip_failures == 0),
        "forbidden_composite_hits": forbidden_hits,
        "inter_row_merge_failures": inter_row_merge_failures,
        "legal_char_merge_failures": legal_char_merge_failures,
        "pipe_minus_merges": pipe_minus_merges,
        "gt_s_merges": gt_s_merges,
        "colon_s_merges": colon_s_merges,
        "gt_char_count": gt_char_count,
        "pipe_char_count": pipe_char_count,
        "bare_prefix_splice_merges": bare_prefix_splice_merges,
        "nl_prefix_splice_merges": nl_prefix_splice_merges,
        "nl_suffix_splice_merges": nl_suffix_splice_merges,
    }


# ---------------------------------------------------------------------------
# SNR-Shift Token Coverage & Option-Letter Collision Audit (0 / 5 / 10 / 20 dB)
# ---------------------------------------------------------------------------

def generate_synthetic_snr_states(
    snr_db: float,
    *,
    n_states: int = 64,
    seed: int = 2202,
    is_training_10db_support: bool = False,
) -> list[QuantizedOperatorState]:
    """Generate synthetic physical frontend states across `0 / 5 / 10 / 20 dB` SNR.

    Matches the normalized half-window coherence physics `g = (p + n_u)^* (p + n_v) / (||.|| ||.||)`:
    - Coherence damping `E[|g|] ~ 1 / (1 + sigma^2)` where `sigma^2 = 10^(-SNR_dB / 10)`.
      - `0 dB`  -> `|maj| ~ 63.5` (`+64 -> ' min'`), `p_hi ~ 2` (`' th'`)
      - `5 dB`  -> `|maj| ~ 96.5` (`+97 -> ' log'`, negative axis crosses `' A'..' E'`)
      - `10 dB` -> `|maj| ~ 115.5` (`A-S2` training distribution, `p_hi == 1`)
      - `20 dB` -> `|maj| ~ 125.7` (`+126 -> ' Ar'`)
    """
    snr_key = int(round(float(snr_db) * 10.0))
    rng = np.random.Generator(np.random.PCG64(seed * 100003 + snr_key + (7 if is_training_10db_support else 0)))
    sigma2 = 10.0 ** (-float(snr_db) / 10.0)
    sigma = float(np.sqrt(sigma2))
    half_len = 256
    # Deterministic phase template length-256 unit-modulus burst
    t_idx = np.arange(half_len, dtype=np.float64)
    p_tmpl = np.exp(1j * 2.0 * np.pi * (t_idx * 7.0 / half_len))
    starts_base = (0, 14, 28, 42)
    z4_axes = (1.0 + 0.0j, 0.0 + 1.0j, -1.0 + 0.0j, 0.0 - 1.0j)

    states: list[QuantizedOperatorState] = []
    for _ in range(int(n_states)):
        phases = [int(rng.integers(0, 4)) for _ in range(4)]
        phases[0] = 0
        bursts_h0 = []
        bursts_h1 = []
        slot_rows: list[SlotRow] = []
        for s_i in range(4):
            ph = z4_axes[phases[s_i]]
            n0 = (rng.standard_normal(half_len) + 1j * rng.standard_normal(half_len)) * (sigma / np.sqrt(2.0))
            n1 = (rng.standard_normal(half_len) + 1j * rng.standard_normal(half_len)) * (sigma / np.sqrt(2.0))
            b0 = ph * p_tmpl + n0
            b1 = ph * p_tmpl + n1
            bursts_h0.append(b0)
            bursts_h1.append(b1)
            p0 = float(np.mean(np.abs(b0) ** 2))
            p1 = float(np.mean(np.abs(b1) ** 2))
            if is_training_10db_support:
                # Match A-S2 training p_hi=1 support (no 0 dB p_hi=2 noise floor)
                p0_q = int(np.clip(round(p0 * 100.0), 100, 199))
                p1_q = int(np.clip(round(p1 * 100.0), 100, 199))
            else:
                p0_q = int(np.clip(round(p0 * 100.0), 0, 9999))
                p1_q = int(np.clip(round(p1 * 100.0), 0, 9999))
            slot_rows.append((1, starts_base[s_i], p0_q, p1_q))

        pair_rows: list[PairRow] = []
        for i, j in PAIR_INDICES:
            d0 = float(np.linalg.norm(bursts_h0[i]) * np.linalg.norm(bursts_h0[j]))
            d1 = float(np.linalg.norm(bursts_h1[i]) * np.linalg.norm(bursts_h1[j]))
            g0 = np.vdot(bursts_h0[i], bursts_h0[j]) / max(d0, 1e-12)
            g1 = np.vdot(bursts_h1[i], bursts_h1[j]) / max(d1, 1e-12)
            pair_rows.append((
                1,
                int(np.clip(round(float(g0.real) * 127.0), -127, 127)),
                int(np.clip(round(float(g0.imag) * 127.0), -127, 127)),
                int(np.clip(round(float(g1.real) * 127.0), -127, 127)),
                int(np.clip(round(float(g1.imag) * 127.0), -127, 127)),
            ))
        states.append(make_operator_state(slot_rows, pair_rows))
    return states


def _extract_coord_and_power_token_ids(
    spec: SignedCodecSpec,
    state: QuantizedOperatorState,
    tokenizer: Any,
) -> tuple[list[int], list[int], list[str]]:
    """Extract token IDs corresponding to pair coordinates, slot powers, and decoded coord strings."""
    coord_vals: list[int] = []
    for _v, r0, m0, r1, m1 in state.pair_rows:
        coord_vals.extend([int(r0), int(m0), int(r1), int(m1)])
    power_vals: list[int] = []
    for _v, _sb, p0, p1 in state.slot_rows:
        power_vals.extend([int(p0), int(p1)])

    if spec.name == S22V2_NEGCTRL_CODEC:
        toks = [s for _, s in CERTIFIED_SPACE_ALPHA_255]
        coord_strs = [toks[c + 127] for c in coord_vals]
        coord_ids = [_encode_ids(tokenizer, s)[0] for s in coord_strs]
        power_ids = []
        for p in power_vals:
            for idx in (p // 100, p % 100):
                power_ids.append(_encode_ids(tokenizer, toks[idx])[0])
        return coord_ids, power_ids, coord_strs

    sign_prefix = (
        " "
        if spec.name in ("base352", "arrow_colon_209", S22V2_DORMANT_PATH_B_CODEC, S22V2_CLASH_CTRL_CODEC)
        else ""
    )
    coord_ids = []
    coord_strs = []
    for c in coord_vals:
        s = f"{sign_prefix}{_fmt_coord_s4(c)}"
        ids = _encode_ids(tokenizer, s)
        coord_ids.extend(ids)
        coord_strs.extend(_decode_single_token(tokenizer, tid) for tid in ids)
    power_ids = []
    for p in power_vals:
        power_ids.extend(_encode_ids(tokenizer, f"{p:04d}"))
    return coord_ids, power_ids, coord_strs


def audit_snr_shift_token_coverage(
    *,
    codec_names: Sequence[str] = S22V2_SUPPORTED_CODECS,
    snr_grid_db: Sequence[float] = S22V2_DEFAULT_SNR_GRID_DB,
    n_train_states: int = 128,
    n_eval_states: int = 64,
    seed: int = 2202,
    tokenizer: Any | None = None,
    train_states: Sequence[QuantizedOperatorState] | None = None,
    eval_states_by_snr: Mapping[float, Sequence[QuantizedOperatorState]] | None = None,
) -> dict[str, Any]:
    """Compute unseen-token rate & `' A'..' E'` option-letter collision rate across SNR shifts.

    Proves `space_alpha_bijective_63_archived_negctrl` triggers `OOD_CLIFF_DISQUALIFIED_FOR_1BT`
    under `0 / 5 / 20 dB` physical frontend coordinate drift while all signed-decimal codecs
    preserve `0.0%` OOD alphabet drift and `0.0%` option-letter collision rate.
    """
    tok = tokenizer if tokenizer is not None else MockQwen35CodecTokenizer()
    tr_states = (
        list(train_states)
        if train_states is not None
        else generate_synthetic_snr_states(10.0, n_states=n_train_states, seed=seed, is_training_10db_support=True)
    )
    ev_by_snr: dict[float, list[QuantizedOperatorState]] = {}
    for snr in snr_grid_db:
        fsnr = float(snr)
        if eval_states_by_snr is not None and fsnr in eval_states_by_snr:
            ev_by_snr[fsnr] = list(eval_states_by_snr[fsnr])
        else:
            ev_by_snr[fsnr] = generate_synthetic_snr_states(
                fsnr, n_states=n_eval_states, seed=seed + 17, is_training_10db_support=False
            )

    opt_letter_set = frozenset(S22V2_OPTION_LETTERS)
    per_codec: dict[str, Any] = {}

    for cname in codec_names:
        spec = get_signed_codec(cname, target="diagnostic_audit", allow_disqualified_negctrl=True)
        # Build 10 dB training token vocabulary
        seen_table_ids: set[int] = set()
        seen_coord_ids: set[int] = set()
        for st in tr_states:
            enc = spec.encode_state(st)
            seen_table_ids.update(_encode_ids(tok, enc))
            c_ids, _p_ids, _ = _extract_coord_and_power_token_ids(spec, st, tok)
            seen_coord_ids.update(c_ids)

        snr_rows: dict[str, Any] = {}
        max_unseen_table = 0.0
        max_unseen_coord = 0.0
        max_unseen_major = 0.0
        max_unseen_power = 0.0
        max_opt_collision = 0.0

        alpha_toks = [s for _, s in CERTIFIED_SPACE_ALPHA_255] if spec.name == S22V2_NEGCTRL_CODEC else None
        maj_sign_prefix = (
            " "
            if spec.name in ("base352", "arrow_colon_209", S22V2_DORMANT_PATH_B_CODEC, S22V2_CLASH_CTRL_CODEC)
            else ""
        )

        for fsnr, ev_states in ev_by_snr.items():
            total_tbl = 0
            unseen_tbl = 0
            total_coord = 0
            unseen_coord = 0
            total_major = 0
            unseen_major = 0
            unseen_major_vs_coord = 0
            opt_collisions = 0
            total_power = 0
            unseen_power = 0
            major_abs_vals: list[int] = []

            for st in ev_states:
                ids = _encode_ids(tok, spec.encode_state(st))
                total_tbl += len(ids)
                unseen_tbl += sum(1 for tid in ids if tid not in seen_table_ids)

                c_ids, p_ids, c_strs = _extract_coord_and_power_token_ids(spec, st, tok)
                total_coord += len(c_ids)
                unseen_coord += sum(1 for tid in c_ids if tid not in seen_table_ids)
                opt_collisions += sum(1 for s in c_strs if s in opt_letter_set)
                total_power += len(p_ids)
                unseen_power += sum(1 for tid in p_ids if tid not in seen_table_ids)

                for _v, r0, m0, r1, m1 in st.pair_rows:
                    for r_val, m_val in ((r0, m0), (r1, m1)):
                        maj_val = r_val if abs(r_val) >= abs(m_val) else m_val
                        major_abs_vals.append(abs(maj_val))
                        if alpha_toks is not None:
                            m_ids = _encode_ids(tok, alpha_toks[int(maj_val) + 127])
                        else:
                            m_ids = _encode_ids(tok, f"{maj_sign_prefix}{_fmt_coord_s4(int(maj_val))}")
                        total_major += len(m_ids)
                        unseen_major += sum(1 for tid in m_ids if tid not in seen_table_ids)
                        unseen_major_vs_coord += sum(1 for tid in m_ids if tid not in seen_coord_ids)

            u_tbl_rate = float(unseen_tbl) / float(max(total_tbl, 1))
            u_coord_rate = float(unseen_coord) / float(max(total_coord, 1))
            u_major_rate = float(unseen_major) / float(max(total_major, 1))
            u_major_vc_rate = float(unseen_major_vs_coord) / float(max(total_major, 1))
            u_power_rate = float(unseen_power) / float(max(total_power, 1))
            opt_col_rate = float(opt_collisions) / float(max(total_coord, 1))

            max_unseen_table = max(max_unseen_table, u_tbl_rate)
            max_unseen_coord = max(max_unseen_coord, u_coord_rate)
            max_unseen_major = max(max_unseen_major, u_major_rate)
            max_unseen_power = max(max_unseen_power, u_power_rate)
            max_opt_collision = max(max_opt_collision, opt_col_rate)

            snr_rows[f"{fsnr:g}dB"] = {
                "snr_db": fsnr,
                "n_eval_states": len(ev_states),
                "median_major_abs_coord": float(np.median(major_abs_vals)) if major_abs_vals else 0.0,
                "unseen_token_rate": round(u_tbl_rate, 6),
                "unseen_coord_token_rate": round(u_coord_rate, 6),
                "unseen_major_axis_token_rate": round(u_major_rate, 6),
                "unseen_major_axis_vs_coord_vocab_rate": round(u_major_vc_rate, 6),
                "unseen_power_token_rate": round(u_power_rate, 6),
                "option_letter_collision_rate": round(opt_col_rate, 6),
            }

        disqualified = bool(
            spec.disqualification_tag is not None
            or max_unseen_coord > 0.0
            or max_unseen_major > 0.0
            or max_unseen_power > 0.0
            or max_unseen_table > 0.05
            or max_opt_collision > 0.0
        )
        per_codec[cname] = {
            "codec_name": cname,
            "alphabet_kind": spec.alphabet_kind,
            "train_vocab_tokens_seen": len(seen_table_ids),
            "max_unseen_token_rate": round(max_unseen_table, 6),
            "max_unseen_coord_token_rate": round(max_unseen_coord, 6),
            "max_unseen_major_axis_token_rate": round(max_unseen_major, 6),
            "max_unseen_power_token_rate": round(max_unseen_power, 6),
            "max_option_letter_collision_rate": round(max_opt_collision, 6),
            "disqualification_verdict": (
                S22V2_DISQUALIFICATION_TAG_ALPHA63 if disqualified else "PASS_ZERO_OOD_DRIFT"
            ),
            "per_snr": snr_rows,
        }

    return {
        "train_snr_db": 10.0,
        "n_train_states": len(tr_states),
        "snr_grid_db": [float(x) for x in snr_grid_db],
        "is_real_qwen_tokenizer": bool(getattr(tok, "is_real_qwen_tokenizer", False))
        or (hasattr(tok, "get_vocab_size") and int(tok.get_vocab_size()) >= 100000),
        "codecs": per_codec,
    }


# ---------------------------------------------------------------------------
# Versioned EMFF-S22A-SUFFIX-CANON-v1 (Strictly Isolated from V1)
# ---------------------------------------------------------------------------

def format_alias_map_canon_v1(alias_to_slot: Mapping[str, int]) -> str:
    """Format `Cedar = S0, Fern = S1, ...` giving every alias a leading-space BPE boundary."""
    ordered = sorted(alias_to_slot.items(), key=lambda kv: (int(kv[1]), kv[0]))
    return ", ".join(f"{alias} = S{int(slot)}" for alias, slot in ordered)


def format_options_line_canon_v1(
    opt_map: Sequence[tuple[str, str]],
    *,
    space_pad_alias_values: bool = False,
    known_aliases: Sequence[str] = (),
) -> str:
    """Format option line; space-pad alias values (`B= Cedar`) to match `Bindings:`/`Task:` BPE IDs."""
    alias_set = set(known_aliases)
    parts: list[str] = []
    for ltr, val in opt_map:
        sval = str(val)
        if space_pad_alias_values and sval in alias_set:
            parts.append(f"{ltr}= {sval}")
        else:
            parts.append(f"{ltr}={sval}")
    return ";".join(parts)


def canonicalize_expr_arrows_v1(expr: str) -> str:
    """Insert spaces around `>` in `alias1>alias2` while leaving `d=0`/`d=1` intact."""
    return _EXPR_ARROW_RE.sub(lambda m: f"{m.group(1)} > {m.group(2)}", expr)


def format_s22a_user_suffix_canon_v1(
    *,
    is_sealed: bool,
    alias_to_slot: dict[str, int],
    expr: str,
    opts_line: str,
    spec_id: str = S22V2_SUFFIX_CANON_SPEC_ID,
    canonicalize_expr_arrows: bool = True,
) -> str:
    """Versioned `EMFF-S22A-SUFFIX-CANON-v1` suffix formatter strictly isolated from V1.

    Eliminates the `16/16` BPE alias token split across `Bindings:`/`Task:`/`JUMP` while
    refusing any attempt to invoke it under immutable V1 (`EMFF_STAGE22_HOST_1A_V1`).
    """
    if spec_id != S22V2_SUFFIX_CANON_SPEC_ID:
        raise ValueError(
            f"EMFF-S22A-SUFFIX-CANON-v1 isolation violation: expected spec_id={S22V2_SUFFIX_CANON_SPEC_ID!r}, "
            f"got {spec_id!r} (V1 {S22V2_SUFFIX_V1_SPEC_ID!r} is strictly immutable)"
        )
    amap = format_alias_map_canon_v1(alias_to_slot)
    expr_out = canonicalize_expr_arrows_v1(expr) if canonicalize_expr_arrows else str(expr)
    # Automatically space-pad JUMP alias option values matching keys of alias_to_slot if unpadded
    opts_parts: list[str] = []
    for item in str(opts_line).split(";"):
        if "=" in item:
            k, v = item.split("=", 1)
            if v in alias_to_slot:
                opts_parts.append(f"{k}= {v}")
            else:
                opts_parts.append(item)
        else:
            opts_parts.append(item)
    opts_out = ";".join(opts_parts)
    if is_sealed:
        return f"{S20_SIGNAL_CLOSE}Registry: {amap}\nEvaluate: {expr_out}\n{opts_out}\nOutput:"
    return f"{S20_SIGNAL_CLOSE}Bindings: {amap}\nTask: {expr_out}\n{opts_out}\nReply:"


def format_s22a_user_suffix_isolated(
    *,
    suffix_spec_id: str,
    is_sealed: bool,
    alias_to_slot: dict[str, int],
    expr: str,
    opts_line: str,
) -> str:
    """Explicitly version-dispatched suffix formatter refusing cross-contract mixing."""
    canonical_suffix_id = resolve_canonical_suffix_id(suffix_spec_id, domain="runtime")
    if canonical_suffix_id == S22V2_SUFFIX_V1_SPEC_ID:
        return format_s20_user_suffix(
            is_sealed=is_sealed,
            alias_to_slot=alias_to_slot,
            expr=expr,
            opts_line=opts_line,
        )
    if canonical_suffix_id == S22V2_SUFFIX_CANON_SPEC_ID:
        return format_s22a_user_suffix_canon_v1(
            is_sealed=is_sealed,
            alias_to_slot=alias_to_slot,
            expr=expr,
            opts_line=opts_line,
            spec_id=canonical_suffix_id,
        )
    raise ValueError(
        f"Unsupported suffix_spec_id={suffix_spec_id!r}; expected {S22V2_SUFFIX_V1_SPEC_ID!r} "
        f"or {S22V2_SUFFIX_CANON_SPEC_ID!r}"
    )


def validate_suffix_canon_v1_format(late_query_suffix: str) -> None:
    """Validate that a rendered late-query suffix conforms to `EMFF-S22A-SUFFIX-CANON-v1` without `>S` splice."""
    if not late_query_suffix.startswith(S20_SIGNAL_CLOSE):
        raise ValueError(
            f"EMFF-S22A-SUFFIX-CANON-v1 suffix must start with {S20_SIGNAL_CLOSE!r} to preserve '\\n' boundary; "
            f"got {late_query_suffix[:24]!r}"
        )
    body = late_query_suffix[len(S20_SIGNAL_CLOSE) :]
    lines = body.split("\n")
    if len(lines) < 3:
        raise ValueError(f"EMFF-S22A-SUFFIX-CANON-v1 suffix malformed (too few lines): {late_query_suffix!r}")
    bind_line = lines[0]
    task_line = lines[1]
    if not (bind_line.startswith("Bindings: ") or bind_line.startswith("Registry: ")):
        raise ValueError(f"EMFF-S22A-SUFFIX-CANON-v1 missing Bindings:/Registry: line: {bind_line!r}")
    if " = S" not in bind_line:
        raise ValueError(
            f"EMFF-S22A-SUFFIX-CANON-v1 requires spaced 'alias = S{{i}}' bindings (got {bind_line!r})"
        )
    if ">S" in body:
        raise ValueError(f"EMFF-S22A-SUFFIX-CANON-v1 suffix contains forbidden '>S' splice sequence: {body!r}")
    if _UNSPACED_EXPR_ARROW_RE.search(task_line):
        raise ValueError(
            f"EMFF-S22A-SUFFIX-CANON-v1 requires spaced ' > ' arrows in task line (got {task_line!r})"
        )


def _count_subseq(seq: Sequence[int], sub: Sequence[int]) -> int:
    m = len(sub)
    if m == 0 or len(seq) < m:
        return 0
    return sum(1 for i in range(len(seq) - m + 1) if list(seq[i : i + m]) == list(sub))


def audit_alias_bpe_consistency(
    tokenizer: Any,
    *,
    suffix_spec_id: str = S22V2_SUFFIX_CANON_SPEC_ID,
) -> dict[str, Any]:
    """Audit leading-space alias BPE token identity across all 16 aliases (public + sealed) & 5 tasks."""
    mismatched_aliases: set[str] = set()
    total_checks = 0
    failures = 0

    for is_sealed, fams in ((False, PUBLIC_ALIAS_FAMILIES), (True, SEALED_ALIAS_FAMILIES)):
        for fam in fams:
            a2s = {a: i for i, a in enumerate(fam)}
            task_specs = (
                ("SIGN", f"SIGN {fam[0]}>{fam[1]}", "A=POS;B=NEG", (fam[0], fam[1])),
                ("AXIS", f"AXIS {fam[1]}>{fam[3]}", "A=NON_ORTHO;B=POS;C=NEG", (fam[1], fam[3])),
                ("JUMP", "JUMP", f"A=CLEAN;B={fam[0]};C={fam[1]};D={fam[2]};E={fam[3]}", fam),
                ("PHASE", f"PHASE {fam[2]}>{fam[1]}", "Digit 0..3", (fam[2], fam[1])),
                ("SUM", f"SUM {fam[0]}>{fam[2]} {fam[1]}>{fam[3]} d=1", "A=0;B=1;C=2;D=3", fam),
            )
            for _task, expr, opts, active_aliases in task_specs:
                suf = format_s22a_user_suffix_isolated(
                    suffix_spec_id=suffix_spec_id,
                    is_sealed=is_sealed,
                    alias_to_slot=a2s,
                    expr=expr,
                    opts_line=opts,
                )
                s_ids = _encode_ids(tokenizer, suf)
                for a in active_aliases:
                    total_checks += 1
                    a_sp_ids = _encode_ids(tokenizer, " " + a)
                    # Alias must match its exact leading-space ID >= 2x (Bindings/Registry + Task/Evaluate/opts)
                    if _count_subseq(s_ids, a_sp_ids) < 2:
                        failures += 1
                        mismatched_aliases.add(a)

    return {
        "suffix_spec_id": suffix_spec_id,
        "total_aliases": 16,
        "mismatched_alias_count": len(mismatched_aliases),
        "mismatched_aliases": sorted(mismatched_aliases),
        "total_task_alias_checks": total_checks,
        "failed_task_alias_checks": failures,
        "all_aliases_consistent": (len(mismatched_aliases) == 0 and failures == 0),
    }


# ---------------------------------------------------------------------------
# Shared PromptBlind Render Hook Compatible with `frontend_1bt.py` (No Monkeypatch)
# ---------------------------------------------------------------------------

class PromptBlindCodecRenderHook:
    """Thread-safe, monkeypatch-free codec render hook for `PromptBlindPhysicalFrontend1BT`.

    Fixes the `compact_codec_s22c.py:328` monkeypatch blocker (which missed `frontend_1bt.py:534`):
    1. Leaves `frontend_1bt.render_s20_struct_table` and `train_eval_s22a.render_s20_struct_table`
       100% unmodified.
    2. Preserves the cryptographically sealed pre-render `table_sha256` (`base352` canonical table)
       independently from `rendered_table_sha256` and `rendered_prompt_sha256`.
    3. Enforces fail-closed `OOD_CLIFF_DISQUALIFIED_FOR_1BT` rejection when `target` is `1B-T` or
       `blind64` unless `allow_disqualified_negctrl=True`.
    """

    def __init__(
        self,
        codec_name: str,
        *,
        target: str = "1B-T",
        allow_disqualified_negctrl: bool = False,
        suffix_spec_id: str = S22V2_SUFFIX_V1_SPEC_ID,
    ) -> None:
        self.spec: SignedCodecSpec = validate_codec_for_target(
            codec_name,
            target=target,
            allow_disqualified_negctrl=allow_disqualified_negctrl,
        )
        self.target: str = str(target)
        self.allow_disqualified_negctrl: bool = bool(allow_disqualified_negctrl)
        self.suffix_spec_id: str = resolve_canonical_suffix_id(suffix_spec_id, domain="runtime")

    @property
    def codec_name(self) -> str:
        return self.spec.name

    def render_sealed_table(
        self,
        sealed_table: Any,
        *,
        prefix_text: str = S20_USER_PREFIX,
        late_query_suffix: str | None = None,
        newline_wrapped: bool = True,
        status_header: str | None = None,
    ) -> RenderedSignalTable:
        """Render an already-sealed `SealedFrontendTable1BT` without touching canonical seal digests."""
        if not bool(sealed_table.sealed_before_query) or not bool(sealed_table.verify_seal()):
            raise RuntimeError("Refusing to render unsealed or tampered SealedFrontendTable1BT")
        expected_canon_sha = compute_canonical_table_sha256(sealed_table.state)
        if sealed_table.table_sha256 != expected_canon_sha:
            raise RuntimeError(
                f"SealedFrontendTable1BT canonical table_sha256 mismatch: "
                f"sealed={sealed_table.table_sha256} != canonical={expected_canon_sha}"
            )
        rendered = render_signal_table(
            self.spec.name,
            sealed_table.state,
            target=self.target,
            allow_disqualified_negctrl=self.allow_disqualified_negctrl,
            prefix_text=prefix_text,
            late_query_suffix=late_query_suffix,
            newline_wrapped=newline_wrapped,
            status_header=status_header,
        )
        assert rendered.canonical_table_sha256 == sealed_table.table_sha256
        return rendered

    def extract_and_render(
        self,
        frontend: Any,
        measured_iq: Any,
        permitted_metadata: Any,
        *,
        status_header: str | None = None,
    ) -> tuple[Any, RenderedSignalTable]:
        """Run `frontend.extract_and_seal(...)` unmodified and attach decoupled codec rendering."""
        sealed = frontend.extract_and_seal(measured_iq, permitted_metadata)
        rendered = self.render_sealed_table(sealed, status_header=status_header)
        return sealed, rendered

    def attach_late_query_rendered(
        self,
        sealed_table: Any,
        late_query_suffix: str,
        *,
        prefix_text: str = S20_USER_PREFIX,
        newline_wrapped: bool = True,
        status_header: str | None = None,
    ) -> dict[str, Any]:
        """Wrap `frontend_1bt.attach_late_query` returning decoupled canonical + rendered hashes."""
        from research.stage22_phys_1b.frontend_1bt import attach_late_query

        if self.suffix_spec_id == S22V2_SUFFIX_CANON_SPEC_ID:
            validate_suffix_canon_v1_format(late_query_suffix)
        envelope = attach_late_query(sealed_table, late_query_suffix)
        rendered = self.render_sealed_table(
            sealed_table,
            prefix_text=prefix_text,
            late_query_suffix=late_query_suffix,
            newline_wrapped=newline_wrapped,
            status_header=status_header,
        )
        return {
            "envelope": envelope,
            "rendered": rendered,
            "codec_name": self.spec.name,
            "suffix_spec_id": self.suffix_spec_id,
            "canonical_table_sha256": sealed_table.table_sha256,
            "state_sha256": sealed_table.state_sha256,
            "rendered_table_sha256": rendered.rendered_table_sha256,
            "rendered_prompt_sha256": rendered.rendered_prompt_sha256,
            "envelope_sha256": envelope.envelope_sha256,
            "disqualification_tag": self.spec.disqualification_tag,
        }


__all__ = [
    "CANONICAL_CODEC_ALIASES",
    "CANONICAL_SUFFIX_ALIASES",
    "CODEC_REGISTRY",
    "MockQwen35CodecTokenizer",
    "PromptBlindCodecRenderHook",
    "QWEN35_KNOWN_MERGED_IDS",
    "RUNTIME_TO_TICKET_CODEC_NAMES",
    "RenderedSignalTable",
    "SignedCodecSpec",
    "assert_roundtrip",
    "audit_alias_bpe_consistency",
    "audit_codec_merges",
    "audit_snr_shift_token_coverage",
    "build_codec_binding_probe_text",
    "build_codec_registry",
    "canonicalize_expr_arrows_v1",
    "compute_canonical_table_sha256",
    "compute_rendered_sha256",
    "default_suffix_for_codec",
    "format_alias_map_canon_v1",
    "format_options_line_canon_v1",
    "format_s22a_user_suffix_canon_v1",
    "format_s22a_user_suffix_isolated",
    "generate_synthetic_snr_states",
    "get_broken_piped_signed_decimal_186_control",
    "get_signed_codec",
    "is_restricted_target",
    "make_operator_state",
    "render_signal_table",
    "resolve_canonical_codec_name",
    "resolve_canonical_suffix_id",
    "try_load_local_qwen35_tokenizer",
    "validate_codec_for_target",
    "validate_suffix_canon_v1_format",
    "wrap_signal_table_for_prompt",
]
