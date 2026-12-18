"""Stage 22A Parallel CPU Compact BPE Encoding Search & Certificate (`Qwen/Qwen3.5-4B @ 851bf6e8`).

Searches and exhaustively verifies lossless, bijective, zero-merge, constant-token-width compact
serializations `c_j: V_j -> A_j^{m_j}` of the 10-row `QuantizedOperatorState` on the REAL locally
cached `Qwen/Qwen3.5-4B @ 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a` tokenizer.

Strictly kept as a certified future ablation: Round 1 GPU training retains the locked `352`-token
symbolic table (`render_s20_struct_table`).

CLI usage:
    python -B -m research.stage22_host_1a.compact_bpe_audit
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import time
from typing import Any, Callable, Sequence

from research.stage20_rcg_rnd.data_s20 import (
    PAIR_INDICES,
    QuantizedOperatorState,
    extract_s20_operator_state,
    format_s20_user_suffix,
    render_s20_struct_table,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    render_s20_chat_segments,
)

from . import (
    S22A_HOST_REPO,
    S22A_HOST_REV,
    S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1,
    S22A_SPEC_ID,
)
from .data_s22a import (
    build_s22a_b2_nondeg64_panel,
    build_s22a_s1_pools,
    build_s22a_s2_pools,
)

FIELD_VALUE_COUNTS: dict[str, int] = {
    "v_slot": 2,        # {0, 1}
    "sb": 65,           # {-1, 0, ..., 63}
    "p0": 10000,        # {0, ..., 9999}
    "p1": 10000,        # {0, ..., 9999}
    "v_pair": 2,        # {0, 1}
    "re_h0": 255,       # {-127, ..., +127}
    "im_h0": 255,       # {-127, ..., +127}
    "re_h1": 255,       # {-127, ..., +127}
    "im_h1": 255,       # {-127, ..., +127}
}

_PREFIX_PROBE: str = "Observed RF baseband capture state:\n<iq_signal>\n"
_SAMPLE_SUFFIXES: tuple[str, ...] = (
    "\n</iq_signal>\nBindings: Cedar=S0,Fern=S1,Moss=S2,Reed=S3\nTask: SIGN Cedar>Fern\nA=POS;B=NEG\nReply:",
    "\n</iq_signal>\nBindings: Ruby=S0,Opal=S1,Jade=S2,Onyx=S3\nTask: AXIS Opal>Onyx\nA=NON_ORTHO;B=POS;C=NEG\nReply:",
    "\n</iq_signal>\nBindings: Moss=S0,Cedar=S1,Reed=S2,Fern=S3\nTask: JUMP\nA=CLEAN;B=Moss;C=Cedar;D=Reed;E=Fern\nReply:",
    "\n</iq_signal>\nBindings: Fern=S0,Reed=S1,Cedar=S2,Moss=S3\nTask: PHASE Reed>Cedar\nDigit 0..3\nReply:",
    "\n</iq_signal>\nBindings: Onyx=S0,Jade=S1,Ruby=S2,Opal=S3\nTask: SUM Onyx>Ruby Jade>Opal d=1\nA=0;B=1;C=2;D=3\nReply:",
    format_s20_user_suffix(
        is_sealed=True,
        alias_to_slot={"Otter": 0, "Hare": 1, "Finch": 2, "Lynx": 3},
        expr="SUM Otter>Hare Finch>Lynx d=0",
        opts_line="A=3;B=1;C=0;D=2",
    ),
)


def _hash_state_rows(
    slot_rows: Sequence[tuple[int, int, int, int]],
    pair_rows: Sequence[tuple[int, int, int, int, int]],
) -> str:
    h = hashlib.sha256()
    h.update(repr((tuple(slot_rows), tuple(pair_rows))).encode("ascii"))
    return h.hexdigest()


def load_real_qwen35_tokenizer() -> tuple[Any, dict[str, Any]]:
    """Load the REAL locally cached `Qwen/Qwen3.5-4B @ 851bf6e8` tokenizer (never guesses widths!)."""
    from huggingface_hub import snapshot_download
    from transformers import AutoTokenizer

    tok_dir = Path(
        snapshot_download(
            repo_id=S22A_HOST_REPO,
            revision=S22A_HOST_REV,
            allow_patterns=["config.json", "tokenizer.json", "tokenizer_config.json", "chat_template.jinja"],
            local_files_only=True,
        )
    )
    jinja_path = tok_dir / "chat_template.jinja"
    if not jinja_path.is_file():
        raise RuntimeError("Missing chat_template.jinja in cached Qwen3.5-4B snapshot")
    chat_template_hash = hashlib.sha256(jinja_path.read_bytes()).hexdigest()
    tok_json_hash = hashlib.sha256((tok_dir / "tokenizer.json").read_bytes()).hexdigest()
    tok = AutoTokenizer.from_pretrained(str(tok_dir), local_files_only=True)
    meta = {
        "repo_id": S22A_HOST_REPO,
        "tokenizer_revision": S22A_HOST_REV,
        "tokenizer_class": type(tok).__name__,
        "tokenizer_vocab_size": int(tok.vocab_size),
        "chat_template_hash": chat_template_hash,
        "tokenizer_json_sha256": tok_json_hash,
    }
    return tok, meta


def discover_zero_merge_space_alpha_alphabet(
    tokenizer: Any,
    *,
    required_size: int = 255,
) -> tuple[list[tuple[int, str]], int]:
    """Discover a verified pure-ASCII space-prefixed alphabetic single-token alphabet `A` of size `required_size`
    that exploits Qwen3.5's `[^\\r\\n\\p{L}\\p{N}]?[\\p{L}\\p{M}]+` pre-tokenizer rule to achieve
    ZERO pairwise merges (`|A|^2` checked exhaustively!) and ZERO boundary merges.
    """
    vocab = tokenizer.get_vocab()
    nl_ids = [int(x) for x in tokenizer.encode("\n", add_special_tokens=False)]
    if len(nl_ids) != 1:
        raise RuntimeError(f"Expected single newline token, got {nl_ids}")
    nl_id = nl_ids[0]
    p_ids = [int(x) for x in tokenizer.encode(_PREFIX_PROBE, add_special_tokens=False)]
    s_ids_list = [[int(x) for x in tokenizer.encode(suf, add_special_tokens=False)] for suf in _SAMPLE_SUFFIXES]

    safe: list[tuple[int, str]] = []
    for raw_k, tid in sorted(vocab.items(), key=lambda kv: kv[1]):
        # In ByteLevel BPE, leading ASCII space is U+0120 'Ġ'
        if not raw_k.startswith("\u0120") or len(raw_k) < 2:
            continue
        word = raw_k[1:]
        if not (word.isascii() and word.isalpha() and len(word) <= 3):
            continue
        s = " " + word
        if tokenizer.encode(s, add_special_tokens=False) != [tid]:
            continue
        if tokenizer.encode(_PREFIX_PROBE + s, add_special_tokens=False) != p_ids + [tid]:
            continue
        if tokenizer.encode("\n" + s, add_special_tokens=False) != [nl_id, tid]:
            continue
        if tokenizer.encode(s + "\n", add_special_tokens=False) != [tid, nl_id]:
            continue
        if any(
            tokenizer.encode(s + suf, add_special_tokens=False) != [tid] + s_ids
            for suf, s_ids in zip(_SAMPLE_SUFFIXES, s_ids_list)
        ):
            continue
        safe.append((int(tid), s))
        if len(safe) >= int(required_size):
            break

    if len(safe) < int(required_size):
        raise RuntimeError(f"Found only {len(safe)} boundary-safe space-alpha tokens, need {required_size}")

    # Exhaustive pairwise merge check over ALL required_size^2 pairs (65,025 pairs for 255)!
    n_a = len(safe)
    pair_merge_failures = 0
    for i in range(0, n_a, 15):
        batch_s = [safe[r][1] + safe[c][1] for r in range(i, min(n_a, i + 15)) for c in range(n_a)]
        batch_exp = [[safe[r][0], safe[c][0]] for r in range(i, min(n_a, i + 15)) for c in range(n_a)]
        enc = tokenizer(batch_s, add_special_tokens=False)["input_ids"]
        for got, exp in zip(enc, batch_exp):
            if got != exp:
                pair_merge_failures += 1

    return safe, pair_merge_failures


@dataclass(frozen=True)
class CompactCodecSpec:
    name: str
    description: str
    field_token_width: dict[str, int]
    encode_state: Callable[[QuantizedOperatorState], str]
    decode_state: Callable[[str], tuple[tuple[tuple[int, int, int, int], ...], tuple[tuple[int, int, int, int, int], ...]]]
    encode_fields_exhaustive: Callable[[], dict[str, list[str]]]
    pairwise_alphabet_merge_failures: int = 0


def build_space_alpha_bijective_63_codec(
    alphabet_255: Sequence[tuple[int, str]],
    *,
    pairwise_merge_failures: int,
) -> CompactCodecSpec:
    """Shortest lossless bijective zero-merge codec: 63 tokens (5.587x shorter than 352!).

    Row layout (10 newline-separated rows):
      - 4 slot rows: `c_v(v) + c_sb(sb) + c_p(p0) + c_p(p1)` -> `1 + 1 + 2 + 2 = 6` tokens/row
      - 6 pair rows: `c_v(v) + c_c(r0) + c_c(m0) + c_c(r1) + c_c(m1)` -> `1 + 1 + 1 + 1 + 1 = 5` tokens/row
      - 9 newline separators -> `24 + 30 + 9 = 63` tokens total!
    """
    toks = [s for _, s in alphabet_255]
    inv = {s: i for i, s in enumerate(toks)}
    assert len(toks) == 255 and len(inv) == 255

    def _enc_p(p: int) -> str:
        iv = int(p)
        if not (0 <= iv <= 9999):
            raise ValueError(f"p out of range [0, 9999]: {iv}")
        return toks[iv // 100] + toks[iv % 100]

    def _dec_p(t_hi: str, t_lo: str) -> int:
        return inv[t_hi] * 100 + inv[t_lo]

    def _enc_state(st: QuantizedOperatorState) -> str:
        lines: list[str] = []
        for v, sb, p0, p1 in st.slot_rows:
            lines.append(toks[int(v)] + toks[int(sb) + 1] + _enc_p(p0) + _enc_p(p1))
        for v, r0, m0, r1, m1 in st.pair_rows:
            lines.append(
                toks[int(v)]
                + toks[int(r0) + 127]
                + toks[int(m0) + 127]
                + toks[int(r1) + 127]
                + toks[int(m1) + 127]
            )
        return "\n".join(lines)

    def _split_space_tokens(line: str) -> list[str]:
        if not line.startswith(" "):
            raise ValueError(f"Expected leading space in space-alpha line: {line!r}")
        return [" " + part for part in line[1:].split(" ")]

    def _dec_state(text: str) -> tuple[tuple[tuple[int, int, int, int], ...], tuple[tuple[int, int, int, int, int], ...]]:
        lines = text.split("\n")
        if len(lines) != 10:
            raise ValueError(f"Expected 10 lines, got {len(lines)}")
        slots: list[tuple[int, int, int, int]] = []
        for row_s in lines[:4]:
            parts = _split_space_tokens(row_s)
            if len(parts) != 6:
                raise ValueError(f"Expected 6 tokens in slot row, got {len(parts)}")
            v = inv[parts[0]]
            sb = inv[parts[1]] - 1
            p0 = _dec_p(parts[2], parts[3])
            p1 = _dec_p(parts[4], parts[5])
            slots.append((v, sb, p0, p1))
        pairs: list[tuple[int, int, int, int, int]] = []
        for row_s in lines[4:]:
            parts = _split_space_tokens(row_s)
            if len(parts) != 5:
                raise ValueError(f"Expected 5 tokens in pair row, got {len(parts)}")
            v = inv[parts[0]]
            r0 = inv[parts[1]] - 127
            m0 = inv[parts[2]] - 127
            r1 = inv[parts[3]] - 127
            m1 = inv[parts[4]] - 127
            pairs.append((v, r0, m0, r1, m1))
        return tuple(slots), tuple(pairs)

    def _exhaustive_fields() -> dict[str, list[str]]:
        return {
            "v_slot": [toks[v] for v in (0, 1)],
            "sb": [toks[sb + 1] for sb in range(-1, 64)],
            "p0": [_enc_p(p) for p in range(10000)],
            "p1": [_enc_p(p) for p in range(10000)],
            "v_pair": [toks[v] for v in (0, 1)],
            "re_h0": [toks[c + 127] for c in range(-127, 128)],
            "im_h0": [toks[c + 127] for c in range(-127, 128)],
            "re_h1": [toks[c + 127] for c in range(-127, 128)],
            "im_h1": [toks[c + 127] for c in range(-127, 128)],
        }

    return CompactCodecSpec(
        name="space_alpha_bijective_63",
        description="10-row space-prefixed pure-ASCII alpha bijection exploiting Qwen3.5 pre-tokenizer isolation (63 tokens)",
        field_token_width={
            "v_slot": 1, "sb": 1, "p0": 2, "p1": 2,
            "v_pair": 1, "re_h0": 1, "im_h0": 1, "re_h1": 1, "im_h1": 1,
        },
        encode_state=_enc_state,
        decode_state=_dec_state,
        encode_fields_exhaustive=_exhaustive_fields,
        pairwise_alphabet_merge_failures=pairwise_merge_failures,
    )


def build_dense_offset_digit_131_codec() -> CompactCodecSpec:
    """Pure ASCII digit (`\\p{N}` isolated) 10-row offset-decimal codec: 131 tokens (2.687x shorter than 352)."""
    def _enc_state(st: QuantizedOperatorState) -> str:
        lines: list[str] = []
        for v, sb, p0, p1 in st.slot_rows:
            lines.append(f"{int(v):1d}{int(sb) + 1:02d}{int(p0):04d}{int(p1):04d}")
        for v, r0, m0, r1, m1 in st.pair_rows:
            lines.append(
                f"{int(v):1d}{int(r0) + 127:03d}{int(m0) + 127:03d}{int(r1) + 127:03d}{int(m1) + 127:03d}"
            )
        return "\n".join(lines)

    def _dec_state(text: str) -> tuple[tuple[tuple[int, int, int, int], ...], tuple[tuple[int, int, int, int, int], ...]]:
        lines = text.split("\n")
        if len(lines) != 10:
            raise ValueError(f"Expected 10 lines, got {len(lines)}")
        slots = tuple(
            (int(ln[0:1]), int(ln[1:3]) - 1, int(ln[3:7]), int(ln[7:11]))
            for ln in lines[:4]
        )
        pairs = tuple(
            (int(ln[0:1]), int(ln[1:4]) - 127, int(ln[4:7]) - 127, int(ln[7:10]) - 127, int(ln[10:13]) - 127)
            for ln in lines[4:]
        )
        return slots, pairs

    def _exhaustive_fields() -> dict[str, list[str]]:
        return {
            "v_slot": [f"{v:1d}" for v in (0, 1)],
            "sb": [f"{sb + 1:02d}" for sb in range(-1, 64)],
            "p0": [f"{p:04d}" for p in range(10000)],
            "p1": [f"{p:04d}" for p in range(10000)],
            "v_pair": [f"{v:1d}" for v in (0, 1)],
            "re_h0": [f"{c + 127:03d}" for c in range(-127, 128)],
            "im_h0": [f"{c + 127:03d}" for c in range(-127, 128)],
            "re_h1": [f"{c + 127:03d}" for c in range(-127, 128)],
            "im_h1": [f"{c + 127:03d}" for c in range(-127, 128)],
        }

    return CompactCodecSpec(
        name="dense_offset_digit_131",
        description="10-row pure-ASCII decimal digits exploiting Qwen3.5 \\p{N} single-digit isolation (131 tokens)",
        field_token_width={
            "v_slot": 1, "sb": 2, "p0": 4, "p1": 4,
            "v_pair": 1, "re_h0": 3, "im_h0": 3, "re_h1": 3, "im_h1": 3,
        },
        encode_state=_enc_state,
        decode_state=_dec_state,
        encode_fields_exhaustive=_exhaustive_fields,
        pairwise_alphabet_merge_failures=0,
    )


def build_piped_offset_digit_167_codec() -> CompactCodecSpec:
    """Pure ASCII digit + `|` delimiter 10-row offset-decimal codec: 167 tokens (2.108x shorter than 352)."""
    def _enc_state(st: QuantizedOperatorState) -> str:
        lines: list[str] = []
        for v, sb, p0, p1 in st.slot_rows:
            lines.append(f"{int(v):1d}|{int(sb) + 1:02d}|{int(p0):04d}|{int(p1):04d}")
        for v, r0, m0, r1, m1 in st.pair_rows:
            lines.append(
                f"{int(v):1d}|{int(r0) + 127:03d}|{int(m0) + 127:03d}|{int(r1) + 127:03d}|{int(m1) + 127:03d}"
            )
        return "\n".join(lines)

    def _dec_state(text: str) -> tuple[tuple[tuple[int, int, int, int], ...], tuple[tuple[int, int, int, int, int], ...]]:
        lines = text.split("\n")
        if len(lines) != 10:
            raise ValueError(f"Expected 10 lines, got {len(lines)}")
        slots = []
        for ln in lines[:4]:
            v_s, sb_s, p0_s, p1_s = ln.split("|")
            slots.append((int(v_s), int(sb_s) - 1, int(p0_s), int(p1_s)))
        pairs = []
        for ln in lines[4:]:
            v_s, r0_s, m0_s, r1_s, m1_s = ln.split("|")
            pairs.append((int(v_s), int(r0_s) - 127, int(m0_s) - 127, int(r1_s) - 127, int(m1_s) - 127))
        return tuple(slots), tuple(pairs)

    def _exhaustive_fields() -> dict[str, list[str]]:
        return {
            "v_slot": [f"{v:1d}" for v in (0, 1)],
            "sb": [f"{sb + 1:02d}" for sb in range(-1, 64)],
            "p0": [f"{p:04d}" for p in range(10000)],
            "p1": [f"{p:04d}" for p in range(10000)],
            "v_pair": [f"{v:1d}" for v in (0, 1)],
            "re_h0": [f"{c + 127:03d}" for c in range(-127, 128)],
            "im_h0": [f"{c + 127:03d}" for c in range(-127, 128)],
            "re_h1": [f"{c + 127:03d}" for c in range(-127, 128)],
            "im_h1": [f"{c + 127:03d}" for c in range(-127, 128)],
        }

    return CompactCodecSpec(
        name="piped_offset_digit_167",
        description="10-row piped pure-ASCII offset-decimal codec exploiting \\p{N} isolation (167 tokens)",
        field_token_width={
            "v_slot": 1, "sb": 2, "p0": 4, "p1": 4,
            "v_pair": 1, "re_h0": 3, "im_h0": 3, "re_h1": 3, "im_h1": 3,
        },
        encode_state=_enc_state,
        decode_state=_dec_state,
        encode_fields_exhaustive=_exhaustive_fields,
        pairwise_alphabet_merge_failures=0,
    )


def build_piped_signed_decimal_186_codec() -> CompactCodecSpec:
    """Human-readable 10-row piped signed-decimal codec: 186 tokens (1.892x shorter than 352)."""
    def _fmt_c(x: int) -> str:
        iv = int(x)
        return "+000" if iv == 0 else f"{iv:+04d}"

    def _enc_state(st: QuantizedOperatorState) -> str:
        lines: list[str] = []
        for v, sb, p0, p1 in st.slot_rows:
            lines.append(f"{int(v):1d}|{int(sb) + 1:02d}|{int(p0):04d}|{int(p1):04d}")
        for v, r0, m0, r1, m1 in st.pair_rows:
            lines.append(f"{int(v):1d}|{_fmt_c(r0)}|{_fmt_c(m0)}|{_fmt_c(r1)}|{_fmt_c(m1)}")
        return "\n".join(lines)

    def _dec_state(text: str) -> tuple[tuple[tuple[int, int, int, int], ...], tuple[tuple[int, int, int, int, int], ...]]:
        lines = text.split("\n")
        if len(lines) != 10:
            raise ValueError(f"Expected 10 lines, got {len(lines)}")
        slots = []
        for ln in lines[:4]:
            v_s, sb_s, p0_s, p1_s = ln.split("|")
            slots.append((int(v_s), int(sb_s) - 1, int(p0_s), int(p1_s)))
        pairs = []
        for ln in lines[4:]:
            v_s, r0_s, m0_s, r1_s, m1_s = ln.split("|")
            pairs.append((int(v_s), int(r0_s), int(m0_s), int(r1_s), int(m1_s)))
        return tuple(slots), tuple(pairs)

    def _exhaustive_fields() -> dict[str, list[str]]:
        return {
            "v_slot": [f"{v:1d}" for v in (0, 1)],
            "sb": [f"{sb + 1:02d}" for sb in range(-1, 64)],
            "p0": [f"{p:04d}" for p in range(10000)],
            "p1": [f"{p:04d}" for p in range(10000)],
            "v_pair": [f"{v:1d}" for v in (0, 1)],
            "re_h0": [_fmt_c(c) for c in range(-127, 128)],
            "im_h0": [_fmt_c(c) for c in range(-127, 128)],
            "re_h1": [_fmt_c(c) for c in range(-127, 128)],
            "im_h1": [_fmt_c(c) for c in range(-127, 128)],
        }

    return CompactCodecSpec(
        name="piped_signed_decimal_186",
        description="10-row piped explicit-sign (+/-) fixed-width decimal codec (186 tokens)",
        field_token_width={
            "v_slot": 1, "sb": 2, "p0": 4, "p1": 4,
            "v_pair": 1, "re_h0": 4, "im_h0": 4, "re_h1": 4, "im_h1": 4,
        },
        encode_state=_enc_state,
        decode_state=_dec_state,
        encode_fields_exhaustive=_exhaustive_fields,
        pairwise_alphabet_merge_failures=0,
    )


def verify_codec_exhaustively(
    tokenizer: Any,
    codec: CompactCodecSpec,
    *,
    counterfactual_state_pairs: Sequence[tuple[QuantizedOperatorState, QuantizedOperatorState]],
    extra_states: Sequence[QuantizedOperatorState],
) -> dict[str, Any]:
    """Exhaustively audit a compact codec across ALL legal field values, full states, C4 pairs & suffixes."""
    field_strings = codec.encode_fields_exhaustive()
    field_width_failures = 0
    observed_widths: dict[str, list[int]] = {}
    for fname, vals in field_strings.items():
        if len(vals) != FIELD_VALUE_COUNTS[fname]:
            raise RuntimeError(f"Codec {codec.name} field {fname} count {len(vals)} != {FIELD_VALUE_COUNTS[fname]}")
        if len(set(vals)) != len(vals):
            raise RuntimeError(f"Codec {codec.name} field {fname} is NOT injective!")
        enc_batch = tokenizer(vals, add_special_tokens=False)["input_ids"]
        lens = sorted({len(ids) for ids in enc_batch})
        observed_widths[fname] = lens
        if lens != [codec.field_token_width[fname]]:
            field_width_failures += 1

    # Verify full-state roundtrip, zero row/newline merges, constant token count, and counterfactual length invariance
    roundtrip_exact = True
    boundary_merge_failures = int(codec.pairwise_alphabet_merge_failures) + int(field_width_failures)
    counterfactual_length_mismatches = 0
    question_boundary_mismatches = 0
    nl_ids = [int(x) for x in tokenizer.encode("\n", add_special_tokens=False)]

    all_states: list[QuantizedOperatorState] = list(extra_states)
    sig_lens: list[int] = []

    for st_a, st_b in counterfactual_state_pairs:
        all_states.append(st_a)
        all_states.append(st_b)
        ta = codec.encode_state(st_a)
        tb = codec.encode_state(st_b)
        la = len(tokenizer.encode(ta, add_special_tokens=False))
        lb = len(tokenizer.encode(tb, add_special_tokens=False))
        if la != lb:
            counterfactual_length_mismatches += 1

    # Also test extreme boundary states (all min/max legal values, NULL_68, POWER_68, 3-slot, 4-slot)
    extreme_states = [
        QuantizedOperatorState(
            mode="null_68", detection_status="OK", num_detected=0,
            slot_rows=((0, -1, 0, 0),) * 4, pair_rows=((0, 0, 0, 0, 0),) * 6,
            state_sha256=_hash_state_rows(((0, -1, 0, 0),) * 4, ((0, 0, 0, 0, 0),) * 6),
        ),
        QuantizedOperatorState(
            mode="full", detection_status="OK", num_detected=4,
            slot_rows=((1, 0, 0, 9999), (1, 1, 9999, 0), (1, 32, 1234, 5678), (1, 63, 9999, 9999)),
            pair_rows=(
                (1, -127, 127, 0, -1), (1, 127, -127, 1, 0), (1, -1, 1, -127, -127),
                (1, 0, 0, 127, 127), (1, -64, 64, -32, 32), (1, 100, -100, 99, -99),
            ),
            state_sha256="extreme_max",
        ),
        QuantizedOperatorState(
            mode="power_68", detection_status="OK", num_detected=3,
            slot_rows=((1, 0, 100, 100), (1, 14, 100, 100), (1, 32, 100, 100), (0, -1, 0, 0)),
            pair_rows=((1, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)),
            state_sha256="extreme_pow3",
        ),
    ]
    all_states.extend(extreme_states)

    for idx_s, st in enumerate(all_states):
        encoded = codec.encode_state(st)
        dec_slots, dec_pairs = codec.decode_state(encoded)
        if dec_slots != st.slot_rows or dec_pairs != st.pair_rows:
            roundtrip_exact = False

        full_sig_ids = [int(x) for x in tokenizer.encode(encoded, add_special_tokens=False)]
        sig_lens.append(len(full_sig_ids))

        # Verify zero inter-row BPE merges: concat(encode(row_i) + nl_id) == full_sig_ids
        rows = encoded.split("\n")
        rebuilt_ids: list[int] = []
        for ri, row_str in enumerate(rows):
            rebuilt_ids.extend(int(x) for x in tokenizer.encode(row_str, add_special_tokens=False))
            if ri + 1 < len(rows):
                rebuilt_ids.extend(nl_ids)
        if rebuilt_ids != full_sig_ids:
            boundary_merge_failures += 1

        # Verify full 3-segment chat-template splice across ALL task suffixes (on first 24 + all extreme states)
        if idx_s < 24 or idx_s >= len(all_states) - len(extreme_states):
            for suf in _SAMPLE_SUFFIXES:
                try:
                    p_ids, sig_ids, s_ids = render_s20_chat_segments(
                        tokenizer, user_suffix=suf, signal_text=encoded
                    )
                    if sig_ids != full_sig_ids or len(p_ids) == 0 or len(s_ids) == 0:
                        question_boundary_mismatches += 1
                except Exception:
                    question_boundary_mismatches += 1

    # Also verify baseline 352-token table length on real tokenizer for exact compression ratio
    baseline_len = len(tokenizer.encode(render_s20_struct_table(extreme_states[1]), add_special_tokens=False))
    if baseline_len != S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1:
        raise RuntimeError(f"Expected baseline 352 tokens, got {baseline_len}")

    min_len = min(sig_lens)
    max_len = max(sig_lens)
    if min_len != max_len:
        counterfactual_length_mismatches += 1

    return {
        "name": codec.name,
        "description": codec.description,
        "field_value_count": dict(FIELD_VALUE_COUNTS),
        "field_token_width": dict(codec.field_token_width),
        "observed_field_token_widths": observed_widths,
        "roundtrip_exact": bool(roundtrip_exact),
        "boundary_merge_failures": int(boundary_merge_failures),
        "signal_token_count_min": int(min_len),
        "signal_token_count_max": int(max_len),
        "baseline_352_token_len": int(baseline_len),
        "compression_ratio": round(float(baseline_len) / float(max_len), 6),
        "counterfactual_length_mismatches": int(counterfactual_length_mismatches),
        "question_boundary_mismatches": int(question_boundary_mismatches),
        "states_verified": len(all_states),
        "counterfactual_pairs_verified": len(counterfactual_state_pairs),
        "passed": bool(
            roundtrip_exact
            and boundary_merge_failures == 0
            and min_len == max_len
            and max_len < baseline_len
            and counterfactual_length_mismatches == 0
            and question_boundary_mismatches == 0
        ),
    }


def run_compact_bpe_audit(*, output_path: Path | None = None) -> dict[str, Any]:
    """Search, verify, and certify compact lossless BPE encodings on real `Qwen/Qwen3.5-4B @ 851bf6e8`."""
    t0 = time.monotonic()
    tok, tok_meta = load_real_qwen35_tokenizer()

    # Build representative real Stage 22A counterfactual state pairs across 3-slot, 4-slot, FULL/POWER/NULL/TEXT_STRUCT
    s1_sample = build_s22a_s1_pools("preflight", n_per_task=4, verify_oracles=True)
    s2_sample = build_s22a_s2_pools("preflight", n_per_flow=4, verify_oracles=True)
    nd_sample = build_s22a_b2_nondeg64_panel("preflight", n_roots=8, verify_oracles=True)

    cf_pairs: list[tuple[QuantizedOperatorState, QuantizedOperatorState]] = []
    extra_states: list[QuantizedOperatorState] = []
    for roots in list(s1_sample.values()) + list(s2_sample.values()):
        for r in roots:
            for mode in ("full", "power_68", "null_68", "text_struct"):
                cf_pairs.append(
                    (
                        extract_s20_operator_state(r.page_a, mode=mode),
                        extract_s20_operator_state(r.page_b, mode=mode),
                    )
                )
    for r in nd_sample:
        extra_states.append(extract_s20_operator_state(r.page, mode="full"))

    alpha_255, pair_merge_fails = discover_zero_merge_space_alpha_alphabet(tok, required_size=255)

    codecs = [
        build_space_alpha_bijective_63_codec(alpha_255, pairwise_merge_failures=pair_merge_fails),
        build_dense_offset_digit_131_codec(),
        build_piped_offset_digit_167_codec(),
        build_piped_signed_decimal_186_codec(),
    ]

    candidate_results = [
        verify_codec_exhaustively(
            tok,
            codec,
            counterfactual_state_pairs=cf_pairs,
            extra_states=extra_states,
        )
        for codec in codecs
    ]

    passed_cands = [c for c in candidate_results if c["passed"]]
    if not passed_cands:
        raise RuntimeError("No compact BPE candidate passed exhaustive verification!")
    # Pick strictly shortest verified candidate
    best = min(passed_cands, key=lambda c: c["signal_token_count_max"])

    certificate: dict[str, Any] = {
        "schema": "stage22a_compact_bpe_certificate_v1",
        "spec_id": S22A_SPEC_ID,
        "status": "PASS",
        "certified_future_ablation_only": True,
        "round1_gpu_locked_table_tokens": S22A_SIGNAL_TABLE_TOKEN_LEN_ROUND1,
        "repo_id": tok_meta["repo_id"],
        "tokenizer_revision": tok_meta["tokenizer_revision"],
        "tokenizer_class": tok_meta["tokenizer_class"],
        "tokenizer_vocab_size": tok_meta["tokenizer_vocab_size"],
        "chat_template_hash": tok_meta["chat_template_hash"],
        "tokenizer_json_sha256": tok_meta["tokenizer_json_sha256"],
        "selected_scheme": best["name"],
        "selected_description": best["description"],
        "field_value_count": best["field_value_count"],
        "field_token_width": best["field_token_width"],
        "roundtrip_exact": best["roundtrip_exact"],
        "boundary_merge_failures": best["boundary_merge_failures"],
        "signal_token_count_min": best["signal_token_count_min"],
        "signal_token_count_max": best["signal_token_count_max"],
        "baseline_352_token_len": best["baseline_352_token_len"],
        "compression_ratio": best["compression_ratio"],
        "counterfactual_length_mismatches": best["counterfactual_length_mismatches"],
        "question_boundary_mismatches": best["question_boundary_mismatches"],
        "space_alpha_255_token_ids_sha256": hashlib.sha256(
            ",".join(str(tid) for tid, _ in alpha_255).encode("ascii")
        ).hexdigest(),
        "space_alpha_255_sample_first_16": [s for _, s in alpha_255[:16]],
        "all_verified_candidates": candidate_results,
        "elapsed_seconds": round(time.monotonic() - t0, 3),
    }

    if output_path is not None:
        output_path.parent.mkdir(parents=True, exist_ok=True)
        raw = (json.dumps(certificate, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
        tmp = output_path.with_name(f".{output_path.name}.tmp")
        tmp.write_bytes(raw)
        os.replace(tmp, output_path)
    return certificate


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stage 22A Compact BPE Encoding Search & Certificate")
    parser.add_argument(
        "--output",
        type=Path,
        default=Path(__file__).resolve().parent / "results" / "compact_bpe_certificate.json",
        help="Output JSON path for compact_bpe_certificate.json",
    )
    args = parser.parse_args(argv)
    cert = run_compact_bpe_audit(output_path=args.output)
    print(
        f"[S22A compact_bpe_audit] status={cert['status']} selected={cert['selected_scheme']} "
        f"tokens={cert['signal_token_count_min']}..{cert['signal_token_count_max']} "
        f"(vs {cert['baseline_352_token_len']}, ratio={cert['compression_ratio']:.3f}x) "
        f"merges={cert['boundary_merge_failures']} cf_mismatch={cert['counterfactual_length_mismatches']} "
        f"q_mismatch={cert['question_boundary_mismatches']} elapsed={cert['elapsed_seconds']}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
