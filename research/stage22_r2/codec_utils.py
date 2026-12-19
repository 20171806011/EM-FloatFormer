"""Shared Stage 22 Round-2 codec, canonical-table parser, checkpoint & finite-JSON utilities."""
from __future__ import annotations

import contextlib
import hashlib
import json
import math
import os
from pathlib import Path
from typing import Any, Iterator

import torch

from research.stage20_rcg_rnd.data_s20 import (
    MAX_SLOTS,
    PAIR_INDICES,
    QuantizedOperatorState,
    _hash_state_rows,
    render_s20_struct_table,
    verify_lossless_24_to_307,
)
from research.stage20_rcg_rnd.lora_cache_s20 import (
    hash_lora_snapshot,
)
from research.stage22_host_1a import train_eval_s22a as _s22a_te
from research.stage22_host_1a_compact.compact_codec_s22c import (
    CompactCodecBundle,
    compact_signal_serializer_context,
    load_certified_compact_codec,
)

from . import S22R2_SUPPORTED_CODECS


def assert_all_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_all_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            assert_all_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")


def write_json_lf(path: Path, payload: dict[str, Any]) -> str:
    """Atomically write strictly finite, UTF-8 without BOM, pure-LF JSON."""
    assert_all_finite(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


def resolve_device_and_dtype(
    device: str | None,
    dtype_str: str | None,
    *,
    mock: bool,
) -> tuple[str, str]:
    eff_device = device if device is not None else ("cpu" if mock else "cuda")
    eff_dtype = dtype_str if dtype_str is not None else ("float32" if mock else "bfloat16")
    if mock and eff_device.startswith("cuda"):
        raise RuntimeError("--mock is strictly CPU-only and forbidden with CUDA")
    if (not mock) and eff_device.startswith("cuda") and eff_dtype != "bfloat16":
        raise RuntimeError(f"Stage 22 R2 locks real CUDA runs strictly to bfloat16 (got {eff_dtype!r})")
    return eff_device, eff_dtype


def validate_codec_name(codec_name: str) -> str:
    if codec_name not in S22R2_SUPPORTED_CODECS:
        raise ValueError(f"Unsupported codec {codec_name!r}; expected one of {S22R2_SUPPORTED_CODECS}")
    return codec_name


def load_optional_compact_codec(
    codec_name: str,
    *,
    tokenizer: Any | None = None,
    mock: bool = False,
) -> CompactCodecBundle | None:
    """Return `None` for `table_352`, or a fail-closed verified `CompactCodecBundle` for compact codecs."""
    validate_codec_name(codec_name)
    if codec_name == "table_352":
        return None
    return load_certified_compact_codec(
        codec_name,
        tokenizer=tokenizer,
        require_real_tokenizer=(not mock),
    )


def enforce_compact_token_len_flag(codec_name: str, *, mock: bool) -> bool:
    if codec_name == "table_352":
        return not mock
    return (not mock) or (codec_name == "dense_offset_digit_131")


@contextlib.contextmanager
def r2_signal_serializer_context(
    codec_name: str,
    *,
    codec_bundle: CompactCodecBundle | None,
    tokenizer: Any | None = None,
    mock: bool = False,
    stats: dict[str, int] | None = None,
) -> Iterator[dict[str, int]]:
    """Unified serializer context: no-op for `table_352`, fail-closed compact swap for 63/131 codecs."""
    validate_codec_name(codec_name)
    local_stats = stats if stats is not None else {"encode_calls": 0, "roundtrip_verified": 0, "token_len_checked": 0}
    local_stats.setdefault("encode_calls", 0)
    local_stats.setdefault("roundtrip_verified", 0)
    local_stats.setdefault("token_len_checked", 0)

    if codec_name == "table_352":
        yield local_stats
        return

    if codec_bundle is None or codec_bundle.name != codec_name:
        raise ValueError(f"Expected CompactCodecBundle for {codec_name!r}")

    enforce_len = enforce_compact_token_len_flag(codec_name, mock=mock)
    with compact_signal_serializer_context(
        codec_bundle,
        tokenizer=tokenizer,
        enforce_exact_token_len=enforce_len,
        stats=local_stats,
    ) as st_dict:
        yield st_dict


def render_signal_text_for_codec(
    state: QuantizedOperatorState,
    *,
    codec_name: str,
    codec_bundle: CompactCodecBundle | None,
) -> str:
    validate_codec_name(codec_name)
    if codec_name == "table_352":
        return render_s20_struct_table(state)
    if codec_bundle is None or codec_bundle.name != codec_name:
        raise ValueError(f"Missing CompactCodecBundle for {codec_name!r}")
    encoded = codec_bundle.codec.encode_state(state)
    dec_slots, dec_pairs = codec_bundle.codec.decode_state(encoded)
    if dec_slots != state.slot_rows or dec_pairs != state.pair_rows:
        raise RuntimeError(f"Compact roundtrip failure for codec={codec_name} state={state.state_sha256}")
    return encoded


def parse_canonical_s20_struct_table(
    table_text: str,
    *,
    mode: str = "full",
    detection_status: str = "OK",
) -> QuantizedOperatorState:
    """Fail-closed parser from canonical 352-token `B-Struct` table text back to `QuantizedOperatorState`.

    Asserts exact formatting, integer bounds, lossless 24->307 check, and byte-identical re-rendering.
    """
    lines = table_text.split("\n")
    if len(lines) != 12:
        raise RuntimeError(f"Canonical B-Struct table must have exactly 12 lines, got {len(lines)}")
    if lines[0] != "SLOTS (slot | valid | start_blk | p0_x100 | p1_x100):":
        raise RuntimeError(f"Unexpected SLOTS header: {lines[0]!r}")
    if lines[5] != (
        "PAIRS G(i,j)=conj(Si)*Sj (pair | valid | re_h0 | im_h0 | re_h1 | im_h1; scale=127, G(j,i)=conj(G(i,j))):"
    ):
        raise RuntimeError(f"Unexpected PAIRS header: {lines[5]!r}")

    slot_rows: list[tuple[int, int, int, int]] = []
    for s_idx in range(MAX_SLOTS):
        parts = [p.strip() for p in lines[1 + s_idx].split("|")]
        if len(parts) != 5 or parts[0] != f"S{s_idx}":
            raise RuntimeError(f"Malformed slot row {s_idx}: {lines[1 + s_idx]!r}")
        v = int(parts[1])
        sb = int(parts[2])
        p0 = int(parts[3])
        p1 = int(parts[4])
        if v not in (0, 1) or not (-1 <= sb <= 63) or not (0 <= p0 <= 9999) or not (0 <= p1 <= 9999):
            raise RuntimeError(f"Out-of-range slot row {s_idx}: {(v, sb, p0, p1)}")
        slot_rows.append((v, sb, p0, p1))

    pair_rows: list[tuple[int, int, int, int, int]] = []
    for p_idx, (i, j) in enumerate(PAIR_INDICES):
        parts = [p.strip() for p in lines[6 + p_idx].split("|")]
        if len(parts) != 6 or parts[0] != f"(S{i},S{j})":
            raise RuntimeError(f"Malformed pair row {p_idx}: {lines[6 + p_idx]!r}")
        v = int(parts[1])
        r0 = int(parts[2])
        m0 = int(parts[3])
        r1 = int(parts[4])
        m1 = int(parts[5])
        if v not in (0, 1) or any(not (-127 <= x <= 127) for x in (r0, m0, r1, m1)):
            raise RuntimeError(f"Out-of-range pair row {p_idx}: {(v, r0, m0, r1, m1)}")
        pair_rows.append((v, r0, m0, r1, m1))

    slots_t = tuple(slot_rows)
    pairs_t = tuple(pair_rows)
    st = QuantizedOperatorState(
        mode=mode,  # type: ignore[arg-type]
        detection_status=detection_status,  # type: ignore[arg-type]
        num_detected=sum(1 for row in slots_t if row[0] == 1),
        slot_rows=slots_t,
        pair_rows=pairs_t,
        state_sha256=_hash_state_rows(slots_t, pairs_t),
    )
    verify_lossless_24_to_307(st)
    re_rendered = render_s20_struct_table(st)
    if re_rendered != table_text:
        raise RuntimeError("Canonical B-Struct table parser roundtrip mismatch!")
    return st


def load_lora_checkpoint_any_format(
    ckpt_path: Path,
    *,
    expected_codec: str | None = None,
    expect_mock: bool | None = None,
) -> tuple[dict[str, torch.Tensor], dict[str, Any]]:
    """Load Stage 22A, Stage 22 Compact, Stage 22 R2, or flat LoRA checkpoint with SHA-256 & guard checks."""
    if not ckpt_path.is_file():
        raise FileNotFoundError(f"Checkpoint not found: {ckpt_path.name}")
    raw = torch.load(ckpt_path, map_location="cpu", weights_only=False)
    if not isinstance(raw, dict):
        raise RuntimeError(f"Corrupt checkpoint {ckpt_path.name}: expected dict, got {type(raw).__name__}")

    snap: dict[str, torch.Tensor] | None = None
    for key in ("lora_state", "lora_weights", "lora_state_dict", "state_dict", "weights"):
        cand = raw.get(key)
        if isinstance(cand, dict) and cand and all(torch.is_tensor(v) for v in cand.values()):
            snap = dict(cand)
            break
    if snap is None and raw and all(torch.is_tensor(v) for v in raw.values()):
        snap = dict(raw)
    if snap is None:
        raise RuntimeError(f"Could not locate tensor LoRA state dict inside {ckpt_path.name}")

    computed_sha = hash_lora_snapshot(snap)
    recorded_sha = raw.get("lora_sha256")
    if recorded_sha is not None and str(recorded_sha) != computed_sha:
        raise RuntimeError(f"Checkpoint lora_sha256 mismatch in {ckpt_path.name}")

    ckpt_codec = raw.get("codec_name")
    if expected_codec is not None and ckpt_codec is not None and str(ckpt_codec) != str(expected_codec):
        raise RuntimeError(
            f"Checkpoint codec mismatch in {ckpt_path.name}: ckpt={ckpt_codec!r} != expected={expected_codec!r}"
        )
    if expect_mock is not None and "is_mock" in raw and bool(raw["is_mock"]) != bool(expect_mock):
        raise RuntimeError(
            f"Checkpoint mock/real mismatch in {ckpt_path.name}: ckpt={raw['is_mock']} != expected={expect_mock}"
        )

    meta = {
        "ckpt_name": ckpt_path.name,
        "spec_id": raw.get("spec_id"),
        "stage": raw.get("stage"),
        "step": raw.get("step"),
        "total_steps": raw.get("total_steps"),
        "codec_name": ckpt_codec,
        "is_mock": raw.get("is_mock"),
        "lora_sha256": computed_sha,
        "source_checkpoint_sha256": raw.get("source_checkpoint_sha256"),
    }
    return snap, meta


__all__ = [
    "assert_all_finite",
    "enforce_compact_token_len_flag",
    "load_lora_checkpoint_any_format",
    "load_optional_compact_codec",
    "parse_canonical_s20_struct_table",
    "r2_signal_serializer_context",
    "render_signal_text_for_codec",
    "resolve_device_and_dtype",
    "validate_codec_name",
    "write_json_lf",
]
