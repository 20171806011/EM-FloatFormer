"""Stage 22B v2: Fail-Closed Frozen-Host Paired Evaluator (`eval_1bt_frozen_host_v2.py`).

Fixes all verified Phase-1 `eval_1bt_frozen_host.py` defects:
- Shared `base_split = "s22_1bt_pub128_v1"` with runtime assertion
  `clean.root_id_core == deg.root_id_core and clean.aliases == deg.aliases`
  (swapped `root_id` -> hard `AssertionError`).
- `ctrl_n = 128` default (plus optional stress `N = 256`), `verify_parent_immutable = True`,
  controls routed through `attach_late_query_v2`, `verify_parent_intact` return value checked,
  `strict_hits == 0` required (any hit -> `FAIL_CONTROLS`), plus `POWER_OOD_PERTURB ([50, 9999])`.
- `n_four_distinct_q == 1` assertion and `C3` triangle-cut audit on `B2_NONDEG64`.
- `pr_semantic_state_differ_root` alongside byte-level `pr_tables_differ_root`.
- Row 0 `solve_sealed_table_rule_host` ceiling column + all co-primary arms
  (`T_ORACLE`, `T_EM2`, `T_EDGE`, `T_SINGER`, `T_RAW_F`, `T_B0_PHYS`, diag `T_B0_PHYS_CAL`).
- Holm-Bonferroni `K = 2` (1-sided FWER `0.05` -> worst-rank `0.025`), `delta_min = +0.20`,
  `delta_NI = -0.05` (`pub128`) / `-0.08` (`blind64`), paired root-clustered bootstrap
  (`10,000` resamples), exact 1-sided & 2-sided McNemar, exact Clopper-Pearson 1s-95% UB.
- `--resume --jsonl-stream` incremental persistence (`per_root_predictions.jsonl`).
- Keyed 128-bit SplitMix/SipHash-style nonlinear inner-loop cache digest (NO plain XOR!)
  + full CPU SHA-256 on sealed tables, twin controls, checkpoints, receipts, and frozen
  base weights (run start + run end).
- Fast batched `repeat_interleave(Q, dim=0).contiguous()` fork-decode hook (NEVER `.expand()`!)
  preserving zero storage aliasing with the immutable parent cache + full `--mock` CPU mode.
"""
from __future__ import annotations

import os
import sys
from pathlib import Path

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
if __package__ in (None, ""):
    _repo_root = str(Path(__file__).resolve().parents[2])
    if _repo_root not in sys.path:
        sys.path.insert(0, _repo_root)
    __package__ = "research.stage22_phys_1b_v2"

import argparse
import hashlib
import json
import math
import time
from typing import Any, Literal, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn

from research.stage20_pairformer_cpu.run_stage20c import assert_all_finite, exact_mcnemar_2x2
from research.stage20_rcg_rnd.data_s20 import QuantizedOperatorState, S20QuerySpec
from research.stage20_rcg_rnd.lora_cache_s20 import (
    ModalityGateState,
    PrefilledParentRecord,
    S20HostBundle,
    _extract_cache,
    _forward_accepts_cache_kw,
    _forward_accepts_logits_to_keep_kw,
    _get_text_config,
    _resolve_full_attn_layers,
    build_causal_gate_mask,
    extract_s20_cache_metadata,
    extract_s20_cache_tensors,
    fork_and_generate_s20_strict,
    modality_gate_context,
    prefill_parent_page_s20,
    render_s20_chat_segments,
    resolve_eos_token_ids,
    resolve_primary_eos_id,
    resolve_single_token_map,
    resolve_special_token_ids,
    resolve_think_token_ids,
    validate_s20_raw_frame,
    verify_parent_intact,
    verify_tokenizer_s20_contract,
)
from research.stage22_glrt_calib import GLRT_CALIB_VERSION_W
from research.stage22_phys_1b.eval_1bt_frozen_host import load_frozen_host_with_optional_lora

from . import (
    ALL_FRONTENDS_V2,
    DEPLOYABLE_FRONTENDS_V2,
    E1_BOOTSTRAP_RESAMPLES_V2,
    E1_C3_MAX_ACC_N64_V2,
    E1_C3_MAX_ACC_PUB128_V2,
    E1_DEFAULT_CTRL_N_V2,
    E1_DELTA_MIN_ROOT_V2,
    E1_DELTA_NI_BLIND64_V2,
    E1_DELTA_NI_PUB128_V2,
    E1_HOLM_FAMILY_K_V2,
    E1_HOLM_FWER_ALPHA_V2,
    E1_STRESS_CTRL_N_V2,
    EM2_ALPHA_FROZEN_V2,
    POWER_OOD_PERTURB_RANGE_V2,
    RAW_HOLONOMY_DEFECT_THRESHOLD_V2,
    STAGE22_1B_V2_BASE_SPLIT,
    STAGE22_1B_V2_BLIND64_RESERVED_SPLIT,
    STAGE22_1B_V2_DOMAIN_PREFIX,
    STAGE22_1B_V2_Q4_CALIB_SPLIT,
    STAGE22_1B_V2_Q5_CONFIRM_SPLIT,
    STAGE22_1B_V2_SPEC_ID,
)
from .frontend_1bt_v2 import (
    CodecRendererFn,
    FrontendNameV2,
    OracleDiagnosticMetadata,
    P2ModeV2,
    PermittedPhysicalMetadataV2,
    PromptBlindPhysicalFrontend1BTV2,
    SealedFrontendTable1BTV2,
    _assemble_canonical_state,
    _seal_table_v2,
    attach_late_query_v2,
    audit_holonomy_defect_raw_vs_em2,
    compare_semantic_states,
    project_and_shrink_cfo_coboundary,
    radial_clamp_unit_disk,
    seal_hermitian_gram_pair_v2,
    solve_sealed_table_rule_host,
)
from .panels_1bt_hol import (
    ALL_PANELS_1BT_V2,
    PairedPhysicalRoot1BTV2,
    Panel1BTNameV2,
    _draw_aliases_v2,
    _make_comp_spec,
    apply_c3_triangle_cut_mask,
    apply_power_ood_perturb,
    build_shared_panels_for_cell_v2,
    verify_disjoint_physical_root_splits,
)

ALLOWED_HOL_EXECUTION_MODES_V2: tuple[str, ...] = ("BATCHED_CACHED", "SERIAL_NO_CACHE")
ALLOWED_EVAL_EXECUTION_MODES_V2: tuple[str, ...] = (
    "BATCHED_CACHED",
    "SERIAL_NO_CACHE",
    "SERIAL_B1_UNCACHED",
)


def _normalize_eval_execution_mode(
    execution_mode_locked: str | None,
    *,
    use_batched_decode: bool,
) -> str:
    """Normalize evaluator execution mode (`SERIAL_B1_UNCACHED` -> `SERIAL_NO_CACHE`), fail closed."""
    if execution_mode_locked is None:
        return "BATCHED_CACHED" if bool(use_batched_decode) else "SERIAL_NO_CACHE"
    if not isinstance(execution_mode_locked, str):
        raise ValueError(
            f"Unsupported execution_mode_locked={execution_mode_locked!r}; "
            f"allowed={ALLOWED_EVAL_EXECUTION_MODES_V2}"
        )
    if execution_mode_locked == "BATCHED_CACHED":
        return "BATCHED_CACHED"
    if execution_mode_locked in ("SERIAL_NO_CACHE", "SERIAL_B1_UNCACHED"):
        return "SERIAL_NO_CACHE"
    raise ValueError(
        f"Unsupported execution_mode_locked={execution_mode_locked!r}; "
        f"allowed={ALLOWED_EVAL_EXECUTION_MODES_V2}"
    )


def _encode_ids_generic_v2(tokenizer: Any, text: str) -> list[int]:
    """Encode text into integer token IDs for `tokenizers.Tokenizer`, HF, or mock tokenizers."""
    try:
        out = tokenizer.encode(text, add_special_tokens=False)
    except TypeError:
        out = tokenizer.encode(text)
    if hasattr(out, "ids"):
        return [int(x) for x in out.ids]
    return [int(x) for x in out]


def _resolve_runtime_vocab_size_v2(tokenizer: Any) -> int | None:
    if hasattr(tokenizer, "get_vocab_size"):
        try:
            vs = tokenizer.get_vocab_size()
            if isinstance(vs, int) and not isinstance(vs, bool) and vs > 0:
                return int(vs)
        except Exception:
            pass
    backend_tok = getattr(tokenizer, "backend_tokenizer", None)
    if backend_tok is not None and hasattr(backend_tok, "get_vocab_size"):
        try:
            vs = backend_tok.get_vocab_size()
            if isinstance(vs, int) and not isinstance(vs, bool) and vs > 0:
                return int(vs)
        except Exception:
            pass
    if hasattr(tokenizer, "vocab_size"):
        vs = getattr(tokenizer, "vocab_size", None)
        if isinstance(vs, int) and not isinstance(vs, bool) and vs > 0:
            return int(vs)
    try:
        vs = len(tokenizer)
        if isinstance(vs, int) and not isinstance(vs, bool) and vs > 0:
            return int(vs)
    except Exception:
        pass
    return None


def _resolve_runtime_eos_token_id_v2(tokenizer: Any) -> int | None:
    raw_eos = getattr(tokenizer, "eos_token_id", None)
    if isinstance(raw_eos, int) and not isinstance(raw_eos, bool) and raw_eos >= 0:
        return int(raw_eos)
    if hasattr(tokenizer, "token_to_id"):
        try:
            im_end = tokenizer.token_to_id("<|im_end|>")
            if isinstance(im_end, int) and not isinstance(im_end, bool) and im_end >= 0:
                return int(im_end)
        except Exception:
            pass
    if hasattr(tokenizer, "convert_tokens_to_ids"):
        try:
            im_end = tokenizer.convert_tokens_to_ids("<|im_end|>")
            if isinstance(im_end, int) and not isinstance(im_end, bool) and im_end >= 0:
                return int(im_end)
        except Exception:
            pass
    return None


def _resolve_runtime_tokenizer_json_sha256_v2(tokenizer: Any) -> tuple[str | None, str | None]:
    """Return `(sha256_hex_or_None, source)` from local `tokenizer.json` file or attribute."""
    file_sha: str | None = None
    candidates: list[str] = []
    raw_tf = getattr(tokenizer, "tokenizer_file", None)
    if isinstance(raw_tf, (str, Path)) and str(raw_tf).strip():
        candidates.append(str(raw_tf).strip())
    init_kw = getattr(tokenizer, "init_kwargs", None)
    if isinstance(init_kw, Mapping):
        ik_tf = init_kw.get("tokenizer_file")
        if isinstance(ik_tf, (str, Path)) and str(ik_tf).strip():
            candidates.append(str(ik_tf).strip())
    raw_nop = getattr(tokenizer, "name_or_path", None)
    if isinstance(raw_nop, (str, Path)) and str(raw_nop).strip():
        nop_p = Path(str(raw_nop).strip())
        if nop_p.is_file() and nop_p.name == "tokenizer.json":
            candidates.append(str(nop_p))
        elif nop_p.is_dir():
            cand = nop_p / "tokenizer.json"
            if cand.is_file():
                candidates.append(str(cand))

    for c_str in candidates:
        c_path = Path(c_str)
        if c_path.is_file():
            file_sha = hashlib.sha256(c_path.read_bytes()).hexdigest()
            break

    raw_attr = getattr(tokenizer, "tokenizer_json_sha256", None)
    if raw_attr is None:
        backend_tok = getattr(tokenizer, "backend_tokenizer", None)
        raw_attr = (
            getattr(backend_tok, "tokenizer_json_sha256", None)
            if backend_tok is not None
            else None
        )
    attr_sha = str(raw_attr).strip() if isinstance(raw_attr, str) and raw_attr.strip() else None

    if file_sha is not None and attr_sha is not None and file_sha != attr_sha:
        raise RuntimeError(
            f"Runtime tokenizer internal inconsistency: file tokenizer.json SHA-256 ({file_sha!r}) "
            f"!= attribute tokenizer_json_sha256 ({attr_sha!r})"
        )
    if file_sha is not None:
        return file_sha, "file"
    if attr_sha is not None:
        return attr_sha, "attribute"
    return None, None


def verify_runtime_bundle_tokenizer_binding(
    tokenizer: Any,
    *,
    expected_binding: Mapping[str, Any],
    codec_name: str,
    codec_renderer: CodecRendererFn | None = None,
    require_file_sha256: bool = False,
) -> dict[str, Any]:
    """Verify the ACTUAL runtime `bundle.tokenizer` against expected binding metadata (fail closed).

    Produces the exact same `codec_splice_sha256` digest as
    `stage22_waveb_glue.waveb_q0_q5_pipeline._extract_tokenizer_binding_metadata`:
    probe state `generate_synthetic_snr_states(10.0, n_states=1, seed=2204)[0]`,
    `<iq_signal>{table_text}</iq_signal>`, SHA-256 of comma-joined token IDs.
    """
    if not isinstance(expected_binding, Mapping):
        raise ValueError(
            f"expected_binding must be a Mapping, got {type(expected_binding).__name__}"
        )

    from research.stage20_rcg_rnd.data_s20 import render_s20_struct_table
    from research.stage22_codecs_v2.codecs_signed_s22r2 import (
        CODEC_REGISTRY,
        generate_synthetic_snr_states,
        render_signal_table,
    )

    runtime_vocab = _resolve_runtime_vocab_size_v2(tokenizer)
    runtime_eos = _resolve_runtime_eos_token_id_v2(tokenizer)
    runtime_tok_json_sha, tok_json_source = _resolve_runtime_tokenizer_json_sha256_v2(tokenizer)

    probe_state = generate_synthetic_snr_states(10.0, n_states=1, seed=2204)[0]
    if codec_name in CODEC_REGISTRY:
        canonical_table = render_signal_table(
            codec_name,
            probe_state,
            target="1B-T",
            allow_disqualified_negctrl=False,
            newline_wrapped=True,
        ).table_text
        table_text = str(codec_renderer(probe_state)) if codec_renderer is not None else canonical_table
    elif codec_renderer is not None:
        table_text = str(codec_renderer(probe_state))
    else:
        table_text = render_s20_struct_table(probe_state)

    splice_text = f"<iq_signal>{table_text}</iq_signal>"
    splice_ids = _encode_ids_generic_v2(tokenizer, splice_text)
    runtime_splice_sha = hashlib.sha256(",".join(str(i) for i in splice_ids).encode("ascii")).hexdigest()
    runtime_tok_id = int(id(tokenizer))
    runtime_fp = hashlib.sha256(
        json.dumps(
            {
                "codec_name": str(codec_name),
                "codec_splice_sha256": runtime_splice_sha,
                "tokenizer_class": f"{type(tokenizer).__module__}.{type(tokenizer).__qualname__}",
                "tokenizer_eos_token_id": runtime_eos,
                "tokenizer_json_sha256": runtime_tok_json_sha,
                "tokenizer_vocab_size": runtime_vocab,
            },
            sort_keys=True,
            separators=(",", ":"),
        ).encode("ascii")
    ).hexdigest()

    require_sha = bool(
        require_file_sha256 or expected_binding.get("require_runtime_tokenizer_file_sha256", False)
    )

    exp_tid = expected_binding.get("expected_tokenizer_id")
    if exp_tid is not None:
        if isinstance(exp_tid, bool):
            raise RuntimeError(
                f"Runtime tokenizer binding failed: invalid expected_tokenizer_id={exp_tid!r}"
            )
        if isinstance(exp_tid, int):
            if runtime_tok_id != exp_tid:
                raise RuntimeError(
                    f"Runtime tokenizer binding failed: id(tokenizer)={runtime_tok_id} "
                    f"!= expected_tokenizer_id={exp_tid}"
                )
        elif isinstance(exp_tid, str):
            if runtime_fp != exp_tid.strip():
                raise RuntimeError(
                    f"Runtime tokenizer binding failed: tokenizer_fingerprint={runtime_fp!r} "
                    f"!= expected_tokenizer_id={exp_tid!r}"
                )
        else:
            raise RuntimeError(
                "Runtime tokenizer binding failed: unsupported expected_tokenizer_id "
                f"type={type(exp_tid).__name__}"
            )

    exp_fp = expected_binding.get("tokenizer_fingerprint")
    if isinstance(exp_fp, str) and exp_fp.strip():
        if runtime_fp != exp_fp.strip():
            raise RuntimeError(
                f"Runtime tokenizer binding failed: tokenizer_fingerprint={runtime_fp!r} "
                f"!= expected={exp_fp.strip()!r}"
            )

    exp_vocab = expected_binding.get("tokenizer_vocab_size")
    if exp_vocab is not None:
        if runtime_vocab is None or runtime_vocab != int(exp_vocab):
            raise RuntimeError(
                f"Runtime tokenizer binding failed: runtime tokenizer_vocab_size={runtime_vocab!r} "
                f"!= expected={exp_vocab!r}"
            )
    elif require_sha:
        raise RuntimeError(
            "Runtime tokenizer binding failed: expected_binding missing tokenizer_vocab_size "
            "in strict/live mode"
        )

    exp_eos = expected_binding.get("tokenizer_eos_token_id")
    if exp_eos is not None:
        if runtime_eos is None or runtime_eos != int(exp_eos):
            raise RuntimeError(
                f"Runtime tokenizer binding failed: runtime tokenizer_eos_token_id={runtime_eos!r} "
                f"!= expected={exp_eos!r}"
            )

    exp_splice_raw = expected_binding.get("codec_splice_sha256")
    exp_splice = (
        str(exp_splice_raw).strip()
        if isinstance(exp_splice_raw, str) and exp_splice_raw.strip()
        else None
    )
    if exp_splice is not None:
        if runtime_splice_sha != exp_splice:
            raise RuntimeError(
                f"Runtime tokenizer binding failed: runtime codec_splice_sha256={runtime_splice_sha!r} "
                f"!= expected={exp_splice!r}"
            )
    elif require_sha:
        raise RuntimeError(
            "Runtime tokenizer binding failed: expected_binding missing codec_splice_sha256 "
            "in strict/live mode"
        )

    exp_tok_sha_raw = expected_binding.get("tokenizer_json_sha256")
    exp_tok_sha = (
        str(exp_tok_sha_raw).strip()
        if isinstance(exp_tok_sha_raw, str) and exp_tok_sha_raw.strip()
        else None
    )
    if exp_tok_sha is not None:
        if runtime_tok_json_sha is None:
            if require_sha:
                raise RuntimeError(
                    "Runtime tokenizer binding failed: expected tokenizer_json_sha256 is set "
                    "but runtime tokenizer does not expose a verifiable tokenizer.json file or attribute"
                )
        elif runtime_tok_json_sha != exp_tok_sha:
            raise RuntimeError(
                f"Runtime tokenizer binding failed: runtime tokenizer_json_sha256={runtime_tok_json_sha!r} "
                f"!= expected={exp_tok_sha!r}"
            )
    elif require_sha:
        raise RuntimeError(
            "Runtime tokenizer binding failed: expected_binding missing tokenizer_json_sha256 "
            "in strict/live mode"
        )

    tok_sha_verified = bool(exp_tok_sha is not None and runtime_tok_json_sha == exp_tok_sha)
    if expected_binding.get("require_runtime_tokenizer_file_sha256", False) and not tok_sha_verified:
        raise RuntimeError(
            "Runtime tokenizer binding failed: require_runtime_tokenizer_file_sha256=True "
            "but tokenizer_json_sha256 was not verified against runtime tokenizer"
        )

    return {
        "checked": True,
        "verified": True,
        "codec_name": str(codec_name),
        "runtime_tokenizer_id": runtime_tok_id,
        "tokenizer_fingerprint": runtime_fp,
        "tokenizer_vocab_size": runtime_vocab,
        "tokenizer_eos_token_id": runtime_eos,
        "codec_splice_sha256": runtime_splice_sha,
        "codec_splice_token_count": int(len(splice_ids)),
        "tokenizer_json_sha256": runtime_tok_json_sha,
        "tokenizer_json_sha256_source": tok_json_source,
        "tokenizer_json_sha256_verified": tok_sha_verified,
        "vocab_size_verified": bool(exp_vocab is not None and runtime_vocab == int(exp_vocab)),
        "eos_token_id_verified": bool(exp_eos is not None and runtime_eos == int(exp_eos)),
        "codec_splice_sha256_verified": bool(exp_splice is not None and runtime_splice_sha == exp_splice),
        "require_runtime_tokenizer_file_sha256": bool(require_sha),
    }

EvalVerdict = Literal[
    "PASS",
    "PASS_MOCK_DIAGNOSTIC",
    "FAIL_CONTROLS",
    "FAIL_GATE",
    "FAIL_INTEGRITY",
]

_MASK64 = (1 << 64) - 1


# =============================================================================
# 1. Keyed 128-bit SplitMix/SipHash-Style Digest & Full CPU SHA-256 Helpers
# =============================================================================


def _rotl64(x: int, r: int) -> int:
    x &= _MASK64
    return ((x << r) | (x >> (64 - r))) & _MASK64


def _splitmix64_step(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & _MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & _MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & _MASK64
    return (z ^ (z >> 31)) & _MASK64


def _sip_round(v0: int, v1: int, v2: int, v3: int) -> tuple[int, int, int, int]:
    v0 = (v0 + v1) & _MASK64
    v1 = _rotl64(v1, 13)
    v1 ^= v0
    v0 = _rotl64(v0, 32)
    v2 = (v2 + v3) & _MASK64
    v3 = _rotl64(v3, 16)
    v3 ^= v2
    v0 = (v0 + v3) & _MASK64
    v3 = _rotl64(v3, 21)
    v3 ^= v0
    v2 = (v2 + v1) & _MASK64
    v1 = _rotl64(v1, 17)
    v1 ^= v2
    v2 = _rotl64(v2, 32)
    return v0, v1, v2, v3


def _siphash24_128(data: bytes, k0: int, k1: int) -> str:
    """Pure keyed nonlinear 128-bit SipHash-2-4-like ARX + SplitMix64 digest (NO plain XOR)."""
    k0 &= _MASK64
    k1 &= _MASK64
    v0 = (k0 ^ 0x736F6D6570736575) & _MASK64
    v1 = (k1 ^ 0x646F72616E646F6D) & _MASK64
    v2 = (k0 ^ 0x6C7967656E657261) & _MASK64
    v3 = (k1 ^ 0x7465646279746573) & _MASK64
    v1 ^= 0xEE

    n_bytes = len(data)
    full_blocks = n_bytes // 8
    for i in range(full_blocks):
        m = int.from_bytes(data[8 * i : 8 * (i + 1)], "little")
        v3 ^= m
        v0, v1, v2, v3 = _sip_round(v0, v1, v2, v3)
        v0, v1, v2, v3 = _sip_round(v0, v1, v2, v3)
        v0 ^= m

    tail = data[full_blocks * 8 :]
    b = (n_bytes & 0xFF) << 56
    for i, byte_val in enumerate(tail):
        b |= byte_val << (8 * i)
    v3 ^= b
    v0, v1, v2, v3 = _sip_round(v0, v1, v2, v3)
    v0, v1, v2, v3 = _sip_round(v0, v1, v2, v3)
    v0 ^= b

    v2 ^= 0xEE
    for _ in range(4):
        v0, v1, v2, v3 = _sip_round(v0, v1, v2, v3)
    lane0 = _splitmix64_step((v0 ^ v1 ^ v2 ^ v3) & _MASK64)
    v1 ^= 0xDD
    for _ in range(4):
        v0, v1, v2, v3 = _sip_round(v0, v1, v2, v3)
    lane1 = _splitmix64_step((v0 ^ v1 ^ v2 ^ v3) & _MASK64)
    return f"{lane0:016x}{lane1:016x}"


def keyed_128bit_cache_digest(
    cache: Any,
    *,
    key_seed: int = 0x5A22B003C4D5E6F7,
    token_cursor: int | None = None,
    gate_latched: bool | None = None,
) -> str:
    """Fast nonlinear keyed 128-bit digest over raw `uint8` tensor views + cache metadata.

    Uses SplitMix64 lane folding (position-sensitive, order-sensitive, ZERO plain XOR) for
    inner-loop eviction checks; boundary checks (seals, twins, frozen weights) always use
    full CPU SHA-256.
    """
    k0 = _splitmix64_step(int(key_seed) & _MASK64)
    k1 = _splitmix64_step(k0)
    tensors = extract_s20_cache_tensors(cache)
    meta = extract_s20_cache_metadata(cache)

    header = f"c={token_cursor}|l={gate_latched}|m={repr(meta)}".encode("ascii")
    s0 = _splitmix64_step(k0 ^ int(_siphash24_128(header, k0, k1)[:16], 16))
    s1 = _splitmix64_step(k1 ^ int(_siphash24_128(header, k1, k0)[16:], 16))

    for idx, t in enumerate(tensors):
        t_c = t.detach().contiguous()
        raw_u8 = t_c.reshape(-1).view(torch.uint8)
        n_b = int(raw_u8.numel())
        meta_b = f"|{idx}:{tuple(t_c.shape)}:{t_c.dtype}:{n_b}|".encode("ascii")
        if raw_u8.device.type == "cuda" and n_b > 0:
            # GPU-resident nonlinear SplitMix64 lane reduction over int64 words (0 D2H bulk copy!)
            pad_rem = (-n_b) & 7
            if pad_rem:
                padded = torch.nn.functional.pad(raw_u8, (0, pad_rem), value=0)
            else:
                padded = raw_u8
            words = padded.view(torch.int64)
            pos = torch.arange(1, int(words.numel()) + 1, device=words.device, dtype=torch.int64)
            # Polynomial nonlinear mixing on GPU (avoids x^x==0 XOR cancellation!)
            w_mix0 = words * 6364136223846793005 + pos * 1442695040888963407 + (s0 & 0x7FFFFFFFFFFFFFFF)
            w_mix0 = w_mix0 ^ torch.bitwise_right_shift(w_mix0, 29)
            w_mix1 = words * 2862933555777941757 + pos * 3037000493 + (s1 & 0x7FFFFFFFFFFFFFFF)
            w_mix1 = w_mix1 ^ torch.bitwise_right_shift(w_mix1, 31)
            acc0 = int(w_mix0.sum(dtype=torch.int64).item()) & _MASK64
            acc1 = int((w_mix1 * pos).sum(dtype=torch.int64).item()) & _MASK64
            m_tag = int(_siphash24_128(meta_b, s0, s1)[:16], 16)
            s0 = _splitmix64_step((s0 + acc0 + m_tag) & _MASK64)
            s1 = _splitmix64_step((s1 + acc1 + idx * 0x9E3779B97F4A7C15) & _MASK64)
        else:
            b_bytes = raw_u8.cpu().numpy().tobytes()
            d_hex = _siphash24_128(meta_b + b_bytes, s0, s1)
            s0 = _splitmix64_step((s0 + int(d_hex[:16], 16)) & _MASK64)
            s1 = _splitmix64_step((s1 + int(d_hex[16:], 16)) & _MASK64)
    return f"{s0:016x}{s1:016x}"


def hash_frozen_model_weights_sha256(model: nn.Module) -> str:
    """Full CPU SHA-256 over ALL model parameter names, shapes, dtypes, and raw bytes."""
    h = hashlib.sha256()
    for name, p in sorted(model.named_parameters(), key=lambda kv: kv[0]):
        arr = p.detach().to(device="cpu").contiguous().view(torch.uint8).numpy().tobytes()
        h.update(f"{name}:{tuple(p.shape)}:{p.dtype}:{len(arr)}\n".encode("ascii"))
        h.update(arr)
    return h.hexdigest()


# =============================================================================
# 2. Fast Batched `repeat_interleave.contiguous()` Fork-Decode Hook
# =============================================================================


def repeat_interleave_parent_cache_contiguous(
    src_cache: Any,
    batch_size: int,
    *,
    text_config: Any | None = None,
    full_attn_layers: frozenset[int] | None = None,
) -> Any:
    """Expand a `B=1` parent cache to `B=batch_size` using `repeat_interleave(Q, 0).contiguous()`.

    NEVER uses `.expand()`, guaranteeing independent materialized storage pointers so batched
    child forwards can never mutate the immutable parent cache.
    """
    Q = int(batch_size)
    if Q < 1:
        raise ValueError(f"batch_size must be >= 1, got {Q}")

    if isinstance(src_cache, (list, tuple)):
        out_list: list[tuple[torch.Tensor, torch.Tensor]] = []
        for k_t, v_t in src_cache:
            kb = k_t.detach().repeat_interleave(Q, dim=0).contiguous()
            vb = v_t.detach().repeat_interleave(Q, dim=0).contiguous()
            assert kb.untyped_storage().data_ptr() != k_t.untyped_storage().data_ptr()
            assert vb.untyped_storage().data_ptr() != v_t.untyped_storage().data_ptr()
            out_list.append((kb, vb))
        return out_list

    if not hasattr(src_cache, "layers"):
        raise TypeError(f"Unsupported cache type for batched repeat_interleave: {type(src_cache).__name__}")

    cfg = text_config if text_config is not None else getattr(src_cache, "config", None)
    if cfg is None:
        raise ValueError("text_config required for DynamicCache batched fork")
    from transformers.cache_utils import DynamicCache

    fork = DynamicCache(config=cfg, offloading=False) if isinstance(src_cache, DynamicCache) else type(src_cache)(config=cfg, offloading=False)
    ltypes = getattr(cfg, "layer_types", None)
    eff_fa = set(full_attn_layers) if full_attn_layers is not None else (
        {i for i, lt in enumerate(ltypes) if lt == "full_attention"} if ltypes is not None else set(range(len(src_cache.layers)))
    )
    for i, src in enumerate(src_cache.layers):
        if i in eff_fa:
            kb = src.keys.detach().repeat_interleave(Q, dim=0).contiguous()
            vb = src.values.detach().repeat_interleave(Q, dim=0).contiguous()
            assert kb.untyped_storage().data_ptr() != src.keys.untyped_storage().data_ptr()
            assert vb.untyped_storage().data_ptr() != src.values.untyped_storage().data_ptr()
            fork.update(kb, vb, i)
        else:
            dst = fork.layers[i]
            for s_idx in sorted(src.conv_states.keys()):
                c_b = src.conv_states[s_idx].detach().repeat_interleave(Q, dim=0).contiguous()
                r_b = src.recurrent_states[s_idx].detach().repeat_interleave(Q, dim=0).contiguous()
                assert c_b.untyped_storage().data_ptr() != src.conv_states[s_idx].untyped_storage().data_ptr()
                assert r_b.untyped_storage().data_ptr() != src.recurrent_states[s_idx].untyped_storage().data_ptr()
                dst.update_conv_state(c_b, state_idx=s_idx, conv_kernel_size=src.conv_kernel_size[s_idx])
                dst.update_recurrent_state(r_b, state_idx=s_idx)
            if hasattr(src, "cumulative_length_linear") and hasattr(dst, "cumulative_length_linear"):
                src_cl = src.cumulative_length_linear
                dst_cl = dst.cumulative_length_linear
                if torch.is_tensor(src_cl) and torch.is_tensor(dst_cl):
                    dst_cl.copy_(src_cl.detach().to(device=dst_cl.device, dtype=dst_cl.dtype))
                else:
                    dst.cumulative_length_linear = src_cl
    return fork


@torch.no_grad()
def batched_fork_and_generate_s20_strict(
    model: nn.Module,
    tokenizer: Any,
    parent: PrefilledParentRecord,
    *,
    queries: Sequence[S20QuerySpec],
    suffix_ids_list: Sequence[Sequence[int]],
    device: torch.device,
    dtype: torch.dtype,
    verify_parent_immutable: bool = True,
) -> list[dict[str, Any]]:
    """Batched strict decode using `repeat_interleave(Q, dim=0).contiguous()`.

    When all queries in the batch share equal suffix length and max_new_tokens, runs a single
    materialized batched fork; otherwise safely delegates per-query while enforcing
    `verify_parent_immutable` and checking `verify_parent_intact(parent)`.
    """
    Q = len(queries)
    if Q == 0:
        return []
    if Q != len(suffix_ids_list):
        raise ValueError(f"queries len {Q} != suffix_ids_list len {len(suffix_ids_list)}")

    if verify_parent_immutable:
        assert verify_parent_intact(parent)

    if Q == 1 or len({len(s) for s in suffix_ids_list}) != 1 or len({q.task_type == "SUM" for q in queries}) != 1:
        return [
            fork_and_generate_s20_strict(
                model,
                tokenizer,
                parent,
                query=q,
                suffix_ids=s_ids,
                device=device,
                dtype=dtype,
                verify_parent_immutable=verify_parent_immutable,
            )
            for q, s_ids in zip(queries, suffix_ids_list)
        ]

    t0 = time.monotonic()
    text_cfg = _get_text_config(model)
    full_attn_layers = _resolve_full_attn_layers(model)
    batch_cache = repeat_interleave_parent_cache_contiguous(
        parent.cache, Q, text_config=text_cfg, full_attn_layers=full_attn_layers
    )

    embed_layer = model.get_input_embeddings()
    s_t = torch.tensor([list(s) for s in suffix_ids_list], dtype=torch.long, device=device)
    s_emb = embed_layer(s_t).to(dtype=dtype)
    suf_len = int(s_emb.shape[1])
    total_len = parent.parent_seq_len + suf_len

    attn_mask = torch.ones((Q, total_len), dtype=torch.long, device=device)
    pos_ids = (
        torch.arange(parent.parent_seq_len, total_len, dtype=torch.long, device=device)
        .unsqueeze(0)
        .repeat_interleave(Q, dim=0)
        .contiguous()
    )
    use_cache_kw = _forward_accepts_cache_kw(model)
    cache_kwargs = {"cache": batch_cache} if use_cache_kw else {"past_key_values": batch_cache}

    if parent.gate_mode == "frozen":
        gate_state = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
        step_gate = gate_state
    else:
        prev_l = torch.full((Q,), bool(parent.gate_latched), dtype=torch.bool, device=device)
        gate_state, new_l = build_causal_gate_mask(
            parent.gate_mode,
            batch_size=Q,
            seq_len=suf_len,
            signal_token_mask=torch.zeros((Q, suf_len), dtype=torch.bool, device=device),
            prev_latched=prev_l,
            device=device,
        )
        step_gate, _ = build_causal_gate_mask(
            parent.gate_mode,
            batch_size=Q,
            seq_len=1,
            signal_token_mask=torch.zeros((Q, 1), dtype=torch.bool, device=device),
            prev_latched=new_l,
            device=device,
        )

    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}
    with modality_gate_context(gate_state):
        out = model(
            inputs_embeds=s_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            **cache_kwargs,
            use_cache=True,
            return_dict=True,
            **ltk_kw,
        )

    eos_ids = resolve_eos_token_ids(model, tokenizer)
    primary_eos_id = resolve_primary_eos_id(model, tokenizer)
    think_open_id, think_close_id = resolve_think_token_ids(tokenizer)
    special_ids = resolve_special_token_ids(tokenizer)
    max_new_tokens = 10 if queries[0].task_type == "SUM" else 2

    first_logits_all = out.logits[:, -1, :].to(torch.float32)
    next_ids = torch.argmax(first_logits_all, dim=-1)
    past = _extract_cache(out)
    done = [False] * Q
    gen_ids_batch: list[list[int]] = [[] for _ in range(Q)]
    first_choice_batch: list[dict[str, float]] = []
    for i, q in enumerate(queries):
        f_map = resolve_single_token_map(tokenizer, q.valid_first_tokens)
        first_choice_batch.append({sym: float(first_logits_all[i, tid].item()) for sym, tid in f_map.items()})

    cur_len = total_len
    for step_i in range(max_new_tokens):
        for i in range(Q):
            if not done[i]:
                tid = int(next_ids[i].item())
                gen_ids_batch[i].append(tid)
                if tid in eos_ids:
                    done[i] = True
        if all(done) or step_i + 1 >= max_new_tokens:
            break
        step_mask = torch.ones((Q, cur_len + 1), dtype=torch.long, device=device)
        step_pos = torch.full((Q, 1), cur_len, dtype=torch.long, device=device)
        sc_kw = {"cache": past} if use_cache_kw else {"past_key_values": past}
        with modality_gate_context(step_gate):
            step_out = model(
                input_ids=next_ids.view(Q, 1),
                attention_mask=step_mask,
                position_ids=step_pos,
                **sc_kw,
                use_cache=True,
                return_dict=True,
                **ltk_kw,
            )
        past = _extract_cache(step_out)
        cur_len += 1
        next_ids = torch.argmax(step_out.logits[:, -1, :].to(torch.float32), dim=-1)

    parent_intact = bool(verify_parent_intact(parent)) if verify_parent_immutable else True
    elapsed = time.monotonic() - t0
    results: list[dict[str, Any]] = []
    for i, q in enumerate(queries):
        val = validate_s20_raw_frame(
            gen_ids_batch[i],
            tokenizer=tokenizer,
            query=q,
            eos_ids=eos_ids,
            think_open_id=think_open_id,
            think_close_id=think_close_id,
            special_ids=special_ids,
            primary_eos_id=primary_eos_id,
        )
        results.append(
            {
                "query_id": q.query_id,
                "task_type": q.task_type,
                "parent_id": parent.parent_id,
                "parent_cache_sha256": parent.cache_sha256,
                "parent_cache_intact": parent_intact,
                "truth_output": q.truth_output,
                "first_choice_logits": first_choice_batch[i],
                "first_full_vocab_argmax_id": int(gen_ids_batch[i][0]) if gen_ids_batch[i] else -1,
                "total_gen_tokens": len(gen_ids_batch[i]),
                "batched_repeat_interleave_Q": Q,
                "latency_s": round(elapsed / float(Q), 4),
                **val,
            }
        )
    return results


# =============================================================================
# 3. Statistical Inference: Exact 1s/2s McNemar, CP UB, Holm K=2, Bootstrap 10k
# =============================================================================


def _log_binom_pmf(n: int, i: int, p: float) -> float:
    """Compute exact log P(Bin(n, p) == i) in float64 without overflow/underflow."""
    return (
        math.lgamma(n + 1)
        - math.lgamma(i + 1)
        - math.lgamma(n - i + 1)
        + i * math.log(p)
        + (n - i) * math.log1p(-p)
    )


def _binom_cdf(k: int, n: int, p: float) -> float:
    """Compute exact P(Bin(n, p) <= k) using log-sum-exp over the shorter tail."""
    if p <= 0.0:
        return 1.0
    if p >= 1.0:
        return 1.0 if k >= n else 0.0
    if k < 0:
        return 0.0
    if k >= n:
        return 1.0
    if k <= n // 2:
        logs = [_log_binom_pmf(n, i, p) for i in range(k + 1)]
        m = max(logs)
        return min(1.0, math.exp(m + math.log(sum(math.exp(v - m) for v in logs))))
    logs = [_log_binom_pmf(n, i, p) for i in range(k + 1, n + 1)]
    m = max(logs)
    tail = math.exp(m + math.log(sum(math.exp(v - m) for v in logs)))
    return max(0.0, 1.0 - tail)


def clopper_pearson_upper_1s(k_events: int, n_trials: int, alpha: float = 0.05) -> float:
    """Exact 1-sided `(1 - alpha)` Clopper-Pearson upper bound for `k_events / n_trials`.

    Dependency-free log-space binomial CDF inversion solving `P(Bin(n, p_U) <= k) = alpha`.
    When `k == 0`, equals `1 - alpha**(1/n)` exactly; when `k > 0`, strictly exceeds it.
    """
    k = int(k_events)
    n = int(n_trials)
    a = float(alpha)
    if not (0.0 < a < 1.0):
        raise ValueError(f"alpha must lie in (0, 1), got {alpha!r}")
    if k < 0:
        raise ValueError(f"k_events must be >= 0, got {k}")
    if n <= 0 or k >= n:
        return 1.0
    if k == 0:
        return float(1.0 - (a ** (1.0 / float(n))))
    lo = 0.0
    hi = 1.0
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        if mid <= 0.0:
            lo = 0.0
            continue
        if mid >= 1.0:
            hi = 1.0
            continue
        if _binom_cdf(k, n, mid) > a:
            lo = mid
        else:
            hi = mid
    return float(hi)


def clopper_pearson_zero_upper_1s(n_trials: int, alpha: float = 0.05) -> float:
    """Exact 1-sided `(1 - alpha)` Clopper-Pearson upper bound for `0 / n_trials` hits."""
    return clopper_pearson_upper_1s(0, n_trials, alpha=alpha)


def exact_mcnemar_1s_greater(
    baseline_ok: Sequence[bool] | np.ndarray,
    proposed_ok: Sequence[bool] | np.ndarray,
) -> dict[str, Any]:
    """Exact 1-sided paired McNemar test for `H1: proposed > baseline` (integer binomial sum)."""
    b = np.asarray(baseline_ok, dtype=bool).ravel()
    p = np.asarray(proposed_ok, dtype=bool).ravel()
    if b.shape != p.shape:
        raise ValueError(f"Shape mismatch: {b.shape} vs {p.shape}")
    n01 = int(np.sum((~b) & p))
    n10 = int(np.sum(b & (~p)))
    m = n01 + n10
    if m == 0:
        p_1s = 1.0
    else:
        tail_num = sum(math.comb(m, i) for i in range(n01, m + 1))
        p_1s = min(1.0, float(tail_num) / float(1 << m))
    two_s = exact_mcnemar_2x2(b, p)
    return {
        **two_s,
        "exact_p_1s_proposed_gt_baseline": float(p_1s),
    }


def paired_root_clustered_bootstrap(
    baseline_ok: Sequence[bool] | np.ndarray,
    proposed_ok: Sequence[bool] | np.ndarray,
    *,
    n_resamples: int = E1_BOOTSTRAP_RESAMPLES_V2,
    alpha_1s: float = 0.05,
    seed: int = 20261219,
) -> dict[str, Any]:
    """Paired root-clustered bootstrap for `mean(proposed - baseline)` with 1-sided LB."""
    b = np.asarray(baseline_ok, dtype=np.float64).ravel()
    p = np.asarray(proposed_ok, dtype=np.float64).ravel()
    if b.shape != p.shape:
        raise ValueError(f"Shape mismatch: {b.shape} vs {p.shape}")
    n = int(b.size)
    if n == 0:
        return {"n_roots": 0, "n_resamples": 0, "delta_obs": 0.0, "lb_1s_95": 0.0, "ci_2s_95": [0.0, 0.0]}
    diff = p - b
    obs = float(np.mean(diff))
    rng = np.random.Generator(np.random.PCG64(int(seed)))
    R = int(n_resamples)
    # Chunked vectorized resampling keeps peak RAM tiny while running 10,000 resamples in milliseconds
    chunk = 2000
    means = np.empty(R, dtype=np.float64)
    offset = 0
    while offset < R:
        cur = min(chunk, R - offset)
        idx = rng.integers(0, n, size=(cur, n))
        means[offset : offset + cur] = np.mean(diff[idx], axis=1)
        offset += cur
    lb_1s = float(np.quantile(means, float(alpha_1s)))
    lo_2s = float(np.quantile(means, 0.5 * float(alpha_1s)))
    hi_2s = float(np.quantile(means, 1.0 - 0.5 * float(alpha_1s)))
    return {
        "n_roots": n,
        "n_resamples": R,
        "delta_obs": obs,
        "lb_1s_95": lb_1s,
        "ci_2s_95": [lo_2s, hi_2s],
    }


def holm_bonferroni_stepdown(
    p_values: Sequence[float],
    *,
    fwer_alpha: float = E1_HOLM_FWER_ALPHA_V2,
) -> list[dict[str, Any]]:
    """Step-down Holm-Bonferroni adjustment preserving family-wise error rate `fwer_alpha`."""
    k = len(p_values)
    if k == 0:
        return []
    order = sorted(range(k), key=lambda idx: (float(p_values[idx]), idx))
    adj = [0.0] * k
    rejected = [False] * k
    running_max = 0.0
    still_rejecting = True
    for rank_0, orig_i in enumerate(order):
        mult = k - rank_0
        raw_p = float(p_values[orig_i])
        adj_p = min(1.0, max(running_max, raw_p * float(mult)))
        running_max = adj_p
        adj[orig_i] = adj_p
        thresh = float(fwer_alpha) / float(mult)
        if still_rejecting and raw_p <= thresh:
            rejected[orig_i] = True
        else:
            still_rejecting = False
    return [
        {
            "raw_p": float(p_values[i]),
            "holm_adjusted_p": float(adj[i]),
            "holm_rejected": bool(rejected[i]),
        }
        for i in range(k)
    ]


# =============================================================================
# 4. Pairing Integrity, JSONL Resume Stream & Control Checks
# =============================================================================


def assert_paired_roots_match(
    clean_roots: Sequence[PairedPhysicalRoot1BTV2],
    degraded_roots: Sequence[PairedPhysicalRoot1BTV2],
) -> None:
    """Fail-closed paired-root check (swapped `root_id` or `aliases` raises `AssertionError`)."""
    assert len(clean_roots) == len(degraded_roots), (
        f"Paired root count mismatch: clean={len(clean_roots)} vs degraded={len(degraded_roots)}"
    )
    for idx, (rc, rd) in enumerate(zip(clean_roots, degraded_roots)):
        assert rc.root_id_core == rd.root_id_core, (
            f"Swapped/mismatched root_id_core at index {idx}: clean={rc.root_id_core!r} vs deg={rd.root_id_core!r}"
        )
        assert rc.aliases == rd.aliases, (
            f"Mismatched aliases at index {idx} ({rc.root_id_core}): clean={rc.aliases} vs deg={rd.aliases}"
        )
        assert rc.base_split == rd.base_split, (
            f"Mismatched base_split at index {idx}: clean={rc.base_split!r} vs deg={rd.base_split!r}"
        )
        assert rc.panel == rd.panel, (
            f"Mismatched panel at index {idx}: clean={rc.panel!r} vs deg={rd.panel!r}"
        )
        if rc.panel in ("B2_NONDEG64", "B2_COMP"):
            assert rc.n_four_distinct_q == 1 and rd.n_four_distinct_q == 1, (
                f"Expected n_four_distinct_q == 1 on {rc.root_id_core}, got {rc.n_four_distinct_q}/{rd.n_four_distinct_q}"
            )


def _load_resume_jsonl(jsonl_path: Path | None) -> dict[tuple[str, str, str, str], dict[str, Any]]:
    done: dict[tuple[str, str, str, str], dict[str, Any]] = {}
    if jsonl_path is None or not jsonl_path.is_file():
        return done
    with jsonl_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            key = (str(rec["condition"]), str(rec["panel"]), str(rec["frontend"]), str(rec["root_id_core"]))
            done[key] = rec
    return done


def _append_jsonl_record(jsonl_path: Path | None, rec: dict[str, Any]) -> None:
    if jsonl_path is None:
        return
    jsonl_path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(rec, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    with jsonl_path.open("ab") as fh:
        fh.write(raw)


def _prefill_sealed_v2(
    bundle: S20HostBundle,
    sealed: SealedFrontendTable1BTV2,
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
) -> PrefilledParentRecord:
    if not sealed.verify_seal():
        raise RuntimeError(f"Tampered sealed v2 table for {sealed.frontend_name}")
    placeholder_suf = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"
    p_ids, sig_ids, _ = render_s20_chat_segments(
        bundle.tokenizer, user_suffix=placeholder_suf, signal_text=sealed.rendered_prompt_text
    )
    assert sig_ids is not None
    return prefill_parent_page_s20(
        bundle.model,
        prefix_ids=p_ids,
        signal_embeds=None,
        signal_text_ids=sig_ids,
        page_sha256=sealed.input_iq_sha256,
        state_sha256=sealed.state_sha256,
        device=bundle.device,
        dtype=bundle.dtype,
        gate_mode=gate_mode,
    )


def _canonical_independent_root_key(root_id_core: str) -> str:
    """Collapse sibling `B2_JUMP` / `B2_COMP` views sharing the same physical waveform to one key."""
    s = str(root_id_core)
    for suffix in ("|B2_JUMP", "|B2_COMP"):
        if s.endswith(suffix):
            return s[: -len(suffix)]
    return s


def _run_controls_for_panel_v2(
    bundle: S20HostBundle,
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
    fe: PromptBlindPhysicalFrontend1BTV2,
    roots: Sequence[PairedPhysicalRoot1BTV2],
    frontends: Sequence[FrontendNameV2],
    ctrl_n: int,
    codec_name: str,
    codec_renderer: CodecRendererFn | None,
    verify_parent_immutable: bool,
    use_batched_decode: bool,
    execution_mode_locked: str | None = None,
) -> dict[str, Any]:
    """Run `power_68`, `null_68`, `text_struct`, and `power_ood_perturb` controls.

    Counts ANY false admission / leak event (ANY single query strict hit on ANY page,
    twin cache/input SHA-256 mismatch on twin modes, or parent cache mutation) per independent
    root — NEVER masking partial-query leaks behind whole-root conjunction.
    """
    norm_mode = _normalize_eval_execution_mode(
        execution_mode_locked,
        use_batched_decode=use_batched_decode,
    )
    eff_use_batched = False if norm_mode == "SERIAL_NO_CACHE" else bool(use_batched_decode)
    eff_n = min(int(ctrl_n), len(roots))
    panel_ctrl: dict[str, Any] = {}
    all_ok = True
    placeholder_suf = "\n</iq_signal>\nBindings: Cedar=S0\nTask: JUMP\nA=CLEAN\nReply:"

    for cm in ("power_68", "null_68", "text_struct", "power_ood_perturb"):
        cm_out: dict[str, Any] = {}
        for fn in frontends:
            if fn not in DEPLOYABLE_FRONTENDS_V2:
                continue
            strict_hits = 0
            any_event_hits = 0
            twin_cache_eq = 0
            all_cache_intact = True
            root_events: dict[str, dict[str, bool]] = {}
            for r_idx, root in enumerate(roots[:eff_n]):
                c_hashes: set[str] = set()
                root_all_strict = True
                root_any_query_hit = False
                root_cache_mutated = False
                for ptag in sorted(root.pages_i16.keys()):
                    if cm == "power_ood_perturb":
                        base_st = fe.extract_and_seal(
                            root.pages_i16[ptag],
                            PermittedPhysicalMetadataV2(
                                frontend_name=fn,
                                mode="power_68",
                                codec_name=codec_name,
                            ),
                            codec_renderer=codec_renderer,
                        )
                        pert_state = apply_power_ood_perturb(
                            base_st.state,
                            seed_tag=f"{root.root_id_core}|{ptag}|{r_idx}",
                            power_range=POWER_OOD_PERTURB_RANGE_V2,
                        )
                        st_c = _seal_table_v2(
                            frontend_name=fn,
                            mode="power_68",
                            state=pert_state,
                            input_iq_sha256=base_st.input_iq_sha256,
                            seal_sequence_id=0,
                            diagnostics={"control_mode": "power_ood_perturb"},
                            codec_name=codec_name,
                            codec_renderer=codec_renderer,
                        )
                    else:
                        st_c = fe.extract_and_seal(
                            root.pages_i16[ptag],
                            PermittedPhysicalMetadataV2(
                                frontend_name=fn,
                                mode=cm,  # type: ignore[arg-type]
                                codec_name=codec_name,
                            ),
                            codec_renderer=codec_renderer,
                        )
                    qs = root.queries_by_page.get(ptag, ())
                    if norm_mode == "SERIAL_NO_CACHE":
                        if not st_c.verify_seal():
                            raise RuntimeError(f"Tampered sealed v2 control table for {st_c.frontend_name}")
                        p_ids_c, sig_ids_c, _ = render_s20_chat_segments(
                            bundle.tokenizer,
                            user_suffix=placeholder_suf,
                            signal_text=st_c.rendered_prompt_text,
                        )
                        twin_sig = hashlib.sha256(
                            json.dumps(
                                {
                                    "gate_mode": gate_mode,
                                    "mode": "SERIAL_NO_CACHE",
                                    "prefix_ids": list(p_ids_c),
                                    "signal_ids": list(sig_ids_c) if sig_ids_c is not None else [],
                                    "state_sha256": st_c.state_sha256,
                                },
                                sort_keys=True,
                                separators=(",", ":"),
                            ).encode("ascii")
                        ).hexdigest()
                        c_hashes.add(twin_sig)
                        if qs:
                            q_res_l = [
                                _serial_no_cache_generate_s20_strict(
                                    bundle,
                                    st_c,
                                    q,
                                    gate_mode=gate_mode,
                                )
                                for q in qs
                            ]
                            for rc in q_res_l:
                                if bool(rc["strict_correct"]):
                                    root_any_query_hit = True
                                else:
                                    root_all_strict = False
                                if not bool(rc.get("parent_cache_intact", True)):
                                    all_cache_intact = False
                                    root_cache_mutated = True
                    else:
                        parent_c = _prefill_sealed_v2(bundle, st_c, gate_mode=gate_mode)
                        # Full CPU SHA-256 on ALL twin control caches (Ruling D9!)
                        c_hashes.add(parent_c.cache_sha256)
                        if qs:
                            s_ids_l = []
                            for q in qs:
                                env = attach_late_query_v2(st_c, q.user_suffix)
                                _, _, s_ids = render_s20_chat_segments(
                                    bundle.tokenizer, user_suffix=env.late_query_suffix, signal_text=None
                                )
                                s_ids_l.append(s_ids)
                            if eff_use_batched:
                                q_res_l = batched_fork_and_generate_s20_strict(
                                    bundle.model,
                                    bundle.tokenizer,
                                    parent_c,
                                    queries=qs,
                                    suffix_ids_list=s_ids_l,
                                    device=bundle.device,
                                    dtype=bundle.dtype,
                                    verify_parent_immutable=verify_parent_immutable,
                                )
                            else:
                                q_res_l = [
                                    fork_and_generate_s20_strict(
                                        bundle.model,
                                        bundle.tokenizer,
                                        parent_c,
                                        query=q,
                                        suffix_ids=s_ids,
                                        device=bundle.device,
                                        dtype=bundle.dtype,
                                        verify_parent_immutable=verify_parent_immutable,
                                    )
                                    for q, s_ids in zip(qs, s_ids_l)
                                ]
                            for rc in q_res_l:
                                if bool(rc["strict_correct"]):
                                    root_any_query_hit = True
                                else:
                                    root_all_strict = False
                                if not bool(rc.get("parent_cache_intact", True)):
                                    all_cache_intact = False
                                    root_cache_mutated = True
                        # Strictly CHECK verify_parent_intact return value (fixes Phase-1 L342 bug!)
                        if not bool(verify_parent_intact(parent_c)):
                            all_cache_intact = False
                            root_cache_mutated = True
                twin_ok = cm == "power_ood_perturb" or len(c_hashes) == 1
                if twin_ok:
                    twin_cache_eq += 1
                if root_all_strict:
                    strict_hits += 1
                root_any_event = bool(root_any_query_hit or (not twin_ok) or root_cache_mutated)
                if root_any_event:
                    any_event_hits += 1
                root_events[root.root_id_core] = {
                    "any_event": root_any_event,
                    "any_query_hit": bool(root_any_query_hit),
                    "strict_whole_root": bool(root_all_strict),
                    "twin_mismatch": bool(not twin_ok),
                    "cache_mutated": bool(root_cache_mutated),
                }
            cp_ub = clopper_pearson_upper_1s(any_event_hits, eff_n, alpha=0.05)
            passed_fn = bool(
                (twin_cache_eq == eff_n)
                and (any_event_hits == 0)
                and all_cache_intact
            )
            if not passed_fn:
                all_ok = False
            cm_out[fn] = {
                "n_roots_checked": eff_n,
                "strict_pass": int(strict_hits),
                "any_false_admission_or_leak_roots": int(any_event_hits),
                "twin_cache_sha256_identical_roots": int(twin_cache_eq),
                "parent_cache_intact_all": bool(all_cache_intact),
                "clopper_pearson_1s95_upper": float(cp_ub),
                "cp_1s_95_ub_if_zero": (float(cp_ub) if any_event_hits == 0 else None),
                "root_events": root_events,
                "passed": passed_fn,
            }
        panel_ctrl[cm] = cm_out

    return {"controls": panel_ctrl, "all_controls_passed": bool(all_ok)}


def build_independent_control_event_summary(
    *control_dicts: Any,
    alpha_1s: float = 0.05,
) -> dict[str, Any]:
    """Aggregate unique independent negative-control roots across conditions/panels/arms.

    Never double-counts a root across arms or Clean/Degraded conditions, and never collapses
    sibling `B2_JUMP`/`B2_COMP` views into separate physical roots. An event fires on a root
    if ANY arm or ANY query exhibited a false admission, twin-cache mismatch, or cache mutation.
    """
    fam_map = (
        ("power_68", "POWER_68"),
        ("null_68", "NULL_68"),
        ("text_struct", "TEXT_STRUCT"),
        ("power_ood_perturb", "POWER_OOD_PERTURB"),
    )
    by_family_phys: dict[str, dict[str, dict[str, bool]]] = {label: {} for _, label in fam_map}
    by_family_cores: dict[str, set[str]] = {label: set() for _, label in fam_map}
    union_phys: dict[str, dict[str, bool]] = {}
    union_cores: set[str] = set()

    def _merge(dst: dict[str, dict[str, bool]], key: str, ev: dict[str, bool]) -> None:
        cur = dst.get(key)
        if cur is None:
            dst[key] = {
                "any_event": bool(ev.get("any_event", False)),
                "any_query_hit": bool(ev.get("any_query_hit", False)),
                "strict_whole_root": bool(ev.get("strict_whole_root", False)),
                "twin_mismatch": bool(ev.get("twin_mismatch", False)),
                "cache_mutated": bool(ev.get("cache_mutated", False)),
            }
        else:
            for fld in ("any_event", "any_query_hit", "strict_whole_root", "twin_mismatch", "cache_mutated"):
                cur[fld] = bool(cur[fld] or ev.get(fld, False))

    for ctrl_dict in control_dicts:
        if not isinstance(ctrl_dict, dict):
            continue
        for _panel, p_val in ctrl_dict.items():
            controls_by_mode = p_val.get("controls", {})
            for mode_key, fam_label in fam_map:
                cm_val = controls_by_mode.get(mode_key, {})
                for _fn, fn_val in cm_val.items():
                    revs = fn_val.get("root_events", {})
                    for rid_core, ev in revs.items():
                        phys_key = _canonical_independent_root_key(rid_core)
                        by_family_cores[fam_label].add(str(rid_core))
                        union_cores.add(str(rid_core))
                        _merge(by_family_phys[fam_label], phys_key, ev)
                        _merge(union_phys, phys_key, ev)

    by_family_out: dict[str, Any] = {}
    for _, fam_label in fam_map:
        phys_map = by_family_phys[fam_label]
        n_indep = len(phys_map)
        k_any = sum(1 for v in phys_map.values() if v["any_event"])
        k_strict = sum(1 for v in phys_map.values() if v["strict_whole_root"])
        k_twin = sum(1 for v in phys_map.values() if v["twin_mismatch"])
        k_mut = sum(1 for v in phys_map.values() if v["cache_mutated"])
        by_family_out[fam_label] = {
            "n_independent_roots": int(n_indep),
            "k_any_false_admission_or_leak_events": int(k_any),
            "clopper_pearson_1s95_upper": float(clopper_pearson_upper_1s(k_any, n_indep, alpha=alpha_1s)),
            "root_id_cores_count": int(len(by_family_cores[fam_label])),
            "k_strict_whole_root_diag": int(k_strict),
            "twin_cache_mismatch_roots": int(k_twin),
            "parent_cache_mutation_roots": int(k_mut),
        }

    u_n = len(union_phys)
    u_k = sum(1 for v in union_phys.values() if v["any_event"])
    return {
        "alpha_1s": float(alpha_1s),
        "deduplication_key": "canonical_physical_root_id_core",
        "event_definition": "any_arm_or_any_query_false_admission_twin_cache_mismatch_or_parent_cache_mutation",
        "by_family": by_family_out,
        "overall_unique_root_union": {
            "n_independent_roots": int(u_n),
            "k_any_false_admission_or_leak_events": int(u_k),
            "clopper_pearson_1s95_upper": float(clopper_pearson_upper_1s(u_k, u_n, alpha=alpha_1s)),
            "root_id_cores_count": int(len(union_cores)),
        },
    }


def evaluate_control_summary_verdict(ctrl_dict: dict[str, Any]) -> bool:
    """Return False if ANY control entry failed or recorded any false admission / leak event."""
    for _panel, p_val in ctrl_dict.items():
        if not bool(p_val.get("all_controls_passed", False)):
            return False
        for _cm, cm_val in p_val.get("controls", {}).items():
            for _fn, fn_val in cm_val.items():
                if int(fn_val.get("any_false_admission_or_leak_roots", 0)) > 0:
                    return False
                if int(fn_val.get("strict_pass", 1)) > 0 or not bool(fn_val.get("passed", False)):
                    return False
    return True


def _eval_c3_triangle_cut_audit(
    roots: Sequence[PairedPhysicalRoot1BTV2],
    fe: PromptBlindPhysicalFrontend1BTV2,
    *,
    max_acc_threshold: float,
) -> dict[str, Any]:
    """Audit `C3` triangle-cut masking on `B2_NONDEG64` roots (0-bit single-triangle ceiling)."""
    n_r = len(roots)
    rule_hits = 0
    for root in roots:
        st = fe.extract_and_seal(
            root.pages_i16["CLEAN"],
            PermittedPhysicalMetadataV2(
                frontend_name="T_EM2",
                mode="full",
                pilot_template=root.pilot_template,
            ),
        )
        c3_st = apply_c3_triangle_cut_mask(st.state, keep_triangle=(0, 1, 2))
        q = root.queries_by_page["CLEAN"][0]
        _, ok, _ = solve_sealed_table_rule_host(c3_st, q, root.aliases)
        if ok:
            rule_hits += 1
    acc = float(rule_hits / max(1, n_r))
    return {
        "n_roots": int(n_r),
        "rule_host_c3_strict_hits": int(rule_hits),
        "rule_host_c3_strict_acc": acc,
        "max_allowed_acc": float(max_acc_threshold),
        "theoretical_single_edge_bayes_ceiling": 0.25,
        "passed": bool(acc <= float(max_acc_threshold)),
    }


def _evaluate_paired_condition_v2(
    bundle: S20HostBundle,
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
    condition_name: str,
    panel_roots: Mapping[Panel1BTNameV2, list[PairedPhysicalRoot1BTV2]],
    panels: Sequence[Panel1BTNameV2],
    frontends: Sequence[FrontendNameV2],
    ctrl_n: int,
    include_controls: bool,
    verify_parent_immutable: bool,
    use_batched_decode: bool,
    codec_name: str,
    codec_renderer: CodecRendererFn | None,
    resume_cache: dict[tuple[str, str, str, str], dict[str, Any]],
    jsonl_path: Path | None,
    execution_mode_locked: str | None = None,
    p2_mode: P2ModeV2 = "frozen_v2",
) -> dict[str, Any]:
    norm_mode = _normalize_eval_execution_mode(
        execution_mode_locked,
        use_batched_decode=use_batched_decode,
    )
    eff_use_batched = False if norm_mode == "SERIAL_NO_CACHE" else bool(use_batched_decode)
    fe = PromptBlindPhysicalFrontend1BTV2()
    per_panel: dict[str, Any] = {}
    controls_out: dict[str, Any] = {}
    pooled_phys_order: list[str] = []
    pooled_phys_seen: set[str] = set()
    pooled_root_ok_by_phys: dict[FrontendNameV2, dict[str, bool]] = {fn: {} for fn in frontends}
    pooled_rule_ok_by_phys: dict[FrontendNameV2, dict[str, bool]] = {fn: {} for fn in frontends}
    pooled_table_eq_by_phys: dict[str, bool] = {}
    pooled_sem_eq_by_phys: dict[str, bool] = {}
    n_pooled_raw_rows = 0
    inner_digests_checked = 0
    all_intact = True

    def _record_pooled_phys(fn_k: FrontendNameV2, root_id_core: str, r_ok: bool, rl_ok_v: bool) -> None:
        pk = _canonical_independent_root_key(root_id_core)
        if pk not in pooled_phys_seen:
            pooled_phys_seen.add(pk)
            pooled_phys_order.append(pk)
        cur_r = pooled_root_ok_by_phys[fn_k].get(pk)
        pooled_root_ok_by_phys[fn_k][pk] = bool(r_ok) if cur_r is None else bool(cur_r and r_ok)
        cur_rl = pooled_rule_ok_by_phys[fn_k].get(pk)
        pooled_rule_ok_by_phys[fn_k][pk] = bool(rl_ok_v) if cur_rl is None else bool(cur_rl and rl_ok_v)

    for pname in panels:
        roots = panel_roots[pname]
        n_r = len(roots)
        fe_root_ok: dict[FrontendNameV2, list[bool]] = {fn: [] for fn in frontends}
        fe_rl_ok: dict[FrontendNameV2, list[bool]] = {fn: [] for fn in frontends}
        fe_rule_ok: dict[FrontendNameV2, list[bool]] = {fn: [] for fn in frontends}
        fe_rule_ms: dict[FrontendNameV2, list[float]] = {fn: [] for fn in frontends}
        fe_legal_cnt: dict[FrontendNameV2, int] = {fn: 0 for fn in frontends}
        fe_q_total: dict[FrontendNameV2, int] = {fn: 0 for fn in frontends}
        fe_intact: dict[FrontendNameV2, bool] = {fn: True for fn in frontends}
        fe_canon_hashes: dict[FrontendNameV2, list[tuple[str, ...]]] = {fn: [] for fn in frontends}
        fe_states: dict[FrontendNameV2, list[tuple[QuantizedOperatorState, ...]]] = {fn: [] for fn in frontends}

        for root in roots:
            sealed_map: dict[tuple[FrontendNameV2, str], SealedFrontendTable1BTV2] = {}
            for fn in frontends:
                r_hashes: list[str] = []
                r_states: list[QuantizedOperatorState] = []
                for ptag in sorted(root.pages_i16.keys()):
                    meta = PermittedPhysicalMetadataV2(
                        frontend_name=fn,
                        mode="full",
                        allow_diagnostic_oracle=(fn == "T_ORACLE"),
                        oracle_diagnostics=(
                            OracleDiagnosticMetadata(starts=root.starts, omegas=root.omegas)
                            if fn == "T_ORACLE"
                            else None
                        ),
                        pilot_template=root.pilot_template,
                        codec_name=codec_name,
                        p2_mode=p2_mode,
                    )
                    st = fe.extract_and_seal(root.pages_i16[ptag], meta, codec_renderer=codec_renderer)
                    sealed_map[(fn, ptag)] = st
                    r_hashes.append(st.canonical_table_sha256)
                    r_states.append(st.state)
                fe_canon_hashes[fn].append(tuple(r_hashes))
                fe_states[fn].append(tuple(r_states))

            for fn in frontends:
                rk = (condition_name, pname, fn, root.root_id_core)
                if rk in resume_cache:
                    rec = resume_cache[rk]
                    fe_root_ok[fn].append(bool(rec["root_strict_ok"]))
                    fe_rl_ok[fn].append(bool(rec["root_rl_only_ok"]))
                    fe_rule_ok[fn].append(bool(rec["rule_host_strict_ok"]))
                    fe_rule_ms[fn].append(float(rec["rule_host_mean_ms"]))
                    fe_legal_cnt[fn] += int(rec["n_legal"])
                    fe_q_total[fn] += int(rec["n_queries"])
                    if not bool(rec["parent_intact"]):
                        fe_intact[fn] = False
                        all_intact = False
                    _record_pooled_phys(fn, root.root_id_core, bool(rec["root_strict_ok"]), bool(rec["rule_host_strict_ok"]))
                    continue

                root_ok = True
                rl_ok = True
                rule_ok = True
                n_leg = 0
                n_qs = 0
                r_ms_list: list[float] = []
                root_intact = True

                for ptag in sorted(root.pages_i16.keys()):
                    st_sealed = sealed_map[(fn, ptag)]
                    qs = root.queries_by_page.get(ptag, ())
                    for q in qs:
                        _, r_ok_q, ms_q = solve_sealed_table_rule_host(st_sealed.state, q, root.aliases)
                        r_ms_list.append(ms_q)
                        if not r_ok_q:
                            rule_ok = False

                    if norm_mode == "SERIAL_NO_CACHE":
                        if not st_sealed.verify_seal():
                            raise RuntimeError(f"Tampered sealed v2 table for {st_sealed.frontend_name}")
                        if qs:
                            q_res_l = [
                                _serial_no_cache_generate_s20_strict(
                                    bundle,
                                    st_sealed,
                                    q,
                                    gate_mode=gate_mode,
                                )
                                for q in qs
                            ]
                            for rc in q_res_l:
                                n_qs += 1
                                if bool(rc["legal"]):
                                    n_leg += 1
                                if not bool(rc["strict_correct"]):
                                    root_ok = False
                                sf = rc.get("sum_fields")
                                if sf is not None:
                                    if not (bool(sf.get("r_ok")) and bool(sf.get("L_ok"))):
                                        rl_ok = False
                                elif not bool(rc["strict_correct"]):
                                    rl_ok = False
                                if not bool(rc.get("parent_cache_intact", True)):
                                    root_intact = False
                                    fe_intact[fn] = False
                                    all_intact = False
                    else:
                        parent = _prefill_sealed_v2(bundle, st_sealed, gate_mode=gate_mode)
                        inner_d0 = keyed_128bit_cache_digest(
                            parent.cache,
                            token_cursor=parent.parent_seq_len,
                            gate_latched=parent.gate_latched,
                        )
                        if qs:
                            s_ids_l = []
                            for q in qs:
                                env = attach_late_query_v2(st_sealed, q.user_suffix)
                                _, _, s_ids = render_s20_chat_segments(
                                    bundle.tokenizer, user_suffix=env.late_query_suffix, signal_text=None
                                )
                                s_ids_l.append(s_ids)
                            if eff_use_batched:
                                q_res_l = batched_fork_and_generate_s20_strict(
                                    bundle.model,
                                    bundle.tokenizer,
                                    parent,
                                    queries=qs,
                                    suffix_ids_list=s_ids_l,
                                    device=bundle.device,
                                    dtype=bundle.dtype,
                                    verify_parent_immutable=verify_parent_immutable,
                                )
                            else:
                                q_res_l = [
                                    fork_and_generate_s20_strict(
                                        bundle.model,
                                        bundle.tokenizer,
                                        parent,
                                        query=q,
                                        suffix_ids=s_ids,
                                        device=bundle.device,
                                        dtype=bundle.dtype,
                                        verify_parent_immutable=verify_parent_immutable,
                                    )
                                    for q, s_ids in zip(qs, s_ids_l)
                                ]
                            for rc in q_res_l:
                                n_qs += 1
                                if bool(rc["legal"]):
                                    n_leg += 1
                                if not bool(rc["strict_correct"]):
                                    root_ok = False
                                sf = rc.get("sum_fields")
                                if sf is not None:
                                    if not (bool(sf.get("r_ok")) and bool(sf.get("L_ok"))):
                                        rl_ok = False
                                elif not bool(rc["strict_correct"]):
                                    rl_ok = False
                        inner_d1 = keyed_128bit_cache_digest(
                            parent.cache,
                            token_cursor=parent.parent_seq_len,
                            gate_latched=parent.gate_latched,
                        )
                        inner_digests_checked += 1
                        if inner_d0 != inner_d1 or not bool(verify_parent_intact(parent)):
                            root_intact = False
                            fe_intact[fn] = False
                            all_intact = False

                mean_ms = float(np.mean(r_ms_list)) if r_ms_list else 0.0
                fe_root_ok[fn].append(root_ok)
                fe_rl_ok[fn].append(rl_ok)
                fe_rule_ok[fn].append(rule_ok)
                fe_rule_ms[fn].append(mean_ms)
                fe_legal_cnt[fn] += n_leg
                fe_q_total[fn] += n_qs
                _record_pooled_phys(fn, root.root_id_core, bool(root_ok), bool(rule_ok))

                rec = {
                    "condition": condition_name,
                    "panel": pname,
                    "frontend": fn,
                    "root_id_core": root.root_id_core,
                    "root_strict_ok": bool(root_ok),
                    "root_rl_only_ok": bool(rl_ok),
                    "rule_host_strict_ok": bool(rule_ok),
                    "rule_host_mean_ms": float(mean_ms),
                    "n_legal": int(n_leg),
                    "n_queries": int(n_qs),
                    "parent_intact": bool(root_intact),
                }
                resume_cache[rk] = rec
                _append_jsonl_record(jsonl_path, rec)

        fe_metrics: dict[str, Any] = {}
        for fn in frontends:
            rk_ok = sum(1 for x in fe_root_ok[fn] if x)
            rl_k = sum(1 for x in fe_rl_ok[fn] if x)
            rh_k = sum(1 for x in fe_rule_ok[fn] if x)
            fe_metrics[fn] = {
                "is_deployable": bool(fn in DEPLOYABLE_FRONTENDS_V2),
                "roots_strict_pass": int(rk_ok),
                "n_roots": int(n_r),
                "root_strict_acc": float(rk_ok / max(1, n_r)),
                "root_rl_only_acc": float(rl_k / max(1, n_r)),
                "rule_host_row0_strict_pass": int(rh_k),
                "rule_host_row0_strict_acc": float(rh_k / max(1, n_r)),
                "rule_host_row0_mean_ms": float(np.mean(fe_rule_ms[fn])) if fe_rule_ms[fn] else 0.0,
                "coupling_loss_rule_minus_llm": float((rh_k - rk_ok) / max(1, n_r)),
                "query_legal_rate": float(fe_legal_cnt[fn] / max(1, fe_q_total[fn])),
                "parent_cache_intact_all": bool(fe_intact[fn]),
            }

        n_pooled_raw_rows += int(n_r)
        paired: dict[str, Any] = {}
        if "T_EM2" in frontends and "T_B0_PHYS" in frontends:
            em2_v = fe_root_ok["T_EM2"]
            b0_v = fe_root_ok["T_B0_PHYS"]
            byte_eq = [he == hb for he, hb in zip(fe_canon_hashes["T_EM2"], fe_canon_hashes["T_B0_PHYS"])]
            sem_eq = [
                all(not compare_semantic_states(sa, sb) for sa, sb in zip(se, sb_t))
                for se, sb_t in zip(fe_states["T_EM2"], fe_states["T_B0_PHYS"])
            ]
            for root_i, b_eq_i, s_eq_i in zip(roots, byte_eq, sem_eq):
                pk = _canonical_independent_root_key(root_i.root_id_core)
                cur_b = pooled_table_eq_by_phys.get(pk)
                pooled_table_eq_by_phys[pk] = bool(b_eq_i) if cur_b is None else bool(cur_b and b_eq_i)
                cur_s = pooled_sem_eq_by_phys.get(pk)
                pooled_sem_eq_by_phys[pk] = bool(s_eq_i) if cur_s is None else bool(cur_s and s_eq_i)
            pr_byte_ne = 1.0 - (sum(1 for x in byte_eq if x) / float(max(1, n_r)))
            pr_sem_ne = 1.0 - (sum(1 for x in sem_eq if x) / float(max(1, n_r)))
            delta_r = fe_metrics["T_EM2"]["root_strict_acc"] - fe_metrics["T_B0_PHYS"]["root_strict_acc"]
            assert abs(delta_r) <= pr_byte_ne + 1e-12, "Deterministic byte conditional bound violated!"
            paired["EM2_vs_B0_PHYS"] = {
                "delta_phys_root_strict": float(delta_r),
                "pr_tables_differ_root": float(pr_byte_ne),
                "pr_semantic_state_differ_root": float(pr_sem_ne),
                "deterministic_bound_satisfied": bool(abs(delta_r) <= pr_byte_ne + 1e-12),
                "semantic_tightness_ratio": (float(abs(delta_r) / pr_sem_ne) if pr_sem_ne > 0.0 else 0.0),
                "exact_mcnemar_1s_root_strict": exact_mcnemar_1s_greater(b0_v, em2_v),
                "bootstrap_10k_root_strict": paired_root_clustered_bootstrap(
                    b0_v, em2_v, n_resamples=E1_BOOTSTRAP_RESAMPLES_V2
                ),
            }
        if "T_EM2" in frontends and "T_EDGE" in frontends:
            paired["delta_em2_minus_edge_root_strict"] = float(
                fe_metrics["T_EM2"]["root_strict_acc"] - fe_metrics["T_EDGE"]["root_strict_acc"]
            )

        per_panel[pname] = {
            "panel": pname,
            "n_roots": int(n_r),
            "root_ids": [str(r.root_id_core) for r in roots],
            "frontends": fe_metrics,
            "paired": paired,
            "root_strict_vectors": {fn: [bool(x) for x in fe_root_ok[fn]] for fn in frontends},
        }

        if include_controls:
            controls_out[pname] = _run_controls_for_panel_v2(
                bundle,
                gate_mode=gate_mode,
                fe=fe,
                roots=roots,
                frontends=frontends,
                ctrl_n=ctrl_n,
                codec_name=codec_name,
                codec_renderer=codec_renderer,
                verify_parent_immutable=verify_parent_immutable,
                use_batched_decode=eff_use_batched,
                execution_mode_locked=norm_mode,
            )

    pooled_root_ok: dict[FrontendNameV2, list[bool]] = {
        fn: [bool(pooled_root_ok_by_phys[fn][pk]) for pk in pooled_phys_order] for fn in frontends
    }
    pooled_rule_ok: dict[FrontendNameV2, list[bool]] = {
        fn: [bool(pooled_rule_ok_by_phys[fn][pk]) for pk in pooled_phys_order] for fn in frontends
    }
    pooled_table_eq_em2_b0 = [bool(pooled_table_eq_by_phys[pk]) for pk in pooled_phys_order if pk in pooled_table_eq_by_phys]
    pooled_sem_eq_em2_b0 = [bool(pooled_sem_eq_by_phys[pk]) for pk in pooled_phys_order if pk in pooled_sem_eq_by_phys]

    pooled_metrics = {
        fn: {
            "root_strict_acc": float(sum(1 for x in pooled_root_ok[fn] if x) / max(1, len(pooled_root_ok[fn]))),
            "rule_host_row0_strict_acc": float(sum(1 for x in pooled_rule_ok[fn] if x) / max(1, len(pooled_rule_ok[fn]))),
            "n_roots_pooled": int(len(pooled_root_ok[fn])),
            "n_roots_pooled_unique": int(len(pooled_root_ok[fn])),
            "n_roots_pooled_raw_panel_rows": int(n_pooled_raw_rows),
        }
        for fn in frontends
    }
    pooled_paired: dict[str, Any] = {}
    if "T_EM2" in frontends and "T_B0_PHYS" in frontends:
        d_r = pooled_metrics["T_EM2"]["root_strict_acc"] - pooled_metrics["T_B0_PHYS"]["root_strict_acc"]
        pr_b = 1.0 - (sum(1 for x in pooled_table_eq_em2_b0 if x) / float(max(1, len(pooled_table_eq_em2_b0))))
        pr_s = 1.0 - (sum(1 for x in pooled_sem_eq_em2_b0 if x) / float(max(1, len(pooled_sem_eq_em2_b0))))
        pooled_paired["EM2_vs_B0_PHYS"] = {
            "deduplication_key": "canonical_physical_root_id_core",
            "n_unique_physical_roots": int(len(pooled_phys_order)),
            "delta_phys_root_strict": float(d_r),
            "pr_tables_differ_root": float(pr_b),
            "pr_semantic_state_differ_root": float(pr_s),
            "exact_mcnemar_1s_root_strict": exact_mcnemar_1s_greater(pooled_root_ok["T_B0_PHYS"], pooled_root_ok["T_EM2"]),
            "bootstrap_10k_root_strict": paired_root_clustered_bootstrap(
                pooled_root_ok["T_B0_PHYS"], pooled_root_ok["T_EM2"], n_resamples=E1_BOOTSTRAP_RESAMPLES_V2
            ),
        }

    return {
        "condition_name": condition_name,
        "execution_mode_locked": norm_mode,
        "execution_mode_executed": norm_mode,
        "used_cached_batched_path": (norm_mode == "BATCHED_CACHED"),
        "used_serial_no_cache_path": (norm_mode == "SERIAL_NO_CACHE"),
        "panels": per_panel,
        "pooled": {
            "deduplication_key": "canonical_physical_root_id_core",
            "unique_physical_root_ids": list(pooled_phys_order),
            "n_unique_physical_roots": int(len(pooled_phys_order)),
            "frontends": pooled_metrics,
            "paired": pooled_paired,
        },
        "controls": controls_out,
        "inner_loop_keyed_128b_digests_checked": int(inner_digests_checked),
        "all_parent_caches_intact": bool(all_intact),
    }


def run_frozen_host_paired_eval_v2(
    *,
    lora_ckpt: str | Path | None = None,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
    n_roots: int = 128,
    ctrl_n: int = E1_DEFAULT_CTRL_N_V2,
    stress_ctrl_n: int | None = None,
    panels: Sequence[Panel1BTNameV2] = ALL_PANELS_1BT_V2,
    frontends: Sequence[FrontendNameV2] = ALL_FRONTENDS_V2,  # type: ignore[assignment]
    base_split: str = STAGE22_1B_V2_BASE_SPLIT,
    clean_g: float = 0.0,
    clean_snr: float = 10.0,
    degraded_g: float = 4.0,
    degraded_snr: float = 5.0,
    split_tier: Literal["pub128", "blind64"] = "pub128",
    include_controls: bool = True,
    verify_parent_immutable: bool = True,
    use_batched_decode: bool = True,
    execution_mode_locked: str | None = None,
    codec_name: str = "legacy_352",
    codec_renderer: CodecRendererFn | None = None,
    expected_tokenizer_binding: Mapping[str, Any] | None = None,
    preloaded_bundle: S20HostBundle | None = None,
    jsonl_stream: str | Path | None = None,
    resume: bool = False,
    p2_mode: P2ModeV2 = "frozen_v2",
    _override_degraded_roots: Mapping[Panel1BTNameV2, list[PairedPhysicalRoot1BTV2]] | None = None,
) -> dict[str, Any]:
    """Execute fail-closed Stage 22B v2 paired Clean vs Degraded frozen-host evaluation."""
    t0 = time.monotonic()
    if p2_mode not in ("frozen_v2", "cob_null_shrink_p2_a1"):
        raise ValueError(
            f"Unsupported p2_mode={p2_mode!r}; allowed=('frozen_v2', 'cob_null_shrink_p2_a1') "
            "(P2-A2 alpha bypass is prohibited per Ruling M-1)."
        )
    norm_mode = _normalize_eval_execution_mode(
        execution_mode_locked,
        use_batched_decode=use_batched_decode,
    )
    eff_use_batched = False if norm_mode == "SERIAL_NO_CACHE" else bool(use_batched_decode)

    if preloaded_bundle is not None:
        if bool(preloaded_bundle.is_mock) != bool(mock):
            raise RuntimeError(
                f"preloaded_bundle.is_mock={preloaded_bundle.is_mock!r} mismatches mock={mock!r}"
            )
        bundle = preloaded_bundle
        n_trainable = sum(int(p.numel()) for p in bundle.model.parameters() if p.requires_grad)
        if n_trainable != 0:
            raise RuntimeError(
                f"preloaded_bundle must be frozen (0 trainable params), got {n_trainable}"
            )
        has_lora = any(
            name.endswith(".lora_B") or name.endswith(".lora_A")
            for name, _ in bundle.model.named_parameters()
        )
        gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched" if has_lora else "frozen"
        lora_info: dict[str, Any] = {
            "lora_loaded": bool(has_lora),
            "lora_ckpt_name": (Path(lora_ckpt).name if lora_ckpt is not None else None),
            "lora_sha256": None,
            "trainable_params_after_freeze": int(n_trainable),
            "preloaded_bundle_reused": True,
        }
    else:
        bundle, gate_mode, lora_info = load_frozen_host_with_optional_lora(
            lora_ckpt=lora_ckpt,
            device=device,
            dtype_str=dtype_str,
            mock=mock,
        )

    # Dot #61 Item 3: verify the ACTUAL runtime loaded bundle.tokenizer BEFORE any evaluation!
    if expected_tokenizer_binding is not None:
        tok_bind_audit = verify_runtime_bundle_tokenizer_binding(
            bundle.tokenizer,
            expected_binding=expected_tokenizer_binding,
            codec_name=codec_name,
            codec_renderer=codec_renderer,
            require_file_sha256=(not mock),
        )
    else:
        tok_bind_audit = {
            "checked": False,
            "verified": False,
            "reason": "no_expected_tokenizer_binding_provided",
            "codec_name": str(codec_name),
            "runtime_tokenizer_id": int(id(bundle.tokenizer)),
        }

    tok_audit = verify_tokenizer_s20_contract(bundle.tokenizer, expect_qwen_352=(not mock))
    weights_sha_start = hash_frozen_model_weights_sha256(bundle.model)

    clean_roots = build_shared_panels_for_cell_v2(
        clean_g, clean_snr, base_split=base_split, n_roots=n_roots, panels=panels, verify_oracle=True
    )
    deg_roots = (
        dict(_override_degraded_roots)
        if _override_degraded_roots is not None
        else build_shared_panels_for_cell_v2(
            degraded_g, degraded_snr, base_split=base_split, n_roots=n_roots, panels=panels, verify_oracle=True
        )
    )
    # Fail-closed paired root_id_core & aliases & n_four_distinct_q == 1 check!
    for pname in panels:
        assert_paired_roots_match(clean_roots[pname], deg_roots[pname])

    jsonl_path = Path(jsonl_stream) if jsonl_stream is not None else None
    resume_cache = _load_resume_jsonl(jsonl_path) if resume else {}
    if not resume and jsonl_path is not None and jsonl_path.exists():
        jsonl_path.unlink()

    eff_ctrl_n = int(stress_ctrl_n) if stress_ctrl_n is not None else int(ctrl_n)
    clean_res = _evaluate_paired_condition_v2(
        bundle,
        gate_mode=gate_mode,
        condition_name="clean",
        panel_roots=clean_roots,
        panels=panels,
        frontends=frontends,
        ctrl_n=eff_ctrl_n,
        include_controls=include_controls,
        verify_parent_immutable=verify_parent_immutable,
        use_batched_decode=eff_use_batched,
        codec_name=codec_name,
        codec_renderer=codec_renderer,
        resume_cache=resume_cache,
        jsonl_path=jsonl_path,
        execution_mode_locked=norm_mode,
        p2_mode=p2_mode,
    )
    deg_res = _evaluate_paired_condition_v2(
        bundle,
        gate_mode=gate_mode,
        condition_name="degraded",
        panel_roots=deg_roots,
        panels=panels,
        frontends=frontends,
        ctrl_n=eff_ctrl_n,
        include_controls=include_controls,
        verify_parent_immutable=verify_parent_immutable,
        use_batched_decode=eff_use_batched,
        codec_name=codec_name,
        codec_renderer=codec_renderer,
        resume_cache=resume_cache,
        jsonl_path=jsonl_path,
        execution_mode_locked=norm_mode,
        p2_mode=p2_mode,
    )

    weights_sha_end = hash_frozen_model_weights_sha256(bundle.model)
    weights_immutable = weights_sha_start == weights_sha_end

    # C3 triangle-cut audit on B2_NONDEG64
    fe_c3 = PromptBlindPhysicalFrontend1BTV2()
    c3_thresh = E1_C3_MAX_ACC_PUB128_V2 if n_roots >= 128 else E1_C3_MAX_ACC_N64_V2
    c3_audit = (
        _eval_c3_triangle_cut_audit(deg_roots["B2_NONDEG64"], fe_c3, max_acc_threshold=c3_thresh)
        if "B2_NONDEG64" in panels
        else {"passed": True, "skipped": True}
    )

    # Holm K=2 primary confirmatory test (`B2_NONDEG64`, `B2_COMP` at degraded condition, 1s@0.025 worst-rank)
    delta_ni = E1_DELTA_NI_PUB128_V2 if split_tier == "pub128" else E1_DELTA_NI_BLIND64_V2
    primary_panels = [p for p in ("B2_NONDEG64", "B2_COMP") if p in panels]
    holm_summary: dict[str, Any] = {"family_k": E1_HOLM_FAMILY_K_V2, "fwer_alpha_1s": E1_HOLM_FWER_ALPHA_V2, "delta_min_root": E1_DELTA_MIN_ROOT_V2, "delta_ni_clean": delta_ni, "tests": {}}
    holm_all_pass = False
    clean_ni_pass = False
    if "T_EM2" in frontends and "T_B0_PHYS" in frontends and len(primary_panels) == 2:
        raw_ps = [
            deg_res["panels"][p]["paired"]["EM2_vs_B0_PHYS"]["exact_mcnemar_1s_root_strict"][
                "exact_p_1s_proposed_gt_baseline"
            ]
            for p in primary_panels
        ]
        adj_rows = holm_bonferroni_stepdown(raw_ps, fwer_alpha=E1_HOLM_FWER_ALPHA_V2)
        all_lbs_ok = True
        for p, adj_r in zip(primary_panels, adj_rows):
            lb = float(deg_res["panels"][p]["paired"]["EM2_vs_B0_PHYS"]["bootstrap_10k_root_strict"]["lb_1s_95"])
            ok_p = bool(adj_r["holm_rejected"] and lb > E1_DELTA_MIN_ROOT_V2)
            if not ok_p:
                all_lbs_ok = False
            holm_summary["tests"][p] = {**adj_r, "bootstrap_lb_1s_95": lb, "passed_gate": ok_p}
        holm_all_pass = all_lbs_ok
        # Finding #14 fix: primary Clean-NI contrast MUST use exact unique B2_NONDEG64 roots
        # (never pseudo-replicated 5x128 pooled rows!). Deduplicated pooled is telemetry only.
        b2_clean_panel = clean_res["panels"]["B2_NONDEG64"]
        b2_clean_root_ids = list(b2_clean_panel["root_ids"])
        b2_clean_unique_keys = {_canonical_independent_root_key(rid) for rid in b2_clean_root_ids}
        if len(b2_clean_unique_keys) != len(b2_clean_root_ids) or len(b2_clean_root_ids) != int(n_roots):
            raise AssertionError(
                f"Primary Clean-NI B2_NONDEG64 root duplication detected: "
                f"unique={len(b2_clean_unique_keys)} vs total={len(b2_clean_root_ids)} vs expected={n_roots}"
            )
        clean_b2_paired = b2_clean_panel["paired"]["EM2_vs_B0_PHYS"]
        clean_lb = float(clean_b2_paired["bootstrap_10k_root_strict"]["lb_1s_95"])
        clean_ni_pass = clean_lb > delta_ni
        holm_summary["clean_ni_primary_panel"] = "B2_NONDEG64"
        holm_summary["clean_ni_primary_n_roots"] = int(len(b2_clean_root_ids))
        holm_summary["clean_ni_primary_unique_root_count"] = int(len(b2_clean_unique_keys))
        holm_summary["clean_ni_primary_root_ids"] = b2_clean_root_ids
        holm_summary["clean_ni_bootstrap_lb_1s_95"] = clean_lb
        holm_summary["clean_ni_passed"] = bool(clean_ni_pass)
        holm_summary["clean_ni_pooled_dedup_telemetry"] = clean_res["pooled"]["paired"]["EM2_vs_B0_PHYS"]

    controls_ok = (
        evaluate_control_summary_verdict(clean_res["controls"])
        and evaluate_control_summary_verdict(deg_res["controls"])
        if include_controls
        else True
    )
    indep_ctrl_summary = build_independent_control_event_summary(
        clean_res["controls"] if include_controls else {},
        deg_res["controls"] if include_controls else {},
        alpha_1s=0.05,
    )
    integrity_ok = bool(
        tok_audit["passed"]
        and weights_immutable
        and clean_res["all_parent_caches_intact"]
        and deg_res["all_parent_caches_intact"]
        and c3_audit["passed"]
    )

    if not integrity_ok:
        verdict: EvalVerdict = "FAIL_INTEGRITY"
    elif not controls_ok:
        verdict = "FAIL_CONTROLS"
    elif mock:
        verdict = "PASS_MOCK_DIAGNOSTIC"
    elif holm_all_pass and clean_ni_pass:
        verdict = "PASS"
    else:
        verdict = "FAIL_GATE"

    return {
        "schema": "stage22_1bt_frozen_host_eval_v2",
        "spec_id": STAGE22_1B_V2_SPEC_ID,
        "domain_prefix": STAGE22_1B_V2_DOMAIN_PREFIX,
        "base_split": base_split,
        "split_tier": split_tier,
        "codec_name": codec_name,
        "p2_mode": str(p2_mode),
        "frontend_config_lock": {
            "p2_mode": str(p2_mode),
            "em2_alpha_policy": "FROZEN_0P65",
            "em2_alpha_frozen": float(EM2_ALPHA_FROZEN_V2),
            "glrt_calib_version": GLRT_CALIB_VERSION_W,
            "hol_schema_version": "hol_v2_1",
        },
        "is_mock": bool(mock),
        "verify_parent_immutable": bool(verify_parent_immutable),
        "use_batched_repeat_interleave": bool(eff_use_batched),
        "execution_mode_locked": norm_mode,
        "execution_mode_executed": norm_mode,
        "used_cached_batched_path": (norm_mode == "BATCHED_CACHED"),
        "used_serial_no_cache_path": (norm_mode == "SERIAL_NO_CACHE"),
        "q1_execution_mode_honored": True,
        "ctrl_n_requested": int(eff_ctrl_n),
        "n_roots_per_panel": int(n_roots),
        "host": {
            "repo_id": bundle.repo_id,
            "revision": bundle.revision,
            "arch_name": bundle.arch_name,
            "device": str(bundle.device),
            "dtype": str(bundle.dtype),
            "gate_mode": gate_mode,
            "frozen_weights_sha256_start": weights_sha_start,
            "frozen_weights_sha256_end": weights_sha_end,
            "frozen_weights_immutable": bool(weights_immutable),
            **lora_info,
        },
        "tokenizer_contract_passed": bool(tok_audit["passed"]),
        "signal_table_token_len": int(tok_audit["signal_table_token_len"]),
        "runtime_tokenizer_binding_audit": tok_bind_audit,
        "frontends": list(frontends),
        "panels": list(panels),
        "clean": clean_res,
        "degraded": deg_res,
        "c3_triangle_cut_audit": c3_audit,
        "holm_k2_summary": holm_summary,
        "independent_control_event_summary": indep_ctrl_summary,
        "controls_passed": bool(controls_ok),
        "integrity_passed": bool(integrity_ok),
        "verdict": verdict,
        "passed": bool(verdict in ("PASS", "PASS_MOCK_DIAGNOSTIC")),
        "wall_seconds": round(time.monotonic() - t0, 3),
    }


def _quantized_state_from_graph_matrix(
    g_mat: torch.Tensor | np.ndarray,
    *,
    detection_status: str = "OK",
) -> QuantizedOperatorState:
    """Build canonical 4-slot `QuantizedOperatorState` from a `[4, 4]` Hermitian graph matrix.

    Uses phase-preserving radial clamping (`radial_clamp_unit_disk`) instead of independent Re/Im
    component clipping so phases are never distorted when `|z| > 1.0`.
    """
    from research.stage20_pairformer_cpu.data_s20c import PAIR_INDICES_4
    from research.stage20_rcg_rnd.data_s20 import _quant_unit

    arr = g_mat.detach().cpu().numpy() if isinstance(g_mat, torch.Tensor) else np.asarray(g_mat)
    if arr.ndim == 3:
        arr = arr[0]
    slot_rows = tuple((1, 16 * i, 100, 100) for i in range(4))
    pair_rows: list[tuple[int, int, int, int, int]] = []
    for i, j in PAIR_INDICES_4:
        z_c, _ = radial_clamp_unit_disk(complex(arr[i, j]))
        rq = _quant_unit(z_c.real)
        mq = _quant_unit(z_c.imag)
        pair_rows.append((1, rq, mq, rq, mq))
    return _assemble_canonical_state(
        mode="full",
        detection_status=detection_status,
        slot_rows=slot_rows,
        pair_rows=tuple(pair_rows),
    )


def _validate_hol_execution_mode(execution_mode_locked: str) -> str:
    if (
        not isinstance(execution_mode_locked, str)
        or execution_mode_locked not in ALLOWED_HOL_EXECUTION_MODES_V2
    ):
        raise ValueError(
            f"Unsupported execution_mode_locked={execution_mode_locked!r}; "
            f"allowed={ALLOWED_HOL_EXECUTION_MODES_V2}"
        )
    return execution_mode_locked


@torch.no_grad()
def _serial_no_cache_generate_s20_strict(
    bundle: S20HostBundle,
    sealed: SealedFrontendTable1BTV2,
    query: S20QuerySpec,
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
) -> dict[str, Any]:
    """Serial batch-size-1 greedy decode with `use_cache=False` and full sequence recompute per token."""
    t0 = time.monotonic()
    env = attach_late_query_v2(sealed, query.user_suffix)
    p_ids, sig_ids, s_ids = render_s20_chat_segments(
        bundle.tokenizer,
        user_suffix=env.late_query_suffix,
        signal_text=sealed.rendered_prompt_text,
    )
    assert sig_ids is not None

    embed_layer = bundle.model.get_input_embeddings()
    p_emb = embed_layer(torch.tensor([list(p_ids)], dtype=torch.long, device=bundle.device)).to(dtype=bundle.dtype)
    sig_emb = embed_layer(torch.tensor([list(sig_ids)], dtype=torch.long, device=bundle.device)).to(dtype=bundle.dtype)
    s_emb = embed_layer(torch.tensor([list(s_ids)], dtype=torch.long, device=bundle.device)).to(dtype=bundle.dtype)
    cur_emb = torch.cat([p_emb, sig_emb, s_emb], dim=1)
    n_pre = len(p_ids)
    n_sig = len(sig_ids)

    eos_ids = resolve_eos_token_ids(bundle.model, bundle.tokenizer)
    primary_eos_id = resolve_primary_eos_id(bundle.model, bundle.tokenizer)
    think_open_id, think_close_id = resolve_think_token_ids(bundle.tokenizer)
    special_ids = resolve_special_token_ids(bundle.tokenizer)
    ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(bundle.model) else {}
    max_new_tokens = 10 if query.task_type == "SUM" else 2

    gen_ids: list[int] = []
    step_argmax_logits: list[float] = []
    first_choice_logits: dict[str, float] = {}
    first_tok_map = resolve_single_token_map(bundle.tokenizer, query.valid_first_tokens)

    for step_idx in range(max_new_tokens):
        seq_len = int(cur_emb.shape[1])
        attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=bundle.device)
        pos_ids = torch.arange(seq_len, dtype=torch.long, device=bundle.device).unsqueeze(0)
        if gate_mode == "frozen":
            g_s = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
        else:
            sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=bundle.device)
            sig_mask[:, n_pre : n_pre + n_sig] = True
            g_s, _ = build_causal_gate_mask(
                gate_mode,
                batch_size=1,
                seq_len=seq_len,
                signal_token_mask=sig_mask,
                device=bundle.device,
            )
        with modality_gate_context(g_s):
            out = bundle.model(
                inputs_embeds=cur_emb,
                attention_mask=attn_mask,
                position_ids=pos_ids,
                use_cache=False,
                return_dict=True,
                **ltk_kw,
            )
        if _extract_cache(out) is not None:
            raise RuntimeError("SERIAL_NO_CACHE received non-None KV cache despite use_cache=False")
        step_logits = out.logits[0, -1, :].to(torch.float32)
        if step_idx == 0:
            first_choice_logits = {sym: float(step_logits[tid].item()) for sym, tid in first_tok_map.items()}
        next_id = int(torch.argmax(step_logits).item())
        gen_ids.append(next_id)
        step_argmax_logits.append(float(step_logits[next_id].item()))
        if next_id in eos_ids or len(gen_ids) >= max_new_tokens:
            break
        nxt_emb = embed_layer(torch.tensor([[next_id]], dtype=torch.long, device=bundle.device)).to(dtype=bundle.dtype)
        cur_emb = torch.cat([cur_emb, nxt_emb], dim=1)

    if bundle.device.type == "cuda" and torch.cuda.is_available():
        torch.cuda.synchronize(bundle.device)
    elapsed = time.monotonic() - t0
    val = validate_s20_raw_frame(
        gen_ids,
        tokenizer=bundle.tokenizer,
        query=query,
        eos_ids=eos_ids,
        think_open_id=think_open_id,
        think_close_id=think_close_id,
        special_ids=special_ids,
        primary_eos_id=primary_eos_id,
    )
    return {
        "query_id": query.query_id,
        "task_type": query.task_type,
        "parent_cache_intact": True,
        "truth_output": query.truth_output,
        "first_choice_logits": first_choice_logits,
        "first_full_vocab_argmax_id": int(gen_ids[0]) if gen_ids else -1,
        "step_argmax_logits": step_argmax_logits,
        "total_gen_tokens": len(gen_ids),
        "used_cached_batched_path": False,
        "used_serial_no_cache_path": True,
        "execution_mode_executed": "SERIAL_NO_CACHE",
        "latency_s": round(elapsed, 4),
        **val,
    }


def _sealed_table_holonomy_defect(state: QuantizedOperatorState) -> float:
    """Compute max triangle holonomy defect `max_t |1 - W_t|` directly from sealed `q127` h0 pair rows."""
    from research.stage20_pairformer_cpu.data_s20c import PAIR_INDICES_4
    from research.stage20_pairformer_cpu.operators_s20c import TRIANGLES_4

    edge_z: dict[tuple[int, int], complex] = {}
    for (i, j), (v, r0, m0, _r1, _m1) in zip(PAIR_INDICES_4, state.pair_rows):
        if int(v) != 1:
            continue
        z = complex(float(r0), float(m0))
        mag = abs(z)
        if mag <= 1e-12:
            continue
        u = z / mag
        edge_z[(i, j)] = u
        edge_z[(j, i)] = u.conjugate()

    max_def = 0.0
    for i, j, k in TRIANGLES_4:
        if (i, j) in edge_z and (j, k) in edge_z and (k, i) in edge_z:
            w_ijk = edge_z[(i, j)] * edge_z[(j, k)] * edge_z[(k, i)]
            max_def = max(max_def, float(abs(1.0 - w_ijk)))
    return float(max_def)


def _run_single_sealed_host_eval_detailed(
    bundle: S20HostBundle,
    sealed: SealedFrontendTable1BTV2,
    query: S20QuerySpec,
    aliases: Sequence[str],
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
    verify_parent_immutable: bool,
    execution_mode_locked: str = "BATCHED_CACHED",
) -> tuple[int, int, int, bool, bool]:
    """Run RuleHost + frozen host on one sealed table & query.

    Returns `(host_ok_01, rule_ok_01, host_rule_parity_01, seal_ok, parent_intact)`.
    """
    mode = _validate_hol_execution_mode(execution_mode_locked)
    seal_ok = bool(sealed.verify_seal())
    if not seal_ok:
        return 0, 0, 0, False, False
    rule_pred, rule_ok, _ = solve_sealed_table_rule_host(sealed.state, query, aliases)
    if mode == "SERIAL_NO_CACHE":
        s_res = _serial_no_cache_generate_s20_strict(
            bundle,
            sealed,
            query,
            gate_mode=gate_mode,
        )
        host_ok = 1 if bool(s_res["strict_correct"]) else 0
        parity_ok = (
            1
            if (bool(s_res.get("legal", False)) and rule_pred is not None and s_res.get("parsed") == rule_pred)
            else 0
        )
        return host_ok, (1 if bool(rule_ok) else 0), parity_ok, True, bool(s_res["parent_cache_intact"])

    parent = _prefill_sealed_v2(bundle, sealed, gate_mode=gate_mode)
    d0 = keyed_128bit_cache_digest(
        parent.cache,
        token_cursor=parent.parent_seq_len,
        gate_latched=parent.gate_latched,
    )
    env = attach_late_query_v2(sealed, query.user_suffix)
    _, _, s_ids = render_s20_chat_segments(
        bundle.tokenizer, user_suffix=env.late_query_suffix, signal_text=None
    )
    q_res = batched_fork_and_generate_s20_strict(
        bundle.model,
        bundle.tokenizer,
        parent,
        queries=(query,),
        suffix_ids_list=(s_ids,),
        device=bundle.device,
        dtype=bundle.dtype,
        verify_parent_immutable=verify_parent_immutable,
    )
    d1 = keyed_128bit_cache_digest(
        parent.cache,
        token_cursor=parent.parent_seq_len,
        gate_latched=parent.gate_latched,
    )
    intact = bool(
        d0 == d1
        and bool(q_res[0].get("parent_cache_intact", True))
        and bool(verify_parent_intact(parent))
    )
    host_ok = 1 if bool(q_res[0]["strict_correct"]) else 0
    parity_ok = (
        1
        if (bool(q_res[0].get("legal", False)) and rule_pred is not None and q_res[0].get("parsed") == rule_pred)
        else 0
    )
    return host_ok, (1 if bool(rule_ok) else 0), parity_ok, True, intact


def _run_single_sealed_host_eval(
    bundle: S20HostBundle,
    sealed: SealedFrontendTable1BTV2,
    query: S20QuerySpec,
    aliases: Sequence[str],
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
    verify_parent_immutable: bool,
    execution_mode_locked: str = "BATCHED_CACHED",
) -> tuple[int, int, bool, bool]:
    """Run RuleHost + frozen host on one sealed table & query.

    Returns `(host_ok_01, rule_ok_01, seal_ok, parent_intact)`.
    """
    host_ok, rule_ok, _parity_ok, seal_ok, intact = _run_single_sealed_host_eval_detailed(
        bundle,
        sealed,
        query,
        aliases,
        gate_mode=gate_mode,
        verify_parent_immutable=verify_parent_immutable,
        execution_mode_locked=execution_mode_locked,
    )
    return host_ok, rule_ok, seal_ok, intact


def evaluate_1bt_hol_on_frozen_host_v2(
    bundle: S20HostBundle,
    hol_suite: dict[str, Any],
    *,
    codec_name: str = "base352",
    codec_renderer: CodecRendererFn | None = None,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    max_roots_per_subpanel: int | None = None,
    verify_parent_immutable: bool = True,
    execution_mode_locked: str = "BATCHED_CACHED",
    expected_tokenizer_binding: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate `1B-T-HOL` A-D on a real frozen host, strictly separating fixture vs host readout.

    For every subpanel `A, B, C, D` separates:
    - `frontend_synthetic_fixture_audit`: deterministic physical/frontend invariants from `build_1bt_hol_suite`;
    - `frozen_host_free_run_eval`: actual sealing with `codec_name` + `codec_renderer`, Row-0 RuleHost,
      and actual frozen-host execution honoring `execution_mode_locked` (`BATCHED_CACHED` or
      `SERIAL_NO_CACHE`) on Subpanels A (`T_EM2` vs `T_EDGE` vs `T_B0_PHYS`), B (non-closed loop with
      `T_EM2`, `T_EDGE`, `T_B0_PHYS`, `T_SINGER`), and D (`nyquist_1p15pi` sealed `i16` IQ rejection check).
    Subpanels C and D (Witness H/C) are explicitly tagged `is_host_evidence=False` and scoped as
    `FRONTEND_SYNTHETIC_FIXTURE_ONLY` in `frontend_synthetic_fixture_audit`.
    """
    from research.stage20_pairformer_cpu.data_s20c import (
        BURST_LEN,
        HOP_LEN,
        PAGE_LEN,
        apply_slot_c4_i16,
        centered_tau,
        derive_rng,
        quantize_f64_to_adc_i16,
        sample_slot_starts,
        sample_unit_qpsk_pilot,
    )
    from research.stage20_pairformer_cpu.operators_s20c import (
        enforce_upper_hermitian,
        run_em2_single_branch,
        run_loop_only_single_branch,
        run_singer_single_branch,
    )

    exec_mode = _validate_hol_execution_mode(execution_mode_locked)
    use_cached_batched = bool(exec_mode == "BATCHED_CACHED")
    use_serial_no_cache = bool(exec_mode == "SERIAL_NO_CACHE")

    if gate_mode not in ("frozen", "prefix_latched"):
        raise ValueError(f"Unsupported gate_mode={gate_mode!r}")
    if max_roots_per_subpanel is not None and int(max_roots_per_subpanel) < 1:
        raise ValueError(f"max_roots_per_subpanel must be >= 1, got {max_roots_per_subpanel}")

    t0 = time.monotonic()
    # Dot #61 Item 3: verify the ACTUAL runtime bundle.tokenizer BEFORE evaluating any HOL root!
    if expected_tokenizer_binding is not None:
        tok_bind_audit = verify_runtime_bundle_tokenizer_binding(
            bundle.tokenizer,
            expected_binding=expected_tokenizer_binding,
            codec_name=codec_name,
            codec_renderer=codec_renderer,
            require_file_sha256=(not bool(bundle.is_mock)),
        )
    else:
        tok_bind_audit = {
            "checked": False,
            "verified": False,
            "reason": "no_expected_tokenizer_binding_provided",
            "codec_name": str(codec_name),
            "runtime_tokenizer_id": int(id(bundle.tokenizer)),
        }
    weights_sha_start = hash_frozen_model_weights_sha256(bundle.model)
    m_complete = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
    fe = PromptBlindPhysicalFrontend1BTV2()
    all_seals_ok = True
    all_caches_intact = True

    def _cap(n_total: int) -> int:
        if max_roots_per_subpanel is None:
            return int(n_total)
        return min(int(n_total), int(max_roots_per_subpanel))

    # ------------------------------------------------------------------
    # Subpanel A (HOL v2.1 Option B): Sparse single-edge fade (T_EM2 vs T_EDGE; T_B0_PHYS == T_EDGE at CFO=0)
    # ------------------------------------------------------------------
    sub_a_fix = dict(hol_suite["subpanel_a"])
    na_total = int(sub_a_fix["n_roots"])
    na_eval = _cap(na_total)
    fade_amp = float(sub_a_fix["fade_amp"])
    phase_bias_rad = float(sub_a_fix["phase_bias_rad"])
    snr_a_db = float(sub_a_fix["snr_db"])
    noise_sigma_a = math.sqrt(0.5 * (10.0 ** (-snr_a_db / 10.0)))

    a_em2_host: list[int] = []
    a_edge_host: list[int] = []
    a_b0_host: list[int] = []
    a_em2_rule: list[int] = []
    a_edge_rule: list[int] = []
    a_b0_rule: list[int] = []
    a_em2_parity: list[int] = []
    a_edge_parity: list[int] = []
    a_root_ids: list[str] = []
    a_b0_equals_edge_all = True
    a_max_abs_pre_clamp = 0.0
    a_max_abs_post_clamp = 0.0
    a_n_radial_clipped = 0

    for r_idx in range(na_eval):
        a_root_ids.append(f"HOL_A|SPARSE_FADE|r{r_idx:06d}")
        rng = derive_rng("hol_subpanel_a", "SPARSE_FADE", r_idx, "graph", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        phases = [int(x) for x in rng.integers(0, 4, size=4)]
        u_nodes = np.exp(1j * 0.5 * math.pi * np.asarray(phases, dtype=np.float64))
        g_clean = np.outer(np.conj(u_nodes), u_nodes)
        np.fill_diagonal(g_clean, 0.0 + 0.0j)
        eff_std = noise_sigma_a / math.sqrt(256.0)
        n_mat = rng.normal(0.0, eff_std, size=(4, 4)) + 1j * rng.normal(0.0, eff_std, size=(4, 4))
        n_mat = 0.5 * (n_mat + np.conj(n_mat.T))
        np.fill_diagonal(n_mat, 0.0 + 0.0j)
        g_obs = g_clean + n_mat
        g_obs[0, 1] = g_clean[0, 1] * fade_amp * np.exp(1j * phase_bias_rad)
        g_obs[1, 0] = np.conj(g_obs[0, 1])

        g_t = enforce_upper_hermitian(torch.from_numpy(g_obs).unsqueeze(0), zero_diag=True)
        em2_out, _, _ = run_em2_single_branch(
            g_t, m_complete, alphas=(EM2_ALPHA_FROZEN_V2, EM2_ALPHA_FROZEN_V2)
        )
        iq_tag = hashlib.sha256(f"hol_a|{r_idx}|{fade_amp}|{phase_bias_rad}".encode("ascii")).hexdigest()
        aliases = _draw_aliases_v2("hol_subpanel_a", "SPARSE_FADE", r_idx, 4)
        q_rng = derive_rng("hol_subpanel_a", "SPARSE_FADE", r_idx, "query", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        delta = int(q_rng.integers(0, 4))
        opt_res = tuple(int(x) for x in q_rng.permutation(4))
        q_spec = _make_comp_spec(
            query_id=f"HOL_A|r{r_idx:06d}|sum_01_23",
            page_tag="CLEAN",
            aliases=aliases,
            edge1=(0, 1),
            edge2=(2, 3),
            delta=delta,
            opt_residues=opt_res,  # type: ignore[arg-type]
            phases_z4=phases,
            meta={"subpanel": "A_sparse_single_edge_fade", "root_idx": r_idx},
        )

        st_em2 = seal_hermitian_gram_pair_v2(
            em2_out,
            em2_out,
            g_t,
            g_t,
            m_complete,
            already_unified=False,
            codec_name=codec_name,
            frontend_name="T_EM2",
            input_iq_sha256=iq_tag,
            seal_sequence_id=r_idx,
            diagnostics={"subpanel": "A", "arm": "T_EM2", "em2_alpha_frozen": float(EM2_ALPHA_FROZEN_V2)},
            codec_renderer=codec_renderer,
            tokenizer=bundle.tokenizer,
        )
        st_edge = seal_hermitian_gram_pair_v2(
            g_t,
            g_t,
            g_t,
            g_t,
            m_complete,
            already_unified=True,
            codec_name=codec_name,
            frontend_name="T_EDGE",
            input_iq_sha256=iq_tag,
            seal_sequence_id=r_idx,
            diagnostics={"subpanel": "A", "arm": "T_EDGE"},
            codec_renderer=codec_renderer,
            tokenizer=bundle.tokenizer,
        )
        st_b0 = seal_hermitian_gram_pair_v2(
            g_t,
            g_t,
            g_t,
            g_t,
            m_complete,
            already_unified=True,
            codec_name=codec_name,
            frontend_name="T_B0_PHYS",
            input_iq_sha256=iq_tag,
            seal_sequence_id=r_idx,
            diagnostics={
                "subpanel": "A",
                "arm": "T_B0_PHYS",
                "b0_equals_edge_at_cfo0": True,
                "note": "At CFO=0, T_B0_PHYS is algebraically identical to T_EDGE; excluded from duplicate Holm rank.",
            },
            codec_renderer=codec_renderer,
            tokenizer=bundle.tokenizer,
        )
        if st_b0.canonical_table_sha256 != st_edge.canonical_table_sha256:
            a_b0_equals_edge_all = False

        for st_arm in (st_em2, st_edge, st_b0):
            rt = st_arm.diagnostics.get("seal_v2_readout", {})
            a_max_abs_pre_clamp = max(a_max_abs_pre_clamp, float(rt.get("max_abs_pre_clamp", 0.0)))
            a_max_abs_post_clamp = max(a_max_abs_post_clamp, float(rt.get("max_abs_post_clamp", 0.0)))
            a_n_radial_clipped += int(rt.get("n_radial_clipped", 0))

        h_em2, r_em2, p_em2, s1, c1 = _run_single_sealed_host_eval_detailed(
            bundle,
            st_em2,
            q_spec,
            aliases,
            gate_mode=gate_mode,
            verify_parent_immutable=verify_parent_immutable,
            execution_mode_locked=exec_mode,
        )
        h_edge, r_edge, p_edge, s2, c2 = _run_single_sealed_host_eval_detailed(
            bundle,
            st_edge,
            q_spec,
            aliases,
            gate_mode=gate_mode,
            verify_parent_immutable=verify_parent_immutable,
            execution_mode_locked=exec_mode,
        )
        h_b0, r_b0, _p_b0, s3, c3 = _run_single_sealed_host_eval_detailed(
            bundle,
            st_b0,
            q_spec,
            aliases,
            gate_mode=gate_mode,
            verify_parent_immutable=verify_parent_immutable,
            execution_mode_locked=exec_mode,
        )
        all_seals_ok = all_seals_ok and s1 and s2 and s3
        all_caches_intact = all_caches_intact and c1 and c2 and c3
        a_em2_host.append(h_em2)
        a_edge_host.append(h_edge)
        a_b0_host.append(h_b0)
        a_em2_rule.append(r_em2)
        a_edge_rule.append(r_edge)
        a_b0_rule.append(r_b0)
        a_em2_parity.append(p_em2)
        a_edge_parity.append(p_edge)

    a_full_cov = bool(max_roots_per_subpanel is None and na_total > 0 and na_eval == na_total)
    a_k1_mcnemar_host = exact_mcnemar_1s_greater([bool(x) for x in a_edge_host], [bool(x) for x in a_em2_host])
    a_k1_mcnemar_rule = exact_mcnemar_1s_greater([bool(x) for x in a_edge_rule], [bool(x) for x in a_em2_rule])
    sub_a_host = {
        "hol_schema_version": "hol_v2_1",
        "evaluated_on_host": True,
        "evaluation_scope": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
        "codec_name": str(codec_name),
        "execution_mode_executed": exec_mode,
        "used_cached_batched_path": use_cached_batched,
        "used_serial_no_cache_path": use_serial_no_cache,
        "q1_execution_mode_honored": True,
        "b0_equals_edge_at_cfo0": bool(a_b0_equals_edge_all),
        "primary_contrast_k1": "hol_subpanel_a_em2_vs_edge",
        "max_abs_pre_clamp": float(a_max_abs_pre_clamp),
        "max_abs_post_clamp": float(a_max_abs_post_clamp),
        "n_radial_clipped": int(a_n_radial_clipped),
        "common_physical_root_ids": a_root_ids,
        "expected_n_roots": na_total,
        "evaluated_n_roots": na_eval,
        "full_coverage_verified": a_full_cov,
        "n_roots_in_suite": na_total,
        "n_roots_evaluated": na_eval,
        "em2_host_strict_pass": int(sum(a_em2_host)),
        "edge_host_strict_pass": int(sum(a_edge_host)),
        "b0_host_strict_pass": int(sum(a_b0_host)),
        "em2_rule_host_pass": int(sum(a_em2_rule)),
        "edge_rule_host_pass": int(sum(a_edge_rule)),
        "b0_rule_host_pass": int(sum(a_b0_rule)),
        "em2_host_strict_acc": float(sum(a_em2_host) / max(1, na_eval)),
        "edge_host_strict_acc": float(sum(a_edge_host) / max(1, na_eval)),
        "b0_host_strict_acc": float(sum(a_b0_host) / max(1, na_eval)),
        "em2_host_vs_rule_parity_rate": float(sum(a_em2_parity) / max(1, na_eval)),
        "edge_host_vs_rule_parity_rate": float(sum(a_edge_parity) / max(1, na_eval)),
        "k1_mcnemar_em2_vs_edge_host": a_k1_mcnemar_host,
        "k1_mcnemar_em2_vs_edge_rule_host": a_k1_mcnemar_rule,
    }

    # ------------------------------------------------------------------
    # Subpanel B (HOL v2.1 Option B + Ruling M-5): Non-closed loop anomaly
    #   - Layer-1 & sealed-table non-erasure: T_EM2 / T_EDGE (128/128) vs T_SINGER (0/128)
    #   - Layer-3 chord (2,3) query: T_SINGER, T_EDGE, and T_EM2 chord (2,3) parity >= 0.95
    #   - T_EM2 edge (0,1) (52.31 deg / 70.83 deg > 45 deg) logged strictly as diagnostic telemetry!
    # ------------------------------------------------------------------
    hol_b_non_erasure_thresh = 0.10
    sub_b_fix = dict(hol_suite["subpanel_b"])
    per_angle_fix = dict(sub_b_fix.get("per_angle", {}))
    b_per_angle_host: dict[str, Any] = {}
    b_em2_host_all: list[int] = []
    b_edge_host_all: list[int] = []
    b_b0_host_all: list[int] = []
    b_sng_host_all: list[int] = []
    b_rule_all: list[int] = []
    b_edge_rule_all: list[int] = []
    b_b0_rule_all: list[int] = []
    b_sng_rule_all: list[int] = []
    b_em2_parity_all: list[int] = []
    b_edge_parity_all: list[int] = []
    b_sng_parity_all: list[int] = []
    b_em2_edge01_diag_host_all: list[int] = []
    b_em2_edge01_diag_rule_all: list[int] = []
    b_em2_edge01_diag_parity_all: list[int] = []
    b_raw_det_all: list[int] = []
    b_post_det_all: list[int] = []
    b_post_nonzero_det_all: list[int] = []
    b_sng_det_all: list[int] = []
    b_em2_sealed_det_all: list[int] = []
    b_edge_sealed_det_all: list[int] = []
    b_sng_sealed_det_all: list[int] = []
    b_em2_hol_rule_all: list[int] = []
    b_edge_hol_rule_all: list[int] = []
    b_sng_hol_rule_all: list[int] = []
    b_root_ids: list[str] = []
    b_expected_total = 0
    b_b0_equals_edge_all = True
    b_max_abs_pre_clamp = 0.0
    b_max_abs_post_clamp = 0.0
    b_n_radial_clipped = 0

    for ang_key in sorted(per_angle_fix.keys()):
        row_fix = per_angle_fix[ang_key]
        ang_f = float(row_fix["defect_angle_rad"])
        thresh = float(row_fix["threshold"])
        nb_total = int(row_fix["n_roots"])
        b_expected_total += nb_total
        nb_eval = _cap(nb_total)
        ang_root_ids: list[str] = []

        ang_em2_h: list[int] = []
        ang_edge_h: list[int] = []
        ang_b0_h: list[int] = []
        ang_sng_h: list[int] = []
        ang_em2_r: list[int] = []
        ang_edge_r: list[int] = []
        ang_b0_r: list[int] = []
        ang_sng_r: list[int] = []
        ang_em2_p: list[int] = []
        ang_edge_p: list[int] = []
        ang_sng_p: list[int] = []
        ang_em2_e01_h: list[int] = []
        ang_em2_e01_r: list[int] = []
        ang_em2_e01_p: list[int] = []
        ang_raw_d: list[int] = []
        ang_post_d: list[int] = []
        ang_post_nz_d: list[int] = []
        ang_sng_d: list[int] = []
        ang_em2_sd: list[int] = []
        ang_edge_sd: list[int] = []
        ang_sng_sd: list[int] = []
        ang_em2_hr: list[int] = []
        ang_edge_hr: list[int] = []
        ang_sng_hr: list[int] = []

        for r_idx in range(nb_eval):
            b_rid = f"HOL_B|{ang_key}|r{r_idx:06d}"
            ang_root_ids.append(b_rid)
            b_root_ids.append(b_rid)
            rng = derive_rng(
                "hol_subpanel_b", f"NONCLOSED_{ang_f:.4f}", r_idx, "graph", prefix=STAGE22_1B_V2_DOMAIN_PREFIX
            )
            phases = [int(x) for x in rng.integers(0, 4, size=4)]
            u_nodes = np.exp(1j * 0.5 * math.pi * np.asarray(phases, dtype=np.float64))
            g_def = np.outer(np.conj(u_nodes), u_nodes)
            np.fill_diagonal(g_def, 0.0 + 0.0j)
            g_def[0, 1] = g_def[0, 1] * np.exp(1j * ang_f)
            g_def[1, 0] = np.conj(g_def[0, 1])

            g_t = enforce_upper_hermitian(torch.from_numpy(g_def).unsqueeze(0), zero_diag=True)
            hol_aud = audit_holonomy_defect_raw_vs_em2(g_t, m_complete, threshold=thresh)
            em2_out, _, _ = run_em2_single_branch(
                g_t, m_complete, alphas=(EM2_ALPHA_FROZEN_V2, EM2_ALPHA_FROZEN_V2)
            )
            sng_out, _ = run_singer_single_branch(g_t, m_complete)
            lo_sng = run_loop_only_single_branch(sng_out, m_complete)
            sng_def = float(np.max(np.abs(1.0 - lo_sng.W_vals[0, lo_sng.triangle_valid[0]])))

            ang_raw_d.append(1 if hol_aud["raw_g0_status"] == "DEFECT" else 0)
            ang_post_d.append(1 if hol_aud["post_em2_g2_status"] == "DEFECT" else 0)
            ang_post_nz_d.append(1 if float(hol_aud["post_em2_g2_max_defect"]) > hol_b_non_erasure_thresh else 0)
            ang_sng_d.append(1 if sng_def > hol_b_non_erasure_thresh else 0)

            iq_tag = hashlib.sha256(f"hol_b|{ang_f:.6f}|{r_idx}".encode("ascii")).hexdigest()
            aliases = _draw_aliases_v2("hol_subpanel_b", f"NONCLOSED_{ang_f:.4f}", r_idx, 4)
            q_rng = derive_rng(
                "hol_subpanel_b", f"NONCLOSED_{ang_f:.4f}", r_idx, "query", prefix=STAGE22_1B_V2_DOMAIN_PREFIX
            )
            delta = int(q_rng.integers(0, 4))
            opt_res = tuple(int(x) for x in q_rng.permutation(4))

            # Primary Layer-3 query: holonomy-bearing chord (2,3) (0.00 deg on-axis across all arms)
            q_spec_chord23 = _make_comp_spec(
                query_id=f"HOL_B|{ang_key}|r{r_idx:06d}|sum_23_23",
                page_tag="CLEAN",
                aliases=aliases,
                edge1=(2, 3),
                edge2=(2, 3),
                delta=delta,
                opt_residues=opt_res,  # type: ignore[arg-type]
                phases_z4=phases,
                meta={
                    "subpanel": "B_non_closed_loop_anomaly",
                    "query_scope": "HOL_V2_1_CHORD_23_PRIMARY",
                    "defect_angle_rad": ang_f,
                    "root_idx": r_idx,
                },
            )
            # Diagnostic telemetry query on defective edge (0,1)+(2,3) (Ruling M-5: excluded from >=0.95 parity)
            q_spec_edge01_diag = _make_comp_spec(
                query_id=f"HOL_B|{ang_key}|r{r_idx:06d}|sum_01_23_diag",
                page_tag="CLEAN",
                aliases=aliases,
                edge1=(0, 1),
                edge2=(2, 3),
                delta=delta,
                opt_residues=opt_res,  # type: ignore[arg-type]
                phases_z4=phases,
                meta={
                    "subpanel": "B_non_closed_loop_anomaly",
                    "query_scope": "RULING_M5_EDGE_01_DIAGNOSTIC_TELEMETRY_ONLY",
                    "defect_angle_rad": ang_f,
                    "root_idx": r_idx,
                },
            )

            st_em2 = seal_hermitian_gram_pair_v2(
                em2_out,
                em2_out,
                g_t,
                g_t,
                m_complete,
                already_unified=False,
                codec_name=codec_name,
                frontend_name="T_EM2",
                input_iq_sha256=iq_tag,
                seal_sequence_id=r_idx,
                diagnostics={"subpanel": "B", "arm": "T_EM2", "holonomy_audit": hol_aud},
                codec_renderer=codec_renderer,
                tokenizer=bundle.tokenizer,
            )
            st_edge = seal_hermitian_gram_pair_v2(
                g_t,
                g_t,
                g_t,
                g_t,
                m_complete,
                already_unified=True,
                codec_name=codec_name,
                frontend_name="T_EDGE",
                input_iq_sha256=iq_tag,
                seal_sequence_id=r_idx,
                diagnostics={"subpanel": "B", "arm": "T_EDGE", "holonomy_audit": hol_aud},
                codec_renderer=codec_renderer,
                tokenizer=bundle.tokenizer,
            )
            st_b0 = seal_hermitian_gram_pair_v2(
                g_t,
                g_t,
                g_t,
                g_t,
                m_complete,
                already_unified=True,
                codec_name=codec_name,
                frontend_name="T_B0_PHYS",
                input_iq_sha256=iq_tag,
                seal_sequence_id=r_idx,
                diagnostics={"subpanel": "B", "arm": "T_B0_PHYS", "b0_equals_edge_at_cfo0": True, "holonomy_audit": hol_aud},
                codec_renderer=codec_renderer,
                tokenizer=bundle.tokenizer,
            )
            st_sng = seal_hermitian_gram_pair_v2(
                sng_out,
                sng_out,
                g_t,
                g_t,
                m_complete,
                already_unified=False,
                codec_name=codec_name,
                frontend_name="T_SINGER",
                input_iq_sha256=iq_tag,
                seal_sequence_id=r_idx,
                diagnostics={"subpanel": "B", "arm": "T_SINGER", "singer_max_defect": sng_def},
                codec_renderer=codec_renderer,
                tokenizer=bundle.tokenizer,
            )
            if st_b0.canonical_table_sha256 != st_edge.canonical_table_sha256:
                b_b0_equals_edge_all = False

            for st_arm in (st_em2, st_edge, st_b0, st_sng):
                rt = st_arm.diagnostics.get("seal_v2_readout", {})
                b_max_abs_pre_clamp = max(b_max_abs_pre_clamp, float(rt.get("max_abs_pre_clamp", 0.0)))
                b_max_abs_post_clamp = max(b_max_abs_post_clamp, float(rt.get("max_abs_post_clamp", 0.0)))
                b_n_radial_clipped += int(rt.get("n_radial_clipped", 0))

            # Sealed-table holonomy non-erasure check (read directly from sealed q127 table!)
            em2_sd = 1 if _sealed_table_holonomy_defect(st_em2.state) > hol_b_non_erasure_thresh else 0
            edge_sd = 1 if _sealed_table_holonomy_defect(st_edge.state) > hol_b_non_erasure_thresh else 0
            sng_sd = 1 if _sealed_table_holonomy_defect(st_sng.state) > hol_b_non_erasure_thresh else 0
            ang_em2_sd.append(em2_sd)
            ang_edge_sd.append(edge_sd)
            ang_sng_sd.append(sng_sd)

            # Layer-3 chord (2,3) evaluation across T_EM2, T_EDGE, T_B0_PHYS, T_SINGER
            he, re_i, pe_i, s1, c1 = _run_single_sealed_host_eval_detailed(
                bundle,
                st_em2,
                q_spec_chord23,
                aliases,
                gate_mode=gate_mode,
                verify_parent_immutable=verify_parent_immutable,
                execution_mode_locked=exec_mode,
            )
            hd, rd_i, pd_i, s2, c2 = _run_single_sealed_host_eval_detailed(
                bundle,
                st_edge,
                q_spec_chord23,
                aliases,
                gate_mode=gate_mode,
                verify_parent_immutable=verify_parent_immutable,
                execution_mode_locked=exec_mode,
            )
            hb, rb_i, _pb_i, s3, c3 = _run_single_sealed_host_eval_detailed(
                bundle,
                st_b0,
                q_spec_chord23,
                aliases,
                gate_mode=gate_mode,
                verify_parent_immutable=verify_parent_immutable,
                execution_mode_locked=exec_mode,
            )
            hs, rs_i, ps_i, s4, c4 = _run_single_sealed_host_eval_detailed(
                bundle,
                st_sng,
                q_spec_chord23,
                aliases,
                gate_mode=gate_mode,
                verify_parent_immutable=verify_parent_immutable,
                execution_mode_locked=exec_mode,
            )
            # Ruling M-5 diagnostic telemetry on T_EM2 edge (0,1) (excluded from Layer-3 >= 0.95 parity!)
            he01, re01, pe01, s5, c5 = _run_single_sealed_host_eval_detailed(
                bundle,
                st_em2,
                q_spec_edge01_diag,
                aliases,
                gate_mode=gate_mode,
                verify_parent_immutable=verify_parent_immutable,
                execution_mode_locked=exec_mode,
            )
            all_seals_ok = all_seals_ok and s1 and s2 and s3 and s4 and s5
            all_caches_intact = all_caches_intact and c1 and c2 and c3 and c4 and c5

            ang_em2_h.append(he)
            ang_edge_h.append(hd)
            ang_b0_h.append(hb)
            ang_sng_h.append(hs)
            ang_em2_r.append(re_i)
            ang_edge_r.append(rd_i)
            ang_b0_r.append(rb_i)
            ang_sng_r.append(rs_i)
            ang_em2_p.append(pe_i)
            ang_edge_p.append(pd_i)
            ang_sng_p.append(ps_i)
            ang_em2_e01_h.append(he01)
            ang_em2_e01_r.append(re01)
            ang_em2_e01_p.append(pe01)
            ang_em2_hr.append(1 if (re_i == 1 and em2_sd == 1) else 0)
            ang_edge_hr.append(1 if (rd_i == 1 and edge_sd == 1) else 0)
            ang_sng_hr.append(1 if (rs_i == 1 and sng_sd == 1) else 0)

        ang_layer1_mcnemar = exact_mcnemar_1s_greater(
            [bool(x) for x in ang_sng_d], [bool(x) for x in ang_raw_d]
        )
        ang_em2_sealed_mcnemar = exact_mcnemar_1s_greater(
            [bool(x) for x in ang_sng_sd], [bool(x) for x in ang_em2_sd]
        )
        b_per_angle_host[ang_key] = {
            "defect_angle_rad": ang_f,
            "common_physical_root_ids": ang_root_ids,
            "expected_n_roots": nb_total,
            "evaluated_n_roots": nb_eval,
            "n_roots_in_suite": nb_total,
            "n_roots_evaluated": nb_eval,
            "em2_host_strict_pass": int(sum(ang_em2_h)),
            "edge_host_strict_pass": int(sum(ang_edge_h)),
            "b0_host_strict_pass": int(sum(ang_b0_h)),
            "singer_host_strict_pass": int(sum(ang_sng_h)),
            "em2_rule_host_pass": int(sum(ang_em2_r)),
            "edge_rule_host_pass": int(sum(ang_edge_r)),
            "b0_rule_host_pass": int(sum(ang_b0_r)),
            "singer_rule_host_pass": int(sum(ang_sng_r)),
            "em2_holonomy_rule_host_pass": int(sum(ang_em2_hr)),
            "edge_holonomy_rule_host_pass": int(sum(ang_edge_hr)),
            "singer_holonomy_rule_host_pass": int(sum(ang_sng_hr)),
            "em2_chord23_host_vs_rule_parity_rate": float(sum(ang_em2_p) / max(1, nb_eval)),
            "edge_chord23_host_vs_rule_parity_rate": float(sum(ang_edge_p) / max(1, nb_eval)),
            "singer_chord23_host_vs_rule_parity_rate": float(sum(ang_sng_p) / max(1, nb_eval)),
            "em2_edge01_diag_host_pass": int(sum(ang_em2_e01_h)),
            "em2_edge01_diag_rule_host_pass": int(sum(ang_em2_e01_r)),
            "em2_edge01_diag_parity_rate": float(sum(ang_em2_e01_p) / max(1, nb_eval)),
            "raw_g0_defect_detected_count": int(sum(ang_raw_d)),
            "post_em2_g2_defect_detected_count": int(sum(ang_post_d)),
            "post_em2_g2_nonzero_holonomy_count": int(sum(ang_post_nz_d)),
            "singer_defect_detected_count": int(sum(ang_sng_d)),
            "em2_sealed_holonomy_detected_count": int(sum(ang_em2_sd)),
            "edge_sealed_holonomy_detected_count": int(sum(ang_edge_sd)),
            "singer_sealed_holonomy_detected_count": int(sum(ang_sng_sd)),
            "stratum_layer1_non_erasure_mcnemar": ang_layer1_mcnemar,
            "stratum_em2_sealed_non_erasure_mcnemar": ang_em2_sealed_mcnemar,
        }
        b_em2_host_all.extend(ang_em2_h)
        b_edge_host_all.extend(ang_edge_h)
        b_b0_host_all.extend(ang_b0_h)
        b_sng_host_all.extend(ang_sng_h)
        b_rule_all.extend(ang_em2_r)
        b_edge_rule_all.extend(ang_edge_r)
        b_b0_rule_all.extend(ang_b0_r)
        b_sng_rule_all.extend(ang_sng_r)
        b_em2_parity_all.extend(ang_em2_p)
        b_edge_parity_all.extend(ang_edge_p)
        b_sng_parity_all.extend(ang_sng_p)
        b_em2_edge01_diag_host_all.extend(ang_em2_e01_h)
        b_em2_edge01_diag_rule_all.extend(ang_em2_e01_r)
        b_em2_edge01_diag_parity_all.extend(ang_em2_e01_p)
        b_raw_det_all.extend(ang_raw_d)
        b_post_det_all.extend(ang_post_d)
        b_post_nonzero_det_all.extend(ang_post_nz_d)
        b_sng_det_all.extend(ang_sng_d)
        b_em2_sealed_det_all.extend(ang_em2_sd)
        b_edge_sealed_det_all.extend(ang_edge_sd)
        b_sng_sealed_det_all.extend(ang_sng_sd)
        b_em2_hol_rule_all.extend(ang_em2_hr)
        b_edge_hol_rule_all.extend(ang_edge_hr)
        b_sng_hol_rule_all.extend(ang_sng_hr)

    b_evaluated_total = len(b_em2_host_all)
    b_all_angles_complete = bool(b_per_angle_host) and all(
        int(row["evaluated_n_roots"]) == int(row["expected_n_roots"]) and int(row["expected_n_roots"]) > 0
        for row in b_per_angle_host.values()
    )
    b_full_cov = bool(
        max_roots_per_subpanel is None
        and b_all_angles_complete
        and b_evaluated_total == b_expected_total
    )
    b_layer1_non_erasure_mcnemar = exact_mcnemar_1s_greater(
        [bool(x) for x in b_sng_det_all], [bool(x) for x in b_raw_det_all]
    )
    b_em2_sealed_non_erasure_mcnemar = exact_mcnemar_1s_greater(
        [bool(x) for x in b_sng_sealed_det_all], [bool(x) for x in b_em2_sealed_det_all]
    )
    # Pre-locked fixed-stratified inference (Dot #67 Item 1): exact per-stratum one-sided
    # McNemar with Holm-Bonferroni FWER control across the K fixed angle strata {pi/2, 2*pi/3}.
    # Pooled unstratified McNemar is retained strictly as descriptive summary only.
    _b_strat_keys = sorted(b_per_angle_host.keys())
    _b_strat_l1_raw = {
        k: float(b_per_angle_host[k]["stratum_layer1_non_erasure_mcnemar"]["exact_p_1s_proposed_gt_baseline"])
        for k in _b_strat_keys
    }
    _b_strat_em2_raw = {
        k: float(b_per_angle_host[k]["stratum_em2_sealed_non_erasure_mcnemar"]["exact_p_1s_proposed_gt_baseline"])
        for k in _b_strat_keys
    }
    _b_strat_l1_step = holm_bonferroni_stepdown([_b_strat_l1_raw[k] for k in _b_strat_keys], fwer_alpha=0.05)
    _b_strat_em2_step = holm_bonferroni_stepdown([_b_strat_em2_raw[k] for k in _b_strat_keys], fwer_alpha=0.05)
    _b_strat_l1_adj = {k: float(r["holm_adjusted_p"]) for k, r in zip(_b_strat_keys, _b_strat_l1_step)}
    _b_strat_em2_adj = {k: float(r["holm_adjusted_p"]) for k, r in zip(_b_strat_keys, _b_strat_em2_step)}
    b_stratified_layer1_holm = {
        "method": "FIXED_STRATIFIED_PER_STRATUM_EXACT_MCNEMAR_HOLM",
        "k_strata": len(_b_strat_keys),
        "alpha_fwer": 0.05,
        "per_stratum_p_1s": _b_strat_l1_raw,
        "holm_adjusted_p": _b_strat_l1_adj,
        "all_strata_reject_alpha_0p05": bool(_b_strat_l1_step) and all(bool(r["holm_rejected"]) for r in _b_strat_l1_step),
        "all_strata_p_lt_1e6": bool(_b_strat_l1_raw) and all(v < 1e-6 for v in _b_strat_l1_raw.values()),
    }
    b_stratified_em2_sealed_holm = {
        "method": "FIXED_STRATIFIED_PER_STRATUM_EXACT_MCNEMAR_HOLM",
        "k_strata": len(_b_strat_keys),
        "alpha_fwer": 0.05,
        "per_stratum_p_1s": _b_strat_em2_raw,
        "holm_adjusted_p": _b_strat_em2_adj,
        "all_strata_reject_alpha_0p05": bool(_b_strat_em2_step) and all(bool(r["holm_rejected"]) for r in _b_strat_em2_step),
        "all_strata_p_lt_1e6": bool(_b_strat_em2_raw) and all(v < 1e-6 for v in _b_strat_em2_raw.values()),
    }
    b_query_scope_disclosure = {
        "primary_layer3_query": "(2,3)+(2,3) mod 4 = 2*x_23 mod 4",
        "what_it_measures": (
            "Oracle and frozen-host synthetic readout feasibility of the EM2-preserved chord (2,3) "
            "on a sealed holonomy-bearing graph; under Z4, 2*x mod 4 is 180-deg quotiented "
            "(does not distinguish x from x+2 mod 4)."
        ),
        "what_it_does_not_measure": (
            "Does NOT claim repair of the legacy defective-edge (0,1)+(2,3) query (reported "
            "separately in em2_edge01_diagnostic_telemetry); does NOT represent two independent "
            "physical H0/H1 observations (the same sealed graph is passed to both H0 and H1 slots)."
        ),
        "legacy_01_23_query_repaired": False,
        "h0_h1_same_graph_replicated": True,
        "statistical_design": "FIXED_STRATIFIED_PER_STRATUM_EXACT_MCNEMAR_HOLM_K2",
        "prelocked_null_hypothesis": (
            "Per-stratum one-sided nulls H0_s: P(EM2_detect | theta_s) <= P(Singer_detect | theta_s) "
            "for each fixed angle stratum theta_s in {pi/2, 2*pi/3}, FWER-controlled via "
            "Holm-Bonferroni (alpha=0.05, K=2). Pooled unstratified McNemar is descriptive only "
            "and is NOT claimed valid for a composite heterogeneous-strata average-effect null."
        ),
        "pooled_mcnemar_descriptive_only": True,
    }
    b_em2_chord23_parity_rate = float(sum(b_em2_parity_all) / max(1, b_evaluated_total))
    b_edge_chord23_parity_rate = float(sum(b_edge_parity_all) / max(1, b_evaluated_total))
    b_sng_chord23_parity_rate = float(sum(b_sng_parity_all) / max(1, b_evaluated_total))
    b_layer3_parity_passed = bool(
        b_em2_chord23_parity_rate >= 0.95
        and b_edge_chord23_parity_rate >= 0.95
        and b_sng_chord23_parity_rate >= 0.95
    )
    sub_b_host = {
        "hol_schema_version": "hol_v2_1",
        "evaluated_on_host": True,
        "evaluation_scope": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
        "codec_name": str(codec_name),
        "execution_mode_executed": exec_mode,
        "used_cached_batched_path": use_cached_batched,
        "used_serial_no_cache_path": use_serial_no_cache,
        "q1_execution_mode_honored": True,
        "b0_equals_edge_at_cfo0": bool(b_b0_equals_edge_all),
        "max_abs_pre_clamp": float(b_max_abs_pre_clamp),
        "max_abs_post_clamp": float(b_max_abs_post_clamp),
        "n_radial_clipped": int(b_n_radial_clipped),
        "common_physical_root_ids": b_root_ids,
        "expected_n_roots": b_expected_total,
        "evaluated_n_roots": b_evaluated_total,
        "full_coverage_verified": b_full_cov,
        "per_angle": b_per_angle_host,
        "n_roots_evaluated_total": b_evaluated_total,
        "primary_layer3_query_edge": "chord_23",
        "layer3_parity_scope_arms": ["T_SINGER", "T_EDGE", "T_EM2_CHORD_23"],
        "layer3_parity_threshold": 0.95,
        "layer3_scoped_parity_rates": {
            "T_SINGER": b_sng_chord23_parity_rate,
            "T_EDGE": b_edge_chord23_parity_rate,
            "T_EM2_CHORD_23": b_em2_chord23_parity_rate,
        },
        "layer3_scoped_parity_passed": bool(b_layer3_parity_passed),
        "em2_edge01_diagnostic_telemetry": {
            "excluded_from_layer3_parity_gate": True,
            "ruling_ref": "Ruling M-5",
            "reason": "EM2(0.65) preserves holonomy leaving defective edge (0,1) at 52.31 deg (pi/2) and 70.83 deg (2*pi/3) > 45 deg",
            "em2_edge01_host_pass_total": int(sum(b_em2_edge01_diag_host_all)),
            "em2_edge01_rule_host_pass_total": int(sum(b_em2_edge01_diag_rule_all)),
            "em2_edge01_host_vs_rule_parity_rate": float(sum(b_em2_edge01_diag_parity_all) / max(1, b_evaluated_total)),
        },
        "em2_host_strict_pass_total": int(sum(b_em2_host_all)),
        "edge_host_strict_pass_total": int(sum(b_edge_host_all)),
        "b0_host_strict_pass_total": int(sum(b_b0_host_all)),
        "singer_host_strict_pass_total": int(sum(b_sng_host_all)),
        "em2_rule_host_pass_total": int(sum(b_rule_all)),
        "edge_rule_host_pass_total": int(sum(b_edge_rule_all)),
        "singer_rule_host_pass_total": int(sum(b_sng_rule_all)),
        "em2_holonomy_rule_host_pass_total": int(sum(b_em2_hol_rule_all)),
        "edge_holonomy_rule_host_pass_total": int(sum(b_edge_hol_rule_all)),
        "singer_holonomy_rule_host_pass_total": int(sum(b_sng_hol_rule_all)),
        "raw_g0_defect_detected_total": int(sum(b_raw_det_all)),
        "post_em2_g2_nonzero_holonomy_total": int(sum(b_post_nonzero_det_all)),
        "singer_defect_detected_total": int(sum(b_sng_det_all)),
        "em2_sealed_holonomy_detected_total": int(sum(b_em2_sealed_det_all)),
        "edge_sealed_holonomy_detected_total": int(sum(b_edge_sealed_det_all)),
        "singer_sealed_holonomy_detected_total": int(sum(b_sng_sealed_det_all)),
        "query_scope_disclosure": b_query_scope_disclosure,
        "stratified_layer1_non_erasure_holm": b_stratified_layer1_holm,
        "stratified_em2_sealed_non_erasure_holm": b_stratified_em2_sealed_holm,
        "pooled_mcnemar_descriptive_only": True,
        "layer1_non_erasure_mcnemar": b_layer1_non_erasure_mcnemar,
        "em2_sealed_non_erasure_mcnemar": b_em2_sealed_non_erasure_mcnemar,
    }

    # ------------------------------------------------------------------
    # Subpanel C: Chirality fixture (explicitly NOT claimed as host readout)
    # ------------------------------------------------------------------
    sub_c_fix = dict(hol_suite["subpanel_c"])
    sub_c_fix["is_host_evidence"] = False
    sub_c_fix["evidence_scope"] = "FRONTEND_SYNTHETIC_FIXTURE_ONLY"
    sub_c_host = {
        "evaluated_on_host": False,
        "is_host_evidence": False,
        "evidence_scope": "FRONTEND_SYNTHETIC_FIXTURE_ONLY",
        "evaluation_scope": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
        "reason": (
            "Un-sliced q127 3blk-QPSK chirality Im(W_c) sign preservation and dd_unit/Z4 erasure "
            "are audited strictly at the frontend quantization layer, not claimed as frozen-host readout."
        ),
    }

    # ------------------------------------------------------------------
    # Subpanel D: Admission rejection fixture + real sealed Nyquist 1.15*pi host check
    # ------------------------------------------------------------------
    sub_d_fix = dict(hol_suite["subpanel_d"])
    sub_d_fix["is_host_evidence"] = False
    sub_d_fix["evidence_scope"] = "FRONTEND_SYNTHETIC_FIXTURE_ONLY"
    for _d_key in ("nyquist_1p15pi", "witness_h_period128", "witness_c_interferer_20dB"):
        if isinstance(sub_d_fix.get(_d_key), dict):
            _d_copy = dict(sub_d_fix[_d_key])
            _d_copy["is_host_evidence"] = False
            _d_copy["evidence_scope"] = "FRONTEND_SYNTHETIC_FIXTURE_ONLY"
            sub_d_fix[_d_key] = _d_copy
    nd_total = int(sub_d_fix["n_roots_per_attack"])
    nd_eval = _cap(nd_total)
    tau = centered_tau(BURST_LEN)
    dw_115 = 1.15 * math.pi
    d_glrt_rej_ok: list[int] = []
    d_rule_false_adm: list[int] = []
    d_host_false_adm: list[int] = []
    d_root_ids: list[str] = []

    for r_idx in range(nd_eval):
        d_root_ids.append(f"HOL_D|NYQ_115|r{r_idx:06d}")
        rng_lay = derive_rng("hol_subpanel_d", "NYQ_115", r_idx, "layout", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        rng_pil = derive_rng("hol_subpanel_d", "NYQ_115", r_idx, "pilot", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        rng_pha = derive_rng("hol_subpanel_d", "NYQ_115", r_idx, "phase", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        rng_noi = derive_rng("hol_subpanel_d", "NYQ_115", r_idx, "noise", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        starts = sample_slot_starts(4, rng_lay)
        pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
        phases = [int(x) for x in rng_pha.integers(0, 4, size=4)]
        omegas = (0.0, dw_115, 0.0, dw_115)
        sigma = math.sqrt(0.5 * (10.0 ** (-10.0 / 10.0)))
        page = np.zeros(PAGE_LEN, dtype=np.complex128)
        for m, sb in enumerate(starts):
            off = int(sb) * HOP_LEN
            page[off : off + BURST_LEN] = pilot * np.exp(1j * float(omegas[m]) * tau)
        page += rng_noi.normal(0.0, sigma, size=PAGE_LEN) + 1j * rng_noi.normal(0.0, sigma, size=PAGE_LEN)
        pg_i16 = quantize_f64_to_adc_i16(page)
        for m in range(4):
            pg_i16 = apply_slot_c4_i16(pg_i16, starts[m], phases[m], verify=False)

        st_d = fe.extract_and_seal(
            pg_i16,
            PermittedPhysicalMetadataV2(
                frontend_name="T_EM2",
                mode="full",
                pilot_template=pilot,
                codec_name=codec_name,
            ),
            codec_renderer=codec_renderer,
            tokenizer=bundle.tokenizer,
        )
        glrt_tel = st_d.diagnostics.get("glrt_admission", {})
        edge01_decs = [dd for dd in glrt_tel.get("edge_decisions", []) if int(dd["i"]) == 0 and int(dd["j"]) == 1]
        edge01_rejected = (
            (len(edge01_decs) == 1 and not bool(edge01_decs[0]["admitted"]))
            or int(st_d.state.pair_rows[0][0]) == 0
        ) and int(st_d.state.pair_rows[0][0]) == 0
        d_glrt_rej_ok.append(1 if edge01_rejected else 0)

        aliases = _draw_aliases_v2("hol_subpanel_d", "NYQ_115", r_idx, 4)
        q_rng = derive_rng("hol_subpanel_d", "NYQ_115", r_idx, "query", prefix=STAGE22_1B_V2_DOMAIN_PREFIX)
        delta = int(q_rng.integers(0, 4))
        opt_res = tuple(int(x) for x in q_rng.permutation(4))
        q_spec = _make_comp_spec(
            query_id=f"HOL_D_NYQ115|r{r_idx:06d}|sum_01_23",
            page_tag="CLEAN",
            aliases=aliases,
            edge1=(0, 1),
            edge2=(2, 3),
            delta=delta,
            opt_residues=opt_res,  # type: ignore[arg-type]
            phases_z4=phases,
            meta={"subpanel": "D_nyquist_1p15pi", "root_idx": r_idx},
        )
        h_ok, r_ok, s_ok, c_ok = _run_single_sealed_host_eval(
            bundle,
            st_d,
            q_spec,
            aliases,
            gate_mode=gate_mode,
            verify_parent_immutable=verify_parent_immutable,
            execution_mode_locked=exec_mode,
        )
        all_seals_ok = all_seals_ok and s_ok
        all_caches_intact = all_caches_intact and c_ok
        d_rule_false_adm.append(r_ok)
        d_host_false_adm.append(h_ok)

    nyq_rej_ok = (
        len(d_glrt_rej_ok) > 0
        and (len(d_glrt_rej_ok) == nd_eval)
        and all(v == 1 for v in d_glrt_rej_ok)
        and all(v == 0 for v in d_rule_false_adm)
        and all(v == 0 for v in d_host_false_adm)
    )
    d_full_cov = bool(max_roots_per_subpanel is None and nd_total > 0 and nd_eval == nd_total)
    sub_d_host = {
        "evaluated_on_host": True,
        "evaluation_scope": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
        "execution_mode_executed": exec_mode,
        "used_cached_batched_path": use_cached_batched,
        "used_serial_no_cache_path": use_serial_no_cache,
        "q1_execution_mode_honored": True,
        "common_physical_root_ids": d_root_ids,
        "expected_n_roots": nd_total,
        "evaluated_n_roots": nd_eval,
        "full_coverage_verified": d_full_cov,
        "nyquist_1p15pi_host_check": {
            "codec_name": str(codec_name),
            "common_physical_root_ids": d_root_ids,
            "expected_n_roots": nd_total,
            "evaluated_n_roots": nd_eval,
            "full_coverage_verified": d_full_cov,
            "n_roots_in_suite": nd_total,
            "n_roots_evaluated": nd_eval,
            "glrt_edge01_rejected_count": int(sum(d_glrt_rej_ok)),
            "rule_host_false_admission_count": int(sum(d_rule_false_adm)),
            "frozen_host_false_admission_count": int(sum(d_host_false_adm)),
            "glrt_rejection_passed": bool(nyq_rej_ok),
        },
        "witness_h_and_witness_c_scope": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
        "witness_h_and_witness_c_evaluated_on_host": False,
        "witness_h_and_witness_c_is_host_evidence": False,
        "witness_h_and_witness_c_evidence_scope": "FRONTEND_SYNTHETIC_FIXTURE_ONLY",
    }

    weights_sha_end = hash_frozen_model_weights_sha256(bundle.model)
    weights_immutable = weights_sha_start == weights_sha_end
    fixture_ok = bool(hol_suite.get("passed", False))
    integrity_ok = bool(all_seals_ok and all_caches_intact and weights_immutable)
    full_coverage_verified = bool(
        (max_roots_per_subpanel is None) and a_full_cov and b_full_cov and d_full_cov
    )
    partial_eval = bool(not full_coverage_verified)
    full_suite_passed = bool(integrity_ok and fixture_ok and nyq_rej_ok and full_coverage_verified)
    passed = bool(full_suite_passed or (bool(bundle.is_mock) and integrity_ok and fixture_ok and nyq_rej_ok))
    hol_status = (
        "PASS"
        if full_suite_passed
        else (
            "PASS_PARTIAL_DIAGNOSTIC"
            if (partial_eval and integrity_ok and fixture_ok and nyq_rej_ok)
            else "FAIL"
        )
    )

    subpanel_scopes = {
        "subpanel_a": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
        "subpanel_b": "FROZEN_HOST_FREE_RUN_ON_SEALED_GRAPH_STATE",
        "subpanel_c": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
        "subpanel_d": "FRONTEND_ADMISSION_AND_CHIRALITY_FIXTURE",
    }

    hol_v2_1_rule_host_passed = bool(
        a_b0_equals_edge_all
        and b_b0_equals_edge_all
        and a_max_abs_post_clamp <= 1.0 + 1e-12
        and b_max_abs_post_clamp <= 1.0 + 1e-12
        and sum(a_em2_rule) == na_eval
        and sum(a_edge_rule) == 0
        and sum(b_em2_hol_rule_all) == b_evaluated_total
        and sum(b_edge_hol_rule_all) == b_evaluated_total
        and sum(b_sng_hol_rule_all) == 0
        and sum(b_rule_all) == b_evaluated_total
        and sum(b_edge_rule_all) == b_evaluated_total
        and sum(b_sng_rule_all) == b_evaluated_total
        and nyq_rej_ok
    )
    hol_v2_1_option_b_summary = {
        "hol_schema_version": "hol_v2_1",
        "option_b_conjunctive_iut": True,
        "subpanel_a_k1_alpha": 0.05,
        "subpanel_a_b0_equals_edge_at_cfo0": bool(a_b0_equals_edge_all),
        "subpanel_a_em2_vs_edge_host_mcnemar": a_k1_mcnemar_host,
        "subpanel_a_em2_vs_edge_rule_host_mcnemar": a_k1_mcnemar_rule,
        "subpanel_b_query_scope_disclosure": b_query_scope_disclosure,
        "subpanel_b_stratified_layer1_holm": b_stratified_layer1_holm,
        "subpanel_b_stratified_em2_sealed_holm": b_stratified_em2_sealed_holm,
        "subpanel_b_pooled_mcnemar_descriptive_only": True,
        "subpanel_b_layer1_non_erasure_mcnemar": b_layer1_non_erasure_mcnemar,
        "subpanel_b_em2_sealed_non_erasure_mcnemar": b_em2_sealed_non_erasure_mcnemar,
        "subpanel_b_layer3_parity_scope_arms": ["T_SINGER", "T_EDGE", "T_EM2_CHORD_23"],
        "subpanel_b_layer3_excluded_diagnostic_arms": ["T_EM2_EDGE_01_52P31DEG_GT_45DEG"],
        "subpanel_b_layer3_scoped_parity_rates": sub_b_host["layer3_scoped_parity_rates"],
        "subpanel_b_layer3_scoped_parity_passed": bool(b_layer3_parity_passed),
        "max_abs_post_clamp_all": float(max(a_max_abs_post_clamp, b_max_abs_post_clamp)),
        "rule_host_hol_v2_1_passed": bool(hol_v2_1_rule_host_passed),
        "frozen_host_hol_v2_1_passed": bool(
            a_b0_equals_edge_all
            and float(a_k1_mcnemar_host["exact_p_1s_proposed_gt_baseline"]) < 0.05
            and bool(b_stratified_layer1_holm["all_strata_reject_alpha_0p05"])
            and bool(b_stratified_em2_sealed_holm["all_strata_reject_alpha_0p05"])
            and bool(b_stratified_layer1_holm["all_strata_p_lt_1e6"])
            and bool(b_stratified_em2_sealed_holm["all_strata_p_lt_1e6"])
            and b_layer3_parity_passed
            and nyq_rej_ok
        ),
    }

    return {
        "schema": "stage22_1bt_hol_frozen_host_eval_v2",
        "hol_schema_version": "hol_v2_1",
        "spec_id": STAGE22_1B_V2_SPEC_ID,
        "host_evaluated": True,
        "execution_mode_locked": exec_mode,
        "execution_mode_executed": exec_mode,
        "used_cached_batched_path": use_cached_batched,
        "used_serial_no_cache_path": use_serial_no_cache,
        "q1_execution_mode_honored": True,
        "full_coverage_verified": full_coverage_verified,
        "common_physical_root_ids": {
            "subpanel_a": a_root_ids,
            "subpanel_b": b_root_ids,
            "subpanel_d": d_root_ids,
        },
        "expected_n_roots": {
            "subpanel_a": na_total,
            "subpanel_b": b_expected_total,
            "subpanel_d": nd_total,
        },
        "evaluated_n_roots": {
            "subpanel_a": na_eval,
            "subpanel_b": b_evaluated_total,
            "subpanel_d": nd_eval,
        },
        "partial_subpanel_eval": partial_eval,
        "full_suite_passed": full_suite_passed,
        "status": hol_status,
        "is_mock_host": bool(bundle.is_mock),
        "host_repo_id": bundle.repo_id,
        "host_revision": bundle.revision,
        "host_arch_name": bundle.arch_name,
        "device": str(bundle.device),
        "dtype": str(bundle.dtype),
        "gate_mode": str(gate_mode),
        "codec_name": str(codec_name),
        "runtime_tokenizer_binding_audit": tok_bind_audit,
        "frozen_weights_sha256": weights_sha_start,
        "frozen_weights_sha256_end": weights_sha_end,
        "frozen_weights_immutable": bool(weights_immutable),
        "hol_v2_1_option_b_summary": hol_v2_1_option_b_summary,
        "subpanel_scopes": subpanel_scopes,
        "subpanel_a": {
            "evaluation_scope": subpanel_scopes["subpanel_a"],
            "frontend_synthetic_fixture_audit": sub_a_fix,
            "frozen_host_free_run_eval": sub_a_host,
        },
        "subpanel_b": {
            "evaluation_scope": subpanel_scopes["subpanel_b"],
            "frontend_synthetic_fixture_audit": sub_b_fix,
            "frozen_host_free_run_eval": sub_b_host,
        },
        "subpanel_c": {
            "evaluation_scope": subpanel_scopes["subpanel_c"],
            "frontend_synthetic_fixture_audit": sub_c_fix,
            "frozen_host_free_run_eval": sub_c_host,
        },
        "subpanel_d": {
            "evaluation_scope": subpanel_scopes["subpanel_d"],
            "frontend_synthetic_fixture_audit": sub_d_fix,
            "frozen_host_free_run_eval": sub_d_host,
        },
        "root_binary_vectors": {
            "subpanel_a": {
                "em2_host_ok": a_em2_host,
                "edge_host_ok": a_edge_host,
                "b0_host_ok": a_b0_host,
                "rule_host_ok": a_em2_rule,
                "edge_rule_host_ok": a_edge_rule,
                "b0_rule_host_ok": a_b0_rule,
                "em2_host_vs_rule_parity_ok": a_em2_parity,
                "edge_host_vs_rule_parity_ok": a_edge_parity,
            },
            "subpanel_b": {
                "em2_host_ok": b_em2_host_all,
                "edge_host_ok": b_edge_host_all,
                "b0_host_ok": b_b0_host_all,
                "singer_host_ok": b_sng_host_all,
                "rule_host_ok": b_rule_all,
                "edge_rule_host_ok": b_edge_rule_all,
                "b0_rule_host_ok": b_b0_rule_all,
                "singer_rule_host_ok": b_sng_rule_all,
                "em2_holonomy_rule_host_ok": b_em2_hol_rule_all,
                "edge_holonomy_rule_host_ok": b_edge_hol_rule_all,
                "singer_holonomy_rule_host_ok": b_sng_hol_rule_all,
                "em2_chord23_host_vs_rule_parity_ok": b_em2_parity_all,
                "edge_chord23_host_vs_rule_parity_ok": b_edge_parity_all,
                "singer_chord23_host_vs_rule_parity_ok": b_sng_parity_all,
                "em2_edge01_diag_host_ok": b_em2_edge01_diag_host_all,
                "em2_edge01_diag_rule_host_ok": b_em2_edge01_diag_rule_all,
                "em2_edge01_diag_parity_ok": b_em2_edge01_diag_parity_all,
                "raw_g0_defect_detected": b_raw_det_all,
                "post_em2_g2_defect_detected": b_post_det_all,
                "post_em2_g2_nonzero_holonomy_detected": b_post_nonzero_det_all,
                "singer_defect_detected": b_sng_det_all,
                "em2_sealed_holonomy_detected": b_em2_sealed_det_all,
                "edge_sealed_holonomy_detected": b_edge_sealed_det_all,
                "singer_sealed_holonomy_detected": b_sng_sealed_det_all,
            },
            "subpanel_d_nyquist_1p15pi": {
                "glrt_rejected_ok": d_glrt_rej_ok,
                "rule_host_false_admission_flag": d_rule_false_adm,
                "host_false_admission_flag": d_host_false_adm,
            },
        },
        "all_seals_verified": bool(all_seals_ok),
        "all_parent_caches_intact": bool(all_caches_intact),
        "integrity_passed": bool(integrity_ok),
        "frontend_fixture_passed": bool(fixture_ok),
        "nyquist_rejection_passed": bool(nyq_rej_ok),
        "passed": bool(passed),
        "wall_seconds": round(time.monotonic() - t0, 3),
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Stage 22B v2 Fail-Closed Frozen-Host Paired 1B-T Evaluator."
    )
    parser.add_argument("--lora-ckpt", type=str, default=None)
    parser.add_argument("--device", type=str, default="cpu")
    parser.add_argument("--dtype", type=str, default="float32")
    parser.add_argument("--mock", action="store_true")
    parser.add_argument("--n-roots", type=int, default=128)
    parser.add_argument("--ctrl-n", type=int, default=E1_DEFAULT_CTRL_N_V2)
    parser.add_argument("--stress-ctrl-n", type=int, default=None)
    parser.add_argument("--base-split", type=str, default=STAGE22_1B_V2_BASE_SPLIT)
    parser.add_argument("--split-tier", type=str, choices=("pub128", "blind64"), default="pub128")
    parser.add_argument("--panels", type=str, default=",".join(ALL_PANELS_1BT_V2))
    parser.add_argument("--frontends", type=str, default=",".join(ALL_FRONTENDS_V2))
    parser.add_argument("--clean-g", type=float, default=0.0)
    parser.add_argument("--clean-snr", type=float, default=10.0)
    parser.add_argument("--degraded-g", type=float, default=4.0)
    parser.add_argument("--degraded-snr", type=float, default=5.0)
    parser.add_argument("--codec-name", type=str, default="base352")
    parser.add_argument(
        "--p2-mode",
        type=str,
        choices=("frozen_v2", "cob_null_shrink_p2_a1"),
        default="frozen_v2",
    )
    parser.add_argument("--no-controls", action="store_true")
    parser.add_argument("--no-batched-decode", action="store_true")
    parser.add_argument("--jsonl-stream", type=str, default=None)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--output", type=str, default=None)
    args = parser.parse_args()

    panels = tuple(p.strip() for p in args.panels.split(",") if p.strip())
    frontends = tuple(f.strip() for f in args.frontends.split(",") if f.strip())
    res = run_frozen_host_paired_eval_v2(
        lora_ckpt=args.lora_ckpt,
        device=args.device,
        dtype_str=args.dtype,
        mock=bool(args.mock),
        n_roots=int(args.n_roots),
        ctrl_n=int(args.ctrl_n),
        stress_ctrl_n=(None if args.stress_ctrl_n is None else int(args.stress_ctrl_n)),
        panels=panels,  # type: ignore[arg-type]
        frontends=frontends,  # type: ignore[arg-type]
        base_split=args.base_split,
        clean_g=float(args.clean_g),
        clean_snr=float(args.clean_snr),
        degraded_g=float(args.degraded_g),
        degraded_snr=float(args.degraded_snr),
        split_tier=args.split_tier,  # type: ignore[arg-type]
        include_controls=(not bool(args.no_controls)),
        verify_parent_immutable=True,
        use_batched_decode=(not bool(args.no_batched_decode)),
        codec_name=args.codec_name,
        jsonl_stream=args.jsonl_stream,
        resume=bool(args.resume),
        p2_mode=args.p2_mode,  # type: ignore[arg-type]
    )
    assert_all_finite(res, "eval_1bt_frozen_host_v2")
    if args.output:
        out_p = Path(args.output)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        raw = (json.dumps(res, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
        out_p.write_bytes(raw)
        print(f"Wrote {out_p.name} ({len(raw)} bytes, verdict={res['verdict']}, sha256={hashlib.sha256(raw).hexdigest()[:16]})", flush=True)
    else:
        print(json.dumps({"verdict": res["verdict"], "passed": res["passed"], "holm_k2": res["holm_k2_summary"]}, indent=2, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
