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
from typing import Any, Literal, Sequence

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
    POWER_OOD_PERTURB_RANGE_V2,
    STAGE22_1B_V2_BASE_SPLIT,
    STAGE22_1B_V2_DOMAIN_PREFIX,
    STAGE22_1B_V2_SPEC_ID,
)
from .frontend_1bt_v2 import (
    CodecRendererFn,
    FrontendNameV2,
    OracleDiagnosticMetadata,
    PermittedPhysicalMetadataV2,
    PromptBlindPhysicalFrontend1BTV2,
    SealedFrontendTable1BTV2,
    attach_late_query_v2,
    compare_semantic_states,
    solve_sealed_table_rule_host,
)
from .panels_1bt_hol import (
    ALL_PANELS_1BT_V2,
    PairedPhysicalRoot1BTV2,
    Panel1BTNameV2,
    apply_c3_triangle_cut_mask,
    apply_power_ood_perturb,
    build_shared_panels_for_cell_v2,
)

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


def clopper_pearson_zero_upper_1s(n_trials: int, alpha: float = 0.05) -> float:
    """Exact 1-sided `(1 - alpha)` Clopper-Pearson upper bound for `0 / n_trials` hits."""
    n = int(n_trials)
    if n <= 0:
        return 1.0
    return float(1.0 - (float(alpha) ** (1.0 / float(n))))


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
) -> dict[str, Any]:
    """Run `power_68`, `null_68`, and `power_ood_perturb` controls with `strict_hits == 0` enforcement."""
    eff_n = min(int(ctrl_n), len(roots))
    panel_ctrl: dict[str, Any] = {}
    all_ok = True

    for cm in ("power_68", "null_68", "power_ood_perturb"):
        cm_out: dict[str, Any] = {}
        for fn in frontends:
            if fn not in DEPLOYABLE_FRONTENDS_V2:
                continue
            strict_hits = 0
            twin_cache_eq = 0
            all_cache_intact = True
            for r_idx, root in enumerate(roots[:eff_n]):
                c_hashes: set[str] = set()
                root_all_strict = True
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
                        # Seal perturbed state with canonical + rendered SHA-256
                        from .frontend_1bt_v2 import _seal_table_v2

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
                    parent_c = _prefill_sealed_v2(bundle, st_c, gate_mode=gate_mode)
                    # Full CPU SHA-256 on ALL twin control caches (Ruling D9!)
                    c_hashes.add(parent_c.cache_sha256)
                    qs = root.queries_by_page.get(ptag, ())
                    if qs:
                        s_ids_l = []
                        for q in qs:
                            env = attach_late_query_v2(st_c, q.user_suffix)
                            _, _, s_ids = render_s20_chat_segments(
                                bundle.tokenizer, user_suffix=env.late_query_suffix, signal_text=None
                            )
                            s_ids_l.append(s_ids)
                        if use_batched_decode:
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
                            if not bool(rc["strict_correct"]):
                                root_all_strict = False
                    # Strictly CHECK verify_parent_intact return value (fixes Phase-1 L342 bug!)
                    if not bool(verify_parent_intact(parent_c)):
                        all_cache_intact = False
                if cm == "power_ood_perturb" or len(c_hashes) == 1:
                    twin_cache_eq += 1
                if root_all_strict:
                    strict_hits += 1
            cp_ub = clopper_pearson_zero_upper_1s(eff_n, alpha=0.05) if strict_hits == 0 else None
            passed_fn = bool(
                (twin_cache_eq == eff_n)
                and (strict_hits == 0)
                and all_cache_intact
            )
            if not passed_fn:
                all_ok = False
            cm_out[fn] = {
                "n_roots_checked": eff_n,
                "strict_pass": int(strict_hits),
                "twin_cache_sha256_identical_roots": int(twin_cache_eq),
                "parent_cache_intact_all": bool(all_cache_intact),
                "cp_1s_95_ub_if_zero": cp_ub,
                "passed": passed_fn,
            }
        panel_ctrl[cm] = cm_out

    return {"controls": panel_ctrl, "all_controls_passed": bool(all_ok)}


def evaluate_control_summary_verdict(ctrl_dict: Mapping[str, Any]) -> bool:
    """Return False if ANY control entry failed or recorded `strict_pass > 0`."""
    for _panel, p_val in ctrl_dict.items():
        if not bool(p_val.get("all_controls_passed", False)):
            return False
        for _cm, cm_val in p_val.get("controls", {}).items():
            for _fn, fn_val in cm_val.items():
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
) -> dict[str, Any]:
    fe = PromptBlindPhysicalFrontend1BTV2()
    per_panel: dict[str, Any] = {}
    controls_out: dict[str, Any] = {}
    pooled_root_ok: dict[FrontendNameV2, list[bool]] = {fn: [] for fn in frontends}
    pooled_rule_ok: dict[FrontendNameV2, list[bool]] = {fn: [] for fn in frontends}
    pooled_table_eq_em2_b0: list[bool] = []
    pooled_sem_eq_em2_b0: list[bool] = []
    inner_digests_checked = 0
    all_intact = True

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
                    pooled_root_ok[fn].append(bool(rec["root_strict_ok"]))
                    pooled_rule_ok[fn].append(bool(rec["rule_host_strict_ok"]))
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
                        if use_batched_decode:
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
                pooled_root_ok[fn].append(root_ok)
                pooled_rule_ok[fn].append(rule_ok)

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

        paired: dict[str, Any] = {}
        if "T_EM2" in frontends and "T_B0_PHYS" in frontends:
            em2_v = fe_root_ok["T_EM2"]
            b0_v = fe_root_ok["T_B0_PHYS"]
            byte_eq = [he == hb for he, hb in zip(fe_canon_hashes["T_EM2"], fe_canon_hashes["T_B0_PHYS"])]
            sem_eq = [
                all(not compare_semantic_states(sa, sb) for sa, sb in zip(se, sb_t))
                for se, sb_t in zip(fe_states["T_EM2"], fe_states["T_B0_PHYS"])
            ]
            pooled_table_eq_em2_b0.extend(byte_eq)
            pooled_sem_eq_em2_b0.extend(sem_eq)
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
                use_batched_decode=use_batched_decode,
            )

    pooled_metrics = {
        fn: {
            "root_strict_acc": float(sum(1 for x in pooled_root_ok[fn] if x) / max(1, len(pooled_root_ok[fn]))),
            "rule_host_row0_strict_acc": float(sum(1 for x in pooled_rule_ok[fn] if x) / max(1, len(pooled_rule_ok[fn]))),
            "n_roots_pooled": int(len(pooled_root_ok[fn])),
        }
        for fn in frontends
    }
    pooled_paired: dict[str, Any] = {}
    if "T_EM2" in frontends and "T_B0_PHYS" in frontends:
        d_r = pooled_metrics["T_EM2"]["root_strict_acc"] - pooled_metrics["T_B0_PHYS"]["root_strict_acc"]
        pr_b = 1.0 - (sum(1 for x in pooled_table_eq_em2_b0 if x) / float(max(1, len(pooled_table_eq_em2_b0))))
        pr_s = 1.0 - (sum(1 for x in pooled_sem_eq_em2_b0 if x) / float(max(1, len(pooled_sem_eq_em2_b0))))
        pooled_paired["EM2_vs_B0_PHYS"] = {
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
        "panels": per_panel,
        "pooled": {"frontends": pooled_metrics, "paired": pooled_paired},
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
    codec_name: str = "legacy_352",
    codec_renderer: CodecRendererFn | None = None,
    jsonl_stream: str | Path | None = None,
    resume: bool = False,
    _override_degraded_roots: Mapping[Panel1BTNameV2, list[PairedPhysicalRoot1BTV2]] | None = None,
) -> dict[str, Any]:
    """Execute fail-closed Stage 22B v2 paired Clean vs Degraded frozen-host evaluation."""
    t0 = time.monotonic()
    bundle, gate_mode, lora_info = load_frozen_host_with_optional_lora(
        lora_ckpt=lora_ckpt,
        device=device,
        dtype_str=dtype_str,
        mock=mock,
    )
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
        use_batched_decode=use_batched_decode,
        codec_name=codec_name,
        codec_renderer=codec_renderer,
        resume_cache=resume_cache,
        jsonl_path=jsonl_path,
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
        use_batched_decode=use_batched_decode,
        codec_name=codec_name,
        codec_renderer=codec_renderer,
        resume_cache=resume_cache,
        jsonl_path=jsonl_path,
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
        clean_lb = float(clean_res["pooled"]["paired"]["EM2_vs_B0_PHYS"]["bootstrap_10k_root_strict"]["lb_1s_95"])
        clean_ni_pass = clean_lb > delta_ni
        holm_summary["clean_ni_bootstrap_lb_1s_95"] = clean_lb
        holm_summary["clean_ni_passed"] = bool(clean_ni_pass)

    controls_ok = (
        evaluate_control_summary_verdict(clean_res["controls"])
        and evaluate_control_summary_verdict(deg_res["controls"])
        if include_controls
        else True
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
        "is_mock": bool(mock),
        "verify_parent_immutable": bool(verify_parent_immutable),
        "use_batched_repeat_interleave": bool(use_batched_decode),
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
        "frontends": list(frontends),
        "panels": list(panels),
        "clean": clean_res,
        "degraded": deg_res,
        "c3_triangle_cut_audit": c3_audit,
        "holm_k2_summary": holm_summary,
        "controls_passed": bool(controls_ok),
        "integrity_passed": bool(integrity_ok),
        "verdict": verdict,
        "passed": bool(verdict in ("PASS", "PASS_MOCK_DIAGNOSTIC")),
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
    parser.add_argument("--codec-name", type=str, default="legacy_352")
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
