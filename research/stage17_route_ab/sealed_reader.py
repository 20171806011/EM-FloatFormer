"""Sealed Parent-Prefill & Read-Only Child Cache Fork Isolation Reader for Stage 17.

Enforces Dot x Astra 6.3 persistent Section 2 process/cache isolation contract:
1. Each physical page is prefilled ONCE into an immutable parent cache record (`parent_id`),
   capturing BOTH full-attention KV tensors AND Qwen3.5 GatedDeltaNet `conv_states` + `recurrent_states`
   plus the active `prefix_latched` gate bit.
2. Every late query spawns a distinct child handle (`child_id != parent_id`) via deep-cloning
   `stage14/gated_lora.py::clone_session_cache` (zero buffer aliasing), runs ONLY the late query
   suffix tokens (ZERO re-encoding of the raw page), and verifies the parent cache SHA-256 is
   BIT-IDENTICAL after every child fork.
3. Pure-text clean sessions execute with `clean_bypass=True` (zero `base+0`) and verify bitwise
   equality (`max_abs_diff = 0.0`) on logits and caches.
4. Supports strict single-letter legal output parsing (`A..E` depending on choice set) with zero
   `<think>` leakage verification.
"""
from __future__ import annotations

import hashlib
import inspect
import uuid
from dataclasses import dataclass
from typing import Any, Literal, Sequence

import torch
import torch.nn as nn

from research.stage14_open_signal.gated_lora import (
    GateMode,
    ModalityGateState,
    QWEN35_FULL_ATTN_LAYER_INDICES,
    build_causal_gate_mask,
    clone_session_cache,
    modality_gate_context,
)
from research.stage16_three_tracks.track2_stage3b_bridge.residual_bridge_307 import (
    _extract_cache_tensors,
    _tensor_raw_bytes,
)


def _forward_accepts_cache_kw(model: nn.Module) -> bool:
    try:
        return "cache" in inspect.signature(model.forward).parameters
    except (TypeError, ValueError):
        return False


def _extract_cache(out: Any) -> Any:
    c = getattr(out, "cache", None)
    return c if c is not None else getattr(out, "past_key_values", None)


def _get_text_config(model: nn.Module) -> Any:
    cfg = getattr(model, "config", None)
    return getattr(cfg, "text_config", cfg)


def _resolve_full_attn_layers(model: nn.Module) -> frozenset[int]:
    cfg = _get_text_config(model)
    ltypes = getattr(cfg, "layer_types", None)
    if ltypes is not None:
        return frozenset(i for i, lt in enumerate(ltypes) if lt == "full_attention")
    n_layers = int(getattr(cfg, "num_hidden_layers", 0) or 0)
    if n_layers == 32:
        return QWEN35_FULL_ATTN_LAYER_INDICES
    return frozenset(range(n_layers))


def _resolve_think_ids(tokenizer: Any) -> set[int]:
    ids: set[int] = set()
    for tok in ("<think>", "</think>"):
        tid = tokenizer.convert_tokens_to_ids(tok) if hasattr(tokenizer, "convert_tokens_to_ids") else None
        if isinstance(tid, int) and tid >= 0:
            ids.add(tid)
    return ids


def hash_cache_bytes(cache: Any) -> str:
    """Compute full raw-byte SHA-256 over all KV / DeltaNet conv / recurrent tensors in a cache."""
    tensors = _extract_cache_tensors(cache)
    h = hashlib.sha256()
    h.update(f"n_tensors={len(tensors)}\n".encode("ascii"))
    for idx, t in enumerate(tensors):
        h.update(f"{idx}:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
        h.update(_tensor_raw_bytes(t))
    return h.hexdigest()


@dataclass
class PrefilledParentRecord:
    """Immutable parent prefill state for a single physical observation page."""

    parent_id: str
    page_sha256: str
    parent_seq_len: int
    gate_mode: GateMode
    gate_latched: bool
    cache: Any
    cache_sha256: str
    n_signal_tokens: int


@torch.no_grad()
def prefill_parent_page(
    model: nn.Module,
    tokenizer: Any,
    *,
    prefix_ids: Sequence[int],
    signal_embeds: torch.Tensor | None,
    page_sha256: str,
    device: torch.device,
    dtype: torch.dtype,
    gate_mode: GateMode = "frozen",
    signal_text_ids: Sequence[int] | None = None,
) -> PrefilledParentRecord:
    """Prefill a single physical page ONCE (either continuous `signal_embeds` or text `signal_text_ids`)."""
    embed_layer = model.get_input_embeddings()
    p_t = torch.tensor([list(prefix_ids)], dtype=torch.long, device=device)
    p_emb = embed_layer(p_t).to(dtype=dtype)

    if signal_embeds is not None:
        sig = signal_embeds.to(device=device, dtype=dtype)
        if sig.ndim == 2:
            sig = sig.unsqueeze(0)
        n_sig = int(sig.shape[1])
        in_emb = torch.cat([p_emb, sig], dim=1)
        sig_mask = torch.zeros((1, int(in_emb.shape[1])), dtype=torch.bool, device=device)
        sig_mask[:, len(prefix_ids) : len(prefix_ids) + n_sig] = True
    elif signal_text_ids is not None:
        st_t = torch.tensor([list(signal_text_ids)], dtype=torch.long, device=device)
        st_emb = embed_layer(st_t).to(dtype=dtype)
        n_sig = int(st_emb.shape[1])
        in_emb = torch.cat([p_emb, st_emb], dim=1)
        sig_mask = torch.zeros((1, int(in_emb.shape[1])), dtype=torch.bool, device=device)
        sig_mask[:, len(prefix_ids) : len(prefix_ids) + n_sig] = True
    else:
        raise ValueError("Provide either signal_embeds or signal_text_ids")

    seq_len = int(in_emb.shape[1])
    attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)

    if gate_mode == "frozen":
        gate_state = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
        latched = False
    else:
        gate_state, new_latched = build_causal_gate_mask(
            gate_mode,
            batch_size=1,
            seq_len=seq_len,
            signal_token_mask=sig_mask,
            prev_latched=torch.zeros((1,), dtype=torch.bool, device=device),
            device=device,
        )
        latched = bool(new_latched[0].item())

    with modality_gate_context(gate_state):
        out = model(
            inputs_embeds=in_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            use_cache=True,
            return_dict=True,
        )
    cache = _extract_cache(out)
    if cache is None:
        raise RuntimeError("Model did not return cache during parent prefill")

    return PrefilledParentRecord(
        parent_id=f"parent_{uuid.uuid4().hex[:12]}",
        page_sha256=str(page_sha256),
        parent_seq_len=seq_len,
        gate_mode=gate_mode,
        gate_latched=latched,
        cache=cache,
        cache_sha256=hash_cache_bytes(cache),
        n_signal_tokens=n_sig,
    )


def parse_choice_letter(text: str, valid_choices: Sequence[str]) -> str:
    """Strict free-text single-letter choice parser (strips only predeclared ASCII whitespace)."""
    s = text.strip(" \t\r\n")
    valid_set = set(valid_choices)
    if s in valid_set:
        return s
    return "INVALID"


@torch.no_grad()
def fork_and_query_parent(
    model: nn.Module,
    tokenizer: Any,
    parent: PrefilledParentRecord,
    *,
    suffix_ids: Sequence[int],
    choice_token_ids: dict[str, int],
    device: torch.device,
    dtype: torch.dtype,
    max_new_tokens: int = 4,
    verify_parent_immutable: bool = True,
) -> dict[str, Any]:
    """Fork an isolated read-only child cache from `parent`, evaluate late query suffix, and verify immutability."""
    child_id = f"child_{uuid.uuid4().hex[:12]}"
    assert child_id != parent.parent_id

    text_cfg = _get_text_config(model)
    full_attn_layers = _resolve_full_attn_layers(model)
    child_cache = clone_session_cache(
        parent.cache,
        text_config=text_cfg,
        full_attn_layers=full_attn_layers,
    )

    embed_layer = model.get_input_embeddings()
    s_t = torch.tensor([list(suffix_ids)], dtype=torch.long, device=device)
    s_emb = embed_layer(s_t).to(dtype=dtype)
    suf_len = int(s_emb.shape[1])
    total_len = parent.parent_seq_len + suf_len

    attn_mask = torch.ones((1, total_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(parent.parent_seq_len, total_len, dtype=torch.long, device=device).unsqueeze(0)
    use_cache_kw = _forward_accepts_cache_kw(model)
    cache_kwargs = {"cache": child_cache} if use_cache_kw else {"past_key_values": child_cache}

    if parent.gate_mode == "frozen":
        gate_state = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
        step_gate = gate_state
    else:
        prev_l = torch.tensor([parent.gate_latched], dtype=torch.bool, device=device)
        gate_state, new_l = build_causal_gate_mask(
            parent.gate_mode,
            batch_size=1,
            seq_len=suf_len,
            signal_token_mask=torch.zeros((1, suf_len), dtype=torch.bool, device=device),
            prev_latched=prev_l,
            device=device,
        )
        step_gate, _ = build_causal_gate_mask(
            parent.gate_mode,
            batch_size=1,
            seq_len=1,
            signal_token_mask=torch.zeros((1, 1), dtype=torch.bool, device=device),
            prev_latched=new_l,
            device=device,
        )

    with modality_gate_context(gate_state):
        out = model(
            inputs_embeds=s_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            **cache_kwargs,
            use_cache=True,
            return_dict=True,
        )

    first_logits = out.logits[0, -1, :].to(torch.float32)
    choice_logits = {k: float(first_logits[tid].item()) for k, tid in choice_token_ids.items()}
    forced_pred = max(choice_logits.items(), key=lambda kv: kv[1])[0]

    past = _extract_cache(out)
    next_id = int(torch.argmax(first_logits).item())
    gen_ids: list[int] = []

    eos_raw = getattr(getattr(model, "generation_config", None), "eos_token_id", None)
    eos_ids: set[int] = set(eos_raw if isinstance(eos_raw, (list, tuple)) else ([eos_raw] if eos_raw is not None else []))
    if getattr(tokenizer, "eos_token_id", None) is not None:
        eos_ids.add(int(tokenizer.eos_token_id))

    cur_len = total_len
    for _ in range(int(max_new_tokens)):
        if next_id in eos_ids:
            break
        gen_ids.append(next_id)
        if len(gen_ids) >= int(max_new_tokens):
            break
        step_mask = torch.ones((1, cur_len + 1), dtype=torch.long, device=device)
        step_pos = torch.tensor([[cur_len]], dtype=torch.long, device=device)
        sc_kw = {"cache": past} if use_cache_kw else {"past_key_values": past}
        with modality_gate_context(step_gate):
            step_out = model(
                input_ids=torch.tensor([[next_id]], dtype=torch.long, device=device),
                attention_mask=step_mask,
                position_ids=step_pos,
                **sc_kw,
                use_cache=True,
                return_dict=True,
            )
        past = _extract_cache(step_out)
        cur_len += 1
        next_id = int(torch.argmax(step_out.logits[0, -1, :]).item())

    think_ids = _resolve_think_ids(tokenizer)
    thinking_leaked = sum(1 for tid in gen_ids if tid in think_ids)
    raw_text = tokenizer.decode(gen_ids, skip_special_tokens=True)
    parsed = parse_choice_letter(raw_text, list(choice_token_ids.keys()))

    parent_intact = True
    if verify_parent_immutable:
        after_hash = hash_cache_bytes(parent.cache)
        parent_intact = (after_hash == parent.cache_sha256)
        if not parent_intact:
            raise RuntimeError(
                f"Parent cache mutated by child fork {child_id}! before={parent.cache_sha256} after={after_hash}"
            )

    return {
        "parent_id": parent.parent_id,
        "child_id": child_id,
        "parent_cache_intact": parent_intact,
        "raw_text": raw_text,
        "parsed": parsed,
        "legal": parsed in choice_token_ids,
        "forced_pred": forced_pred,
        "choice_logits": choice_logits,
        "thinking_tokens_leaked": thinking_leaked,
    }


@torch.no_grad()
def verify_fork_vs_uncached_parity(
    model: nn.Module,
    tokenizer: Any,
    *,
    prefix_ids: Sequence[int],
    signal_embeds: torch.Tensor | None,
    suffix_ids: Sequence[int],
    choice_token_ids: dict[str, int],
    device: torch.device,
    dtype: torch.dtype,
    gate_mode: GateMode = "frozen",
    signal_text_ids: Sequence[int] | None = None,
    max_logit_tol: float = 0.25,
) -> dict[str, Any]:
    """Verify parent-prefill + child-fork logits match full uncached single-pass forward."""
    parent = prefill_parent_page(
        model,
        tokenizer,
        prefix_ids=prefix_ids,
        signal_embeds=signal_embeds,
        signal_text_ids=signal_text_ids,
        page_sha256="parity_check",
        device=device,
        dtype=dtype,
        gate_mode=gate_mode,
    )
    fork_res = fork_and_query_parent(
        model,
        tokenizer,
        parent,
        suffix_ids=suffix_ids,
        choice_token_ids=choice_token_ids,
        device=device,
        dtype=dtype,
    )

    embed_layer = model.get_input_embeddings()
    p_emb = embed_layer(torch.tensor([list(prefix_ids)], dtype=torch.long, device=device)).to(dtype=dtype)
    s_emb = embed_layer(torch.tensor([list(suffix_ids)], dtype=torch.long, device=device)).to(dtype=dtype)
    if signal_embeds is not None:
        sig = signal_embeds.to(device=device, dtype=dtype)
        if sig.ndim == 2:
            sig = sig.unsqueeze(0)
    else:
        assert signal_text_ids is not None
        sig = embed_layer(torch.tensor([list(signal_text_ids)], dtype=torch.long, device=device)).to(dtype=dtype)
    full_emb = torch.cat([p_emb, sig, s_emb], dim=1)
    seq_len = int(full_emb.shape[1])
    attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
    pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)

    if gate_mode == "frozen":
        g_full = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
    else:
        sig_mask = torch.zeros((1, seq_len), dtype=torch.bool, device=device)
        sig_mask[:, len(prefix_ids) : len(prefix_ids) + int(sig.shape[1])] = True
        g_full, _ = build_causal_gate_mask(
            gate_mode,
            batch_size=1,
            seq_len=seq_len,
            signal_token_mask=sig_mask,
            device=device,
        )

    with modality_gate_context(g_full):
        out_full = model(
            inputs_embeds=full_emb,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            use_cache=False,
            return_dict=True,
        )
    full_logits = out_full.logits[0, -1, :].to(torch.float32)
    full_choices = {k: float(full_logits[tid].item()) for k, tid in choice_token_ids.items()}
    max_diff = max(abs(fork_res["choice_logits"][k] - full_choices[k]) for k in choice_token_ids)
    full_forced = max(full_choices.items(), key=lambda kv: kv[1])[0]

    return {
        "max_choice_logit_diff": float(max_diff),
        "argmax_match": (fork_res["forced_pred"] == full_forced),
        "parent_cache_intact": fork_res["parent_cache_intact"],
        "passed": (max_diff <= max_logit_tol and fork_res["forced_pred"] == full_forced and fork_res["parent_cache_intact"]),
    }


@torch.no_grad()
def verify_clean_text_bitwise_bypass(
    model: nn.Module,
    tokenizer: Any,
    prompts: Sequence[str],
    *,
    device: torch.device,
    reference_snapshots: Sequence[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Verify pure-text clean sessions bypass adapters bit-exactly (ZERO base+0, max_abs_diff == 0.0)."""
    clean_state = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
    embed_layer = model.get_input_embeddings()
    snaps: list[dict[str, Any]] = []
    for text in prompts:
        ids = tokenizer.encode(text, add_special_tokens=False)
        t_ids = torch.tensor([ids], dtype=torch.long, device=device)
        seq_len = int(t_ids.shape[1])
        attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
        pos_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)
        with modality_gate_context(clean_state):
            out = model(
                inputs_embeds=embed_layer(t_ids),
                attention_mask=attn_mask,
                position_ids=pos_ids,
                use_cache=True,
                return_dict=True,
            )
        logits_last = out.logits[0, -1, :].detach().cpu()
        snaps.append(
            {
                "logits": logits_last,
                "logits_sha256": hashlib.sha256(_tensor_raw_bytes(logits_last)).hexdigest(),
                "cache_sha256": hash_cache_bytes(_extract_cache(out)),
            }
        )

    if reference_snapshots is None:
        return {"snapshots": snaps}

    max_abs = 0.0
    logits_exact = True
    cache_exact = True
    for ref, cur in zip(reference_snapshots, snaps):
        diff = float((cur["logits"].float() - ref["logits"].float()).abs().max().item())
        max_abs = max(max_abs, diff)
        logits_exact = logits_exact and (cur["logits_sha256"] == ref["logits_sha256"])
        cache_exact = cache_exact and (cur["cache_sha256"] == ref["cache_sha256"])

    return {
        "n_prompts": len(prompts),
        "max_abs_diff": float(max_abs),
        "logits_bytes_identical": logits_exact,
        "cache_bytes_identical": cache_exact,
        "passed": (max_abs == 0.0 and logits_exact and cache_exact),
    }
