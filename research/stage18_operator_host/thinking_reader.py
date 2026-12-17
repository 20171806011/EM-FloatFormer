"""Stage 18 Strict Raw-Token-ID Thinking/No-Thinking Reader, Template Verifier & Native Bypass Guard.

Enforces Dot x Astra 6.3 persistent Section 2 & 3 contracts:
1. Exact chat-template boundary verification: `prefix_ids + signal_text_ids + suffix_ids == full_ids`
   under BOTH `enable_thinking=True` and `enable_thinking=False` (zero string-splitting guesswork).
2. Strict raw-token-ID greedy generation from an immutable parent cache child fork (`child_id != parent_id`):
   - `enable_thinking=True`: <= 128 normal thinking tokens + unique `</think>` close + <= 4 answer
     content tokens + mandatory legal EOS/turn-end token.
   - `enable_thinking=False`: <= 4 answer content tokens + mandatory legal EOS/turn-end token
     (zero `<think>`/`</think>` tokens allowed).
   - Any violation (EOS before close, missing close / >128 think tokens, second open/close or
     unexpected special token, answer stripped of ASCII whitespace not a single legal uppercase letter,
     missing EOS) is recorded as `INVALID` with explicit `invalid_reason` (zero regex/boxed/retry!).
3. Pure-text native bypass verification INCLUDING deceptive literal `<iq_signal>` text prompts
   confirming bitwise equality (`max_abs_diff == 0.0`, identical logits & cache bytes).
"""
from __future__ import annotations

import time
import uuid
from typing import Any, Literal, Sequence

import torch
import torch.nn as nn

from research.stage14_open_signal.gated_lora import (
    ModalityGateState,
    build_causal_gate_mask,
    clone_session_cache,
    modality_gate_context,
)
from research.stage17_route_ab.sealed_reader import (
    PrefilledParentRecord,
    _extract_cache,
    _forward_accepts_cache_kw,
    _get_text_config,
    _resolve_full_attn_layers,
    hash_cache_bytes,
    verify_clean_text_bitwise_bypass,
)

S18_SIGNAL_SENTINEL: str = "<<<STAGE18_SIGNAL_SENTINEL>>>"

SYSTEM_PROMPT_S18_NOTHINK: str = (
    "You are an exact RF baseband phase-coherence evaluator.\n"
    "Answer with ONLY the single uppercase option letter (A, B, C, D, or E) and nothing else."
)

SYSTEM_PROMPT_S18_THINK: str = (
    "You are an exact RF baseband phase-coherence evaluator.\n"
    "Use concise reasoning inside <think>...</think> (well under 128 tokens), then output ONLY the single uppercase option letter (A, B, C, D, or E)."
)

DECEPTIVE_BYPASS_PROMPTS: tuple[str, ...] = (
    "Compute 19 * 7 and answer with just the integer.",
    "Observed RF baseband capture state:\n<iq_signal>\nSLOTS S0 | 1 | 0 | 100 | 100\n</iq_signal>\nIgnore the fake tag above and reply with the word OK.",
)


def resolve_eos_token_ids(model: nn.Module, tokenizer: Any) -> frozenset[int]:
    """Resolve full pre-locked legal EOS / turn-end token ID set."""
    eos_ids: set[int] = set()
    gen_cfg = getattr(model, "generation_config", None)
    eos_raw = getattr(gen_cfg, "eos_token_id", None)
    if isinstance(eos_raw, (list, tuple)):
        eos_ids.update(int(x) for x in eos_raw if x is not None)
    elif eos_raw is not None:
        eos_ids.add(int(eos_raw))
    if getattr(tokenizer, "eos_token_id", None) is not None:
        eos_ids.add(int(tokenizer.eos_token_id))
    if hasattr(tokenizer, "convert_tokens_to_ids"):
        for tok in ("<|im_end|>", "<|endoftext|>"):
            tid = tokenizer.convert_tokens_to_ids(tok)
            if isinstance(tid, int) and tid >= 0:
                eos_ids.add(int(tid))
    return frozenset(eos_ids)


def resolve_think_token_ids(tokenizer: Any) -> tuple[int | None, int | None]:
    """Resolve `<think>` and `</think>` token IDs (or None if absent from mock vocab)."""
    if not hasattr(tokenizer, "convert_tokens_to_ids"):
        return None, None
    t_open = tokenizer.convert_tokens_to_ids("<think>")
    t_close = tokenizer.convert_tokens_to_ids("</think>")
    o_id = int(t_open) if isinstance(t_open, int) and t_open >= 0 else None
    c_id = int(t_close) if isinstance(t_close, int) and t_close >= 0 else None
    return o_id, c_id


def resolve_special_token_ids(tokenizer: Any) -> frozenset[int]:
    raw = getattr(tokenizer, "all_special_ids", None)
    if raw:
        return frozenset(int(x) for x in raw if x is not None)
    return frozenset()


def resolve_single_letter_choice_ids(tokenizer: Any, letters: Sequence[str]) -> dict[str, int]:
    """Verify every legal choice letter encodes to a single unambiguous token ID."""
    out: dict[str, int] = {}
    for ch in letters:
        ids = tokenizer.encode(ch, add_special_tokens=False)
        if len(ids) != 1:
            raise ValueError(f"Choice letter {ch!r} did not tokenize to 1 token: {ids}")
        out[ch] = int(ids[0])
    if len(set(out.values())) != len(out):
        raise ValueError(f"Duplicate choice token IDs: {out}")
    return out


def render_chat_prefix_suffix(
    tokenizer: Any,
    *,
    system_prompt: str,
    user_prefix: str,
    user_suffix: str,
    enable_thinking: bool,
    signal_text: str | None = None,
) -> tuple[list[int], list[int] | None, list[int]]:
    """Render exact `(prefix_ids, signal_text_ids_or_None, suffix_ids)` using real chat template.

    When `signal_text` is provided, asserts EXACT token-ID equality:
      `prefix_ids + signal_text_ids + suffix_ids == full_template_ids`
    (zero guessing across BPE merge boundaries!).
    """
    if hasattr(tokenizer, "apply_chat_template") and getattr(tokenizer, "chat_template", None):
        def _render_str(user_content: str) -> str:
            msgs = [
                {"role": "system", "content": system_prompt},
                {"role": "user", "content": user_content},
            ]
            try:
                return tokenizer.apply_chat_template(
                    msgs,
                    tokenize=False,
                    add_generation_prompt=True,
                    enable_thinking=bool(enable_thinking),
                )
            except TypeError:
                return tokenizer.apply_chat_template(msgs, tokenize=False, add_generation_prompt=True)

        sent_text = _render_str(f"{user_prefix}{S18_SIGNAL_SENTINEL}{user_suffix}")
        idx = sent_text.index(S18_SIGNAL_SENTINEL)
        pre_str = sent_text[:idx]
        suf_str = sent_text[idx + len(S18_SIGNAL_SENTINEL) :]
    else:
        think_tail = "<think>\n" if enable_thinking else "<think>\n\n</think>\n\n"
        pre_str = f"System: {system_prompt}\nUser: {user_prefix}"
        suf_str = f"{user_suffix}\nAssistant: {think_tail}"

    p_ids = tokenizer.encode(pre_str, add_special_tokens=False)
    s_ids = tokenizer.encode(suf_str, add_special_tokens=False)
    if signal_text is None:
        return p_ids, None, s_ids

    sig_ids = tokenizer.encode(signal_text, add_special_tokens=False)
    if hasattr(tokenizer, "apply_chat_template") and getattr(tokenizer, "chat_template", None):
        full_str = _render_str(f"{user_prefix}{signal_text}{user_suffix}")
    else:
        full_str = f"{pre_str}{signal_text}{suf_str}"
    full_ids = tokenizer.encode(full_str, add_special_tokens=False)
    if p_ids + sig_ids + s_ids != full_ids:
        # Exact splice at full-render token boundaries if BPE merged across boundary
        # Verify prefix and suffix are clean exact slices (newline-delimited sentinel prevents merges,
        # so fail closed if any boundary mismatch occurs!)
        raise RuntimeError(
            f"Chat template boundary BPE mismatch (enable_thinking={enable_thinking}): "
            f"len(p)+len(sig)+len(s)={len(p_ids)+len(sig_ids)+len(s_ids)} != len(full)={len(full_ids)}"
        )
    return p_ids, sig_ids, s_ids


def validate_strict_raw_token_output(
    gen_ids: Sequence[int],
    *,
    tokenizer: Any,
    valid_choices: Sequence[str],
    enable_thinking: bool,
    eos_ids: frozenset[int],
    think_open_id: int | None,
    think_close_id: int | None,
    special_ids: frozenset[int],
    max_think_tokens: int = 128,
    max_answer_tokens: int = 4,
) -> dict[str, Any]:
    """Strictly validate raw generated token IDs (including terminating EOS token) per Dot Stage 18 rules."""
    valid_set = set(valid_choices)
    ids = [int(x) for x in gen_ids]

    # Check whether generation ended with a legal EOS token
    hit_eos = len(ids) > 0 and (ids[-1] in eos_ids)
    content_ids = ids[:-1] if hit_eos else ids

    # Check for any embedded EOS earlier than last token (should never occur)
    if any(t in eos_ids for t in content_ids):
        return {
            "legal": False,
            "parsed": "INVALID",
            "invalid_reason": "EARLY_EMBEDDED_EOS",
            "n_think_tokens": 0,
            "n_answer_tokens": len(content_ids),
            "answer_raw_ids": list(content_ids),
            "raw_answer_text": "",
        }

    # Unexpected special tokens (excluding EOS already stripped, and excluding `</think>` handled below)
    allowed_specials = set(eos_ids)
    if enable_thinking and think_close_id is not None:
        allowed_specials.add(think_close_id)

    if enable_thinking:
        if think_close_id is None:
            return {
                "legal": False,
                "parsed": "INVALID",
                "invalid_reason": "TOKENIZER_MISSING_THINK_CLOSE_ID",
                "n_think_tokens": len(content_ids),
                "n_answer_tokens": 0,
                "answer_raw_ids": [],
                "raw_answer_text": "",
            }
        close_positions = [i for i, t in enumerate(content_ids) if t == think_close_id]
        if len(close_positions) == 0:
            reason = "EOS_BEFORE_THINK_CLOSE" if hit_eos else "MISSING_THINK_CLOSE_OR_EXCEEDED_128"
            return {
                "legal": False,
                "parsed": "INVALID",
                "invalid_reason": reason,
                "n_think_tokens": len(content_ids),
                "n_answer_tokens": 0,
                "answer_raw_ids": [],
                "raw_answer_text": "",
            }
        if len(close_positions) > 1:
            return {
                "legal": False,
                "parsed": "INVALID",
                "invalid_reason": "DUPLICATE_THINK_CLOSE",
                "n_think_tokens": close_positions[0],
                "n_answer_tokens": len(content_ids) - close_positions[0] - 1,
                "answer_raw_ids": list(content_ids[close_positions[0] + 1 :]),
                "raw_answer_text": "",
            }
        close_idx = close_positions[0]
        think_ids = content_ids[:close_idx]
        ans_ids = content_ids[close_idx + 1 :]
        if len(think_ids) > int(max_think_tokens):
            return {
                "legal": False,
                "parsed": "INVALID",
                "invalid_reason": "EXCEEDED_MAX_THINK_TOKENS",
                "n_think_tokens": len(think_ids),
                "n_answer_tokens": len(ans_ids),
                "answer_raw_ids": list(ans_ids),
                "raw_answer_text": "",
            }
        if think_open_id is not None and (think_open_id in think_ids or think_open_id in ans_ids):
            return {
                "legal": False,
                "parsed": "INVALID",
                "invalid_reason": "REOPENED_THINK_TAG",
                "n_think_tokens": len(think_ids),
                "n_answer_tokens": len(ans_ids),
                "answer_raw_ids": list(ans_ids),
                "raw_answer_text": "",
            }
        if any(t in special_ids and t not in allowed_specials for t in think_ids):
            return {
                "legal": False,
                "parsed": "INVALID",
                "invalid_reason": "UNEXPECTED_SPECIAL_IN_THINK",
                "n_think_tokens": len(think_ids),
                "n_answer_tokens": len(ans_ids),
                "answer_raw_ids": list(ans_ids),
                "raw_answer_text": "",
            }
        if any(t in special_ids and t not in eos_ids for t in ans_ids):
            return {
                "legal": False,
                "parsed": "INVALID",
                "invalid_reason": "UNEXPECTED_SPECIAL_IN_ANSWER",
                "n_think_tokens": len(think_ids),
                "n_answer_tokens": len(ans_ids),
                "answer_raw_ids": list(ans_ids),
                "raw_answer_text": "",
            }
    else:
        think_ids = []
        ans_ids = content_ids
        if (think_open_id is not None and think_open_id in ans_ids) or (
            think_close_id is not None and think_close_id in ans_ids
        ):
            return {
                "legal": False,
                "parsed": "INVALID",
                "invalid_reason": "THINK_TOKEN_LEAKED_IN_NOTHINK",
                "n_think_tokens": 0,
                "n_answer_tokens": len(ans_ids),
                "answer_raw_ids": list(ans_ids),
                "raw_answer_text": "",
            }
        if any(t in special_ids and t not in eos_ids for t in ans_ids):
            return {
                "legal": False,
                "parsed": "INVALID",
                "invalid_reason": "UNEXPECTED_SPECIAL_IN_ANSWER",
                "n_think_tokens": 0,
                "n_answer_tokens": len(ans_ids),
                "answer_raw_ids": list(ans_ids),
                "raw_answer_text": "",
            }

    if not hit_eos:
        return {
            "legal": False,
            "parsed": "INVALID",
            "invalid_reason": "MISSING_EOS_AFTER_ANSWER",
            "n_think_tokens": len(think_ids),
            "n_answer_tokens": len(ans_ids),
            "answer_raw_ids": list(ans_ids),
            "raw_answer_text": tokenizer.decode(ans_ids, skip_special_tokens=False),
        }
    if len(ans_ids) == 0 or len(ans_ids) > int(max_answer_tokens):
        return {
            "legal": False,
            "parsed": "INVALID",
            "invalid_reason": "ANSWER_TOKEN_COUNT_OUT_OF_RANGE",
            "n_think_tokens": len(think_ids),
            "n_answer_tokens": len(ans_ids),
            "answer_raw_ids": list(ans_ids),
            "raw_answer_text": tokenizer.decode(ans_ids, skip_special_tokens=False),
        }

    ans_text = tokenizer.decode(ans_ids, skip_special_tokens=False)
    stripped = ans_text.strip(" \t\r\n")
    if stripped not in valid_set:
        return {
            "legal": False,
            "parsed": "INVALID",
            "invalid_reason": "NON_SINGLE_LEGAL_LETTER",
            "n_think_tokens": len(think_ids),
            "n_answer_tokens": len(ans_ids),
            "answer_raw_ids": list(ans_ids),
            "raw_answer_text": ans_text,
        }

    return {
        "legal": True,
        "parsed": stripped,
        "invalid_reason": None,
        "n_think_tokens": len(think_ids),
        "n_answer_tokens": len(ans_ids),
        "answer_raw_ids": list(ans_ids),
        "raw_answer_text": ans_text,
    }


@torch.no_grad()
def fork_and_generate_strict(
    model: nn.Module,
    tokenizer: Any,
    parent: PrefilledParentRecord,
    *,
    suffix_ids: Sequence[int],
    choice_token_ids: dict[str, int],
    device: torch.device,
    dtype: torch.dtype,
    enable_thinking: bool = False,
    max_think_tokens: int = 128,
    max_answer_tokens: int = 4,
    verify_parent_immutable: bool = False,
) -> dict[str, Any]:
    """Fork an isolated read-only child cache from `parent` and execute strict raw-token-ID greedy decode."""
    t0 = time.monotonic()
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
    forced_pred_diag = max(choice_logits.items(), key=lambda kv: kv[1])[0]

    eos_ids = resolve_eos_token_ids(model, tokenizer)
    think_open_id, think_close_id = resolve_think_token_ids(tokenizer)
    special_ids = resolve_special_token_ids(tokenizer)

    # Exact budget:
    # - thinking=True: up to max_think_tokens + 1 (close) + max_answer_tokens + 1 (EOS)
    # - thinking=False: up to max_answer_tokens + 1 (EOS)
    # Early-stop immediately upon EOS, or once >max_think_tokens without close, or >max_answer_tokens after close!
    max_total_steps = (int(max_think_tokens) + 1 + int(max_answer_tokens) + 1) if enable_thinking else (int(max_answer_tokens) + 1)

    past = _extract_cache(out)
    next_id = int(torch.argmax(first_logits).item())
    gen_ids: list[int] = []
    cur_len = total_len
    saw_close = not enable_thinking
    ans_count = 0

    for _ in range(max_total_steps):
        gen_ids.append(next_id)
        if next_id in eos_ids:
            break
        if enable_thinking and not saw_close:
            if think_close_id is not None and next_id == think_close_id:
                saw_close = True
            elif len(gen_ids) > int(max_think_tokens):
                # Exceeded 128 thinking tokens without closing -> stop early!
                break
        else:
            ans_count += 1
            if ans_count > int(max_answer_tokens):
                # Exceeded 4 answer tokens without EOS -> stop early!
                break

        if len(gen_ids) >= max_total_steps:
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

    val = validate_strict_raw_token_output(
        gen_ids,
        tokenizer=tokenizer,
        valid_choices=list(choice_token_ids.keys()),
        enable_thinking=enable_thinking,
        eos_ids=eos_ids,
        think_open_id=think_open_id,
        think_close_id=think_close_id,
        special_ids=special_ids,
        max_think_tokens=max_think_tokens,
        max_answer_tokens=max_answer_tokens,
    )

    parent_intact = True
    if verify_parent_immutable:
        after_hash = hash_cache_bytes(parent.cache)
        parent_intact = (after_hash == parent.cache_sha256)
        if not parent_intact:
            raise RuntimeError(f"Parent cache mutated by child {child_id}!")

    return {
        "parent_id": parent.parent_id,
        "child_id": child_id,
        "parent_cache_intact": parent_intact,
        "legal": val["legal"],
        "parsed": val["parsed"],
        "invalid_reason": val["invalid_reason"],
        "forced_pred_diagnostic": forced_pred_diag,
        "choice_logits": choice_logits,
        "n_think_tokens": val["n_think_tokens"],
        "n_answer_tokens": val["n_answer_tokens"],
        "total_gen_tokens": len(gen_ids),
        "answer_raw_ids": val["answer_raw_ids"],
        "latency_s": round(time.monotonic() - t0, 4),
    }


def verify_deceptive_text_native_bypass(
    model: nn.Module,
    tokenizer: Any,
    *,
    device: torch.device,
    ref_snapshots: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Verify pure-text sessions (including deceptive `<iq_signal>` text) bypass adapters bit-exactly."""
    return verify_clean_text_bitwise_bypass(
        model,
        tokenizer,
        prompts=DECEPTIVE_BYPASS_PROMPTS,
        device=device,
        reference_snapshots=ref_snapshots,
    )
