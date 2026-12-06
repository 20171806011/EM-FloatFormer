"""Stage 14B Frozen-Base Frontend Alignment Trainer, Batched Evaluator & Go/No-Go Reporter.

CPU-import-safe: ``transformers`` is lazy-imported only inside GPU execution functions so
``MilestoneResolver.require_module("stage14b_align", "M2")`` and offline unit tests run on CPU
without GPU, network access, or ``transformers`` installed.
"""
from __future__ import annotations

import argparse
import datetime as dt
import gc
import hashlib
import inspect
import json
import math
import time
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch
import torch.nn.functional as F

from .analytic_sim import (
    evaluate_weak_component_recovery,
    generate_stress_suite_1000,
    generate_weak_component_suite,
)
from .atomic_suite import (
    AtomicWaveformExample,
    DEFAULT_TRAIN_FAMILY_MIX,
    DevBalancedPair,
    PrimaryDevSuite,
    generate_atomic_family_batch,
    generate_atomic_manifest,
    generate_primary_dev_500_pairs,
    verify_train_dev_zero_leakage,
)
from .iq_frontend import (
    AcquisitionMetadata,
    FrontendAblationMode,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    TOTAL_PAGE_TOKENS,
)
from .plotting import plot_stage14b_reversibility_c5, plot_stage14b_summary
from .structured_eval import (
    FROZEN_ABSTENTION_REASONS,
    STAGE14B_PRIMARY_FAMILIES,
    score_structured_v1_example,
)

PINNED_MODEL_ID = "Qwen/Qwen3.5-4B"
PINNED_REVISION = "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a"
DEFAULT_CONFIG_PATH = Path(__file__).resolve().parent / "configs" / "stage14b_align.json"
DEFAULT_STEP5_TELEMETRY_PATH = (
    Path(__file__).resolve().parent / "results_stage14a_gpu" / "stage14a_step5_telemetry.json"
)
_SIGNAL_PLACEHOLDER = "__EMFF_SIGNAL_ATTACHMENT_SENTINEL__"


def load_stage14b_config(path: Path | str | None = None) -> dict[str, Any]:
    """Load the frozen Stage 14B JSON configuration."""
    cfg_path = Path(path) if path is not None else DEFAULT_CONFIG_PATH
    with cfg_path.open("r", encoding="utf-8") as f:
        return json.load(f)


def sha256_file(path: Path | str) -> str:
    """Compute hex SHA-256 checksum of a file on disk."""
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        while True:
            buf = f.read(1024 * 1024)
            if not buf:
                break
            h.update(buf)
    return h.hexdigest()


def format_qwen35_signal_prompt(
    tokenizer: Any,
    prompt_text: str,
    *,
    enable_thinking: bool = False,
) -> tuple[str, str]:
    """Build identical Qwen3.5 non-thinking user/assistant split around the signal placeholder."""
    user_content = f"{_SIGNAL_PLACEHOLDER}\n{prompt_text}"
    rendered: str | None = None
    if hasattr(tokenizer, "apply_chat_template"):
        msgs = [{"role": "user", "content": user_content}]
        try:
            rendered = tokenizer.apply_chat_template(
                msgs,
                tokenize=False,
                add_generation_prompt=True,
                enable_thinking=bool(enable_thinking),
            )
        except TypeError:
            try:
                rendered = tokenizer.apply_chat_template(
                    msgs,
                    tokenize=False,
                    add_generation_prompt=True,
                )
            except Exception:
                rendered = None
        except Exception:
            rendered = None

    if rendered is None or _SIGNAL_PLACEHOLDER not in rendered:
        think_block = "" if enable_thinking else "<think>\n\n</think>\n\n"
        rendered = (
            f"<|im_start|>user\n{user_content}<|im_end|>\n"
            f"<|im_start|>assistant\n{think_block}"
        )
    pre_str, post_str = rendered.split(_SIGNAL_PLACEHOLDER, 1)
    return pre_str, post_str


def chunked_vocab_ce_sum(
    hidden: torch.Tensor,
    lm_head: torch.nn.Module,
    labels: torch.Tensor,
    *,
    chunk_size: int = 64,
) -> tuple[torch.Tensor, int]:
    """Compute summed FP32 cross-entropy over shifted supervised tokens (labels != -100) in chunks.

    Returns ``(loss_sum, num_supervised_tokens)`` so accumulation windows can divide by the exact
    window-wide supervised token total ``N_sup_W`` without materializing ``[S, 248320]`` logits.
    """
    shift_h = hidden[:, :-1, :].reshape(-1, hidden.shape[-1])
    shift_y = labels[:, 1:].reshape(-1)
    valid_idx = torch.nonzero(shift_y != -100, as_tuple=False).squeeze(-1)
    n_sup = int(valid_idx.numel())
    if n_sup == 0:
        return hidden.sum() * 0.0, 0
    h_val = shift_h.index_select(0, valid_idx)
    y_val = shift_y.index_select(0, valid_idx)
    loss_acc = torch.zeros((), dtype=torch.float32, device=hidden.device)
    c_sz = max(1, int(chunk_size))
    for st in range(0, n_sup, c_sz):
        en = min(st + c_sz, n_sup)
        logits_c = lm_head(h_val[st:en]).float()
        loss_acc = loss_acc + F.cross_entropy(logits_c, y_val[st:en], reduction="sum")
    return loss_acc, n_sup


def _extract_hidden_states(backbone_out: Any) -> torch.Tensor:
    if hasattr(backbone_out, "last_hidden_state"):
        return backbone_out.last_hidden_state
    if isinstance(backbone_out, Mapping) and "last_hidden_state" in backbone_out:
        return backbone_out["last_hidden_state"]
    if isinstance(backbone_out, (tuple, list)) and len(backbone_out) > 0:
        return backbone_out[0]
    raise TypeError(f"Unsupported backbone output type: {type(backbone_out)}")


def _extract_cache(backbone_out: Any) -> Any:
    if hasattr(backbone_out, "cache"):
        return backbone_out.cache
    if hasattr(backbone_out, "past_key_values"):
        return backbone_out.past_key_values
    if isinstance(backbone_out, Mapping):
        return backbone_out.get("cache", backbone_out.get("past_key_values"))
    if isinstance(backbone_out, (tuple, list)) and len(backbone_out) > 1:
        return backbone_out[1]
    return None


def _backbone_accepts_kwarg(text_backbone: torch.nn.Module, kwarg: str) -> bool:
    try:
        sig = inspect.signature(text_backbone.forward)
        return kwarg in sig.parameters
    except Exception:
        return False


def run_frozen_qwen_forward_step(
    text_backbone: torch.nn.Module,
    lm_head: torch.nn.Module,
    inputs_embeds: torch.Tensor,
    attention_mask: torch.Tensor,
    position_ids: torch.Tensor,
    labels: torch.Tensor,
    *,
    chunk_size: int = 64,
) -> tuple[torch.Tensor, int]:
    """Standardized frozen-backbone forward step (use_cache=False, 2-D position_ids, no cache_position)."""
    if not inputs_embeds.requires_grad:
        raise AssertionError("inputs_embeds must require_grad=True so gradients flow into ReversibleIQFrontend")
    kwargs: dict[str, Any] = {"inputs_embeds": inputs_embeds}
    if _backbone_accepts_kwarg(text_backbone, "attention_mask"):
        kwargs["attention_mask"] = attention_mask
    if _backbone_accepts_kwarg(text_backbone, "position_ids"):
        kwargs["position_ids"] = position_ids
    if _backbone_accepts_kwarg(text_backbone, "use_cache"):
        kwargs["use_cache"] = False
    out = text_backbone(**kwargs)
    hidden = _extract_hidden_states(out)
    return chunked_vocab_ce_sum(hidden, lm_head, labels, chunk_size=chunk_size)


def _tokenize_ids(tokenizer: Any, text: str) -> list[int]:
    enc = tokenizer(text, add_special_tokens=False)
    ids = enc["input_ids"] if isinstance(enc, Mapping) else enc.input_ids
    return [int(x) for x in ids]


def prepare_conversation_tensors(
    ex: AtomicWaveformExample,
    frontend: ReversibleIQFrontend,
    tokenizer: Any,
    embed_layer: torch.nn.Module,
    *,
    device: torch.device,
    embed_dtype: torch.dtype,
    max_seq_len: int = 1024,
    include_answer: bool = True,
    enable_thinking: bool = False,
) -> dict[str, Any]:
    """Build single-conversation inputs_embeds, attention_mask, 2-D position_ids, and labels."""
    pre_str, post_str = format_qwen35_signal_prompt(
        tokenizer,
        ex.prompt_text,
        enable_thinking=enable_thinking,
    )
    pre_ids_list = _tokenize_ids(tokenizer, pre_str)
    post_ids_list = _tokenize_ids(tokenizer, post_str)
    sig_len = len(ex.pages) * TOTAL_PAGE_TOKENS

    if include_answer:
        eos_id = getattr(tokenizer, "eos_token_id", None)
        if eos_id is None:
            eos_id = 0
        ans_ids_list = _tokenize_ids(tokenizer, ex.gold_json) + [int(eos_id)]
    else:
        ans_ids_list = []

    total_len = len(pre_ids_list) + sig_len + len(post_ids_list) + len(ans_ids_list)
    if total_len > int(max_seq_len):
        raise ValueError(
            f"Conversation {ex.example_id} length {total_len} exceeds max_seq_len={max_seq_len}"
        )

    pre_ids = torch.tensor(pre_ids_list, dtype=torch.long, device=device).unsqueeze(0)
    post_ids = torch.tensor(post_ids_list, dtype=torch.long, device=device).unsqueeze(0)

    with torch.no_grad():
        pre_e = embed_layer(pre_ids).to(dtype=embed_dtype)
        post_e = embed_layer(post_ids).to(dtype=embed_dtype)
        if ans_ids_list:
            ans_ids = torch.tensor(ans_ids_list, dtype=torch.long, device=device).unsqueeze(0)
            ans_e = embed_layer(ans_ids).to(dtype=embed_dtype)
        else:
            ans_e = None

    iq_np = np.stack(ex.pages, axis=0)  # (P, 8192)
    sig_e = frontend.forward_pages(iq_np, ex.metadata, out_dtype=embed_dtype)

    parts = [pre_e, sig_e, post_e]
    if ans_e is not None:
        parts.append(ans_e)
    inputs_embeds = torch.cat(parts, dim=1)

    seq_len = int(inputs_embeds.shape[1])
    attention_mask = torch.ones((1, seq_len), dtype=torch.long, device=device)
    position_ids = torch.arange(seq_len, dtype=torch.long, device=device).unsqueeze(0)

    if ans_ids_list:
        prompt_toks = len(pre_ids_list) + sig_len + len(post_ids_list)
        labels_list = [-100] * prompt_toks + ans_ids_list
        labels = torch.tensor(labels_list, dtype=torch.long, device=device).unsqueeze(0)
        sup_tokens = len(ans_ids_list)
    else:
        labels = torch.full((1, seq_len), -100, dtype=torch.long, device=device)
        sup_tokens = 0

    return {
        "inputs_embeds": inputs_embeds,
        "attention_mask": attention_mask,
        "position_ids": position_ids,
        "labels": labels,
        "nonpad_tokens": seq_len,
        "sup_tokens": sup_tokens,
    }


def _build_cosine_warmup_scheduler(
    optimizer: torch.optim.Optimizer,
    *,
    total_steps: int,
    warmup_ratio: float = 0.03,
    min_lr_ratio: float = 0.1,
) -> torch.optim.lr_scheduler.LambdaLR:
    t_steps = max(1, int(total_steps))
    warmup_steps = max(1, int(round(t_steps * float(warmup_ratio)))) if t_steps > 1 else 0

    def _lr_lambda(step: int) -> float:
        if warmup_steps > 0 and step < warmup_steps:
            return float(step + 1) / float(warmup_steps)
        denom = max(1, t_steps - warmup_steps)
        progress = min(1.0, max(0.0, float(step - warmup_steps) / float(denom)))
        cosine = 0.5 * (1.0 + math.cos(math.pi * progress))
        return float(min_lr_ratio) + (1.0 - float(min_lr_ratio)) * cosine

    return torch.optim.lr_scheduler.LambdaLR(optimizer, lr_lambda=_lr_lambda)


def build_frontend_optimizer(
    frontend: ReversibleIQFrontend,
    *,
    lr: float = 2e-4,
    betas: tuple[float, float] = (0.9, 0.999),
    weight_decay_proj: float = 0.01,
    weight_decay_log_beta: float = 0.0,
) -> torch.optim.AdamW:
    """Create AdamW over ReversibleIQFrontend with separate weight decay for projectors vs log_beta."""
    proj_params: list[torch.nn.Parameter] = []
    beta_params: list[torch.nn.Parameter] = []
    for name, p in frontend.named_parameters():
        if not p.requires_grad:
            continue
        if name.endswith("log_beta"):
            beta_params.append(p)
        else:
            proj_params.append(p)
    groups = []
    if proj_params:
        groups.append({"params": proj_params, "weight_decay": float(weight_decay_proj)})
    if beta_params:
        groups.append({"params": beta_params, "weight_decay": float(weight_decay_log_beta)})
    return torch.optim.AdamW(groups, lr=float(lr), betas=betas)


def _group_examples_into_windows(
    examples: Sequence[AtomicWaveformExample],
    token_counts: Sequence[int],
    sup_counts: Sequence[int],
    *,
    target_student_tokens: int,
    grad_accum_target_tokens: int,
) -> list[tuple[list[int], int, int]]:
    """Group complete single-conversation examples into ~4,096-token accumulation windows."""
    windows: list[tuple[list[int], int, int]] = []
    cur_idxs: list[int] = []
    cur_toks = 0
    cur_sup = 0
    total_toks = 0

    for idx, (ntok, nsup) in enumerate(zip(token_counts, sup_counts)):
        if total_toks >= int(target_student_tokens) and not cur_idxs:
            break
        cur_idxs.append(idx)
        cur_toks += int(ntok)
        cur_sup += int(nsup)
        total_toks += int(ntok)
        if cur_toks >= int(grad_accum_target_tokens) or total_toks >= int(target_student_tokens):
            windows.append((cur_idxs, cur_toks, cur_sup))
            cur_idxs = []
            cur_toks = 0
            cur_sup = 0
        if total_toks >= int(target_student_tokens):
            break

    if cur_idxs:
        windows.append((cur_idxs, cur_toks, cur_sup))
    return windows


def _load_frozen_qwen35(
    model_id: str = PINNED_MODEL_ID,
    revision: str = PINNED_REVISION,
    *,
    device: torch.device,
) -> tuple[Any, Any, dict[str, Any]]:
    """Lazy-import transformers and load 100%-frozen BF16 Qwen/Qwen3.5-4B (visual dropped)."""
    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration  # noqa: WPS433

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False

    tokenizer = AutoTokenizer.from_pretrained(model_id, revision=revision, trust_remote_code=False)
    tokenizer.padding_side = "left"
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0

    try:
        model = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=revision,
            dtype=torch.bfloat16,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    except TypeError:
        model = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=revision,
            torch_dtype=torch.bfloat16,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    model = model.to(device=device, dtype=torch.bfloat16)
    for p in model.parameters():
        p.requires_grad_(False)

    if hasattr(model, "model") and hasattr(model.model, "visual"):
        model.model.visual = None
    if hasattr(model, "visual"):
        model.visual = None
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()

    with torch.no_grad():
        emb_w = model.get_input_embeddings().weight.detach().float()
        emb_norms = emb_w.norm(dim=-1)
        emb_stats = {
            "vocab_size": int(emb_w.shape[0]),
            "hidden_size": int(emb_w.shape[1]),
            "mean_l2_norm": float(emb_norms.mean().item()),
            "median_l2_norm": float(emb_norms.median().item()),
        }

    return model, tokenizer, emb_stats


def greedy_decode_examples_batched(
    frontend: ReversibleIQFrontend,
    text_backbone: torch.nn.Module,
    lm_head: torch.nn.Module,
    embed_layer: torch.nn.Module,
    tokenizer: Any,
    examples: Sequence[AtomicWaveformExample],
    *,
    device: torch.device,
    embed_dtype: torch.dtype,
    batch_size: int = 16,
    max_new_tokens: int = 96,
    max_seq_len: int = 1024,
    enable_thinking: bool = False,
    equal_length_buckets: bool = True,
    log_label: str = "",
) -> list[str]:
    """Batched greedy decode via text_backbone + lm_head (supports zero-pad equal-length bucketing)."""
    if not examples:
        return []
    prep_embeds: list[torch.Tensor] = [torch.empty(0)] * len(examples)
    lengths: list[int] = [0] * len(examples)
    frontend.eval()
    with torch.inference_mode():
        # Batch frontend.forward_pages by num_pages to eliminate per-example Python/CUDA STFT overhead
        by_pages: dict[int, list[int]] = {}
        for idx, ex in enumerate(examples):
            by_pages.setdefault(len(ex.pages), []).append(idx)

        for n_pages, idxs in by_pages.items():
            for st in range(0, len(idxs), 64):
                sub_idxs = idxs[st : st + 64]
                iq_batch = np.stack([np.stack(examples[i].pages, axis=0) for i in sub_idxs], axis=0)
                meta_batch = [list(examples[i].metadata) for i in sub_idxs]
                sig_batch = frontend.forward_pages(iq_batch, meta_batch, out_dtype=embed_dtype)
                for row_k, orig_i in enumerate(sub_idxs):
                    ex = examples[orig_i]
                    pre_s, post_s = format_qwen35_signal_prompt(
                        tokenizer,
                        ex.prompt_text,
                        enable_thinking=enable_thinking,
                    )
                    pre_ids = torch.tensor(_tokenize_ids(tokenizer, pre_s), dtype=torch.long, device=device).unsqueeze(0)
                    post_ids = torch.tensor(_tokenize_ids(tokenizer, post_s), dtype=torch.long, device=device).unsqueeze(0)
                    pre_e = embed_layer(pre_ids).to(dtype=embed_dtype)
                    post_e = embed_layer(post_ids).to(dtype=embed_dtype)
                    sig_e = sig_batch[row_k : row_k + 1]
                    emb = torch.cat([pre_e, sig_e, post_e], dim=1)
                    if int(emb.shape[1]) > int(max_seq_len):
                        raise ValueError(
                            f"Conversation {ex.example_id} length {emb.shape[1]} exceeds max_seq_len={max_seq_len}"
                        )
                    prep_embeds[orig_i] = emb
                    lengths[orig_i] = int(emb.shape[1])

    bsz_cap = max(1, int(batch_size))
    batches_idx: list[list[int]] = []
    if equal_length_buckets:
        by_len: dict[int, list[int]] = {}
        for idx, seq_l in enumerate(lengths):
            by_len.setdefault(seq_l, []).append(idx)
        for seq_l in sorted(by_len.keys()):
            bucket = by_len[seq_l]
            for st in range(0, len(bucket), bsz_cap):
                batches_idx.append(bucket[st : st + bsz_cap])
    else:
        order = sorted(range(len(examples)), key=lambda idx: lengths[idx])
        for st in range(0, len(order), bsz_cap):
            batches_idx.append(order[st : st + bsz_cap])

    results: list[str] = [""] * len(examples)
    use_cache_arg = _backbone_accepts_kwarg(text_backbone, "cache")
    eos_id = getattr(tokenizer, "eos_token_id", None)
    done_cnt = 0

    for b_num, batch_indices in enumerate(batches_idx):
        bsz = len(batch_indices)
        b_lens = [lengths[idx] for idx in batch_indices]
        l_max = max(b_lens)
        h_dim = int(prep_embeds[0].shape[-1])

        if all(l_i == l_max for l_i in b_lens):
            padded_emb = torch.cat([prep_embeds[orig_idx] for orig_idx in batch_indices], dim=0)
            attn_mask = torch.ones((bsz, l_max), dtype=torch.long, device=device)
        else:
            padded_emb = torch.zeros((bsz, l_max, h_dim), dtype=embed_dtype, device=device)
            attn_mask = torch.zeros((bsz, l_max), dtype=torch.long, device=device)
            for row_i, orig_idx in enumerate(batch_indices):
                l_i = b_lens[row_i]
                padded_emb[row_i, l_max - l_i :, :] = prep_embeds[orig_idx][0]
                attn_mask[row_i, l_max - l_i :] = 1
        pos_ids = (attn_mask.cumsum(dim=-1) - 1).clamp(min=0)

        finished = torch.zeros((bsz,), dtype=torch.bool, device=device)
        gen_cols: list[torch.Tensor] = []
        with torch.inference_mode():
            out = text_backbone(
                inputs_embeds=padded_emb,
                attention_mask=attn_mask,
                position_ids=pos_ids,
                use_cache=True,
            )
            hidden = _extract_hidden_states(out)
            cache = _extract_cache(out)
            logits = lm_head(hidden[:, -1:, :])[:, 0, :]
            next_tok = logits.argmax(dim=-1, keepdim=True)
            gen_cols.append(next_tok)
            if eos_id is not None:
                finished = finished | (next_tok.squeeze(-1) == int(eos_id))

            cur_mask = attn_mask
            cur_pos = pos_ids[:, -1:] + 1
            for _ in range(int(max_new_tokens) - 1):
                if bool(finished.all().item()):
                    break
                cur_mask = torch.cat([cur_mask, torch.ones((bsz, 1), dtype=torch.long, device=device)], dim=1)
                step_emb = embed_layer(next_tok).to(dtype=embed_dtype)
                step_kwargs: dict[str, Any] = {
                    "inputs_embeds": step_emb,
                    "attention_mask": cur_mask,
                    "position_ids": cur_pos,
                    "use_cache": True,
                }
                if use_cache_arg:
                    step_kwargs["cache"] = cache
                else:
                    step_kwargs["past_key_values"] = cache
                out = text_backbone(**step_kwargs)
                hidden = _extract_hidden_states(out)
                cache = _extract_cache(out)
                logits = lm_head(hidden)[:, 0, :]
                next_tok = logits.argmax(dim=-1, keepdim=True)
                gen_cols.append(next_tok)
                if eos_id is not None:
                    finished = finished | (next_tok.squeeze(-1) == int(eos_id))
                cur_pos = cur_pos + 1

        gen_cpu = torch.cat(gen_cols, dim=1).detach().cpu()
        for row_i, orig_idx in enumerate(batch_indices):
            tok_seq = gen_cpu[row_i].tolist()
            if eos_id is not None and int(eos_id) in tok_seq:
                tok_seq = tok_seq[: tok_seq.index(int(eos_id))]
            results[orig_idx] = str(tokenizer.decode(tok_seq, skip_special_tokens=True)).strip()

        done_cnt += bsz
        if log_label and ((b_num + 1) % 25 == 0 or done_cnt == len(examples)):
            print(f"[Stage14B:{log_label}] decoded {done_cnt}/{len(examples)} (batch={bsz}, batches={len(batches_idx)})", flush=True)

    return results


def verify_batched_left_pad_parity(
    frontend: ReversibleIQFrontend,
    text_backbone: torch.nn.Module,
    lm_head: torch.nn.Module,
    embed_layer: torch.nn.Module,
    tokenizer: Any,
    sample_examples: Sequence[AtomicWaveformExample],
    *,
    device: torch.device,
    embed_dtype: torch.dtype,
    batch_size: int = 16,
    max_new_tokens: int = 32,
    enable_thinking: bool = False,
) -> dict[str, Any]:
    """Quick B=1 vs equal-length batched & left-padded batched greedy decode parity check."""
    probe_exs = list(sample_examples[: min(len(sample_examples), max(4, batch_size))])
    b1_texts = [
        greedy_decode_examples_batched(
            frontend,
            text_backbone,
            lm_head,
            embed_layer,
            tokenizer,
            [ex],
            device=device,
            embed_dtype=embed_dtype,
            batch_size=1,
            max_new_tokens=max_new_tokens,
            enable_thinking=enable_thinking,
            equal_length_buckets=True,
        )[0]
        for ex in probe_exs
    ]
    eq_batched_texts = greedy_decode_examples_batched(
        frontend,
        text_backbone,
        lm_head,
        embed_layer,
        tokenizer,
        probe_exs,
        device=device,
        embed_dtype=embed_dtype,
        batch_size=batch_size,
        max_new_tokens=max_new_tokens,
        enable_thinking=enable_thinking,
        equal_length_buckets=True,
    )
    lp_batched_texts = greedy_decode_examples_batched(
        frontend,
        text_backbone,
        lm_head,
        embed_layer,
        tokenizer,
        probe_exs,
        device=device,
        embed_dtype=embed_dtype,
        batch_size=batch_size,
        max_new_tokens=max_new_tokens,
        enable_thinking=enable_thinking,
        equal_length_buckets=False,
    )
    eq_matches = sum(1 for a, b in zip(b1_texts, eq_batched_texts) if a == b)
    lp_matches = sum(1 for a, b in zip(b1_texts, lp_batched_texts) if a == b)
    return {
        "num_probed": len(probe_exs),
        "equal_len_exact_matches": eq_matches,
        "equal_len_parity_rate": float(eq_matches) / float(max(1, len(probe_exs))),
        "equal_len_passed": eq_matches == len(probe_exs),
        "left_pad_exact_matches": lp_matches,
        "left_pad_parity_rate": float(lp_matches) / float(max(1, len(probe_exs))),
        "left_pad_passed": lp_matches == len(probe_exs),
        "passed": (eq_matches == len(probe_exs)) or (lp_matches == len(probe_exs)),
    }


def _score_paired_suite(
    suite: PrimaryDevSuite,
    pred_texts: Sequence[str],
    swap_pred_texts: Sequence[str],
) -> dict[str, Any]:
    n_pairs = len(suite.pairs)
    assert len(pred_texts) == 2 * n_pairs
    assert len(swap_pred_texts) == 2 * n_pairs

    both_ok = 0
    marginal_ok = 0
    parse_ok = 0
    swap_both_ok = 0
    swap_marginal_ok = 0

    for p_idx, pair in enumerate(suite.pairs):
        r0 = score_structured_v1_example(
            pred_texts[2 * p_idx],
            targets=pair.member_0.targets,
            fs_hz=pair.member_0.metadata[0].sample_rate_hz,
            window_total_samples=pair.member_0.window_total_samples,
        )
        r1 = score_structured_v1_example(
            pred_texts[2 * p_idx + 1],
            targets=pair.member_1.targets,
            fs_hz=pair.member_1.metadata[0].sample_rate_hz,
            window_total_samples=pair.member_1.window_total_samples,
        )
        parse_ok += int(r0["parsed_ok"]) + int(r1["parsed_ok"])
        marginal_ok += int(r0["correct"]) + int(r1["correct"])
        if r0["correct"] and r1["correct"]:
            both_ok += 1

        sw_pair = suite.swapped_pairs[p_idx]
        s0 = score_structured_v1_example(
            swap_pred_texts[2 * p_idx],
            targets=sw_pair.member_0.targets,
            fs_hz=sw_pair.member_0.metadata[0].sample_rate_hz,
            window_total_samples=sw_pair.member_0.window_total_samples,
        )
        s1 = score_structured_v1_example(
            swap_pred_texts[2 * p_idx + 1],
            targets=sw_pair.member_1.targets,
            fs_hz=sw_pair.member_1.metadata[0].sample_rate_hz,
            window_total_samples=sw_pair.member_1.window_total_samples,
        )
        swap_marginal_ok += int(s0["correct"]) + int(s1["correct"])
        if s0["correct"] and s1["correct"]:
            swap_both_ok += 1

    both_acc = float(both_ok) / float(n_pairs)
    swap_acc = float(swap_both_ok) / float(n_pairs)
    marg_acc = float(marginal_ok) / float(2 * n_pairs)
    return {
        "num_pairs": n_pairs,
        "both_correct_acc": both_acc,
        "evidence_swap_acc": swap_acc,
        "swap_lead": both_acc - swap_acc,
        "marginal_acc": marg_acc,
        "swap_marginal_acc": float(swap_marginal_ok) / float(2 * n_pairs),
        "json_parse_rate": float(parse_ok) / float(2 * n_pairs),
        "opposite_binary_pairs": bool(suite.opposite_binary_pairs),
        "declared_pair_chance": float(suite.declared_pair_chance),
        "c5_bf16_power_equal_count": int(suite.c5_bf16_power_equal_count),
    }


def run_post_train_reversibility_audit(
    frontend: ReversibleIQFrontend,
    *,
    device: torch.device,
    out_dtype: torch.dtype = torch.bfloat16,
    num_stress_pages: int = 1000,
    num_weak_cases: int = 200,
) -> dict[str, Any]:
    """Run post-training BF16 1,000-page stress + -30 dBc recovery + QR isometry audit."""
    frontend.eval()
    iso_err = frontend.max_isometry_error()

    pages_1k, metas_1k, recs_1k = generate_stress_suite_1000(num_pages=int(num_stress_pages), seed=14001)
    recon_1k = np.zeros_like(pages_1k)
    with torch.inference_mode():
        for st in range(0, len(pages_1k), 64):
            en = min(st + 64, len(pages_1k))
            emb_b = frontend(pages_1k[st:en], metas_1k[st:en], out_dtype=out_dtype)
            recon_1k[st:en] = frontend.reconstruct_raw_from_embeddings(emb_b).cpu().numpy()

    nz_nrmse = [
        float(
            np.linalg.norm(recon_1k[i].astype(np.complex128) - pages_1k[i].astype(np.complex128))
            / np.linalg.norm(pages_1k[i].astype(np.complex128))
        )
        for i, r in enumerate(recs_1k)
        if r.is_nonzero and r.in_operating_range
    ]
    sil_vals = [float(np.max(np.abs(recon_1k[i]))) for i, r in enumerate(recs_1k) if not r.is_nonzero]
    arr_n = np.array(nz_nrmse, dtype=np.float64)

    w_pages, w_metas, w_recs = generate_weak_component_suite(num_cases=int(num_weak_cases), dbc=-30.0, seed=14099)
    w_recon = np.zeros_like(w_pages)
    with torch.inference_mode():
        for st in range(0, len(w_pages), 64):
            en = min(st + 64, len(w_pages))
            emb_w = frontend(w_pages[st:en], w_metas[st:en], out_dtype=out_dtype)
            w_recon[st:en] = frontend.reconstruct_raw_from_embeddings(emb_w).cpu().numpy()
    weak_metrics = evaluate_weak_component_recovery(w_pages, w_recon, w_recs)

    return {
        "isometry_max_error": float(iso_err["max"]),
        "isometry_by_branch": {k: float(v) for k, v in iso_err.items()},
        "bf16_nrmse_lt_2pct_frac": float(np.mean(arr_n < 0.02)) if arr_n.size > 0 else 0.0,
        "stress_median_nrmse_pct": float(np.median(arr_n) * 100.0) if arr_n.size > 0 else 0.0,
        "stress_p99_nrmse_pct": float(np.percentile(arr_n, 99) * 100.0) if arr_n.size > 0 else 0.0,
        "stress_max_nrmse_pct": float(np.max(arr_n) * 100.0) if arr_n.size > 0 else 0.0,
        "silence_max_abs": float(max(sil_vals)) if sil_vals else 0.0,
        "weak_30dbc_recovery": float(weak_metrics["joint_sign_phase_recovery"]),
        "weak_30dbc_details": weak_metrics,
    }


def evaluate_stage14b_gates_local(report: Mapping[str, Any]) -> dict[str, Any]:
    """Local Go/No-Go gate evaluator mirroring ``gate_auditor_e2e.evaluate_stage14b_gates`` exactly."""
    tel = report.get("step5_telemetry", {})
    tel_ok = (
        isinstance(tel, Mapping)
        and isinstance(tel.get("saved"), bool)
        and tel.get("saved") is True
        and isinstance(tel.get("steps"), int)
        and not isinstance(tel.get("steps"), bool)
        and int(tel.get("steps", 0)) >= 30
        and float(tel.get("peak_vram_gb", 0.0)) > 0.0
        and float(tel.get("tokens_per_sec", 0.0)) > 0.0
    )

    fams = report.get("primary_families", {})
    all_fams_ok = True
    failed: list[str] = []
    if not tel_ok:
        failed.append("step5_telemetry")

    for fam in STAGE14B_PRIMARY_FAMILIES:
        entry = fams.get(fam) if isinstance(fams, Mapping) else None
        if not isinstance(entry, Mapping):
            all_fams_ok = False
            failed.append(f"family_{fam}_missing")
            continue
        n_pairs = int(entry.get("num_pairs", 0))
        both_acc = float(entry.get("both_correct_acc", -1.0))
        swap_acc = float(entry.get("evidence_swap_acc", -1.0))
        opp = entry.get("opposite_binary_pairs", True)
        chance = entry.get("declared_pair_chance", 0.5)
        marg = entry.get("marginal_acc")
        ok = (
            n_pairs >= 500
            and 0.0 <= both_acc <= 1.0
            and 0.0 <= swap_acc <= 1.0
            and both_acc >= 0.70
            and (both_acc - swap_acc) >= (0.15 - 1e-12)
            and opp is True
            and (chance is None or float(chance) >= 0.49)
            and (marg is None or (float(marg) >= both_acc - 1e-6 and not (both_acc == 0.0 and float(marg) >= 0.45)))
        )
        if not ok:
            all_fams_ok = False
            failed.append(f"family_{fam}")

    rev = report.get("reversibility_audit", {})
    iso_ok = isinstance(rev, Mapping) and 0.0 <= float(rev.get("isometry_max_error", 1.0)) < 1e-4
    nrmse_ok = (
        isinstance(rev, Mapping)
        and float(rev.get("bf16_nrmse_lt_2pct_frac", 0.0)) >= 0.99
        and float(rev.get("silence_max_abs", 1.0)) == 0.0
    )
    weak_ok = isinstance(rev, Mapping) and float(rev.get("weak_30dbc_recovery", 0.0)) >= 0.95
    if not iso_ok:
        failed.append("reversibility_isometry")
    if not nrmse_ok:
        failed.append("reversibility_bf16_nrmse")
    if not weak_ok:
        failed.append("reversibility_weak_30dbc")

    geometry_passed = iso_ok and nrmse_ok and weak_ok
    passed = len(failed) == 0
    fallback_allowed = bool(geometry_passed and not all_fams_ok)
    status = "PASSED" if passed else ("FAILED_FALLBACK_ELIGIBLE" if fallback_allowed else "FAILED")
    return {
        "passed": passed,
        "stage14b_status": status,
        "fallback_stage15_adapter_pilot_allowed": fallback_allowed,
        "failed_gates": failed,
        "geometry_passed": geometry_passed,
        "frozen_alignment_passed": tel_ok and all_fams_ok,
    }


def load_step5_telemetry(telemetry_path: Path | str | None = None) -> dict[str, Any]:
    """Load and adapt Stage 14A Step-5 GPU telemetry for Stage 14B gate reporting."""
    p = Path(telemetry_path) if telemetry_path is not None else DEFAULT_STEP5_TELEMETRY_PATH
    if not p.is_file():
        return {"saved": False, "steps": 0, "peak_vram_gb": 0.0, "tokens_per_sec": 0.0}
    raw = json.loads(p.read_text(encoding="utf-8"))
    mb = raw.get("stage14b_15_train_microbench", {})
    return {
        "saved": bool(mb.get("passed", False)),
        "steps": int(mb.get("timed_steps", 0)),
        "peak_vram_gb": float(mb.get("peak_vram_gb", 0.0)),
        "tokens_per_sec": float(mb.get("tokens_per_sec", 0.0)),
        "source_gpu_name": str(raw.get("gpu_name", "")),
        "source_schema": str(raw.get("schema", "")),
    }


def train_frontend_stage14b(
    *,
    ablation_mode: FrontendAblationMode,
    model: Any,
    tokenizer: Any,
    emb_stats: Mapping[str, Any],
    cfg: Mapping[str, Any],
    train_examples: Sequence[AtomicWaveformExample],
    checkpoint_dir: Path,
    device: torch.device,
) -> tuple[ReversibleIQFrontend, dict[str, Any]]:
    """Train only ReversibleIQFrontend against 100%-frozen Qwen/Qwen3.5-4B for 250k tokens."""
    fe_cfg = cfg["frontend"]
    tr_cfg = cfg["training"]
    beta_init = float(emb_stats.get("mean_l2_norm", fe_cfg["beta_init_fallback"]))
    frontend = ReversibleIQFrontend(
        hidden_size=int(fe_cfg["hidden_size"]),
        beta_init=beta_init,
        learn_beta=bool(fe_cfg["learn_beta"]),
        ablation_mode=ablation_mode,
        seed=int(fe_cfg["seed"]),
    ).to(device=device)
    frontend.train()

    # Keep frozen Qwen in train() + non-reentrant gradient checkpointing for low VRAM
    model.train()
    if hasattr(model, "gradient_checkpointing_enable"):
        model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": bool(tr_cfg["use_reentrant"])})
    text_backbone = model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()

    # Pre-tokenize metadata/token counts once on CPU/GPU without grad to partition accumulation windows
    max_seq_len = int(tr_cfg["max_seq_len"])
    enable_thinking = bool(tr_cfg.get("enable_thinking", False))
    eos_id = int(getattr(tokenizer, "eos_token_id", 0) or 0)

    filtered_examples: list[AtomicWaveformExample] = []
    token_counts: list[int] = []
    sup_counts: list[int] = []
    for ex in train_examples:
        pre_s, post_s = format_qwen35_signal_prompt(tokenizer, ex.prompt_text, enable_thinking=enable_thinking)
        n_pre = len(_tokenize_ids(tokenizer, pre_s))
        n_post = len(_tokenize_ids(tokenizer, post_s))
        n_ans = len(_tokenize_ids(tokenizer, ex.gold_json)) + 1
        n_sig = len(ex.pages) * TOTAL_PAGE_TOKENS
        tot = n_pre + n_sig + n_post + n_ans
        if tot <= max_seq_len:
            filtered_examples.append(ex)
            token_counts.append(tot)
            sup_counts.append(n_ans)

    target_tokens = int(tr_cfg["target_student_tokens"])
    accum_target = int(tr_cfg["grad_accum_target_tokens"])
    windows = _group_examples_into_windows(
        filtered_examples,
        token_counts,
        sup_counts,
        target_student_tokens=target_tokens,
        grad_accum_target_tokens=accum_target,
    )
    if not windows:
        raise RuntimeError("No valid training windows generated under max_seq_len")

    opt = build_frontend_optimizer(
        frontend,
        lr=float(tr_cfg["lr"]),
        betas=(float(tr_cfg["betas"][0]), float(tr_cfg["betas"][1])),
        weight_decay_proj=float(tr_cfg["weight_decay_proj"]),
        weight_decay_log_beta=float(tr_cfg["weight_decay_log_beta"]),
    )
    scheduler = _build_cosine_warmup_scheduler(
        opt,
        total_steps=len(windows),
        warmup_ratio=float(tr_cfg["warmup_ratio"]),
        min_lr_ratio=float(tr_cfg["min_lr_ratio"]),
    )
    trainable_params = [p for p in frontend.parameters() if p.requires_grad]
    chunk_size = int(tr_cfg["chunk_size"])
    grad_clip = float(tr_cfg["grad_clip_norm"])

    checkpoint_dir.mkdir(parents=True, exist_ok=True)
    history: list[dict[str, Any]] = []
    processed_tokens = 0
    processed_sup_tokens = 0
    processed_convs = 0
    t_start = time.perf_counter()

    if torch.cuda.is_available():
        torch.cuda.reset_peak_memory_stats(device)

    for step_idx, (ex_indices, win_toks, win_sup) in enumerate(windows):
        opt.zero_grad(set_to_none=True)
        win_loss_val = 0.0
        n_sup_w = max(1, int(win_sup))

        for ex_i in ex_indices:
            ex = filtered_examples[ex_i]
            prep = prepare_conversation_tensors(
                ex,
                frontend,
                tokenizer,
                embed_layer,
                device=device,
                embed_dtype=torch.bfloat16,
                max_seq_len=max_seq_len,
                include_answer=True,
                enable_thinking=enable_thinking,
            )
            loss_sum_i, _ = run_frozen_qwen_forward_step(
                text_backbone,
                lm_head,
                prep["inputs_embeds"],
                prep["attention_mask"],
                prep["position_ids"],
                prep["labels"],
                chunk_size=chunk_size,
            )
            scaled_loss = loss_sum_i / float(n_sup_w)
            scaled_loss.backward()
            win_loss_val += float(scaled_loss.detach().item())
            processed_convs += 1

        # Verify gradients reached raw_proj and meta_proj (spec_proj is None in raw_only)
        if step_idx == 0:
            if frontend.raw_proj.raw_weight.grad is None or float(frontend.raw_proj.raw_weight.grad.abs().max().item()) == 0.0:
                raise RuntimeError("Step 0 gradient check failed: raw_proj.raw_weight.grad is None or zero")
            if frontend.meta_proj.raw_weight.grad is None:
                raise RuntimeError("Step 0 gradient check failed: meta_proj.raw_weight.grad is None")
            if ablation_mode == "full" and frontend.spec_proj.raw_weight.grad is None:
                raise RuntimeError("Step 0 gradient check failed: spec_proj.raw_weight.grad is None in full mode")

        grad_norm = float(torch.nn.utils.clip_grad_norm_(trainable_params, max_norm=grad_clip).item())
        opt.step()
        scheduler.step()

        processed_tokens += int(win_toks)
        processed_sup_tokens += int(win_sup)
        iso_now = frontend.max_isometry_error()["max"]
        lr_now = float(opt.param_groups[0]["lr"])
        rec = {
            "update": step_idx + 1,
            "tokens": processed_tokens,
            "sup_tokens": processed_sup_tokens,
            "conversations": processed_convs,
            "loss": round(win_loss_val, 5),
            "grad_norm": round(grad_norm, 5),
            "lr": lr_now,
            "isometry_max": iso_now,
            "beta_raw": float(frontend.raw_proj.beta.item()),
        }
        history.append(rec)

        if (step_idx + 1) % 10 == 0 or (step_idx + 1) == len(windows):
            elapsed = max(time.perf_counter() - t_start, 1e-6)
            print(
                f"[Stage14B:{ablation_mode}] update {step_idx + 1}/{len(windows)} "
                f"tok={processed_tokens:,} convs={processed_convs} loss={win_loss_val:.4f} "
                f"gnorm={grad_norm:.3f} iso={iso_now:.2e} ({processed_tokens/elapsed:.1f} tok/s)",
                flush=True,
            )

        if (step_idx + 1) % 20 == 0:
            ckpt_tmp = checkpoint_dir / f"stage14b_{ablation_mode}_step{step_idx + 1}.pt"
            torch.save(
                {
                    "ablation_mode": ablation_mode,
                    "step": step_idx + 1,
                    "processed_tokens": processed_tokens,
                    "frontend_state_dict": frontend.state_dict(),
                },
                ckpt_tmp,
            )

    if torch.cuda.is_available():
        torch.cuda.synchronize()
    wall_s = round(time.perf_counter() - t_start, 2)
    peak_vram = round(torch.cuda.max_memory_allocated(device) / (1024**3), 2) if torch.cuda.is_available() else 0.0

    final_ckpt = checkpoint_dir / f"stage14b_{ablation_mode}_final.pt"
    torch.save(
        {
            "schema": "stage14b_frontend_checkpoint_v1",
            "ablation_mode": ablation_mode,
            "model_id": str(cfg["model_id"]),
            "model_revision": str(cfg["model_revision"]),
            "hidden_size": int(fe_cfg["hidden_size"]),
            "beta_init": beta_init,
            "processed_tokens": processed_tokens,
            "processed_sup_tokens": processed_sup_tokens,
            "processed_conversations": processed_convs,
            "frontend_state_dict": frontend.state_dict(),
            "history": history,
        },
        final_ckpt,
    )
    ckpt_sha = sha256_file(final_ckpt)

    summary = {
        "ablation_mode": ablation_mode,
        "processed_student_tokens": processed_tokens,
        "processed_supervised_tokens": processed_sup_tokens,
        "processed_conversations": processed_convs,
        "mean_tokens_per_conv": round(float(processed_tokens) / float(max(1, processed_convs)), 2),
        "num_updates": len(windows),
        "train_wall_s": wall_s,
        "tokens_per_sec": round(float(processed_tokens) / max(wall_s, 1e-6), 1),
        "peak_vram_gb": peak_vram,
        "final_loss": history[-1]["loss"],
        "checkpoint_path": final_ckpt.as_posix(),
        "checkpoint_sha256": ckpt_sha,
        "history": history,
    }
    return frontend, summary


def evaluate_frontend_stage14b(
    *,
    frontend: ReversibleIQFrontend,
    ablation_mode: str,
    model: Any,
    tokenizer: Any,
    cfg: Mapping[str, Any],
    primary_suites: Mapping[str, PrimaryDevSuite],
    secondary_batches: Mapping[str, list[AtomicWaveformExample]],
    device: torch.device,
    include_secondary: bool = True,
) -> dict[str, Any]:
    """Evaluate trained frontend on 500-pair primary dev + swaps, secondary families, and reversibility."""
    eval_cfg = cfg["eval"]
    tr_cfg = cfg["training"]
    batch_size = int(eval_cfg["eval_batch_size"])
    max_new_tokens = int(eval_cfg["max_new_tokens"])
    max_seq_len = int(tr_cfg["max_seq_len"])
    enable_thinking = bool(tr_cfg.get("enable_thinking", False))

    model.eval()
    frontend.eval()
    text_backbone = model.model.language_model
    lm_head = model.lm_head
    embed_layer = model.get_input_embeddings()

    # Quick B=1 vs equal-length batched & left-pad parity check before running 500-pair eval
    probe_suite = primary_suites["c5_relative_phase"]
    probe_exs = [p.member_0 for p in probe_suite.pairs[:batch_size]]
    parity = verify_batched_left_pad_parity(
        frontend,
        text_backbone,
        lm_head,
        embed_layer,
        tokenizer,
        probe_exs,
        device=device,
        embed_dtype=torch.bfloat16,
        batch_size=batch_size,
        max_new_tokens=32,
        enable_thinking=enable_thinking,
    )
    use_equal_buckets = bool(parity["equal_len_passed"])
    eff_bsz = batch_size if (parity["equal_len_passed"] or parity["left_pad_passed"]) else 1
    print(
        f"[Stage14B:{ablation_mode}] Batched parity: eq_len={parity['equal_len_parity_rate']:.2f}, "
        f"left_pad={parity['left_pad_parity_rate']:.2f}, eff_bsz={eff_bsz}, equal_buckets={use_equal_buckets}",
        flush=True,
    )

    primary_results: dict[str, Any] = {}
    for fam in STAGE14B_PRIMARY_FAMILIES:
        suite = primary_suites[fam]
        t_fam = time.perf_counter()
        flat_exs: list[AtomicWaveformExample] = []
        flat_swaps: list[AtomicWaveformExample] = []
        for p, sw in zip(suite.pairs, suite.swapped_pairs):
            flat_exs.extend([p.member_0, p.member_1])
            flat_swaps.extend([sw.member_0, sw.member_1])

        preds = greedy_decode_examples_batched(
            frontend,
            text_backbone,
            lm_head,
            embed_layer,
            tokenizer,
            flat_exs,
            device=device,
            embed_dtype=torch.bfloat16,
            batch_size=eff_bsz,
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            equal_length_buckets=use_equal_buckets,
            log_label=f"{ablation_mode}:{fam}:dev",
        )
        swap_preds = greedy_decode_examples_batched(
            frontend,
            text_backbone,
            lm_head,
            embed_layer,
            tokenizer,
            flat_swaps,
            device=device,
            embed_dtype=torch.bfloat16,
            batch_size=eff_bsz,
            max_new_tokens=max_new_tokens,
            max_seq_len=max_seq_len,
            enable_thinking=enable_thinking,
            equal_length_buckets=use_equal_buckets,
            log_label=f"{ablation_mode}:{fam}:swap",
        )
        metrics = _score_paired_suite(suite, preds, swap_preds)
        metrics["eval_wall_s"] = round(time.perf_counter() - t_fam, 2)
        primary_results[fam] = metrics
        print(
            f"[Stage14B:{ablation_mode}] Primary {fam}: both_correct={metrics['both_correct_acc']*100:.2f}% "
            f"swap={metrics['evidence_swap_acc']*100:.2f}% lead={metrics['swap_lead']*100:+.2f}pp "
            f"parse={metrics['json_parse_rate']*100:.1f}% ({metrics['eval_wall_s']}s)",
            flush=True,
        )

    secondary_results: dict[str, Any] = {}
    if include_secondary:
        for fam, exs in secondary_batches.items():
            preds = greedy_decode_examples_batched(
                frontend,
                text_backbone,
                lm_head,
                embed_layer,
                tokenizer,
                exs,
                device=device,
                embed_dtype=torch.bfloat16,
                batch_size=eff_bsz,
                max_new_tokens=max_new_tokens,
                max_seq_len=max_seq_len,
                enable_thinking=enable_thinking,
                equal_length_buckets=use_equal_buckets,
                log_label=f"{ablation_mode}:{fam}:sec",
            )
            n_ok = 0
            n_parse = 0
            tp_sum = fp_sum = fn_sum = 0
            empty_fp = 0
            empty_obs_s = 0.0
            abs_tot = abs_ok = 0
            ans_tot = ans_ok = 0

            for ex, txt in zip(exs, preds):
                sc = score_structured_v1_example(
                    txt,
                    targets=ex.targets,
                    fs_hz=ex.metadata[0].sample_rate_hz,
                    window_total_samples=ex.window_total_samples,
                )
                n_parse += int(sc["parsed_ok"])
                n_ok += int(sc["correct"])
                if sc["mixture_stats"] is not None:
                    ms = sc["mixture_stats"]
                    tp_sum += int(ms["tp"])
                    fp_sum += int(ms["fp"])
                    fn_sum += int(ms["fn"])
                    if ex.targets[0].value == 0:
                        empty_fp += int(ms["fp"])
                        fs_v = ex.metadata[0].sample_rate_hz or 1.0
                        empty_obs_s += float(ex.window_total_samples) / float(fs_v)
                elif fam == "multisource_description" and ex.targets[0].value == 0:
                    fs_v = ex.metadata[0].sample_rate_hz or 1.0
                    empty_obs_s += float(ex.window_total_samples) / float(fs_v)

                if fam == "unidentifiable_abstention":
                    if ex.answerable:
                        ans_tot += 1
                        ans_ok += int(sc["correct"])
                    else:
                        abs_tot += 1
                        abs_ok += int(sc["correct"])

            entry: dict[str, Any] = {
                "num_examples": len(exs),
                "accuracy": float(n_ok) / float(max(1, len(exs))),
                "json_parse_rate": float(n_parse) / float(max(1, len(exs))),
            }
            if fam == "multisource_description":
                denom = 2 * tp_sum + fp_sum + fn_sum
                entry["event_f1"] = float(2 * tp_sum) / float(denom) if denom > 0 else 0.0
                entry["tp"] = tp_sum
                entry["fp"] = fp_sum
                entry["fn"] = fn_sum
                entry["empty_window_fp"] = empty_fp
                entry["empty_window_fp_per_s"] = float(empty_fp) / max(empty_obs_s, 1e-9)
            if fam == "unidentifiable_abstention":
                entry["rate"] = float(abs_ok) / float(max(1, abs_tot))
                entry["answerable_coverage"] = float(ans_ok) / float(max(1, ans_tot))
            secondary_results[fam] = entry

    rev_audit = run_post_train_reversibility_audit(
        frontend,
        device=device,
        out_dtype=torch.bfloat16,
        num_stress_pages=int(eval_cfg["reversibility_stress_pages"]),
        num_weak_cases=int(eval_cfg["reversibility_weak_cases"]),
    )
    return {
        "ablation_mode": ablation_mode,
        "batched_left_pad_parity": parity,
        "eval_batch_size_used": eff_bsz,
        "primary_families": primary_results,
        "secondary_families": secondary_results,
        "reversibility_audit": rev_audit,
    }


def render_stage14b_markdown(report: Mapping[str, Any]) -> str:
    """Render concise Markdown summary report for Stage 14B."""
    tel = report.get("step5_telemetry", {})
    prim = report.get("primary_families", {})
    raw_prim = report.get("raw_only_primary_families", {})
    rev = report.get("reversibility_audit", {})
    gate = report.get("gate_evaluation", {})
    lines = [
        "# Stage 14B — Frozen-Base Frontend Alignment Report",
        "",
        f"- **Generated UTC**: `{report.get('generated_utc', '')}`",
        f"- **Base Model**: `{report.get('model_id', PINNED_MODEL_ID)}` @ `{str(report.get('model_revision', PINNED_REVISION))[:10]}` (100% frozen, zero LoRA)",
        f"- **GPU**: `{report.get('gpu_name', 'unknown')}` (`{report.get('vram_gb', 0.0)}` GB)",
        f"- **Stage 14B Status**: **`{gate.get('stage14b_status', 'UNKNOWN')}`** (fallback_allowed=`{gate.get('fallback_stage15_adapter_pilot_allowed', False)}`)",
        "",
        "## 1. Stage 14A Step-5 Telemetry",
        f"- Saved: `{tel.get('saved')}`, Steps: `{tel.get('steps')}`, Peak VRAM: `{tel.get('peak_vram_gb')} GB`, Throughput: `{tel.get('tokens_per_sec')} tok/s`",
        "",
        "## 2. Primary 500-Pair Balanced Dev Results (`full` vs `raw_only`)",
        "| Family | `full` Both-Correct | `full` Swap | `full` Lead | `raw_only` Both-Correct | `raw_only` Lead |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for fam in STAGE14B_PRIMARY_FAMILIES:
        fe_m = prim.get(fam, {})
        ro_m = raw_prim.get(fam, {})
        lines.append(
            f"| `{fam}` | {fe_m.get('both_correct_acc', 0.0)*100:.2f}% | "
            f"{fe_m.get('evidence_swap_acc', 0.0)*100:.2f}% | "
            f"{fe_m.get('swap_lead', 0.0)*100:+.2f} pp | "
            f"{ro_m.get('both_correct_acc', 0.0)*100:.2f}% | "
            f"{ro_m.get('swap_lead', 0.0)*100:+.2f} pp |"
        )
    lines.extend(
        [
            "",
            "## 3. Post-Training BF16 Reversibility Audit",
            f"- QR Isometry Max Error: `{rev.get('isometry_max_error', 0.0):.3e}` (gate `< 1e-4`)",
            f"- 1,000-Page Stress NRMSE < 2%: `{rev.get('bf16_nrmse_lt_2pct_frac', 0.0)*100:.2f}%` (median `{rev.get('stress_median_nrmse_pct', 0.0):.3f}%`, p99 `{rev.get('stress_p99_nrmse_pct', 0.0):.3f}%`)",
            f"- Silence Max Abs: `{rev.get('silence_max_abs', 0.0):.1e}` (gate `== 0.0`)",
            f"- -30 dBc Joint Recovery: `{rev.get('weak_30dbc_recovery', 0.0)*100:.2f}%` (gate `>= 95.0%`)",
            "",
            "## 4. Checkpoints & Leakage Audit",
            f"- Train/Dev Zero Leakage Passed: `{report.get('train_dev_zero_leakage', {}).get('passed')}`",
        ]
    )
    for mode, cinfo in report.get("checkpoints", {}).items():
        lines.append(f"- `{mode}` checkpoint: `{cinfo.get('checkpoint_path', '')}` (SHA-256: `{cinfo.get('checkpoint_sha256', '')}`)")
    if gate.get("failed_gates"):
        lines.extend(["", f"- Failed gates: `{gate['failed_gates']}`"])
    lines.append("")
    return "\n".join(lines)


def run_stage14b_pipeline(
    *,
    config_path: Path | str | None = None,
    output_dir: Path | str,
    checkpoint_dir: Path | str,
    step5_telemetry_path: Path | str | None = None,
) -> dict[str, Any]:
    """Execute complete Stage 14B GPU pipeline: train full & raw_only, eval 500-pair dev, audit & plot."""
    if not torch.cuda.is_available() or not torch.cuda.is_bf16_supported():
        raise RuntimeError("Qualifying CUDA BF16 GPU is required for Stage 14B alignment")

    t_pipeline = time.perf_counter()
    cfg = load_stage14b_config(config_path)
    out_dir = Path(output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    ckpt_dir = Path(checkpoint_dir).resolve()
    ckpt_dir.mkdir(parents=True, exist_ok=True)

    device = torch.device("cuda")
    gpu_name = torch.cuda.get_device_name(0)
    vram_gb = round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2)
    print(f"[Stage14B] Device={gpu_name} ({vram_gb} GB)", flush=True)

    step5_tel = load_step5_telemetry(step5_telemetry_path)
    if not step5_tel.get("saved"):
        raise RuntimeError(f"Valid Stage 14A Step-5 telemetry required before Stage 14B: {step5_tel}")

    model, tokenizer, emb_stats = _load_frozen_qwen35(
        str(cfg["model_id"]),
        str(cfg["model_revision"]),
        device=device,
    )
    print(f"[Stage14B] Loaded frozen Qwen3.5-4B (embed mean L2 norm={emb_stats['mean_l2_norm']:.4f})", flush=True)

    # Generate deterministic train manifest (~1,600 examples guarantees >= 250k nonpadding tokens)
    tr_cfg = cfg["training"]
    train_manifest = generate_atomic_manifest(
        split="train",
        total_examples=1600,
        family_weights=tr_cfg.get("family_mix", DEFAULT_TRAIN_FAMILY_MIX),
        seed=int(tr_cfg["train_seed"]),
    )

    # Generate sealed 500-pair primary dev suites + secondary dev batches
    ev_cfg = cfg["eval"]
    n_pairs = int(ev_cfg["dev_pairs_per_primary_family"])
    fe_c5_check = ReversibleIQFrontend(
        hidden_size=320,
        beta_init=emb_stats["mean_l2_norm"],
        ablation_mode="power_only",
        seed=int(cfg["frontend"]["seed"]),
    ).eval()
    primary_suites: dict[str, PrimaryDevSuite] = {
        fam: generate_primary_dev_500_pairs(fam, num_pairs=n_pairs, c5_power_check_frontend=fe_c5_check)
        for fam in STAGE14B_PRIMARY_FAMILIES
    }
    n_sec = int(ev_cfg["secondary_examples_per_family"])
    secondary_batches: dict[str, list[AtomicWaveformExample]] = {
        fam: generate_atomic_family_batch(fam, split="dev", num_examples=n_sec)
        for fam in (
            "timing_onset_offset_duration",
            "unit_conversion",
            "multisource_description",
            "unidentifiable_abstention",
        )
    }

    dev_flat: list[AtomicWaveformExample] = []
    for s in primary_suites.values():
        for p in s.pairs:
            dev_flat.extend([p.member_0, p.member_1])
    for b in secondary_batches.values():
        dev_flat.extend(b)
    leak_audit = verify_train_dev_zero_leakage(train_manifest, dev_flat)
    if not leak_audit["passed"]:
        raise RuntimeError(f"Train/Dev zero-leakage check failed: {leak_audit}")
    print(f"[Stage14B] Train/Dev zero-leakage verified ({len(train_manifest)} train, {len(dev_flat)} dev)", flush=True)

    baseline_runs: dict[str, Any] = {}
    checkpoints_meta: dict[str, Any] = {}
    train_histories: dict[str, Any] = {}

    for mode in cfg["baselines"]:
        fe_trained, tr_summary = train_frontend_stage14b(
            ablation_mode=mode,  # type: ignore[arg-type]
            model=model,
            tokenizer=tokenizer,
            emb_stats=emb_stats,
            cfg=cfg,
            train_examples=train_manifest,
            checkpoint_dir=ckpt_dir,
            device=device,
        )
        ev_summary = evaluate_frontend_stage14b(
            frontend=fe_trained,
            ablation_mode=mode,
            model=model,
            tokenizer=tokenizer,
            cfg=cfg,
            primary_suites=primary_suites,
            secondary_batches=secondary_batches,
            device=device,
            include_secondary=(mode == "full"),
        )
        baseline_runs[mode] = {"train": tr_summary, "eval": ev_summary}
        checkpoints_meta[mode] = {
            "checkpoint_path": tr_summary["checkpoint_path"],
            "checkpoint_sha256": tr_summary["checkpoint_sha256"],
            "processed_student_tokens": tr_summary["processed_student_tokens"],
            "train_wall_s": tr_summary["train_wall_s"],
        }
        train_histories[mode] = tr_summary["history"]

    full_eval = baseline_runs["full"]["eval"]
    raw_eval = baseline_runs.get("raw_only", {}).get("eval", {})

    report: dict[str, Any] = {
        "schema": "stage14b_report_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "model_id": str(cfg["model_id"]),
        "model_revision": str(cfg["model_revision"]),
        "gpu_name": gpu_name,
        "vram_gb": vram_gb,
        "native_embed_norm_stats": emb_stats,
        "step5_telemetry": step5_tel,
        "train_dev_zero_leakage": leak_audit,
        "primary_families": full_eval["primary_families"],
        "secondary_families": full_eval["secondary_families"],
        "reversibility_audit": full_eval["reversibility_audit"],
        "raw_only_primary_families": raw_eval.get("primary_families", {}),
        "raw_only_reversibility_audit": raw_eval.get("reversibility_audit", {}),
        "train_summaries": {k: {kk: vv for kk, vv in v["train"].items() if kk != "history"} for k, v in baseline_runs.items()},
        "train_history": train_histories,
        "checkpoints": checkpoints_meta,
        "total_wall_s": round(time.perf_counter() - t_pipeline, 2),
    }
    report["gate_evaluation"] = evaluate_stage14b_gates_local(report)

    report_json_path = out_dir / "stage14b_report.json"
    report_json_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    (out_dir / "STAGE14B_REPORT.md").write_text(render_stage14b_markdown(report), encoding="utf-8")

    plot_stage14b_summary(
        report,
        out_dir / "stage14b_summary.png",
        raw_only_report={"primary_families": report["raw_only_primary_families"]} if report["raw_only_primary_families"] else None,
        train_history=train_histories,
    )
    c5_full = report["primary_families"].get("c5_relative_phase", {})
    c5_raw = report["raw_only_primary_families"].get("c5_relative_phase", {})
    plot_stage14b_reversibility_c5(
        report["reversibility_audit"],
        {
            "full_both_correct_acc": c5_full.get("both_correct_acc", 0.0),
            "full_evidence_swap_acc": c5_full.get("evidence_swap_acc", 0.0),
            "raw_only_both_correct_acc": c5_raw.get("both_correct_acc", 0.0),
            "raw_only_evidence_swap_acc": c5_raw.get("evidence_swap_acc", 0.0),
        },
        out_dir / "stage14b_reversibility_c5.png",
    )

    print(
        f"[Stage14B] Completed in {report['total_wall_s']}s | status={report['gate_evaluation']['stage14b_status']} "
        f"| failed={report['gate_evaluation']['failed_gates']}",
        flush=True,
    )
    return report


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="EM-FloatFormer Stage 14B Frozen-Base Frontend Alignment")
    ap.add_argument("--config", type=str, default=str(DEFAULT_CONFIG_PATH))
    ap.add_argument("--output-dir", type=str, required=True)
    ap.add_argument("--checkpoint-dir", type=str, required=True)
    ap.add_argument("--step5-telemetry", type=str, default=str(DEFAULT_STEP5_TELEMETRY_PATH))
    args = ap.parse_args(argv)

    run_stage14b_pipeline(
        config_path=args.config,
        output_dir=args.output_dir,
        checkpoint_dir=args.checkpoint_dir,
        step5_telemetry_path=args.step5_telemetry,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
