"""Track 2: Stage 3B Trainer, Blind Confirmation & True Causal Swap Evaluator.

Implements SPEC.md §5.4:
1. Decoupled host loading (`Qwen2.5-0.5B-Instruct`, `Qwen2.5-3B-Instruct`, `Qwen3.5-4B` via
   `Qwen3_5ForConditionalGeneration` with `enable_thinking=False` and explicit 2D `position_ids`),
   plus a fast offline `--mock` RoPE causal LM for CPU unit/smoke tests.
2. FP32 next-token CE training strictly on the single choice token `'A'`/`'B'` (`labels=-100`
   everywhere else), balanced across `pos`/`neg`, `(u->v)`/`(v->u)`, and `order_AB`/`order_BA`.
3. `384` fit + `128` calib + `64` blind confirmation on unseen disjoint spacings `d_test`,
   unseen global phase `theta`, and unseen phrasing templates, with strict 10-query root criterion
   and exact binomial gate (`n=64, p=0.80`: `>= 57/64` PASS, `<= 45/64` FAIL, `46..56` UNRESOLVED).
4. Mandatory controls (`untouched_frozen_host`, same-budget `power_only_trained` with 0/64 guarantee
   and byte-identical inputs, `zero_bridge` / `random_bridge`, isolated non-local `Im(<u, v>)` oracle)
   and True Causal Swaps (queried-pair phase flip, unqueried 3rd-burst invariance, length-matched
   dummy masking, source-state swap, and pure-text bitwise bypass).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import gc
import hashlib
import inspect
import json
import math
from pathlib import Path
import sys
import time
from types import SimpleNamespace
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage14_open_signal.iq_frontend import NUM_RAW_TOKENS  # noqa: E402
from research.stage16_three_tracks.track2_stage3b_bridge.phase_ring_panel import (  # noqa: E402
    BURST_BLOCKS,
    BURST_LEN,
    DEFAULT_SNR_DB,
    PhaseRingQuery,
    PhaseRingRoot,
    build_abstention_pi_queries,
    build_phase_ring_panels,
    build_root_queries,
    raw_cross_burst_im,
)
from research.stage16_three_tracks.track2_stage3b_bridge.raw_only_frontend import (  # noqa: E402
    RAW_ONLY_TOTAL_TOKENS,
    StrictRawOnlyFrontend,
    audit_non_support_invariance,
    canon_zero_f32,
    stft_support_union_report,
)
from research.stage16_three_tracks.track2_stage3b_bridge.residual_bridge_307 import (  # noqa: E402
    BRIDGE_PARAM_COUNT,
    SOFT_TOKEN_PARAM_COUNT,
    SharedRank32ResidualBridge307,
    StaticSoftTokens307,
    capture_pure_text_snapshots,
    verify_text_bypass_bitwise_exact,
)

SYSTEM_PROMPT: str = "Answer with only A or B."
SIGNAL_SENTINEL: str = "<<<IQ_SIGNAL_SENTINEL_BLOCK>>>"

COLUMN_SPECS: dict[str, dict[str, Any]] = {
    "A": {
        "repo_id": "Qwen/Qwen2.5-0.5B-Instruct",
        "revision": "7ae557604adf67be50417f59c2c2f167def9a775",
        "arch": "Qwen2ForCausalLM",
        "hidden_size": 896,
        "num_layers": 24,
        "enable_thinking": None,
    },
    "B": {
        "repo_id": "Qwen/Qwen2.5-3B-Instruct",
        "revision": "aa8e72537993ba99e69dfaafa59ed015b17504d1",
        "arch": "Qwen2ForCausalLM",
        "hidden_size": 2048,
        "num_layers": 36,
        "enable_thinking": None,
    },
    "C": {
        "repo_id": "Qwen/Qwen3.5-4B",
        "revision": "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
        "arch": "Qwen3_5ForConditionalGeneration",
        "hidden_size": 2560,
        "num_layers": 32,
        "enable_thinking": False,
    },
}


# ---------------------------------------------------------------------------
# Exact Binomial Gate & Full-Tensor SHA-256 Weight-Freeze Proof
# ---------------------------------------------------------------------------

def exact_binom_upper_tail(k: int, n: int, p: float) -> float:
    return sum(math.comb(n, j) * (p**j) * ((1.0 - p) ** (n - j)) for j in range(k, n + 1))


def exact_binom_lower_tail(k: int, n: int, p: float) -> float:
    return sum(math.comb(n, j) * (p**j) * ((1.0 - p) ** (n - j)) for j in range(0, k + 1))


def compute_binomial_thresholds(
    n: int,
    p: float = 0.80,
    alpha_upper: float = 0.05,
    alpha_lower: float = 0.05,
) -> tuple[int, int]:
    if n < 1:
        raise ValueError(f"n must be >= 1, got {n}")
    valid_pass = [k for k in range(n + 1) if exact_binom_upper_tail(k, n, p) <= alpha_upper]
    valid_fail = [k for k in range(n + 1) if exact_binom_lower_tail(k, n, p) <= alpha_lower]
    k_pass = min(valid_pass, default=n + 1)
    k_fail = max(valid_fail, default=-1)
    return k_pass, k_fail


def exact_one_sided_95_fail_upper(k: int, n: int) -> float:
    failures = n - k
    if failures >= n:
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if exact_binom_lower_tail(failures, n, mid) >= 0.05:
            lo = mid
        else:
            hi = mid
    return float(hi)


def _param_fingerprint(model: nn.Module) -> str:
    """Full-tensor byte-by-byte SHA-256 over all parameters and persistent buffers."""
    h = hashlib.sha256()
    items: list[tuple[str, torch.Tensor]] = []
    for name, p in model.named_parameters():
        items.append((f"param:{name}", p))
    for name, b in model.named_buffers():
        items.append((f"buffer:{name}", b))
    items.sort(key=lambda kv: kv[0])
    for name, t in items:
        cpu_t = t.detach().cpu().contiguous()
        h.update(name.encode("utf-8"))
        h.update(str(tuple(cpu_t.shape)).encode("utf-8"))
        h.update(str(cpu_t.dtype).encode("utf-8"))
        raw_bytes = cpu_t.reshape(-1).view(torch.uint8).numpy().tobytes()
        h.update(raw_bytes)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# Fast Offline Mock RoPE Causal LM (CPU Unit & Pipeline Smoke Tests)
# ---------------------------------------------------------------------------

class MockTokenizer:
    """Deterministic ASCII/byte-level ChatML tokenizer with special tokens."""

    def __init__(self) -> None:
        self.eos_token_id = 2
        self.pad_token_id = 0
        self.bos_token_id = 1
        self.think_start_id = 3
        self.think_end_id = 4
        self._special_tokens = {
            "<|im_start|>": 5,
            "<|im_end|>": 6,
            "<think>": 3,
            "</think>": 4,
        }
        self._id_to_special = {v: k for k, v in self._special_tokens.items()}

    def get_vocab(self) -> dict[str, int]:
        vocab = {chr(i): 16 + i for i in range(128)}
        vocab.update(self._special_tokens)
        return vocab

    def convert_tokens_to_ids(self, token: str) -> int | None:
        if token in self._special_tokens:
            return self._special_tokens[token]
        if len(token) == 1 and ord(token) < 128:
            return 16 + ord(token)
        return None

    def apply_chat_template(
        self,
        messages: Sequence[dict[str, str]],
        *,
        tokenize: bool = False,
        add_generation_prompt: bool = True,
        enable_thinking: bool | None = None,
    ) -> str:
        chunks: list[str] = []
        for msg in messages:
            chunks.append(f"<|im_start|>{msg['role']}\n{msg['content']}<|im_end|>\n")
        if add_generation_prompt:
            if enable_thinking is False:
                chunks.append("<|im_start|>assistant\n<think>\n\n</think>\n\n")
            else:
                chunks.append("<|im_start|>assistant\n")
        rendered = "".join(chunks)
        if tokenize:
            return self.encode(rendered, add_special_tokens=False)  # type: ignore[return-value]
        return rendered

    def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
        del add_special_tokens
        ids: list[int] = []
        i = 0
        while i < len(text):
            matched = False
            for tok, tid in self._special_tokens.items():
                if text.startswith(tok, i):
                    ids.append(tid)
                    i += len(tok)
                    matched = True
                    break
            if not matched:
                code = ord(text[i])
                ids.append(16 + (code if code < 128 else 63))
                i += 1
        return ids

    def decode(self, token_ids: Sequence[int], skip_special_tokens: bool = True) -> str:
        chars: list[str] = []
        for tid in token_ids:
            t = int(tid)
            if t in (self.eos_token_id, self.pad_token_id, self.bos_token_id):
                if not skip_special_tokens:
                    chars.append(f"<{t}>")
                continue
            if t in self._id_to_special:
                if not skip_special_tokens:
                    chars.append(self._id_to_special[t])
                continue
            if 16 <= t < 144:
                chars.append(chr(t - 16))
        return "".join(chars)


def _apply_rope(x: torch.Tensor, pos_ids: torch.Tensor) -> torch.Tensor:
    """Apply deterministic rotary position embedding to [B, H, S, D]."""
    bsz, n_heads, seq_len, dim = x.shape
    half = dim // 2
    inv_freq = torch.pow(
        10000.0,
        -torch.arange(0, half, dtype=torch.float32, device=x.device) / float(max(1, half)),
    )
    angles = pos_ids.to(dtype=torch.float32).unsqueeze(1).unsqueeze(-1) * inv_freq.view(1, 1, 1, half)
    cos = torch.cos(angles).to(dtype=x.dtype)
    sin = torch.sin(angles).to(dtype=x.dtype)
    x1 = x[..., :half]
    x2 = x[..., half : 2 * half]
    rot = torch.cat([x1 * cos - x2 * sin, x1 * sin + x2 * cos], dim=-1)
    if 2 * half < dim:
        rot = torch.cat([rot, x[..., 2 * half :]], dim=-1)
    return rot


class _MockBlock(nn.Module):
    def __init__(self, hidden_size: int, num_heads: int = 4) -> None:
        super().__init__()
        self.hidden_size = hidden_size
        self.num_heads = num_heads
        self.head_dim = hidden_size // num_heads
        self.ln1 = nn.LayerNorm(hidden_size)
        self.q_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.k_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.v_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.o_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.ln2 = nn.LayerNorm(hidden_size)
        self.mlp = nn.Sequential(
            nn.Linear(hidden_size, hidden_size * 2, bias=False),
            nn.GELU(),
            nn.Linear(hidden_size * 2, hidden_size, bias=False),
        )

    def forward(
        self,
        x: torch.Tensor,
        *,
        attention_mask: torch.Tensor,
        position_ids: torch.Tensor,
        past_kv: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        bsz, seq_len, _ = x.shape
        h = self.ln1(x)
        q = self.q_proj(h).view(bsz, seq_len, self.num_heads, self.head_dim).transpose(1, 2)
        k = self.k_proj(h).view(bsz, seq_len, self.num_heads, self.head_dim).transpose(1, 2)
        v = self.v_proj(h).view(bsz, seq_len, self.num_heads, self.head_dim).transpose(1, 2)

        q = _apply_rope(q, position_ids)
        k = _apply_rope(k, position_ids)

        if past_kv is not None:
            k = torch.cat([past_kv[0], k], dim=2)
            v = torch.cat([past_kv[1], v], dim=2)
        new_kv = (k, v)

        total_len = k.shape[2]
        scores = torch.matmul(q, k.transpose(-2, -1)) / math.sqrt(float(self.head_dim))

        # Causal mask using position_ids (key positions <= query positions)
        q_pos = position_ids.unsqueeze(1).unsqueeze(-1)  # [B, 1, S_q, 1]
        k_pos = torch.arange(total_len, device=x.device).view(1, 1, 1, total_len)
        causal = k_pos <= q_pos
        if attention_mask is not None:
            mask_k = (attention_mask > 0).view(bsz, 1, 1, total_len)
            causal = causal & mask_k
        scores = scores.masked_fill(~causal, -1e4)
        attn = F.softmax(scores.to(torch.float32), dim=-1).to(dtype=x.dtype)
        ctx = torch.matmul(attn, v).transpose(1, 2).contiguous().view(bsz, seq_len, self.hidden_size)
        x = x + self.o_proj(ctx)
        x = x + self.mlp(self.ln2(x))
        return x, new_kv


class MockCausalLM(nn.Module):
    """Tiny offline RoPE causal LM supporting inputs_embeds, 2D position_ids, and KV cache."""

    def __init__(self, hidden_size: int = 320, num_layers: int = 2, vocab_size: int = 256, seed: int = 16901) -> None:
        super().__init__()
        torch.manual_seed(int(seed))
        self.config = SimpleNamespace(
            hidden_size=int(hidden_size),
            num_hidden_layers=int(num_layers),
            vocab_size=int(vocab_size),
            model_type="mock_qwen",
        )
        self.generation_config = SimpleNamespace(eos_token_id=2)
        self.embed_tokens = nn.Embedding(vocab_size, hidden_size)
        nn.init.normal_(self.embed_tokens.weight, mean=0.0, std=0.02)
        self.layers = nn.ModuleList([_MockBlock(hidden_size, num_heads=4) for _ in range(num_layers)])
        self.norm = nn.LayerNorm(hidden_size)
        self.lm_head = nn.Linear(hidden_size, vocab_size, bias=False)

    def get_input_embeddings(self) -> nn.Embedding:
        return self.embed_tokens

    def forward(
        self,
        *,
        input_ids: torch.Tensor | None = None,
        inputs_embeds: torch.Tensor | None = None,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        past_key_values: list[tuple[torch.Tensor, torch.Tensor]] | None = None,
        use_cache: bool = False,
        output_hidden_states: bool = False,
        return_dict: bool = True,
    ) -> SimpleNamespace:
        del return_dict
        if inputs_embeds is None:
            if input_ids is None:
                raise ValueError("Either input_ids or inputs_embeds must be provided")
            inputs_embeds = self.embed_tokens(input_ids)
        bsz, seq_len, _ = inputs_embeds.shape
        if position_ids is None:
            offset = past_key_values[0][0].shape[2] if past_key_values is not None else 0
            position_ids = torch.arange(offset, offset + seq_len, device=inputs_embeds.device).unsqueeze(0).expand(bsz, -1)
        if attention_mask is None:
            total_len = (past_key_values[0][0].shape[2] if past_key_values is not None else 0) + seq_len
            attention_mask = torch.ones((bsz, total_len), dtype=torch.long, device=inputs_embeds.device)

        h = inputs_embeds
        hidden_states: list[torch.Tensor] | None = [h] if output_hidden_states else None
        next_past: list[tuple[torch.Tensor, torch.Tensor]] = []
        for idx, layer in enumerate(self.layers):
            pkv = past_key_values[idx] if past_key_values is not None else None
            h, nkv = layer(h, attention_mask=attention_mask, position_ids=position_ids, past_kv=pkv)
            if use_cache:
                next_past.append(nkv)
            if hidden_states is not None:
                hidden_states.append(h)

        h = self.norm(h)
        logits = self.lm_head(h)
        return SimpleNamespace(
            logits=logits,
            past_key_values=next_past if use_cache else None,
            hidden_states=tuple(hidden_states) if hidden_states is not None else None,
        )


# ---------------------------------------------------------------------------
# Host Bundle & Model Adapter (Decoupled from M1, Compatible with Qwen3.5-4B)
# ---------------------------------------------------------------------------

@dataclass
class HostBundle:
    column: str
    repo_id: str
    revision: str
    arch_name: str
    model: nn.Module
    tokenizer: Any
    hidden_size: int
    num_layers: int
    embed_rms: float
    device: torch.device
    dtype: torch.dtype
    enable_thinking: bool | None
    is_mock: bool


def resolve_hidden_size(model: nn.Module) -> int:
    cfg = getattr(model, "config", None)
    if cfg is not None:
        hs = getattr(cfg, "hidden_size", None)
        if hs is not None:
            return int(hs)
        tcfg = getattr(cfg, "text_config", None)
        if tcfg is not None and getattr(tcfg, "hidden_size", None) is not None:
            return int(tcfg.hidden_size)
    raise ValueError("Unable to resolve hidden_size from model.config or model.config.text_config")


def resolve_num_layers(model: nn.Module) -> int:
    cfg = getattr(model, "config", None)
    if cfg is not None:
        nl = getattr(cfg, "num_hidden_layers", None)
        if nl is not None:
            return int(nl)
        tcfg = getattr(cfg, "text_config", None)
        if tcfg is not None and getattr(tcfg, "num_hidden_layers", None) is not None:
            return int(tcfg.num_hidden_layers)
    raise ValueError("Unable to resolve num_hidden_layers from model.config or model.config.text_config")


def resolve_choice_token_ids(tokenizer: Any, prompt_tail: str) -> tuple[int, int, str]:
    """Context-aware BPE guard for target single choice tokens 'A' and 'B'."""
    candidates = [prompt_tail]
    if prompt_tail.endswith(" "):
        candidates.append(prompt_tail.rstrip(" "))
    for tail in candidates:
        base_ids = tokenizer.encode(tail, add_special_tokens=False)
        ids_a = tokenizer.encode(tail + "A", add_special_tokens=False)
        ids_b = tokenizer.encode(tail + "B", add_special_tokens=False)
        if (
            len(ids_a) == len(base_ids) + 1
            and len(ids_b) == len(base_ids) + 1
            and ids_a[:-1] == base_ids
            and ids_b[:-1] == base_ids
        ):
            return int(ids_a[-1]), int(ids_b[-1]), tail

    raw_a = tokenizer.encode("A", add_special_tokens=False)
    raw_b = tokenizer.encode("B", add_special_tokens=False)
    if len(raw_a) != 1 or len(raw_b) != 1:
        raise RuntimeError(f"Expected single-token A/B in context, got A={raw_a}, B={raw_b}")
    return int(raw_a[0]), int(raw_b[0]), prompt_tail


def _get_think_token_ids(tokenizer: Any) -> set[int]:
    ids: set[int] = set()
    for tok in ("<think>", "</think>"):
        tid = None
        if hasattr(tokenizer, "convert_tokens_to_ids"):
            tid = tokenizer.convert_tokens_to_ids(tok)
        if isinstance(tid, int) and tid >= 0:
            ids.add(int(tid))
    return ids


def load_host_bundle(
    column: str,
    *,
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
) -> HostBundle:
    dev = torch.device(device)
    dtype = torch.bfloat16 if dtype_str == "bfloat16" else torch.float32
    if dev.type == "cuda" and dtype == torch.bfloat16:
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False

    if mock or column == "mock":
        tok = MockTokenizer()
        model = MockCausalLM(hidden_size=320, num_layers=2).to(device=dev, dtype=dtype)
        model.eval()
        for p in model.parameters():
            p.requires_grad_(False)
        emb_w = model.get_input_embeddings().weight.detach().to(torch.float64)
        embed_rms = float(torch.sqrt(emb_w.pow(2).mean()).item())
        return HostBundle(
            column=column,
            repo_id="mock/causal-lm-320",
            revision="mock",
            arch_name="MockCausalLM",
            model=model,
            tokenizer=tok,
            hidden_size=resolve_hidden_size(model),
            num_layers=resolve_num_layers(model),
            embed_rms=embed_rms,
            device=dev,
            dtype=dtype,
            enable_thinking=False if column == "C" else None,
            is_mock=True,
        )

    if column not in COLUMN_SPECS:
        raise ValueError(f"Unknown column {column!r}; expected one of {list(COLUMN_SPECS)} or 'mock'")
    spec = COLUMN_SPECS[column]

    from huggingface_hub import snapshot_download
    from transformers import AutoModelForCausalLM, AutoTokenizer

    allow_patterns = ["*.json", "*.safetensors", "vocab.json", "merges.txt"]
    try:
        model_dir = Path(
            snapshot_download(
                repo_id=spec["repo_id"],
                revision=spec["revision"],
                allow_patterns=allow_patterns,
                local_files_only=True,
            )
        )
    except Exception:
        model_dir = Path(
            snapshot_download(
                repo_id=spec["repo_id"],
                revision=spec["revision"],
                allow_patterns=allow_patterns,
            )
        )

    tokenizer = AutoTokenizer.from_pretrained(str(model_dir), local_files_only=True)
    if spec["arch"] == "Qwen3_5ForConditionalGeneration":
        from transformers import Qwen3_5ForConditionalGeneration

        model = Qwen3_5ForConditionalGeneration.from_pretrained(
            str(model_dir),
            dtype=dtype,
            local_files_only=True,
        )
    else:
        model = AutoModelForCausalLM.from_pretrained(
            str(model_dir),
            dtype=dtype,
            local_files_only=True,
        )
    model = model.to(device=dev)
    model.eval()
    for p in model.parameters():
        p.requires_grad_(False)

    emb_w = model.get_input_embeddings().weight.detach().to(torch.float64)
    embed_rms = float(torch.sqrt(emb_w.pow(2).mean()).item())
    return HostBundle(
        column=column,
        repo_id=spec["repo_id"],
        revision=spec["revision"],
        arch_name=spec["arch"],
        model=model,
        tokenizer=tokenizer,
        hidden_size=resolve_hidden_size(model),
        num_layers=resolve_num_layers(model),
        embed_rms=embed_rms,
        device=dev,
        dtype=dtype,
        enable_thinking=spec["enable_thinking"],
        is_mock=False,
    )


# ---------------------------------------------------------------------------
# Prompt Rendering, Batched Training & Isolated Greedy Evaluation
# ---------------------------------------------------------------------------

def _render_query_parts(bundle: HostBundle, query: PhaseRingQuery) -> tuple[list[int], list[int], int, int]:
    messages = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user", "content": f"{query.user_prefix}{SIGNAL_SENTINEL}{query.user_suffix}"},
    ]
    kwargs: dict[str, Any] = {"tokenize": False, "add_generation_prompt": True}
    if bundle.enable_thinking is not None:
        kwargs["enable_thinking"] = bundle.enable_thinking
    rendered = bundle.tokenizer.apply_chat_template(messages, **kwargs)

    # Verify thinking lock on decoding boundary when enable_thinking=False
    if bundle.enable_thinking is False:
        tail_check = rendered.split(SIGNAL_SENTINEL)[-1]
        open_idx = tail_check.rfind("<think>")
        close_idx = tail_check.rfind("</think>")
        if open_idx != -1 and open_idx > close_idx:
            raise AssertionError("Unclosed <think> tag found at Qwen3.5 decoding boundary")

    parts = rendered.split(SIGNAL_SENTINEL)
    if len(parts) != 2:
        raise RuntimeError("ChatML sentinel split failed")
    prefix_str, suffix_str = parts[0], parts[1]
    prefix_ids = bundle.tokenizer.encode(prefix_str, add_special_tokens=False)
    tok_a, tok_b, normalized_suffix = resolve_choice_token_ids(bundle.tokenizer, suffix_str)
    suffix_ids = bundle.tokenizer.encode(normalized_suffix, add_special_tokens=False)
    return prefix_ids, suffix_ids, tok_a, tok_b


def _parse_single_letter_strict(text: str) -> str:
    # Strip ONLY predeclared ASCII whitespace
    s = text.strip(" \t\r\n")
    if s in ("A", "B"):
        return s
    return "INVALID"


@dataclass
class PreparedQuery:
    query: PhaseRingQuery
    prefix_ids: list[int]
    suffix_ids: list[int]
    tok_a: int
    tok_b: int
    target_id: int
    raw_feats_cpu: torch.Tensor  # [64, 307] FP32
    meta_feats_cpu: torch.Tensor  # [4, 64] FP32


def _prepare_queries(
    bundle: HostBundle,
    frontend: StrictRawOnlyFrontend,
    queries: Sequence[PhaseRingQuery],
) -> list[PreparedQuery]:
    if not queries:
        return []
    pages = np.stack([q.page for q in queries], axis=0)
    with torch.no_grad():
        raw_all, meta_all = frontend.encode_features(pages)
    raw_all_cpu = raw_all.detach().cpu()
    meta_all_cpu = meta_all.detach().cpu()

    prepared: list[PreparedQuery] = []
    for idx, q in enumerate(queries):
        p_ids, s_ids, tok_a, tok_b = _render_query_parts(bundle, q)
        if q.truth_letter == "A":
            target_id = tok_a
        elif q.truth_letter == "B":
            target_id = tok_b
        else:
            target_id = -100
        prepared.append(
            PreparedQuery(
                query=q,
                prefix_ids=p_ids,
                suffix_ids=s_ids,
                tok_a=tok_a,
                tok_b=tok_b,
                target_id=target_id,
                raw_feats_cpu=raw_all_cpu[idx],
                meta_feats_cpu=meta_all_cpu[idx],
            )
        )
    return prepared


def _build_batch_inputs(
    bundle: HostBundle,
    frontend: StrictRawOnlyFrontend,
    batch: Sequence[PreparedQuery],
    *,
    bridge: nn.Module | None = None,
    soft_tokens: nn.Module | None = None,
    include_target: bool = True,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, list[int]]:
    embed_layer = bundle.model.get_input_embeddings()
    raw_batch = torch.stack([item.raw_feats_cpu for item in batch], dim=0).to(device=bundle.device)
    meta_batch = torch.stack([item.meta_feats_cpu for item in batch], dim=0).to(device=bundle.device)
    iq_embs = frontend.lift_features(
        raw_batch,
        meta_batch,
        bridge=bridge,
        soft_tokens=soft_tokens,
        out_dtype=bundle.dtype,
    )

    seqs: list[torch.Tensor] = []
    target_positions: list[int] = []
    target_ids: list[int] = []
    for b_idx, item in enumerate(batch):
        p_t = torch.tensor([item.prefix_ids], dtype=torch.long, device=bundle.device)
        s_t = torch.tensor([item.suffix_ids], dtype=torch.long, device=bundle.device)
        with torch.no_grad():
            p_emb = embed_layer(p_t)[0].to(dtype=bundle.dtype)
            s_emb = embed_layer(s_t)[0].to(dtype=bundle.dtype)
            t_emb: torch.Tensor | None = None
            if include_target:
                t_t = torch.tensor([[item.target_id]], dtype=torch.long, device=bundle.device)
                t_emb = embed_layer(t_t)[0].to(dtype=bundle.dtype)
        # CRITICAL: slice iq_embs[b_idx] OUTSIDE torch.no_grad() so PyTorch attaches SelectBackward!
        parts = [p_emb, iq_embs[b_idx], s_emb]
        if t_emb is not None:
            parts.append(t_emb)
        seq = torch.cat(parts, dim=0)
        seqs.append(seq)
        target_positions.append(seq.shape[0] - 1)
        target_ids.append(item.target_id)

    max_len = max(s.shape[0] for s in seqs)
    bsz = len(batch)
    padded_seqs: list[torch.Tensor] = []
    attn_mask = torch.zeros((bsz, max_len), dtype=torch.long, device=bundle.device)
    pos_ids = torch.zeros((bsz, max_len), dtype=torch.long, device=bundle.device)
    labels = torch.full((bsz, max_len), -100, dtype=torch.long, device=bundle.device)

    for b_idx, seq in enumerate(seqs):
        cur_len = seq.shape[0]
        if cur_len < max_len:
            pad = torch.zeros((max_len - cur_len, bundle.hidden_size), dtype=bundle.dtype, device=bundle.device)
            padded_seqs.append(torch.cat([seq, pad], dim=0))
        else:
            padded_seqs.append(seq)
        attn_mask[b_idx, :cur_len] = 1
        pos_ids[b_idx, :cur_len] = torch.arange(cur_len, dtype=torch.long, device=bundle.device)
        if include_target:
            labels[b_idx, cur_len - 1] = target_ids[b_idx]

    inputs_embeds = torch.stack(padded_seqs, dim=0)
    return inputs_embeds, attn_mask, pos_ids, labels, target_positions


def _forward_accepts_cache(model: nn.Module) -> bool:
    try:
        return "cache" in inspect.signature(model.forward).parameters
    except (TypeError, ValueError):
        return False


def _extract_out_cache(out: Any) -> Any:
    c = getattr(out, "cache", None)
    return c if c is not None else getattr(out, "past_key_values", None)


def _compute_batch_ce_loss(
    bundle: HostBundle,
    frontend: StrictRawOnlyFrontend,
    batch: Sequence[PreparedQuery],
    *,
    bridge: nn.Module | None = None,
    soft_tokens: nn.Module | None = None,
) -> torch.Tensor:
    inputs_embeds, attn_mask, pos_ids, _, target_positions = _build_batch_inputs(
        bundle,
        frontend,
        batch,
        bridge=bridge,
        soft_tokens=soft_tokens,
        include_target=True,
    )
    out = bundle.model(
        inputs_embeds=inputs_embeds,
        attention_mask=attn_mask,
        position_ids=pos_ids,
        use_cache=False,
        return_dict=True,
    )
    bsz = len(batch)
    dev = out.logits.device
    row_idx = torch.arange(bsz, device=dev)
    target_logit_pos = torch.tensor([p - 1 for p in target_positions], dtype=torch.long, device=dev)
    target_ids = torch.tensor([it.target_id for it in batch], dtype=torch.long, device=dev)
    sel_logits = out.logits[row_idx, target_logit_pos, :].float()
    return F.cross_entropy(sel_logits, target_ids)


@torch.no_grad()
def _forward_and_greedy_decode(
    bundle: HostBundle,
    inputs_embeds: torch.Tensor,
    tok_a: int,
    tok_b: int,
    *,
    max_new_tokens: int = 4,
) -> dict[str, Any]:
    seq_len = int(inputs_embeds.shape[1])
    attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=bundle.device)
    pos_ids = torch.arange(seq_len, dtype=torch.long, device=bundle.device).unsqueeze(0)
    use_cache_kw = _forward_accepts_cache(bundle.model)

    out = bundle.model(
        inputs_embeds=inputs_embeds,
        attention_mask=attn_mask,
        position_ids=pos_ids,
        use_cache=True,
        return_dict=True,
    )
    first_logits = out.logits[0, -1, :].to(torch.float32)
    logit_a = float(first_logits[tok_a].item())
    logit_b = float(first_logits[tok_b].item())
    forced_pred = "A" if logit_a > logit_b else ("B" if logit_b > logit_a else "TIE")

    past = _extract_out_cache(out)
    next_id = int(torch.argmax(first_logits).item())
    gen_ids: list[int] = []

    eos_raw = getattr(getattr(bundle.model, "generation_config", None), "eos_token_id", None)
    eos_ids: set[int] = set(eos_raw if isinstance(eos_raw, (list, tuple)) else ([eos_raw] if eos_raw is not None else []))
    if getattr(bundle.tokenizer, "eos_token_id", None) is not None:
        eos_ids.add(int(bundle.tokenizer.eos_token_id))

    cur_len = seq_len
    for _ in range(max_new_tokens):
        if next_id in eos_ids:
            break
        gen_ids.append(next_id)
        if len(gen_ids) >= max_new_tokens:
            break
        step_mask = torch.ones((1, cur_len + 1), dtype=torch.long, device=bundle.device)
        step_pos = torch.tensor([[cur_len]], dtype=torch.long, device=bundle.device)
        step_cache_kwargs = {"cache": past} if use_cache_kw else {"past_key_values": past}
        step_out = bundle.model(
            input_ids=torch.tensor([[next_id]], dtype=torch.long, device=bundle.device),
            attention_mask=step_mask,
            position_ids=step_pos,
            **step_cache_kwargs,
            use_cache=True,
            return_dict=True,
        )
        past = _extract_out_cache(step_out)
        cur_len += 1
        next_id = int(torch.argmax(step_out.logits[0, -1, :]).item())

    think_ids = _get_think_token_ids(bundle.tokenizer)
    thinking_leaked = sum(1 for tid in gen_ids if tid in think_ids)
    raw_text = bundle.tokenizer.decode(gen_ids, skip_special_tokens=True)
    parsed = _parse_single_letter_strict(raw_text)
    return {
        "raw_text": raw_text,
        "parsed": parsed,
        "legal": parsed in ("A", "B"),
        "forced_pred": forced_pred,
        "logit_a": logit_a,
        "logit_b": logit_b,
        "gen_token_ids": gen_ids,
        "thinking_tokens_leaked": thinking_leaked,
    }


@torch.no_grad()
def evaluate_prepared_queries(
    bundle: HostBundle,
    frontend: StrictRawOnlyFrontend,
    prepared: Sequence[PreparedQuery],
    *,
    bridge: nn.Module | None = None,
    soft_tokens: nn.Module | None = None,
) -> dict[str, Any]:
    embed_layer = bundle.model.get_input_embeddings()
    records: list[dict[str, Any]] = []
    for item in prepared:
        raw_t = item.raw_feats_cpu.unsqueeze(0).to(device=bundle.device)
        meta_t = item.meta_feats_cpu.unsqueeze(0).to(device=bundle.device)
        iq_emb = frontend.lift_features(
            raw_t,
            meta_t,
            bridge=bridge,
            soft_tokens=soft_tokens,
            out_dtype=bundle.dtype,
        )
        p_t = torch.tensor([item.prefix_ids], dtype=torch.long, device=bundle.device)
        s_t = torch.tensor([item.suffix_ids], dtype=torch.long, device=bundle.device)
        p_emb = embed_layer(p_t).to(dtype=bundle.dtype)
        s_emb = embed_layer(s_t).to(dtype=bundle.dtype)
        in_emb = torch.cat([p_emb, iq_emb, s_emb], dim=1)
        res = _forward_and_greedy_decode(bundle, in_emb, item.tok_a, item.tok_b)
        q = item.query
        records.append(
            {
                "root_id": q.root_id,
                "query_kind": q.query_kind,
                "sign": q.sign,
                "direction": q.direction,
                "presentation": q.presentation,
                "truth_letter": q.truth_letter,
                "truth_sign": q.truth_sign,
                "block_spacing": q.block_spacing,
                **res,
            }
        )
    return summarize_strict_root_records(records)


def summarize_strict_root_records(records: Sequence[dict[str, Any]]) -> dict[str, Any]:
    by_root: dict[str, list[dict[str, Any]]] = {}
    for rec in records:
        by_root.setdefault(rec["root_id"], []).append(rec)

    n_roots = len(by_root)
    strict_free_roots = 0
    strict_forced_roots = 0
    free_legal = 0
    free_correct = 0
    forced_correct = 0
    thinking_leaked_total = 0

    for rows in by_root.values():
        if all(r["legal"] and r["parsed"] == r["truth_letter"] for r in rows):
            strict_free_roots += 1
        if all(r["forced_pred"] == r["truth_letter"] for r in rows):
            strict_forced_roots += 1
        for r in rows:
            thinking_leaked_total += int(r.get("thinking_tokens_leaked", 0))
            if r["legal"]:
                free_legal += 1
                if r["parsed"] == r["truth_letter"]:
                    free_correct += 1
            if r["forced_pred"] == r["truth_letter"]:
                forced_correct += 1

    k_pass, k_fail = compute_binomial_thresholds(max(1, n_roots), 0.80) if n_roots > 0 else (1, -1)
    if strict_free_roots >= k_pass:
        binom_verdict = "PASS"
    elif strict_free_roots <= k_fail:
        binom_verdict = "FAIL"
    else:
        binom_verdict = "UNRESOLVED"

    return {
        "n_roots": n_roots,
        "total_queries": len(records),
        "strict_free_roots": strict_free_roots,
        "strict_forced_roots_diagnostic_only": strict_forced_roots,
        "query_free_legal": free_legal,
        "query_free_correct": free_correct,
        "query_forced_correct_diagnostic_only": forced_correct,
        "thinking_tokens_leaked": thinking_leaked_total,
        "binom_p0p80_pass_k": k_pass,
        "binom_p0p80_fail_k": k_fail,
        "binom_verdict": binom_verdict,
        "one_sided_95_fail_upper_free": exact_one_sided_95_fail_upper(strict_free_roots, max(1, n_roots)),
        "binom_upper_tail_p0p80": exact_binom_upper_tail(strict_free_roots, max(1, n_roots), 0.80) if n_roots > 0 else 1.0,
        "binom_lower_tail_p0p80": exact_binom_lower_tail(strict_free_roots, max(1, n_roots), 0.80) if n_roots > 0 else 1.0,
        "records": list(records),
    }


def _clone_state_dict_cpu(mod: nn.Module) -> dict[str, torch.Tensor]:
    return {k: v.detach().cpu().clone() for k, v in mod.state_dict().items()}


def train_stage3b_arm(
    bundle: HostBundle,
    frontend: StrictRawOnlyFrontend,
    fit_prepared: Sequence[PreparedQuery],
    calib_prepared: Sequence[PreparedQuery],
    *,
    arm: Literal["bridge", "soft_tokens"],
    epochs: int = 2,
    batch_size: int = 4,
    lr: float = 1e-3,
    seed: int = 1679001,
) -> tuple[nn.Module, dict[str, Any]]:
    """Train either SharedRank32ResidualBridge307 or StaticSoftTokens307 with frozen host."""
    if arm == "bridge":
        trainable: nn.Module = SharedRank32ResidualBridge307().to(device=bundle.device)
        bridge_arg: nn.Module | None = trainable
        soft_arg: nn.Module | None = None
    elif arm == "soft_tokens":
        trainable = StaticSoftTokens307().to(device=bundle.device)
        bridge_arg = None
        soft_arg = trainable
    else:
        raise ValueError(f"Unknown arm={arm!r}")

    for p in trainable.parameters():
        if p.dtype != torch.float32:
            raise AssertionError(f"Trainable parameter must stay FP32, got {p.dtype}")
        p.requires_grad_(True)

    optimizer = torch.optim.AdamW(trainable.parameters(), lr=float(lr), weight_decay=0.0)
    rng = np.random.default_rng(int(seed))

    init_state = _clone_state_dict_cpu(trainable)
    best_state = _clone_state_dict_cpu(trainable)
    best_calib_loss = float("inf")
    best_calib_roots = -1
    optimizer_steps = 0
    nonzero_grad_steps = 0
    first_step_grad_norm: float | None = None
    max_grad_norm = 0.0
    expect_nonzero_grad = not (frontend.ablation_mode == "power_only" and arm == "bridge")
    history: list[dict[str, Any]] = []

    for epoch in range(int(epochs)):
        trainable.train()
        order = rng.permutation(len(fit_prepared))
        epoch_losses: list[float] = []
        for start in range(0, len(order), int(batch_size)):
            idxs = order[start : start + int(batch_size)]
            batch = [fit_prepared[int(i)] for i in idxs]
            optimizer.zero_grad(set_to_none=True)
            loss = _compute_batch_ce_loss(
                bundle,
                frontend,
                batch,
                bridge=bridge_arg,
                soft_tokens=soft_arg,
            )
            if not loss.requires_grad:
                if expect_nonzero_grad:
                    raise RuntimeError(
                        f"Stage 3B autograd disconnect detected on arm={arm!r}, step={optimizer_steps + 1}: "
                        "loss.requires_grad is False."
                    )
            else:
                loss.backward()
                grad_sq = 0.0
                has_any_grad = False
                for p in trainable.parameters():
                    if p.grad is not None:
                        has_any_grad = True
                        if not bool(torch.isfinite(p.grad).all().item()):
                            raise RuntimeError(
                                f"Non-finite gradient detected on arm={arm!r}, step={optimizer_steps + 1}"
                            )
                        grad_sq += float(p.grad.detach().float().pow(2).sum().item())
                grad_norm = math.sqrt(grad_sq)
                if first_step_grad_norm is None:
                    first_step_grad_norm = grad_norm
                if grad_norm > max_grad_norm:
                    max_grad_norm = grad_norm
                if grad_norm > 0.0:
                    nonzero_grad_steps += 1
                elif expect_nonzero_grad and optimizer_steps == 0:
                    raise RuntimeError(
                        f"Stage 3B zero/missing gradient on step 1 for arm={arm!r} "
                        f"(has_any_grad={has_any_grad}, grad_norm={grad_norm})."
                    )
                torch.nn.utils.clip_grad_norm_(trainable.parameters(), max_norm=1.0)
                optimizer.step()
            optimizer_steps += 1
            epoch_losses.append(float(loss.detach().cpu().item()))

        trainable.eval()
        with torch.no_grad():
            calib_losses: list[float] = []
            for start in range(0, len(calib_prepared), int(batch_size)):
                cbatch = calib_prepared[start : start + int(batch_size)]
                closs = _compute_batch_ce_loss(
                    bundle,
                    frontend,
                    cbatch,
                    bridge=bridge_arg,
                    soft_tokens=soft_arg,
                )
                calib_losses.append(float(closs.detach().cpu().item()))
            mean_calib_loss = float(np.mean(calib_losses)) if calib_losses else 0.0
            calib_eval = evaluate_prepared_queries(
                bundle,
                frontend,
                calib_prepared,
                bridge=bridge_arg,
                soft_tokens=soft_arg,
            )
            calib_roots = int(calib_eval["strict_free_roots"])

        history.append(
            {
                "epoch": epoch + 1,
                "mean_fit_loss": float(np.mean(epoch_losses)) if epoch_losses else 0.0,
                "mean_calib_loss": mean_calib_loss,
                "calib_strict_free_roots": calib_roots,
                "calib_n_roots": int(calib_eval["n_roots"]),
            }
        )
        if (calib_roots > best_calib_roots) or (
            calib_roots == best_calib_roots and mean_calib_loss < best_calib_loss
        ):
            best_calib_roots = calib_roots
            best_calib_loss = mean_calib_loss
            best_state = _clone_state_dict_cpu(trainable)

    trainable.load_state_dict({k: v.to(device=bundle.device) for k, v in best_state.items()})
    trainable.eval()
    for p in trainable.parameters():
        p.requires_grad_(False)

    final_state = _clone_state_dict_cpu(trainable)
    param_l2_deltas: dict[str, float] = {}
    total_delta_sq = 0.0
    for k, init_t in init_state.items():
        diff_sq = float((final_state[k].float() - init_t.float()).pow(2).sum().item())
        param_l2_deltas[k] = math.sqrt(diff_sq)
        total_delta_sq += diff_sq
    param_l2_delta_total = math.sqrt(total_delta_sq)
    if expect_nonzero_grad and optimizer_steps > 0 and param_l2_delta_total <= 0.0:
        raise RuntimeError(
            f"Stage 3B parameter freeze detected on arm={arm!r}: total L2 parameter delta is 0.0 after "
            f"{optimizer_steps} optimizer steps."
        )

    summary = {
        "arm": arm,
        "param_count": sum(int(p.numel()) for p in trainable.parameters()),
        "param_dtype": "float32",
        "optimizer_steps": optimizer_steps,
        "nonzero_grad_steps": nonzero_grad_steps,
        "first_step_grad_norm": float(first_step_grad_norm or 0.0),
        "max_grad_norm": float(max_grad_norm),
        "param_l2_delta_total": float(param_l2_delta_total),
        "param_l2_deltas": param_l2_deltas,
        "epochs": int(epochs),
        "batch_size": int(batch_size),
        "best_calib_loss": best_calib_loss,
        "best_calib_strict_free_roots": best_calib_roots,
        "history": history,
    }
    return trainable, summary


# ---------------------------------------------------------------------------
# True Causal Swap Audits & Isolated Non-Local Oracle
# ---------------------------------------------------------------------------

@torch.no_grad()
def run_isolated_nonlocal_oracle(
    frontend: StrictRawOnlyFrontend,
    blind_queries: Sequence[PhaseRingQuery],
) -> dict[str, Any]:
    """Evaluator-isolated non-local Im(<u, v>) oracle on reconstructed embeddings."""
    by_root: dict[str, list[bool]] = {}
    q_correct = 0
    for q in blind_queries:
        emb = frontend(q.page, out_dtype=torch.float32)
        rec = frontend.reconstruct_raw_from_embeddings(emb)[0].cpu().numpy()
        im_val = raw_cross_burst_im(rec, q.u_sample_start, q.v_sample_start, BURST_LEN)
        ok = (im_val > 0.0) if q.truth_sign == "pos" else (im_val < 0.0)
        if ok:
            q_correct += 1
        by_root.setdefault(q.root_id, []).append(ok)
    strict_roots = sum(1 for flags in by_root.values() if all(flags))
    return {
        "is_isolated_nonlocal_oracle": True,
        "strict_roots": strict_roots,
        "n_roots": len(by_root),
        "query_correct": q_correct,
        "total_queries": len(blind_queries),
    }


@torch.no_grad()
def run_true_causal_swaps(
    bundle: HostBundle,
    frontend: StrictRawOnlyFrontend,
    blind_roots: Sequence[PhaseRingRoot],
    blind_prepared: Sequence[PreparedQuery],
    *,
    bridge: nn.Module | None = None,
    soft_tokens: nn.Module | None = None,
) -> dict[str, Any]:
    """Execute True Causal Swap audits on the trained arm:
    1. Queried-pair phase flip (fixed prompt, flip page_pos <-> page_neg)
    2. Unqueried 3rd-burst invariance (base vs unqueried_mutated)
    3. Length-matched dummy masking (replace queried burst tokens with zeroed power_only tokens)
    4. Source-state swap (swap ONLY the 8 queried burst tokens from the opposite-sign twin)
    """
    embed_layer = bundle.model.get_input_embeddings()

    # 1. Queried-pair phase flip & 3. Dummy masking & 4. Source-state swap on base queries
    base_items = [it for it in blind_prepared if it.query.query_kind == "base"]
    by_key: dict[tuple[str, str, str], PreparedQuery] = {}
    for it in base_items:
        by_key[(it.query.root_id, it.query.direction, it.query.presentation)] = it

    # Map twin pages
    twin_pages = np.stack([it.query.twin_page for it in base_items], axis=0)
    twin_raw_all, twin_meta_all = frontend.encode_features(twin_pages)

    flip_pairs_total = 0
    flip_pred_changed = 0
    dummy_masked_records: list[dict[str, Any]] = []
    dummy_changed = 0
    source_swap_total = 0
    source_swap_flipped = 0

    for idx, it in enumerate(base_items):
        q = it.query
        raw_orig = it.raw_feats_cpu.unsqueeze(0).to(device=bundle.device)
        meta_orig = it.meta_feats_cpu.unsqueeze(0).to(device=bundle.device)
        raw_twin = twin_raw_all[idx : idx + 1].to(device=bundle.device)
        meta_twin = twin_meta_all[idx : idx + 1].to(device=bundle.device)

        iq_orig = frontend.lift_features(raw_orig, meta_orig, bridge=bridge, soft_tokens=soft_tokens, out_dtype=bundle.dtype)
        iq_twin = frontend.lift_features(raw_twin, meta_twin, bridge=bridge, soft_tokens=soft_tokens, out_dtype=bundle.dtype)

        # Length-matched dummy masking: zero ONLY the 8 queried burst raw tokens (u & v)
        iq_dummy = iq_orig.clone()
        u0 = q.u_block_start
        v0 = q.v_block_start
        iq_dummy[:, u0 : u0 + BURST_BLOCKS, :] = 0.0
        iq_dummy[:, v0 : v0 + BURST_BLOCKS, :] = 0.0

        # Source-state swap: replace ONLY the 8 queried burst tokens from iq_twin
        iq_src_swap = iq_orig.clone()
        iq_src_swap[:, u0 : u0 + BURST_BLOCKS, :] = iq_twin[:, u0 : u0 + BURST_BLOCKS, :]
        iq_src_swap[:, v0 : v0 + BURST_BLOCKS, :] = iq_twin[:, v0 : v0 + BURST_BLOCKS, :]

        p_t = torch.tensor([it.prefix_ids], dtype=torch.long, device=bundle.device)
        s_t = torch.tensor([it.suffix_ids], dtype=torch.long, device=bundle.device)
        p_emb = embed_layer(p_t).to(dtype=bundle.dtype)
        s_emb = embed_layer(s_t).to(dtype=bundle.dtype)

        out_orig = _forward_and_greedy_decode(bundle, torch.cat([p_emb, iq_orig, s_emb], dim=1), it.tok_a, it.tok_b)
        out_twin = _forward_and_greedy_decode(bundle, torch.cat([p_emb, iq_twin, s_emb], dim=1), it.tok_a, it.tok_b)
        out_dummy = _forward_and_greedy_decode(bundle, torch.cat([p_emb, iq_dummy, s_emb], dim=1), it.tok_a, it.tok_b)
        out_swap = _forward_and_greedy_decode(bundle, torch.cat([p_emb, iq_src_swap, s_emb], dim=1), it.tok_a, it.tok_b)

        flip_pairs_total += 1
        if out_orig["parsed"] != out_twin["parsed"]:
            flip_pred_changed += 1

        if out_dummy["parsed"] != out_orig["parsed"]:
            dummy_changed += 1
        dummy_masked_records.append(
            {
                "root_id": q.root_id,
                "truth_letter": q.truth_letter,
                **out_dummy,
            }
        )

        source_swap_total += 1
        if out_swap["parsed"] != out_orig["parsed"]:
            source_swap_flipped += 1

    dummy_summary = summarize_strict_root_records(dummy_masked_records)

    # 2. Unqueried 3rd-burst invariance: compare base vs unqueried_mutated on matching (root_id, sign, direction, presentation)
    unq_items = [it for it in blind_prepared if it.query.query_kind == "unqueried_mutated"]
    base_lookup = {
        (it.query.root_id, it.query.sign, it.query.direction, it.query.presentation): it
        for it in base_items
    }
    unq_total = 0
    unq_invariant_parsed = 0
    unq_invariant_forced = 0
    for it_mut in unq_items:
        q_mut = it_mut.query
        it_base = base_lookup[(q_mut.root_id, q_mut.sign, q_mut.direction, q_mut.presentation)]
        p_t = torch.tensor([it_base.prefix_ids], dtype=torch.long, device=bundle.device)
        s_t = torch.tensor([it_base.suffix_ids], dtype=torch.long, device=bundle.device)
        p_emb = embed_layer(p_t).to(dtype=bundle.dtype)
        s_emb = embed_layer(s_t).to(dtype=bundle.dtype)

        iq_b = frontend.lift_features(
            it_base.raw_feats_cpu.unsqueeze(0).to(bundle.device),
            it_base.meta_feats_cpu.unsqueeze(0).to(bundle.device),
            bridge=bridge,
            soft_tokens=soft_tokens,
            out_dtype=bundle.dtype,
        )
        iq_m = frontend.lift_features(
            it_mut.raw_feats_cpu.unsqueeze(0).to(bundle.device),
            it_mut.meta_feats_cpu.unsqueeze(0).to(bundle.device),
            bridge=bridge,
            soft_tokens=soft_tokens,
            out_dtype=bundle.dtype,
        )
        res_b = _forward_and_greedy_decode(bundle, torch.cat([p_emb, iq_b, s_emb], dim=1), it_base.tok_a, it_base.tok_b)
        res_m = _forward_and_greedy_decode(bundle, torch.cat([p_emb, iq_m, s_emb], dim=1), it_mut.tok_a, it_mut.tok_b)
        unq_total += 1
        if res_b["parsed"] == res_m["parsed"]:
            unq_invariant_parsed += 1
        if res_b["forced_pred"] == res_m["forced_pred"]:
            unq_invariant_forced += 1

    del blind_roots
    return {
        "queried_pair_phase_flip": {
            "total": flip_pairs_total,
            "flipped": flip_pred_changed,
            "swap_flip_rate": float(flip_pred_changed) / float(max(1, flip_pairs_total)),
        },
        "unqueried_3rd_burst_invariance": {
            "total": unq_total,
            "invariant_parsed": unq_invariant_parsed,
            "invariant_forced": unq_invariant_forced,
            "unqueried_invariance_rate": float(unq_invariant_parsed) / float(max(1, unq_total)),
        },
        "length_matched_dummy_masking": {
            "total": len(base_items),
            "dummy_masked_strict_roots": int(dummy_summary["strict_free_roots"]),
            "dummy_masked_n_roots": int(dummy_summary["n_roots"]),
            "dummy_masked_query_correct": int(dummy_summary["query_free_correct"]),
            "prediction_changed_count": dummy_changed,
        },
        "source_state_swap": {
            "total": source_swap_total,
            "flipped": source_swap_flipped,
            "source_swap_flip_rate": float(source_swap_flipped) / float(max(1, source_swap_total)),
        },
    }


# ---------------------------------------------------------------------------
# End-to-End Column Runner
# ---------------------------------------------------------------------------

def run_stage3b_for_column(
    column: str,
    *,
    fit_roots_n: int = 384,
    calib_roots_n: int = 128,
    blind_roots_n: int = 64,
    diag_fixed_n: int = 16,
    abstain_n: int = 16,
    epochs: int = 4,
    batch_size: int = 4,
    lr: float = 1e-3,
    snr_db: float = DEFAULT_SNR_DB,
    queries_per_fit_root: int = 2,
    arm: Literal["bridge", "soft_tokens", "both"] = "both",
    device: str = "cpu",
    dtype_str: str = "float32",
    mock: bool = False,
) -> dict[str, Any]:
    t0 = time.monotonic()
    bundle = load_host_bundle(column, device=device, dtype_str=dtype_str, mock=mock)
    fp_before = _param_fingerprint(bundle.model)

    text_prompts = [
        "Determine whether +pi/2 leads or lags. Answer with A or B.",
        "If Im(<u, v>) > 0, choose Positive. Answer:",
    ]
    text_ref_snaps = capture_pure_text_snapshots(bundle.model, bundle.tokenizer, text_prompts, device=bundle.device)

    fe_raw = StrictRawOnlyFrontend(
        hidden_size=bundle.hidden_size,
        beta_H=bundle.embed_rms,
        ablation_mode="raw_only",
    ).to(device=bundle.device)
    fe_pow = StrictRawOnlyFrontend(
        hidden_size=bundle.hidden_size,
        beta_H=bundle.embed_rms,
        ablation_mode="power_only",
    ).to(device=bundle.device)

    panels = build_phase_ring_panels(
        n_fit=fit_roots_n,
        n_calib=calib_roots_n,
        n_blind=blind_roots_n,
        n_diag_fixed=diag_fixed_n,
        snr_db=snr_db,
    )
    if queries_per_fit_root == 2:
        fit_queries = build_root_queries(panels["fit"], mode="paired_twin")
    else:
        fit_queries = build_root_queries(panels["fit"], mode="balanced_single", queries_per_root=queries_per_fit_root)
    calib_queries = build_root_queries(panels["calib"], mode="paired_twin")
    blind_queries = build_root_queries(panels["blind"], mode="strict_10")

    fit_prep = _prepare_queries(bundle, fe_raw, fit_queries)
    calib_prep = _prepare_queries(bundle, fe_raw, calib_queries)
    blind_prep = _prepare_queries(bundle, fe_raw, blind_queries)

    # Non-support perturbation audit on first blind root (mutating its unqueried 3rd burst)
    r0 = panels["blind"][0]
    unq_slot0 = r0.slots_by_role[r0.unqueried_role]
    unq_blocks0 = list(range(unq_slot0.block_start, unq_slot0.block_start + BURST_BLOCKS))
    non_support_no_bridge = audit_non_support_invariance(
        fe_raw,
        r0.page_pos,
        r0.page_pos_unq_mut,
        perturbed_blocks=unq_blocks0,
        bridge=None,
    )
    rand_bridge = SharedRank32ResidualBridge307(seed=16499, zero_init_up=False).to(device=bundle.device)
    non_support_with_bridge = audit_non_support_invariance(
        fe_raw,
        r0.page_pos,
        r0.page_pos_unq_mut,
        perturbed_blocks=unq_blocks0,
        bridge=rand_bridge,
    )

    # Mandatory Control 4: Isolated Non-Local Oracle
    oracle_res = run_isolated_nonlocal_oracle(fe_raw, blind_queries)

    # Mandatory Control 1: Untouched Frozen Host Baseline
    untouched_res = evaluate_prepared_queries(bundle, fe_raw, blind_prep, bridge=None, soft_tokens=None)
    untouched_res.pop("records", None)

    # Mandatory Control 3: Zero-up (step-0) and Random-init local bridge controls
    zero_bridge = SharedRank32ResidualBridge307(zero_init_up=True).to(device=bundle.device)
    zero_bridge_res = evaluate_prepared_queries(bundle, fe_raw, blind_prep, bridge=zero_bridge)
    zero_bridge_res.pop("records", None)
    rand_bridge_res = evaluate_prepared_queries(bundle, fe_raw, blind_prep, bridge=rand_bridge)
    rand_bridge_res.pop("records", None)

    # Mandatory Control 2: Same-budget trained power_only control (verify byte-identical inputs + 0/64)
    pow_fit_prep = _prepare_queries(bundle, fe_pow, fit_queries)
    pow_calib_prep = _prepare_queries(bundle, fe_pow, calib_queries)
    pow_blind_prep = _prepare_queries(bundle, fe_pow, blind_queries)

    # Verify byte-identical power_only embeddings across every blind (pos, neg) twin
    pow_input_bytes_exact = 0
    pow_twins_checked = 0
    for r in panels["blind"]:
        ep = canon_zero_f32(fe_pow(r.page_pos, out_dtype=torch.float32))
        en = canon_zero_f32(fe_pow(r.page_neg, out_dtype=torch.float32))
        pow_twins_checked += 1
        if ep.cpu().numpy().tobytes() == en.cpu().numpy().tobytes():
            pow_input_bytes_exact += 1

    pow_arm_type: Literal["bridge", "soft_tokens"] = "soft_tokens" if arm == "soft_tokens" else "bridge"
    pow_mod, pow_train_sum = train_stage3b_arm(
        bundle,
        fe_pow,
        pow_fit_prep,
        pow_calib_prep,
        arm=pow_arm_type,
        epochs=epochs,
        batch_size=batch_size,
        lr=lr,
    )
    pow_blind_res = evaluate_prepared_queries(
        bundle,
        fe_pow,
        pow_blind_prep,
        bridge=pow_mod if pow_arm_type == "bridge" else None,
        soft_tokens=pow_mod if pow_arm_type == "soft_tokens" else None,
    )
    pow_blind_res.pop("records", None)

    arms_out: dict[str, Any] = {}
    arms_to_run: list[Literal["bridge", "soft_tokens"]] = (
        ["bridge", "soft_tokens"] if arm == "both" else [arm]  # type: ignore[list-item]
    )
    for cur_arm in arms_to_run:
        trained_mod, train_sum = train_stage3b_arm(
            bundle,
            fe_raw,
            fit_prep,
            calib_prep,
            arm=cur_arm,
            epochs=epochs,
            batch_size=batch_size,
            lr=lr,
        )
        b_arg = trained_mod if cur_arm == "bridge" else None
        s_arg = trained_mod if cur_arm == "soft_tokens" else None
        blind_res = evaluate_prepared_queries(bundle, fe_raw, blind_prep, bridge=b_arg, soft_tokens=s_arg)
        blind_res.pop("records", None)

        causal_swaps = run_true_causal_swaps(
            bundle,
            fe_raw,
            panels["blind"],
            blind_prep,
            bridge=b_arg,
            soft_tokens=s_arg,
        )
        diag_res = None
        if panels["diag_fixed"]:
            diag_q = build_root_queries(panels["diag_fixed"], mode="all_8")
            diag_prep = _prepare_queries(bundle, fe_raw, diag_q)
            diag_res = evaluate_prepared_queries(bundle, fe_raw, diag_prep, bridge=b_arg, soft_tokens=s_arg)
            diag_res.pop("records", None)

        arms_out[cur_arm] = {
            "training": train_sum,
            "blind_eval": blind_res,
            "true_causal_swaps": causal_swaps,
            "diag_fixed_eval": diag_res,
        }

    # Separate pi-diff abstention split summary (strictly segregated from binary +/-pi/2)
    abstention_summary = None
    if abstain_n > 0:
        abstain_roots = panels["blind"][: min(abstain_n, len(panels["blind"]))]
        abstain_queries = build_abstention_pi_queries(abstain_roots)
        abstention_summary = {
            "n_roots": len(abstain_roots),
            "n_queries": len(abstain_queries),
            "segregated_from_binary_eval": True,
            "max_abs_im_pi_pair": float(max(abs(q.raw_im) for q in abstain_queries)) if abstain_queries else 0.0,
            "all_non_identifiable_tagged": all(not q.is_binary_identifiable for q in abstain_queries),
        }

    text_bypass = verify_text_bypass_bitwise_exact(
        bundle.model,
        bundle.tokenizer,
        text_prompts,
        device=bundle.device,
        reference_snapshots=text_ref_snaps,
    )
    fp_after = _param_fingerprint(bundle.model)

    result = {
        "column": column,
        "host_lock": {
            "repo_id": bundle.repo_id,
            "revision": bundle.revision,
            "arch": bundle.arch_name,
            "hidden_size": bundle.hidden_size,
            "num_layers": bundle.num_layers,
            "embed_rms": bundle.embed_rms,
            "device": str(bundle.device),
            "dtype": str(bundle.dtype),
            "enable_thinking": bundle.enable_thinking,
            "is_mock": bundle.is_mock,
            "param_fingerprint_before": fp_before,
            "param_fingerprint_after": fp_after,
            "weights_byte_unchanged": (fp_before == fp_after),
        },
        "frontend_lock": {
            "class": "StrictRawOnlyFrontend",
            "tokens_per_page": RAW_ONLY_TOTAL_TOKENS,
            "raw_tokens": NUM_RAW_TOKENS,
            "meta_tokens": RAW_ONLY_TOTAL_TOKENS - NUM_RAW_TOKENS,
            "isometry_errors": fe_raw.isometry_errors(),
            "non_support_audit_no_bridge": non_support_no_bridge,
            "non_support_audit_with_bridge": non_support_with_bridge,
            "stft_support_union_audit": stft_support_union_report(),
        },
        "budget": {
            "fit_roots": len(panels["fit"]),
            "calib_roots": len(panels["calib"]),
            "blind_roots": len(panels["blind"]),
            "diag_fixed_roots": len(panels["diag_fixed"]),
            "epochs": int(epochs),
            "batch_size": int(batch_size),
            "snr_db": snr_db,
            "bridge_param_count": BRIDGE_PARAM_COUNT,
            "soft_token_param_count": SOFT_TOKEN_PARAM_COUNT,
        },
        "controls": {
            "untouched_frozen_host": untouched_res,
            "power_only_trained": {
                "training": pow_train_sum,
                "blind_eval": pow_blind_res,
                "power_only_input_bytes_exact": [pow_input_bytes_exact, pow_twins_checked],
            },
            "zero_local_bridge": zero_bridge_res,
            "random_local_bridge": rand_bridge_res,
            "isolated_nonlocal_oracle": oracle_res,
            "pure_text_bypass": text_bypass,
        },
        "arms": arms_out,
        "abstention_pi_diff_split": abstention_summary,
        "wall_seconds": round(time.monotonic() - t0, 3),
    }
    del bundle
    gc.collect()
    if torch.cuda.is_available():
        torch.cuda.empty_cache()
    return result


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Track 2 Stage 3B Raw-Only Bridge Trainer & Eval.")
    parser.add_argument("--columns", nargs="+", default=["A"], choices=["A", "B", "C", "mock"])
    parser.add_argument("--fit-roots", type=int, default=384)
    parser.add_argument("--calib-roots", type=int, default=128)
    parser.add_argument("--blind-roots", type=int, default=64)
    parser.add_argument("--diag-fixed-roots", type=int, default=16)
    parser.add_argument("--abstain-roots", type=int, default=16)
    parser.add_argument("--epochs", type=int, default=4)
    parser.add_argument("--batch-size", type=int, default=4)
    parser.add_argument("--queries-per-fit-root", type=int, default=2)
    parser.add_argument("--lr", type=float, default=1e-3)
    parser.add_argument("--snr-db", type=float, default=DEFAULT_SNR_DB)
    parser.add_argument("--arm", choices=["bridge", "soft_tokens", "both"], default="both")
    parser.add_argument("--device", type=str, default="cpu")
    parser.add_argument("--dtype", choices=["float32", "bfloat16"], default="float32")
    parser.add_argument("--mock", action="store_true")
    parser.add_argument("--out", type=str, default="")
    parser.add_argument("--output-dir", type=str, default="")
    args = parser.parse_args(argv)

    columns_results: dict[str, Any] = {}
    for col in args.columns:
        columns_results[col] = run_stage3b_for_column(
            col,
            fit_roots_n=args.fit_roots,
            calib_roots_n=args.calib_roots,
            blind_roots_n=args.blind_roots,
            diag_fixed_n=args.diag_fixed_roots,
            abstain_n=args.abstain_roots,
            epochs=args.epochs,
            batch_size=args.batch_size,
            lr=args.lr,
            snr_db=args.snr_db,
            queries_per_fit_root=args.queries_per_fit_root,
            arm=args.arm,
            device=args.device,
            dtype_str=args.dtype,
            mock=args.mock,
        )
        gc.collect()
        if torch.cuda.is_available():
            torch.cuda.empty_cache()

    payload = {
        "suite": "stage16_track2_stage3b_raw_only_bridge",
        "columns": columns_results,
    }
    text = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False)

    out_path: Path | None = None
    if args.out:
        out_path = Path(args.out)
    elif args.output_dir:
        out_path = Path(args.output_dir) / "track2_stage3b_results.json"

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text + "\n", encoding="utf-8", newline="\n")
        print(f"WROTE {out_path} ({len(text)} bytes)", flush=True)
    else:
        print(text, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
