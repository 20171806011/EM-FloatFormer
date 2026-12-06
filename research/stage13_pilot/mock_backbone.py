"""EM-FloatFormer Stage 13 Pilot — Isolated Frozen Backbone, Tokenizer & Format Adapter.

Zero top-level ``transformers`` imports and zero imports of ``data_loader_v13``,
``contracts``, ``baselines``, ``eval_v13``, ``train_v13``, or ``challenge_set_v13``
so process-isolated inference workers stay strictly decoupled.
"""
from __future__ import annotations

import gc
import math
import re
import time
from typing import Any, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

# ---------------------------------------------------------------------------
# Pinned Backbone Constants & Chat Wrapper
# ---------------------------------------------------------------------------

PINNED_QWEN_4B: dict[str, Any] = {
    "model_id": "Qwen/Qwen3.5-4B",
    "revision": "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
    "expected_num_layers": 32,
    "expected_hidden_size": 2560,
    "expected_h_alpha": 32,
    "expected_h_beta": 32,
}

ACTIVE_LAYERS: tuple[int, ...] = (14, 22)
EARLIEST_PHYSICAL_LAYER_IDX: int = 14
FORMAT_ADAPTER_LAYER_IDX: int = 30
FORMAT_ADAPTER_RANK: int = 32

NUM_RF_SLOTS: int = 8
NUM_CARRIER_SLOTS: int = NUM_RF_SLOTS
NUM_QUERY_HEADS: int = 2
CARRIER_PHRASE: str = "slot alpha beta gamma delta epsilon zeta eta"
MAX_CTX_TOKENS: int = 512
MAX_NEW_TOKENS: int = 24

PROMPT_WRAPPER_SUFFIX: str = (
    "\nReply ONLY two tokens: S1:value ANS:value "
    "(HI LO A B SAFE OLD; YES NO A B).<|im_end|>\n"
    "<|im_start|>assistant\n<think>\n\n</think>\n"
)


def format_physical_prompt(raw_prompt: str) -> str:
    """Wrap a raw task prompt in the exact Stage 11/12/13 physical chat template."""
    return f"<|im_start|>user\n{str(raw_prompt).strip()}{PROMPT_WRAPPER_SUFFIX}"


def rms_norm_zero(h: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
    """Parameter-free RMS_0 normalization in FP32."""
    hf = h.float()
    return hf * torch.rsqrt(hf.pow(2).mean(dim=-1, keepdim=True) + eps)


RMS_0 = rms_norm_zero


def build_fixed_carrier_ids(tokenizer: Any | None) -> list[int]:
    """Return 8 deterministic carrier token IDs for post-prompt RF slots 0..7."""
    if tokenizer is None:
        return [101, 102, 103, 104, 105, 106, 107, 108]
    ids = list(tokenizer.encode(CARRIER_PHRASE, add_special_tokens=False))
    if len(ids) >= NUM_RF_SLOTS:
        return [int(x) for x in ids[:NUM_RF_SLOTS]]
    pad_ids = tokenizer.encode(" slot", add_special_tokens=False)
    pad_tok = int(pad_ids[0])
    while len(ids) < NUM_RF_SLOTS:
        ids.append(pad_tok)
    return [int(x) for x in ids[:NUM_RF_SLOTS]]


# ---------------------------------------------------------------------------
# Deterministic CPU Mock Tokenizer & Causal LM (Zero transformers Import)
# ---------------------------------------------------------------------------

class TinyMockTokenizer:
    """Deterministic, non-truncating, reversible CPU mock tokenizer."""

    _FIXED_TOKENS: tuple[str, ...] = (
        "<pad>",
        "<|endoftext|>",
        "<unk>",
        "\n",
        " ",
        "<|im_start|>",
        "<|im_end|>",
        "<think>",
        "</think>",
        "user",
        "assistant",
        "S1:",
        "ANS:",
        "HI",
        "LO",
        "A",
        "B",
        "SAFE",
        "OLD",
        "YES",
        "NO",
        "slot",
        " alpha",
        " beta",
        " gamma",
        " delta",
        " epsilon",
        " zeta",
        " eta",
        " slot",
        "Reply",
        " ONLY",
        " two",
        " tokens",
        ":",
        " value",
        " (",
        " )",
        ".",
        ",",
        ";",
        "=",
        "+",
        "-",
        "<=",
        ">=",
        "/",
        "Evaluate",
        "Report",
        "Select",
        "P=",
        "A=",
        "B=",
        "old",
        "safe",
        "amp",
        "if",
        "else",
        "report",
        "on",
        "the",
        "higher",
        "power",
        "probe",
        "channel",
        "update",
        "trusted",
        "then",
        "test",
        "selected",
        "window",
    )

    _PIECE_RE = re.compile(
        r"<\|im_start\|>|<\|im_end\|>|</?think>|S1:|ANS:|>=|<=|"
        r" (?:alpha|beta|gamma|delta|epsilon|zeta|eta|slot|ONLY|two|tokens|value)|"
        r"[A-Za-z]+(?:'[A-Za-z]+)?|[0-9]+(?:\.[0-9]+)?|\n| +|."
    )

    def __init__(self, vocab_size: int = 2048) -> None:
        self.vocab_size = int(vocab_size)
        self.pad_token_id = 0
        self.eos_token_id = 1
        self.unk_token_id = 2

        self._tok_to_id: dict[str, int] = {}
        self._id_to_tok: dict[int, str] = {}
        next_id = 0
        for tok in self._FIXED_TOKENS:
            if tok not in self._tok_to_id:
                self._tok_to_id[tok] = next_id
                self._id_to_tok[next_id] = tok
                next_id += 1
        self._dyn_start = next_id
        assert self.vocab_size > self._dyn_start + 128

    def _piece_to_id(self, piece: str) -> int:
        if piece in self._tok_to_id:
            return self._tok_to_id[piece]
        h = 2166136261
        for ch in piece.encode("utf-8"):
            h = ((h ^ ch) * 16777619) & 0xFFFFFFFF
        span = self.vocab_size - self._dyn_start
        tid = self._dyn_start + (h % span)
        if tid not in self._id_to_tok:
            self._id_to_tok[tid] = piece
        return tid

    def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
        del add_special_tokens
        if not text:
            return []
        pieces = self._PIECE_RE.findall(text)
        return [self._piece_to_id(p) for p in pieces]

    def decode(self, token_ids: Sequence[int], skip_special_tokens: bool = True) -> str:
        parts: list[str] = []
        skip_set = {self.pad_token_id, self.eos_token_id} if skip_special_tokens else set()
        for tid in token_ids:
            it = int(tid)
            if it in skip_set:
                continue
            parts.append(self._id_to_tok.get(it, f"<tok_{it}>"))
        return "".join(parts)

    def __len__(self) -> int:
        return self.vocab_size


class _TinyMockRotaryEmb(nn.Module):
    def __init__(self, dim: int = 8) -> None:
        super().__init__()
        self.dim = int(dim)

    def forward(self, x: torch.Tensor, position_ids: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        pos = position_ids[0].float().unsqueeze(-1)
        inv = torch.arange(0, self.dim, 2, device=x.device, dtype=torch.float32)
        freqs = pos * (10000.0 ** (-inv / float(self.dim)))
        emb = torch.cat([freqs, freqs], dim=-1)
        return emb.cos().to(x.dtype), emb.sin().to(x.dtype)


class _TinyMockRMSNormGated(nn.Module):
    def __init__(self, head_v_dim: int, eps: float = 1e-6) -> None:
        super().__init__()
        self.weight = nn.Parameter(torch.ones(head_v_dim))
        self.eps = eps

    def forward(self, x: torch.Tensor, gate: torch.Tensor) -> torch.Tensor:
        xf = x.float()
        normed = xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + self.eps) * self.weight.float()
        return (normed * F.silu(gate.float())).to(x.dtype)


class _TinyMockGDN(nn.Module):
    """Lightweight Gated-DeltaNet submodule with exact associative recurrent state."""

    def __init__(
        self,
        hidden_size: int,
        h_alpha: int = 32,
        h_beta: int = 32,
        thin_mock: bool = True,
    ) -> None:
        super().__init__()
        self.h_alpha = int(h_alpha)
        self.h_beta = int(h_beta)
        self.num_k_heads = 2
        self.num_v_heads = 4
        self.head_dim = 4 if thin_mock else 8
        self.key_dim = self.num_k_heads * self.head_dim
        self.value_dim = self.num_v_heads * self.head_dim
        conv_dim = 2 * self.key_dim + self.value_dim

        self.in_proj_qkv = nn.Linear(hidden_size, conv_dim, bias=False)
        self.in_proj_a = nn.Linear(hidden_size, self.h_alpha, bias=False)
        self.in_proj_b = nn.Linear(hidden_size, self.h_beta, bias=False)
        self.in_proj_z = nn.Linear(hidden_size, self.value_dim, bias=False)
        self.A_log = nn.Parameter(torch.zeros(self.h_alpha))
        self.dt_bias = nn.Parameter(torch.full((self.h_alpha,), -1.0))
        self.norm = _TinyMockRMSNormGated(self.head_dim)
        self.out_proj = nn.Linear(self.value_dim, hidden_size, bias=False)

    def forward(
        self,
        hidden_states: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        state: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        del attention_mask
        bsz, seq_len, _ = hidden_states.shape
        qkv = F.silu(self.in_proj_qkv(hidden_states))
        q_raw, k_raw, v_raw = torch.split(qkv, [self.key_dim, self.key_dim, self.value_dim], dim=-1)
        q_t = F.normalize(q_raw.reshape(bsz, seq_len, self.num_k_heads, self.head_dim).float(), dim=-1)
        k_t = F.normalize(k_raw.reshape(bsz, seq_len, self.num_k_heads, self.head_dim).float(), dim=-1)
        v_t = v_raw.reshape(bsz, seq_len, self.num_v_heads, self.head_dim).float()
        rep = self.num_v_heads // self.num_k_heads
        q_t = q_t.repeat_interleave(rep, dim=2) * (self.head_dim ** -0.5)
        k_t = k_t.repeat_interleave(rep, dim=2)

        a_pre = self.in_proj_a(hidden_states).float()
        b_pre = self.in_proj_b(hidden_states).float()
        alpha_full = torch.exp(-self.A_log.float().exp() * F.softplus(a_pre + self.dt_bias.float()))
        beta_full = torch.sigmoid(b_pre)
        alpha_t = alpha_full.reshape(bsz, seq_len, self.num_v_heads, -1).mean(dim=-1)
        beta_t = beta_full.reshape(bsz, seq_len, self.num_v_heads, -1).mean(dim=-1)
        z_t = self.in_proj_z(hidden_states).reshape(bsz, seq_len, self.num_v_heads, self.head_dim)

        log_alpha = torch.log(alpha_t.clamp(min=1e-12))
        c_bh = torch.cumsum(log_alpha, dim=1).transpose(1, 2)
        q_bh = q_t.transpose(1, 2)
        k_bh = k_t.transpose(1, 2)
        v_bh = (beta_t.unsqueeze(-1) * v_t).transpose(1, 2)

        if seq_len == 1:
            decay_1 = torch.exp(c_bh.clamp(min=-80.0)).unsqueeze(-1)
            m = k_bh.transpose(-1, -2) @ v_bh
            if state is not None:
                m = m + state * decay_1
            core_bh = torch.matmul(q_bh, m)
        else:
            tril = torch.tril(torch.ones((seq_len, seq_len), device=hidden_states.device, dtype=torch.bool))
            diff = (c_bh.unsqueeze(-1) - c_bh.unsqueeze(-2)).clamp(min=-80.0, max=0.0)
            decay = torch.where(tril, torch.exp(diff), torch.zeros_like(diff))
            attn_mat = torch.matmul(q_bh, k_bh.transpose(-1, -2)) * decay
            core_bh = torch.matmul(attn_mat, v_bh)
            if state is not None:
                decay_0 = torch.exp(c_bh.clamp(min=-80.0)).unsqueeze(-1)
                core_bh = core_bh + torch.matmul(q_bh, state) * decay_0

            c_last = c_bh[:, :, -1:]
            decay_end = torch.exp((c_last - c_bh).clamp(min=-80.0)).unsqueeze(-1)
            m = torch.matmul(k_bh.transpose(-1, -2), v_bh * decay_end)
            if state is not None:
                m = m + state * torch.exp(c_last.clamp(min=-80.0)).unsqueeze(-1)

        core = core_bh.transpose(1, 2)
        normed = self.norm(core.reshape(-1, self.head_dim).to(z_t.dtype), z_t.reshape(-1, self.head_dim))
        y_out = self.out_proj(normed.reshape(bsz, seq_len, self.value_dim))
        return y_out, m


class _TinyMockFullAttn(nn.Module):
    """Causal self-attention supporting exact KV cache equivalence."""

    def __init__(self, hidden_size: int, thin_mock: bool = True) -> None:
        super().__init__()
        self.num_heads = 2
        self.head_dim = 4 if thin_mock else 8
        inner = self.num_heads * self.head_dim
        self.q_proj = nn.Linear(hidden_size, inner, bias=False)
        self.k_proj = nn.Linear(hidden_size, inner, bias=False)
        self.v_proj = nn.Linear(hidden_size, inner, bias=False)
        self.o_proj = nn.Linear(inner, hidden_size, bias=False)

    def forward(
        self,
        hidden_states: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        kv_state: tuple[torch.Tensor, torch.Tensor] | None = None,
    ) -> tuple[torch.Tensor, tuple[torch.Tensor, torch.Tensor]]:
        bsz, t_q, _ = hidden_states.shape
        q = self.q_proj(hidden_states).view(bsz, t_q, self.num_heads, self.head_dim).transpose(1, 2).float()
        k = self.k_proj(hidden_states).view(bsz, t_q, self.num_heads, self.head_dim).transpose(1, 2).float()
        v = self.v_proj(hidden_states).view(bsz, t_q, self.num_heads, self.head_dim).transpose(1, 2).float()

        if kv_state is not None:
            k_prev, v_prev = kv_state
            k_all = torch.cat([k_prev, k], dim=2)
            v_all = torch.cat([v_prev, v], dim=2)
        else:
            k_all, v_all = k, v

        t_k = k_all.shape[2]
        scores = torch.matmul(q, k_all.transpose(-1, -2)) * (self.head_dim ** -0.5)
        q_pos = torch.arange(t_k - t_q, t_k, device=hidden_states.device).unsqueeze(1)
        k_pos = torch.arange(0, t_k, device=hidden_states.device).unsqueeze(0)
        causal_allow = k_pos <= q_pos
        scores = scores.masked_fill(~causal_allow.view(1, 1, t_q, t_k), -1e9)

        if attention_mask is not None and attention_mask.dim() == 2 and attention_mask.shape[1] == t_k:
            key_allow = attention_mask[:, None, None, :].bool()
            scores = scores.masked_fill(~key_allow, -1e9)

        probs = F.softmax(scores, dim=-1)
        ctx = torch.matmul(probs, v_all).transpose(1, 2).contiguous().view(bsz, t_q, -1)
        out = self.o_proj(ctx.to(hidden_states.dtype))
        return out, (k_all, v_all)


class _TinyMockDecoderLayer(nn.Module):
    def __init__(
        self,
        hidden_size: int,
        layer_type: str,
        layer_idx: int,
        h_alpha: int = 32,
        h_beta: int = 32,
        thin_mock: bool = True,
    ) -> None:
        super().__init__()
        self.layer_type = layer_type
        self.layer_idx = int(layer_idx)
        self.input_layernorm = nn.RMSNorm(hidden_size, eps=1e-6)
        self.post_attention_layernorm = nn.RMSNorm(hidden_size, eps=1e-6)
        if layer_type == "linear_attention":
            self.linear_attn = _TinyMockGDN(
                hidden_size=hidden_size, h_alpha=h_alpha, h_beta=h_beta, thin_mock=thin_mock
            )
        else:
            self.self_attn = _TinyMockFullAttn(hidden_size=hidden_size, thin_mock=thin_mock)
        mlp_mid = min(hidden_size * 2, 32) if thin_mock else (hidden_size * 2)
        self.mlp = nn.Sequential(
            nn.Linear(hidden_size, mlp_mid, bias=False),
            nn.SiLU(),
            nn.Linear(mlp_mid, hidden_size, bias=False),
        )

    def forward(
        self,
        hidden_states: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        position_embeddings: Any = None,
        cache: Any = None,
        use_cache: bool = False,
        **_: Any,
    ) -> torch.Tensor:
        del position_ids, position_embeddings, use_cache
        normed = self.input_layernorm(hidden_states)
        if self.layer_type == "linear_attention":
            st = cache.get(self.layer_idx) if isinstance(cache, dict) else None
            attn_out, new_st = self.linear_attn(normed, attention_mask=attention_mask, state=st)
            if isinstance(cache, dict):
                cache[self.layer_idx] = new_st
        else:
            kv = cache.get(self.layer_idx) if isinstance(cache, dict) else None
            attn_out, new_kv = self.self_attn(normed, attention_mask=attention_mask, kv_state=kv)
            if isinstance(cache, dict):
                cache[self.layer_idx] = new_kv
        h = hidden_states + attn_out
        return h + self.mlp(self.post_attention_layernorm(h))


class _TinyMockTextModel(nn.Module):
    def __init__(
        self,
        vocab_size: int,
        hidden_size: int,
        layer_types: list[str],
        h_alpha: int,
        h_beta: int,
        thin_mock: bool,
    ) -> None:
        super().__init__()
        self.config = type(
            "MockTextCfg",
            (),
            {
                "hidden_size": hidden_size,
                "num_hidden_layers": len(layer_types),
                "layer_types": list(layer_types),
            },
        )()
        self.embed_tokens = nn.Embedding(vocab_size, hidden_size)
        self.layers = nn.ModuleList(
            [
                _TinyMockDecoderLayer(
                    hidden_size=hidden_size,
                    layer_type=lt,
                    layer_idx=idx,
                    h_alpha=h_alpha,
                    h_beta=h_beta,
                    thin_mock=thin_mock,
                )
                for idx, lt in enumerate(layer_types)
            ]
        )
        self.norm = nn.RMSNorm(hidden_size, eps=1e-6)
        self.rotary_emb = _TinyMockRotaryEmb(dim=8)


class _TinyMockInnerModel(nn.Module):
    def __init__(self, language_model: _TinyMockTextModel) -> None:
        super().__init__()
        self.language_model = language_model
        self.visual: Any = nn.Identity()


class TinyMockCausalLM(nn.Module):
    """Pure-PyTorch CPU mock matching Qwen3.5-4B hierarchy & transformers 5.24.0 API.

    Default ``hidden_size = 128`` supports ``K = 32`` isometric window writes
    (``2 * (K + 1) = 66 <= 128``).
    """

    def __init__(
        self,
        vocab_size: int = 2048,
        hidden_size: int = 128,
        num_layers: int = 32,
        h_alpha: int = 32,
        h_beta: int = 32,
        thin_mock: bool = True,
        seed: int = 20261203,
    ) -> None:
        super().__init__()
        torch.manual_seed(int(seed))
        pattern = ["linear_attention", "linear_attention", "linear_attention", "full_attention"]
        layer_types = [pattern[i % 4] for i in range(int(num_layers))]
        text_model = _TinyMockTextModel(
            vocab_size=int(vocab_size),
            hidden_size=int(hidden_size),
            layer_types=layer_types,
            h_alpha=int(h_alpha),
            h_beta=int(h_beta),
            thin_mock=bool(thin_mock),
        )
        self.model = _TinyMockInnerModel(text_model)
        self.config = type(
            "MockTopCfg",
            (),
            {
                "hidden_size": int(hidden_size),
                "num_hidden_layers": int(num_layers),
                "layer_types": list(layer_types),
                "text_config": text_model.config,
            },
        )()
        self.lm_head = nn.Linear(int(hidden_size), int(vocab_size), bias=False)
        self.is_mock = True

    def get_input_embeddings(self) -> nn.Embedding:
        return self.model.language_model.embed_tokens

    def get_output_embeddings(self) -> nn.Linear:
        return self.lm_head

    def forward(
        self,
        input_ids: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        position_ids: torch.Tensor | None = None,
        cache: Any = None,
        past_key_values: Any = None,
        cache_position: torch.Tensor | None = None,
        use_cache: bool = False,
        output_hidden_states: bool = False,
        **_: Any,
    ) -> Any:
        del position_ids
        in_cache = cache if cache is not None else past_key_values
        next_cache = (
            {}
            if (use_cache and in_cache is None)
            else (dict(in_cache) if (use_cache and isinstance(in_cache, dict)) else None)
        )

        tm = self.model.language_model
        h = tm.embed_tokens(input_ids)
        bsz, seq_len = input_ids.shape
        if cache_position is not None:
            t_pos = cache_position.view(1, 1, -1).expand(4, bsz, -1)
        else:
            seen = 0
            if isinstance(in_cache, dict) and 3 in in_cache:
                seen = int(in_cache[3][0].shape[2])
            t_pos = (
                torch.arange(seen, seen + seq_len, device=input_ids.device, dtype=torch.long)
                .view(1, 1, -1)
                .expand(4, bsz, -1)
            )
        pos_emb = tm.rotary_emb(h, t_pos[1:])

        hs = [h] if output_hidden_states else None
        for layer in tm.layers:
            h = layer(
                h,
                attention_mask=attention_mask,
                position_ids=t_pos[0],
                position_embeddings=pos_emb,
                cache=next_cache,
                use_cache=use_cache,
            )
            if hs is not None:
                hs.append(h)
        h = tm.norm(h)
        if hs is not None:
            hs[-1] = h
        logits = self.lm_head(h)
        return type(
            "MockCausalLMOutput",
            (),
            {
                "logits": logits,
                "past_key_values": next_cache,
                "cache": next_cache,
                "hidden_states": tuple(hs) if hs else None,
            },
        )()


class _Stub2560Layer(nn.Module):
    def __init__(self, layer_type: str, layer_idx: int) -> None:
        super().__init__()
        self.layer_type = layer_type
        self.layer_idx = int(layer_idx)

    def forward(self, hidden_states: torch.Tensor, *args: Any, **kwargs: Any) -> torch.Tensor:
        del args, kwargs
        return hidden_states


class _Stub2560TextModel(nn.Module):
    def __init__(self, hidden_size: int, num_layers: int, vocab_size: int, layer_types: list[str]) -> None:
        super().__init__()
        self.config = type(
            "StubTextCfg",
            (),
            {
                "hidden_size": int(hidden_size),
                "num_hidden_layers": int(num_layers),
                "layer_types": list(layer_types),
                "vocab_size": int(vocab_size),
            },
        )()
        self.embed_tokens = nn.Embedding(int(vocab_size), int(hidden_size))
        self.layers = nn.ModuleList(
            [_Stub2560Layer(lt, idx) for idx, lt in enumerate(layer_types)]
        )
        self.norm = nn.RMSNorm(int(hidden_size), eps=1e-6)


class _Stub2560CausalLM(nn.Module):
    def __init__(self, num_layers: int = 32, hidden_size: int = 2560, vocab_size: int = 256) -> None:
        super().__init__()
        pattern = ["linear_attention", "linear_attention", "linear_attention", "full_attention"]
        layer_types = [pattern[i % 4] for i in range(int(num_layers))]
        tm = _Stub2560TextModel(hidden_size, num_layers, vocab_size, layer_types)
        self.model = _TinyMockInnerModel(tm)  # type: ignore[arg-type]
        self.config = type(
            "StubTopCfg",
            (),
            {
                "hidden_size": int(hidden_size),
                "num_hidden_layers": int(num_layers),
                "layer_types": list(layer_types),
                "text_config": tm.config,
            },
        )()
        self.lm_head = nn.Linear(int(hidden_size), int(vocab_size), bias=False)
        self.is_mock = True

    def forward(self, input_ids: torch.Tensor, **kwargs: Any) -> Any:
        del kwargs
        h = self.model.language_model.embed_tokens(input_ids)
        for layer in self.model.language_model.layers:
            h = layer(h)
        h = self.model.language_model.norm(h)
        return type("StubOut", (), {"logits": self.lm_head(h), "past_key_values": None, "cache": None})()


def build_bridge_2560_stub(
    *,
    num_layers: int = 32,
    hidden_size: int = 2560,
    vocab_size: int = 256,
) -> tuple[nn.Module, TinyMockTokenizer]:
    """Build a lightweight D=2560 stub backbone for geometry/whitelist unit tests."""
    tok = TinyMockTokenizer(vocab_size=max(256, int(vocab_size)))
    lm = _Stub2560CausalLM(num_layers=int(num_layers), hidden_size=int(hidden_size), vocab_size=len(tok))
    lm.eval()
    for p in lm.parameters():
        p.requires_grad_(False)
    return lm, tok


class FormatAdapterRank2(nn.Module):
    """Shared frozen rank-r residual format adapter at a decoder layer native output (zero bias)."""

    def __init__(self, hidden_size: int, rank: int = FORMAT_ADAPTER_RANK, seed: int = 20261203) -> None:
        super().__init__()
        self.hidden_size = int(hidden_size)
        self.rank = int(rank)
        gen = torch.Generator(device="cpu")
        gen.manual_seed(int(seed))
        down = torch.empty((self.rank, self.hidden_size), dtype=torch.float32)
        down.normal_(0.0, 1.0 / math.sqrt(float(self.hidden_size)), generator=gen)
        up = torch.zeros((self.hidden_size, self.rank), dtype=torch.float32)
        self.F_down = nn.Parameter(down)
        self.F_up = nn.Parameter(up)

    def forward(self, h_native_out: torch.Tensor) -> torch.Tensor:
        hf = h_native_out.float()
        z = F.linear(hf, self.F_down)
        return F.linear(z, self.F_up)


class MultiLayerFormatAdapter(nn.Module):
    """Opt-in multi-layer bias-free FP32 residual format adapter keyed by layer index."""

    def __init__(
        self,
        hidden_size: int,
        format_layers: Sequence[int] = (26, 30),
        format_ranks: Sequence[int] | int = 16,
        seed: int = 20261203,
    ) -> None:
        super().__init__()
        fl = tuple(int(x) for x in format_layers)
        if len(fl) == 0:
            raise ValueError("format_layers must be non-empty")
        if len(set(fl)) != len(fl):
            raise ValueError(f"format_layers must not contain duplicates: {fl}")
        if isinstance(format_ranks, int):
            fr = tuple(int(format_ranks) for _ in fl)
        else:
            fr = tuple(int(x) for x in format_ranks)
            if len(fr) != len(fl):
                raise ValueError(f"format_ranks length {len(fr)} != format_layers length {len(fl)}")
        if any(r <= 0 for r in fr):
            raise ValueError(f"format_ranks must be positive, got {fr}")

        self.hidden_size = int(hidden_size)
        self.format_layers: tuple[int, ...] = fl
        self.format_ranks: tuple[int, ...] = fr
        self.adapters = nn.ModuleDict()
        for l_idx, rk in zip(fl, fr):
            self.adapters[f"L{l_idx}"] = FormatAdapterRank2(
                hidden_size=self.hidden_size,
                rank=rk,
                seed=int(seed) + int(l_idx) * 101,
            )

    def forward_layer(self, layer_idx: int, h_native_out: torch.Tensor) -> torch.Tensor:
        return self.adapters[f"L{int(layer_idx)}"](h_native_out)

    def forward(self, h_native_out: torch.Tensor, layer_idx: int | None = None) -> torch.Tensor:
        if layer_idx is not None:
            return self.forward_layer(int(layer_idx), h_native_out)
        if len(self.format_layers) == 1:
            return self.forward_layer(self.format_layers[0], h_native_out)
        raise ValueError("MultiLayerFormatAdapter.forward requires layer_idx when len(format_layers) > 1")


class PromptCarrierRead(nn.Module):
    """Bias-free FP32 factored multi-channel window-direction carrier reader (FactoredMulti, zero-init U)."""

    def __init__(
        self,
        hidden_size: int,
        rank: int = 8,
        seed: int = 20261203,
        out_cap: float = 1.6,
    ) -> None:
        super().__init__()
        self.hidden_size = int(hidden_size)
        self.rank = int(rank)
        self.out_cap = float(out_cap)
        if self.rank <= 0:
            raise ValueError(f"rank must be positive, got {self.rank}")
        if self.out_cap <= 0.0:
            raise ValueError(f"out_cap must be positive, got {self.out_cap}")

        self.G_w = nn.Linear(self.hidden_size, self.rank, bias=False, dtype=torch.float32)
        self.G_t = nn.Linear(self.hidden_size, self.rank, bias=False, dtype=torch.float32)
        self.V_o = nn.Linear(self.hidden_size, self.rank, bias=False, dtype=torch.float32)
        self.V_s = nn.Linear(self.hidden_size, self.rank, bias=False, dtype=torch.float32)
        self.U = nn.Linear(self.rank, self.hidden_size, bias=False, dtype=torch.float32)

        gen = torch.Generator(device="cpu")
        gen.manual_seed(int(seed))
        std = 1.0 / math.sqrt(float(self.hidden_size))
        with torch.no_grad():
            for proj in (self.G_w, self.G_t, self.V_o, self.V_s):
                proj.weight.normal_(0.0, std, generator=gen)
            self.U.weight.zero_()

    def forward_with_aux(
        self,
        h_slice: torch.Tensor,
        a_idx: int | torch.Tensor,
        support_gate: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        if h_slice.dim() != 3:
            raise ValueError(f"Expected h_slice shape (B, L, D), got {tuple(h_slice.shape)}")
        bsz, seq_len, dim = h_slice.shape
        if dim != self.hidden_size:
            raise ValueError(f"Expected hidden_size={self.hidden_size}, got {dim}")

        if torch.is_tensor(a_idx) and a_idx.ndim > 0:
            a_t = a_idx.to(device=h_slice.device, dtype=torch.long)
            if a_t.shape != (bsz,):
                raise ValueError(f"Expected a_idx shape ({bsz},), got {tuple(a_t.shape)}")
            if not bool(((a_t >= 1) & (a_t + NUM_RF_SLOTS <= seq_len)).all().item()):
                raise IndexError(f"a_idx {a_t.tolist()} out of bounds for seq_len={seq_len}")
            b_ar = torch.arange(bsz, device=h_slice.device, dtype=torch.long)
            c = rms_norm_zero(h_slice[b_ar, a_t - 1, :])
            offs_a = a_t.unsqueeze(1) + torch.arange(4, device=h_slice.device, dtype=torch.long).unsqueeze(0)
            offs_b = a_t.unsqueeze(1) + torch.arange(4, 8, device=h_slice.device, dtype=torch.long).unsqueeze(0)
            x_a = rms_norm_zero(h_slice[b_ar.unsqueeze(1), offs_a, :]).mean(dim=1)
            x_b = rms_norm_zero(h_slice[b_ar.unsqueeze(1), offs_b, :]).mean(dim=1)
        else:
            idx0 = int(a_idx.item()) if torch.is_tensor(a_idx) else int(a_idx)
            if idx0 < 1 or (idx0 + NUM_RF_SLOTS) > seq_len:
                raise IndexError(f"a_idx={idx0} out of bounds for seq_len={seq_len}")
            c = rms_norm_zero(h_slice[:, idx0 - 1, :])
            x_a = rms_norm_zero(h_slice[:, idx0 : idx0 + 4, :]).mean(dim=1)
            x_b = rms_norm_zero(h_slice[:, idx0 + 4 : idx0 + 8, :]).mean(dim=1)

        d = 0.5 * (x_a - x_b)
        w_logits = self.G_w(c)
        t_logits = self.G_t(c)
        p = torch.sigmoid(w_logits)
        q = torch.tanh(t_logits)
        z = q * (p * self.V_o(d) + (1.0 - p) * self.V_s(d))
        u = self.U(z)
        u_sq = (u * u).sum(dim=-1, keepdim=True)
        u_norm_safe = torch.sqrt(u_sq.clamp(min=1e-12))
        u_norm_pre = torch.sqrt(u_sq.detach()).squeeze(-1)
        delta = u / torch.clamp(u_norm_safe / self.out_cap, min=1.0)
        if support_gate is not None:
            sg = support_gate.to(device=delta.device, dtype=delta.dtype).view(bsz, 1)
            delta = delta * sg
        delta_norm_post = torch.sqrt((delta.detach() * delta.detach()).sum(dim=-1))
        return delta, w_logits.mean(dim=-1), t_logits.mean(dim=-1), u_norm_pre, delta_norm_post

    def forward(
        self,
        h_slice: torch.Tensor,
        a_idx: int | torch.Tensor,
        support_gate: torch.Tensor | None = None,
    ) -> torch.Tensor:
        delta, _, _, _, _ = self.forward_with_aux(h_slice, a_idx, support_gate=support_gate)
        return delta


FactoredMulti = PromptCarrierRead


def locate_text_backbone(lm: nn.Module) -> tuple[nn.Module, nn.ModuleList, Any, nn.Module]:
    """Locate decoder text model, layers, config, and final norm on Qwen3.5 or mock."""
    base = getattr(lm, "model", lm)
    if hasattr(base, "language_model") and hasattr(base.language_model, "layers"):
        tm = base.language_model
    elif hasattr(base, "layers"):
        tm = base
    else:
        raise AttributeError(f"Could not locate decoder layers on {type(lm)}")
    cfg = (
        getattr(tm, "config", None)
        or getattr(getattr(lm, "config", None), "text_config", None)
        or getattr(lm, "config")
    )
    norm = getattr(tm, "norm", None) or getattr(tm, "final_layernorm", None)
    assert norm is not None, "Could not locate final RMSNorm"
    return tm, tm.layers, cfg, norm


def load_stage13_backbone(
    *,
    mock_tiny: bool = False,
    mock_hidden_size: int = 128,
    thin_mock: bool = True,
    seed: int = 20261203,
    dtype_str: str = "bf16",
) -> tuple[nn.Module, Any, torch.device, torch.dtype, dict[str, Any]]:
    """Load frozen Qwen/Qwen3.5-4B (lazy transformers import) or CPU TinyMockCausalLM."""
    t0 = time.perf_counter()
    if mock_tiny:
        lm = TinyMockCausalLM(
            vocab_size=2048,
            hidden_size=int(mock_hidden_size),
            num_layers=32,
            h_alpha=32,
            h_beta=32,
            thin_mock=bool(thin_mock),
            seed=int(seed),
        )
        tok = TinyMockTokenizer(vocab_size=2048)
        device = torch.device("cpu")
        dtype = torch.float32
        lm.eval()
        for p in lm.parameters():
            p.requires_grad_(False)
        meta = {
            "model_id": "TinyMockCausalLM",
            "revision": "mock_local_cpu",
            "dtype": "float32",
            "is_mrope": True,
            "gpu_name": "cpu",
            "vram_gb": 0.0,
            "torch_version": torch.__version__,
            "load_wall_s": round(time.perf_counter() - t0, 3),
        }
        return lm, tok, device, dtype, meta

    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration
    import transformers

    model_id = PINNED_QWEN_4B["model_id"]
    rev = PINNED_QWEN_4B["revision"]
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    if device.type != "cuda":
        dtype = torch.float32
    elif dtype_str == "fp16":
        dtype = torch.float16
    elif dtype_str == "bf16":
        dtype = torch.bfloat16
    else:
        dtype = torch.bfloat16 if torch.cuda.is_bf16_supported() else torch.float16

    tokenizer = AutoTokenizer.from_pretrained(model_id, revision=rev, trust_remote_code=False)
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0

    try:
        lm = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=rev,
            dtype=dtype,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    except TypeError:
        lm = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=rev,
            torch_dtype=dtype,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )

    if hasattr(lm, "model") and hasattr(lm.model, "visual"):
        lm.model.visual = None
    if hasattr(lm, "visual"):
        lm.visual = None
    gc.collect()

    lm = lm.to(device=device, dtype=dtype)
    lm.eval()
    for p in lm.parameters():
        p.requires_grad_(False)

    with torch.inference_mode():
        probe_text = format_physical_prompt(
            "Task P1: inspect physical record state and answer strictly in format S1:HI ANS:YES or S1:LO ANS:NO."
        )
        probe_ids = tokenizer.encode(probe_text, add_special_tokens=False)
        test_ids = torch.tensor([probe_ids[:64]], device=device, dtype=torch.long)
        test_lg = lm(input_ids=test_ids, use_cache=False).logits
        if not bool(torch.isfinite(test_lg).all().item()):
            if dtype == torch.float16:
                dtype = torch.bfloat16
                lm = lm.to(dtype=dtype)
                test_lg2 = lm(input_ids=test_ids, use_cache=False).logits
                assert bool(torch.isfinite(test_lg2).all().item()), "BF16 fallback produced non-finite logits"
            else:
                raise RuntimeError(f"Non-finite logits under dtype={dtype}")

    gpu_name = torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu"
    vram_gb = (
        round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2)
        if device.type == "cuda"
        else 0.0
    )
    meta = {
        "model_id": model_id,
        "revision": rev,
        "dtype": str(dtype).replace("torch.", ""),
        "requested_dtype": dtype_str,
        "native_bf16_supported": bool(torch.cuda.is_bf16_supported()) if device.type == "cuda" else False,
        "gpu_name": gpu_name,
        "vram_gb": vram_gb,
        "torch_version": torch.__version__,
        "cuda_version": str(torch.version.cuda),
        "transformers_version": transformers.__version__,
        "is_mrope": True,
        "load_wall_s": round(time.perf_counter() - t0, 3),
    }
    return lm, tokenizer, device, dtype, meta


__all__ = [
    "ACTIVE_LAYERS",
    "CARRIER_PHRASE",
    "EARLIEST_PHYSICAL_LAYER_IDX",
    "FactoredMulti",
    "FORMAT_ADAPTER_LAYER_IDX",
    "FORMAT_ADAPTER_RANK",
    "FormatAdapterRank2",
    "MultiLayerFormatAdapter",
    "MAX_CTX_TOKENS",
    "MAX_NEW_TOKENS",
    "NUM_CARRIER_SLOTS",
    "NUM_QUERY_HEADS",
    "NUM_RF_SLOTS",
    "PINNED_QWEN_4B",
    "PROMPT_WRAPPER_SUFFIX",
    "PromptCarrierRead",
    "RMS_0",
    "TinyMockCausalLM",
    "TinyMockTokenizer",
    "build_bridge_2560_stub",
    "build_fixed_carrier_ids",
    "format_physical_prompt",
    "load_stage13_backbone",
    "locate_text_backbone",
    "rms_norm_zero",
]
