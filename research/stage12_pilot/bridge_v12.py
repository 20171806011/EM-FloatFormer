"""EM-FloatFormer Stage 12 Pilot — Causal Decoupling Bridge (Feature F4).

Implements the Stage 12 four-arm causal decoupling interface (``A``, ``O``,
``B0``, ``B+``) on frozen Qwen/Qwen3.5-4B (BF16) and CPU ``TinyMockCausalLM``:

  - Strictly isolated from parser/Oracle/scorer/eval modules (zero imports of
    ``contracts``, ``baselines``, ``data_loader``, ``challenge_set``,
    ``eval_v12``, ``attribution_v12``, or ``run_stage12_pilot``).
  - Self-contained 34-byte ``packet_hex`` unpacking (``QUANT_SCALE = 32.0``).
  - 8 fixed post-prompt, pre-answer RF slots (``CARRIER_PHRASE``, ``0..7``):
      ``full_ids = p_ids + carrier_ids + t_ids``
      ``rf_start = len(p_ids)``, ``prompt_end_idx = rf_start - 1``.
  - Single-shot query generation from pre-injection Layer 14 input ``h_*`` at
    ``prompt_end_idx``, using parameter-free FP32 ``RMS_0(h_*)`` and dual real
    heads ``K=2`` (``P_k in R^{8 x D}``, ``q_k = u_k / ||u_k||_2``,
    ``p_hat_{k,j} = q_{k,j}^2``) with gradient-safe ``< 1e-8`` uniform fallback
    and ``uniform_fallback_count`` tracking. Cached and reused across ``{14,22,30}``
    and all decode steps.
  - Train-only standardization ``z_b(x) = (x - mu_b) / max(sigma_b, 1e-3)`` and
    unified ``z_b(0)`` across real ``W=0``, ``erased``, ``erased_keep_flags``,
    and ``ndr`` (``no_dynamic_read``).
  - Bias-free residual writebacks ``R_{l,E}`` (RF slots ``0..7`` only) and
    ``R_{l,F}`` (RF slots through answer/decode tokens) on ``{14, 22, 30}`` with
    trainable GDN gates disabled and shared frozen Layer 30 ``FormatAdapterRank2``
    applied in parallel on Layer 30 native output ``h_nat``.
  - Exact parameter whitelists (``D=2560``: ``A/O`` = ``40,960`` total /
    ``15,360`` joint; ``B0/B+`` = ``81,920`` total / ``56,320`` joint;
    backbone trainable = ``0``).
"""
from __future__ import annotations

import contextlib
import gc
import inspect
import math
import re
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterator, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

# ---------------------------------------------------------------------------
# Frozen Stage 12 Constants & Prompt Wrapper (Inherited from Stage 11)
# ---------------------------------------------------------------------------

PINNED_QWEN_4B: dict[str, Any] = {
    "model_id": "Qwen/Qwen3.5-4B",
    "revision": "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
    "expected_num_layers": 32,
    "expected_hidden_size": 2560,
    "expected_h_alpha": 32,
    "expected_h_beta": 32,
}

ACTIVE_LAYERS: tuple[int, ...] = (14, 22, 30)
EARLIEST_PHYSICAL_LAYER_IDX: int = 14
FORMAT_ADAPTER_LAYER_IDX: int = 30
FORMAT_ADAPTER_RANK: int = 2

NUM_RF_SLOTS: int = 8
NUM_CARRIER_SLOTS: int = NUM_RF_SLOTS
NUM_QUERY_HEADS: int = 2
CARRIER_PHRASE: str = "slot alpha beta gamma delta epsilon zeta eta"
MAX_CTX_TOKENS: int = 512
MAX_NEW_TOKENS: int = 24

PACKET_BYTES: int = 34
QUANT_SCALE: float = 32.0
ERASED_PACKET_HEX: str = "00" * PACKET_BYTES

NORM_UNDERFLOW_THRESH: float = 1e-8
STD_EPS: float = 1e-3

VALID_ARMS: tuple[str, ...] = ("A", "O", "B0", "B+")
VALID_MODES: tuple[str, ...] = (
    "normal",
    "erased",
    "erased_keep_flags",
    "ndr",
    "fixed_uniform",
    "format_only",
)

PROMPT_WRAPPER_SUFFIX: str = (
    "\nReply ONLY two tokens: S1:value ANS:value "
    "(HI LO A B SAFE OLD; YES NO A B).<|im_end|>\n"
    "<|im_start|>assistant\n<think>\n\n</think>\n"
)


def format_physical_prompt(raw_prompt: str) -> str:
    """Wrap a raw task prompt in the exact Stage 11/12 physical chat template."""
    return f"<|im_start|>user\n{raw_prompt.strip()}{PROMPT_WRAPPER_SUFFIX}"


def rms_norm_zero(h: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
    """Parameter-free RMS_0 normalization in FP32 (inherited verbatim from Stage 11)."""
    hf = h.float()
    return hf * torch.rsqrt(hf.pow(2).mean(dim=-1, keepdim=True) + eps)


RMS_0 = rms_norm_zero


# ---------------------------------------------------------------------------
# Self-Contained 34-Byte Packet Unpacking & Train-Only Standardization
# ---------------------------------------------------------------------------

def _validate_train_stats(train_stats: Mapping[str, Any]) -> dict[str, float]:
    required = ("mu_old", "sigma_old", "mu_safe", "sigma_safe", "s_0", "s_1")
    out: dict[str, float] = {}
    for k in required:
        if k not in train_stats:
            raise KeyError(f"train_stats missing required key {k!r}")
        v = float(train_stats[k])
        if not math.isfinite(v):
            raise ValueError(f"train_stats[{k!r}] is not finite: {v!r}")
        out[k] = v
    if out["sigma_old"] < 0.0 or out["sigma_safe"] < 0.0:
        raise ValueError("train_stats sigma_b must be non-negative")
    if out["s_0"] < 1.0 or out["s_1"] < 1.0:
        raise ValueError(f"train_stats s_0/s_1 must be >= 1.0, got {out['s_0']}, {out['s_1']}")
    return out


def unpack_packet_hex_v12(packet_hex: str) -> dict[str, Any]:
    """Self-contained 34-byte packet unpacker (bytes 0..15 q_old, 16..31 q_safe, 32 f0, 33 f1)."""
    raw = bytes.fromhex(str(packet_hex))
    if len(raw) != PACKET_BYTES:
        raise ValueError(f"Packet must be exactly {PACKET_BYTES} bytes, got {len(raw)}")
    old_i8 = np.frombuffer(raw[0:16], dtype=np.int8)
    safe_i8 = np.frombuffer(raw[16:32], dtype=np.int8)
    old_f64 = old_i8.astype(np.float64) / QUANT_SCALE
    safe_f64 = safe_i8.astype(np.float64) / QUANT_SCALE
    m_old = (old_f64[0::2] ** 2 + old_f64[1::2] ** 2).astype(np.float32)
    m_safe = (safe_f64[0::2] ** 2 + safe_f64[1::2] ** 2).astype(np.float32)
    flags_0 = int(raw[32])
    flags_1 = int(raw[33])
    return {
        "m_old": m_old,
        "m_safe": m_safe,
        "flags_0": flags_0,
        "flags_1": flags_1,
    }


@dataclass
class DecodedPacketBatchV12:
    m_old: torch.Tensor        # (B, 8) FP32
    m_safe: torch.Tensor       # (B, 8) FP32
    flags_scaled: torch.Tensor # (B, 2) FP32
    flags_raw: torch.Tensor    # (B, 2) int64
    packet_hexes: list[str]

    def to(self, device: torch.device | str) -> "DecodedPacketBatchV12":
        dev = torch.device(device)
        return DecodedPacketBatchV12(
            m_old=self.m_old.to(device=dev),
            m_safe=self.m_safe.to(device=dev),
            flags_scaled=self.flags_scaled.to(device=dev),
            flags_raw=self.flags_raw.to(device=dev),
            packet_hexes=self.packet_hexes,
        )


def decode_packet_batch_v12(
    packet_hexes: Sequence[str],
    train_stats: Mapping[str, Any],
    device: torch.device | str = "cpu",
) -> DecodedPacketBatchV12:
    stats = _validate_train_stats(train_stats)
    s0 = stats["s_0"]
    s1 = stats["s_1"]
    bsz = len(packet_hexes)
    m_old_np = np.empty((bsz, NUM_RF_SLOTS), dtype=np.float32)
    m_safe_np = np.empty((bsz, NUM_RF_SLOTS), dtype=np.float32)
    flags_sc_np = np.empty((bsz, 2), dtype=np.float32)
    flags_raw_np = np.empty((bsz, 2), dtype=np.int64)

    for i, phex in enumerate(packet_hexes):
        unp = unpack_packet_hex_v12(phex)
        m_old_np[i] = unp["m_old"]
        m_safe_np[i] = unp["m_safe"]
        f0 = unp["flags_0"]
        f1 = unp["flags_1"]
        flags_raw_np[i, 0] = f0
        flags_raw_np[i, 1] = f1
        flags_sc_np[i, 0] = 0.0 if f0 == 0 else float(f0) / s0
        flags_sc_np[i, 1] = 0.0 if f1 == 0 else float(f1) / s1

    dev = torch.device(device)
    return DecodedPacketBatchV12(
        m_old=torch.from_numpy(m_old_np).to(dev),
        m_safe=torch.from_numpy(m_safe_np).to(dev),
        flags_scaled=torch.from_numpy(flags_sc_np).to(dev),
        flags_raw=torch.from_numpy(flags_raw_np).to(dev),
        packet_hexes=[str(p) for p in packet_hexes],
    )


def standardize_window_energies(
    val: torch.Tensor,
    mu: float,
    sigma: float,
) -> torch.Tensor:
    """Train-only standardization z_b(x) = (x - mu_b) / max(sigma_b, 1e-3)."""
    denom = max(float(sigma), STD_EPS)
    return (val.float() - float(mu)) / denom


# ---------------------------------------------------------------------------
# Carrier & Tokenizer Helpers
# ---------------------------------------------------------------------------

def build_fixed_carrier_ids(tokenizer: Any | None) -> list[int]:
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


class TinyMockTokenizer:
    """Deterministic, non-truncating, reversible CPU mock tokenizer.

    Preserves exact decision-token boundaries for ``S1:<val> ANS:<val>\\n``
    and maps ``CARRIER_PHRASE`` to 8 exact distinct token IDs while keeping
    all Stage 12 wrapped prompts well within ``MAX_CTX_TOKENS = 512``.
    """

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
        " alpha",  # placeholder slot unused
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
        "value",
        " ",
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
        # Deterministic FNV-1a-like hash into [dyn_start, vocab_size - 1]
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


# ---------------------------------------------------------------------------
# Pure-PyTorch CPU Mock Backbone (Zero transformers Import)
# ---------------------------------------------------------------------------

class _TinyMockRotaryEmb(nn.Module):
    def __init__(self, dim: int = 8) -> None:
        super().__init__()
        self.dim = int(dim)

    def forward(self, x: torch.Tensor, position_ids: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        # position_ids: (3, B, T) M-RoPE
        pos = position_ids[0].float().unsqueeze(-1)  # (B, T, 1)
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
    """Lightweight Gated-DeltaNet submodule with exact in_proj_a/b & recurrent state."""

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
        # Group h_alpha/h_beta heads into num_v_heads cleanly
        alpha_t = alpha_full.reshape(bsz, seq_len, self.num_v_heads, -1).mean(dim=-1)
        beta_t = beta_full.reshape(bsz, seq_len, self.num_v_heads, -1).mean(dim=-1)
        z_t = self.in_proj_z(hidden_states).reshape(bsz, seq_len, self.num_v_heads, self.head_dim)

        # Vectorized causal associative gated recurrence (exact cache equivalence, zero Python loop)
        log_alpha = torch.log(alpha_t.clamp(min=1e-12))  # (B, T, H) <= 0
        c_bh = torch.cumsum(log_alpha, dim=1).transpose(1, 2)  # (B, H, T)
        q_bh = q_t.transpose(1, 2)  # (B, H, T, D)
        k_bh = k_t.transpose(1, 2)  # (B, H, T, D)
        v_bh = (beta_t.unsqueeze(-1) * v_t).transpose(1, 2)  # (B, H, T, D)

        if seq_len == 1:
            decay_1 = torch.exp(c_bh.clamp(min=-80.0)).unsqueeze(-1)  # (B, H, 1, 1)
            m = k_bh.transpose(-1, -2) @ v_bh
            if state is not None:
                m = m + state * decay_1
            core_bh = torch.matmul(q_bh, m)
        else:
            tril = torch.tril(torch.ones((seq_len, seq_len), device=hidden_states.device, dtype=torch.bool))
            diff = (c_bh.unsqueeze(-1) - c_bh.unsqueeze(-2)).clamp(min=-80.0, max=0.0)
            decay = torch.where(tril, torch.exp(diff), torch.zeros_like(diff))  # (B, H, T, T)
            attn_mat = torch.matmul(q_bh, k_bh.transpose(-1, -2)) * decay
            core_bh = torch.matmul(attn_mat, v_bh)
            if state is not None:
                decay_0 = torch.exp(c_bh.clamp(min=-80.0)).unsqueeze(-1)
                core_bh = core_bh + torch.matmul(q_bh, state) * decay_0

            c_last = c_bh[:, :, -1:]  # (B, H, 1)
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

        # Exact causal mask for query indices [t_k - t_q .. t_k - 1]
        q_pos = torch.arange(t_k - t_q, t_k, device=hidden_states.device).unsqueeze(1)
        k_pos = torch.arange(0, t_k, device=hidden_states.device).unsqueeze(0)
        causal_allow = k_pos <= q_pos  # (t_q, t_k)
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
    """Pure-PyTorch CPU mock matching Qwen3.5-4B hierarchy & transformers 5.24.0 API."""

    def __init__(
        self,
        vocab_size: int = 2048,
        hidden_size: int = 64,
        num_layers: int = 32,
        h_alpha: int = 32,
        h_beta: int = 32,
        thin_mock: bool = True,
        seed: int = 20261203,
    ) -> None:
        super().__init__()
        torch.manual_seed(int(seed))
        # Repeating pattern ["linear_attention"]*3 + ["full_attention"] places GDN at {14, 22, 30}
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
        next_cache = {} if (use_cache and in_cache is None) else (dict(in_cache) if (use_cache and isinstance(in_cache, dict)) else None)

        tm = self.model.language_model
        h = tm.embed_tokens(input_ids)
        bsz, seq_len = input_ids.shape
        if cache_position is not None:
            t_pos = cache_position.view(1, 1, -1).expand(4, bsz, -1)
        else:
            seen = 0
            if isinstance(in_cache, dict) and 3 in in_cache:
                seen = int(in_cache[3][0].shape[2])
            t_pos = torch.arange(seen, seen + seq_len, device=input_ids.device, dtype=torch.long).view(1, 1, -1).expand(4, bsz, -1)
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


# ---------------------------------------------------------------------------
# Trainable Modules (Inherited FormatAdapterRank2 + Stage 12 Decoupled Bridge)
# ---------------------------------------------------------------------------

class FormatAdapterRank2(nn.Module):
    """Shared frozen rank-2 residual format adapter at Layer 30 native output.

    No bias. Exact parameter count = 2 * hidden_size * 2 = 10,240 (for D=2560).
    """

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


@dataclass
class PhysicalSessionV12:
    packet: DecodedPacketBatchV12
    rf_start: torch.Tensor              # (B,) int64: prompt_len (index of RF slot 0)
    left_pad: torch.Tensor              # (B,) int64: usually zeros
    seq_offset: int = 0
    seq_lengths: torch.Tensor | None = None
    mode: str = "normal"
    oracle_p: torch.Tensor | None = None
    use_format_adapter: bool = True
    example_ids: list[str] | None = None
    audit_records: list[dict[str, Any]] | None = None
    audit_max_records: int | None = None
    audit_seen_keys: set[tuple[str, int, int]] = field(default_factory=set)
    # Single-shot cached outputs (computed once at prefill Layer 14 input)
    cached_p_hat: torch.Tensor | None = None
    cached_z_slots: torch.Tensor | None = None
    cached_f_scaled: torch.Tensor | None = None
    # Optional per-step norm diagnostics
    res_norm_E_vals: list[float] = field(default_factory=list)
    res_norm_F_vals: list[float] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Backbone Inspection & Stage 12 Bridge
# ---------------------------------------------------------------------------

def locate_text_backbone(lm: nn.Module) -> tuple[nn.Module, nn.ModuleList, Any, nn.Module]:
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


class _StopEarlyForward(Exception):
    pass


class Stage12Bridge(nn.Module):
    """Stage 12 Four-Arm Causal Decoupling Bridge (Arms A, O, B0, B+)."""

    def __init__(
        self,
        backbone: nn.Module,
        tokenizer: Any,
        train_stats: Mapping[str, Any],
        arm: str,
        device: torch.device | str = "cpu",
        dtype: torch.dtype = torch.float32,
        use_grad_ckpt: bool = True,
        *,
        model_meta: Mapping[str, Any] | None = None,
        is_mock: bool | None = None,
        seed: int = 20261203,
    ) -> None:
        super().__init__()
        if arm not in VALID_ARMS:
            raise ValueError(f"Unknown arm {arm!r}; expected one of {VALID_ARMS}")
        self.arm = str(arm)
        self.lm = backbone
        self.tokenizer = tokenizer
        self.train_stats = _validate_train_stats(train_stats)
        self.device = torch.device(device)
        self.dtype = dtype
        self.use_grad_ckpt = bool(use_grad_ckpt)
        self.seed = int(seed)
        self.model_meta = dict(model_meta) if model_meta is not None else {}

        if is_mock is None:
            self.is_mock = bool(getattr(backbone, "is_mock", False) or isinstance(backbone, TinyMockCausalLM))
        else:
            self.is_mock = bool(is_mock)

        # Freeze 100% of backbone parameters
        self.lm.eval()
        for p in self.lm.parameters():
            p.requires_grad_(False)

        self.text_model, self.layers, self.text_cfg, self.final_norm = locate_text_backbone(self.lm)
        self.num_layers = int(len(self.layers))
        self.hidden_size = int(getattr(self.text_cfg, "hidden_size"))
        self.layer_types = list(getattr(self.text_cfg, "layer_types", ["linear_attention"] * self.num_layers))
        self.lm_head = self.lm.lm_head if hasattr(self.lm, "lm_head") else self.lm.get_output_embeddings()
        self.carrier_token_ids = build_fixed_carrier_ids(tokenizer)

        assert self.num_layers == PINNED_QWEN_4B["expected_num_layers"], f"Expected 32 layers, got {self.num_layers}"
        for l_idx in ACTIVE_LAYERS:
            assert self.layer_types[l_idx] == "linear_attention", (
                f"Layer {l_idx} has type {self.layer_types[l_idx]!r}, expected 'linear_attention'"
            )
        if not self.is_mock:
            assert self.hidden_size == PINNED_QWEN_4B["expected_hidden_size"], (
                f"Expected hidden_size={PINNED_QWEN_4B['expected_hidden_size']}, got {self.hidden_size}"
            )

        self.active_layers = ACTIVE_LAYERS
        self.earliest_phys_layer_idx = EARLIEST_PHYSICAL_LAYER_IDX
        self.format_layer_idx = FORMAT_ADAPTER_LAYER_IDX
        self._is_mrope = bool(self.model_meta.get("is_mrope", hasattr(self.text_model, "rotary_emb")))
        self._active_session: PhysicalSessionV12 | None = None
        self.uniform_fallback_count: int = 0

        # Trainable / frozen bridge modules in FP32 master precision
        self.format_adapter = FormatAdapterRank2(
            hidden_size=self.hidden_size, rank=FORMAT_ADAPTER_RANK, seed=self.seed
        ).to(device=self.device)

        self.R_E = nn.ParameterDict()
        self.R_F = nn.ParameterDict()
        self.init_bridge_weights(seed=self.seed)

    def init_bridge_weights(self, seed: int | None = None) -> None:
        """Deterministic FP32 initialization for R_E, R_F, and (for B0/B+) P."""
        use_seed = self.seed if seed is None else int(seed)
        gen = torch.Generator(device="cpu")
        gen.manual_seed(use_seed)

        for l_idx in self.active_layers:
            key = f"L{l_idx}"
            re_init = torch.empty((self.hidden_size, 2), dtype=torch.float32)
            re_init.normal_(0.0, 1e-3, generator=gen)
            rf_init = torch.zeros((self.hidden_size, 2), dtype=torch.float32)
            self.R_E[key] = nn.Parameter(re_init.to(device=self.device))
            self.R_F[key] = nn.Parameter(rf_init.to(device=self.device))

        if self.arm in ("B0", "B+"):
            p_init = torch.empty((NUM_QUERY_HEADS, NUM_RF_SLOTS, self.hidden_size), dtype=torch.float32)
            p_init.normal_(0.0, 1.0 / math.sqrt(float(self.hidden_size)), generator=gen)
            self.P: nn.Parameter | None = nn.Parameter(p_init.to(device=self.device))
        else:
            self.P = None

    def reinit_joint_params(self, seed: int | None = None) -> None:
        """Freshly re-initialize only R_E (and P for B0/B+), preserving R_F & format_adapter."""
        use_seed = self.seed if seed is None else int(seed)
        gen = torch.Generator(device="cpu")
        gen.manual_seed(use_seed)
        with torch.no_grad():
            for l_idx in self.active_layers:
                key = f"L{l_idx}"
                re_init = torch.empty((self.hidden_size, 2), dtype=torch.float32)
                re_init.normal_(0.0, 1e-3, generator=gen)
                self.R_E[key].copy_(re_init.to(device=self.device))
            if self.P is not None:
                p_init = torch.empty((NUM_QUERY_HEADS, NUM_RF_SLOTS, self.hidden_size), dtype=torch.float32)
                p_init.normal_(0.0, 1.0 / math.sqrt(float(self.hidden_size)), generator=gen)
                self.P.copy_(p_init.to(device=self.device))

    # ------------------------------------------------------------------
    # Exact Parameter Whitelist Verification
    # ------------------------------------------------------------------

    def verify_whitelist(
        self,
        stage: str = "joint",
        optimizer: torch.optim.Optimizer | None = None,
    ) -> dict[str, Any]:
        """Verify exact param shapes, biases=0, backbone trainable=0, and optimizer membership."""
        valid_stages = ("fmt_warmup", "rf_warmup", "joint", "frozen")
        if stage not in valid_stages:
            raise ValueError(f"Unknown stage {stage!r}; expected {valid_stages}")

        backbone_trainable = [n for n, p in self.lm.named_parameters() if p.requires_grad]
        assert len(backbone_trainable) == 0, f"Backbone trainable params leaked: {backbone_trainable[:5]}"
        backbone_total = sum(int(p.numel()) for p in self.lm.parameters())

        # Check zero biases and exact shapes/dtypes
        d = self.hidden_size
        n_act = len(self.active_layers)
        re_cnt = 0
        rf_cnt = 0
        for l_idx in self.active_layers:
            k = f"L{l_idx}"
            pe = self.R_E[k]
            pf = self.R_F[k]
            assert tuple(pe.shape) == (d, 2) and pe.dtype == torch.float32
            assert tuple(pf.shape) == (d, 2) and pf.dtype == torch.float32
            re_cnt += int(pe.numel())
            rf_cnt += int(pf.numel())

        fmt_cnt = 0
        assert tuple(self.format_adapter.F_down.shape) == (FORMAT_ADAPTER_RANK, d)
        assert tuple(self.format_adapter.F_up.shape) == (d, FORMAT_ADAPTER_RANK)
        for name, p in self.format_adapter.named_parameters():
            assert "bias" not in name, f"Unexpected bias in format_adapter: {name}"
            assert p.dtype == torch.float32
            fmt_cnt += int(p.numel())

        if self.arm in ("B0", "B+"):
            assert self.P is not None
            assert tuple(self.P.shape) == (NUM_QUERY_HEADS, NUM_RF_SLOTS, d) and self.P.dtype == torch.float32
            p_cnt = int(self.P.numel())
        else:
            assert self.P is None, f"Arm {self.arm} must not have P parameter"
            p_cnt = 0

        total_params = re_cnt + rf_cnt + fmt_cnt + p_cnt
        exp_re = n_act * 2 * d
        exp_rf = n_act * 2 * d
        exp_fmt = 2 * FORMAT_ADAPTER_RANK * d
        exp_p = (NUM_QUERY_HEADS * NUM_RF_SLOTS * d) if self.arm in ("B0", "B+") else 0
        exp_total = exp_re + exp_rf + exp_fmt + exp_p
        assert (re_cnt, rf_cnt, fmt_cnt, p_cnt, total_params) == (exp_re, exp_rf, exp_fmt, exp_p, exp_total)

        if d == 2560:
            if self.arm in ("A", "O"):
                assert total_params == 40960, f"Expected 40,960 total for {self.arm}, got {total_params}"
            else:
                assert total_params == 81920, f"Expected 81,920 total for {self.arm}, got {total_params}"

        # Stage-specific requires_grad checks
        expected_trainable_params: list[nn.Parameter] = []
        if stage == "fmt_warmup":
            for p in self.format_adapter.parameters():
                assert p.requires_grad, "fmt_warmup requires format_adapter trainable"
                expected_trainable_params.append(p)
            for p in list(self.R_E.parameters()) + list(self.R_F.parameters()) + ([self.P] if self.P is not None else []):
                assert not p.requires_grad, "fmt_warmup requires R_E/R_F/P frozen"
        elif stage == "rf_warmup":
            for p in self.R_F.parameters():
                assert p.requires_grad, "rf_warmup requires R_F trainable"
                expected_trainable_params.append(p)
            for p in list(self.format_adapter.parameters()) + list(self.R_E.parameters()) + ([self.P] if self.P is not None else []):
                assert not p.requires_grad, "rf_warmup requires format_adapter/R_E/P frozen"
        elif stage == "joint":
            for p in self.R_E.parameters():
                assert p.requires_grad, "joint requires R_E trainable"
                expected_trainable_params.append(p)
            if self.arm in ("B0", "B+"):
                assert self.P is not None and self.P.requires_grad, f"joint requires P trainable for {self.arm}"
                expected_trainable_params.append(self.P)
            for p in list(self.format_adapter.parameters()) + list(self.R_F.parameters()):
                assert not p.requires_grad, "joint requires format_adapter & R_F strictly frozen"
        elif stage == "frozen":
            for p in list(self.format_adapter.parameters()) + list(self.R_E.parameters()) + list(self.R_F.parameters()) + ([self.P] if self.P is not None else []):
                assert not p.requires_grad, "frozen stage requires all bridge params frozen"

        trainable_params = sum(int(p.numel()) for p in expected_trainable_params)
        if d == 2560 and stage == "joint":
            exp_joint = 15360 if self.arm in ("A", "O") else 56320
            assert trainable_params == exp_joint, f"Expected {exp_joint} joint trainable for {self.arm}, got {trainable_params}"

        if optimizer is not None:
            opt_ids = {id(p) for g in optimizer.param_groups for p in g["params"]}
            exp_ids = {id(p) for p in expected_trainable_params}
            assert opt_ids == exp_ids, (
                f"Optimizer parameter leak/mismatch for stage={stage}, arm={self.arm}: "
                f"extra={len(opt_ids - exp_ids)}, missing={len(exp_ids - opt_ids)}"
            )

        return {
            "arm": self.arm,
            "stage": stage,
            "hidden_size": d,
            "active_layers": list(self.active_layers),
            "backbone_total_params": backbone_total,
            "backbone_trainable_params": 0,
            "R_E_params": re_cnt,
            "R_F_params": rf_cnt,
            "format_adapter_params": fmt_cnt,
            "P_params": p_cnt,
            "total_bridge_params": total_params,
            "trainable_bridge_params": trainable_params,
            "verified": True,
        }

    # ------------------------------------------------------------------
    # Single-Shot Dual-Head Query & Energy Readout
    # ------------------------------------------------------------------

    def _coerce_packet_batch(
        self, packet_input: DecodedPacketBatchV12 | bytes | bytearray | str | Sequence[str]
    ) -> DecodedPacketBatchV12:
        if isinstance(packet_input, DecodedPacketBatchV12):
            return packet_input
        if isinstance(packet_input, (bytes, bytearray, memoryview)):
            return decode_packet_batch_v12([bytes(packet_input).hex()], self.train_stats, device=self.device)
        if isinstance(packet_input, str):
            return decode_packet_batch_v12([packet_input], self.train_stats, device=self.device)
        return decode_packet_batch_v12(packet_input, self.train_stats, device=self.device)

    def compute_queries_and_energies(
        self,
        prompt_end_h: torch.Tensor,
        packet_input: DecodedPacketBatchV12 | bytes | bytearray | str | Sequence[str],
        oracle_p: torch.Tensor | Sequence[Sequence[float]] | None = None,
        mode: str = "normal",
        *,
        update_fallback_counter: bool = True,
    ) -> tuple[torch.Tensor | None, torch.Tensor, torch.Tensor]:
        """Compute single-shot dual-head p_hat (B,2,8), z_slots (B,8,2), and f_scaled (B,2)."""
        if mode not in VALID_MODES:
            raise ValueError(f"Unknown mode {mode!r}; expected {VALID_MODES}")
        if self.arm in ("B0", "B+") and oracle_p is not None:
            raise ValueError(f"Arm {self.arm} strictly forbids oracle_p during inference")

        if prompt_end_h.dim() == 1:
            h_in = prompt_end_h.unsqueeze(0)
        elif prompt_end_h.dim() == 2:
            h_in = prompt_end_h
        else:
            raise ValueError(f"Expected prompt_end_h shape (B, D) or (D,), got {tuple(prompt_end_h.shape)}")

        bsz, dim = h_in.shape
        assert dim == self.hidden_size, f"Expected hidden_size={self.hidden_size}, got {dim}"
        pkt = self._coerce_packet_batch(packet_input).to(self.device)
        assert pkt.m_old.shape[0] == bsz, f"Packet batch size {pkt.m_old.shape[0]} != {bsz}"

        mu_old = self.train_stats["mu_old"]
        sigma_old = self.train_stats["sigma_old"]
        mu_safe = self.train_stats["mu_safe"]
        sigma_safe = self.train_stats["sigma_safe"]

        if mode == "format_only":
            z_slots = torch.zeros((bsz, NUM_RF_SLOTS, 2), device=self.device, dtype=torch.float32)
            f_scaled = torch.zeros((bsz, 2), device=self.device, dtype=torch.float32)
            return None, z_slots, f_scaled

        f_scaled = (
            torch.zeros_like(pkt.flags_scaled)
            if mode == "erased"
            else pkt.flags_scaled
        )

        is_zero_energy = mode in ("erased", "erased_keep_flags", "ndr")

        # 1. Compute query distributions p_hat (B, 2, 8) if applicable
        p_hat: torch.Tensor | None = None
        if self.arm == "A":
            p_hat = None
        elif mode == "fixed_uniform":
            p_hat = torch.full(
                (bsz, NUM_QUERY_HEADS, NUM_RF_SLOTS),
                1.0 / float(NUM_RF_SLOTS),
                device=self.device,
                dtype=torch.float32,
            )
        elif is_zero_energy:
            # Zero-energy modes (erased, erased_keep_flags, ndr): do not query P, oracle_p, or fallback counter
            p_hat = None
        elif self.arm == "O":
            if oracle_p is not None:
                op = torch.as_tensor(oracle_p, device=self.device, dtype=torch.float32)
                if op.dim() == 2:
                    op = op.unsqueeze(0).expand(bsz, -1, -1)
                assert op.shape == (bsz, NUM_QUERY_HEADS, NUM_RF_SLOTS), f"oracle_p shape {tuple(op.shape)}"
                p_hat = op
            elif not is_zero_energy:
                raise ValueError("Arm O requires oracle_p in normal mode")
        else:
            # Arms B0 / B+: single-shot pre-Layer-14 RMS_0(h_*) -> dual real heads K=2
            assert self.P is not None
            h_norm = rms_norm_zero(h_in)  # (B, D) FP32
            u = torch.einsum("bd,khd->bkh", h_norm, self.P)  # (B, 2, 8) FP32
            sq = u.pow(2).sum(dim=-1, keepdim=True)
            underflow = sq < (NORM_UNDERFLOW_THRESH * NORM_UNDERFLOW_THRESH)
            # Gradient-safe denominator: replace underflowing norm^2 with 1.0 BEFORE sqrt
            safe_sq = torch.where(underflow, torch.ones_like(sq), sq)
            safe_norm = torch.sqrt(safe_sq)
            q = u / safe_norm
            p_raw = q * q
            p_unif = torch.full_like(p_raw, 1.0 / float(NUM_RF_SLOTS))
            p_hat = torch.where(underflow, p_unif, p_raw)
            if update_fallback_counter and bool(underflow.any().item()):
                self.uniform_fallback_count += int(underflow.sum().item())

        # 2. Compute z_slots (B, 8, 2) with unified z_b(0) for zeroed/erased/ndr
        if self.arm == "A":
            m_old_eff = torch.zeros_like(pkt.m_old) if is_zero_energy else pkt.m_old
            m_safe_eff = torch.zeros_like(pkt.m_safe) if is_zero_energy else pkt.m_safe
            z_old = standardize_window_energies(m_old_eff, mu_old, sigma_old)    # (B, 8)
            z_safe = standardize_window_energies(m_safe_eff, mu_safe, sigma_safe) # (B, 8)
            z_slots = torch.stack([z_old, z_safe], dim=-1)  # (B, 8, 2)
        else:
            if is_zero_energy:
                e_old = torch.zeros((bsz, NUM_QUERY_HEADS), device=self.device, dtype=torch.float32)
                e_safe = torch.zeros((bsz, NUM_QUERY_HEADS), device=self.device, dtype=torch.float32)
            else:
                assert p_hat is not None
                e_old = (pkt.m_old.unsqueeze(1) * p_hat).sum(dim=-1)   # (B, 2)
                e_safe = (pkt.m_safe.unsqueeze(1) * p_hat).sum(dim=-1) # (B, 2)
            z_old_k = standardize_window_energies(e_old, mu_old, sigma_old)    # (B, 2)
            z_safe_k = standardize_window_energies(e_safe, mu_safe, sigma_safe) # (B, 2)
            z_heads = torch.stack([z_old_k, z_safe_k], dim=-1)  # (B, 2, 2)
            # Slots 0..3 receive head 1 (idx 0); slots 4..7 receive head 2 (idx 1)
            z_slots = torch.cat(
                [
                    z_heads[:, 0:1, :].expand(bsz, 4, 2),
                    z_heads[:, 1:2, :].expand(bsz, 4, 2),
                ],
                dim=1,
            )  # (B, 8, 2)

        return p_hat, z_slots, f_scaled

    # ------------------------------------------------------------------
    # Pure-Text Zero-Hook Hard Bypass (Gate 0 Structural Guarantee)
    # ------------------------------------------------------------------

    def _assert_zero_hooks_attached(self) -> None:
        for mod_name, mod in self.lm.named_modules():
            if (
                len(getattr(mod, "_forward_hooks", {})) > 0
                or len(getattr(mod, "_forward_pre_hooks", {})) > 0
                or len(getattr(mod, "_backward_hooks", {})) > 0
                or len(getattr(mod, "_full_backward_hooks", {})) > 0
            ):
                raise RuntimeError(f"Non-zero hook found on {mod_name or type(mod).__name__} during forward_pure_text")

    def forward_pure_text(self, **kwargs: Any) -> Any:
        """Direct native forward with ZERO active session and ZERO hooks on any module."""
        if self._active_session is not None:
            raise RuntimeError("forward_pure_text is forbidden inside an active physical_session")
        self._assert_zero_hooks_attached()
        sig = inspect.signature(self.lm.forward).parameters
        call_kw = dict(kwargs)
        if "cache" in sig and "past_key_values" in call_kw and "cache" not in call_kw:
            call_kw["cache"] = call_kw.pop("past_key_values")
        if "cache_position" in call_kw and "cache_position" not in sig:
            call_kw.pop("cache_position")
        return self.lm(**call_kw)

    # ------------------------------------------------------------------
    # Physical Session Hook Manager (Strict Cleanup on Any Exit)
    # ------------------------------------------------------------------

    @torch.no_grad()
    def _capture_audit_record(
        self,
        *,
        layer_idx: int,
        session: PhysicalSessionV12,
        p_hat: torch.Tensor | None,
        z_slots: torch.Tensor,
        f_scaled: torch.Tensor,
    ) -> None:
        if session.audit_records is None:
            return
        max_n = session.audit_max_records
        if max_n is not None and len(session.audit_records) >= max_n:
            return
        bsz = z_slots.shape[0]
        for b in range(bsz):
            ex_id = session.example_ids[b] if session.example_ids is not None else f"row_{b}"
            pos_val = int(session.rf_start[b].item()) - 1
            key = (ex_id, int(layer_idx), pos_val)
            if key in session.audit_seen_keys:
                continue
            session.audit_seen_keys.add(key)

            m_old_b = session.packet.m_old[b]
            m_safe_b = session.packet.m_safe[b]
            is_zero_energy = session.mode in ("erased", "erased_keep_flags", "ndr")
            if self.arm == "A":
                if is_zero_energy:
                    e_old_list = [0.0] * NUM_RF_SLOTS
                    e_safe_list = [0.0] * NUM_RF_SLOTS
                else:
                    e_old_list = [float(x) for x in m_old_b.detach().cpu().tolist()]
                    e_safe_list = [float(x) for x in m_safe_b.detach().cpu().tolist()]
                p_list = None
            else:
                if (not is_zero_energy) and (p_hat is not None):
                    ph_b = p_hat[b].detach()
                    e_old_b = (m_old_b.unsqueeze(0) * ph_b).sum(dim=-1)
                    e_safe_b = (m_safe_b.unsqueeze(0) * ph_b).sum(dim=-1)
                    p_list = [[float(v) for v in row] for row in ph_b.cpu().tolist()]
                else:
                    e_old_b = torch.zeros(NUM_QUERY_HEADS, device=m_old_b.device)
                    e_safe_b = torch.zeros(NUM_QUERY_HEADS, device=m_safe_b.device)
                    p_list = None
                e_old_list = [float(x) for x in e_old_b.detach().cpu().tolist()]
                e_safe_list = [float(x) for x in e_safe_b.detach().cpu().tolist()]

            session.audit_records.append(
                {
                    "example_id": ex_id,
                    "arm": self.arm,
                    "mode": session.mode,
                    "layer_idx": int(layer_idx),
                    "pos": pos_val,
                    "packet_hex": session.packet.packet_hexes[b],
                    "p_hat": p_list,
                    "m_old": [float(x) for x in m_old_b.detach().cpu().tolist()],
                    "m_safe": [float(x) for x in m_safe_b.detach().cpu().tolist()],
                    "E_old": e_old_list,
                    "E_safe": e_safe_list,
                    "z_old": [float(x) for x in z_slots[b, :, 0].detach().cpu().tolist()],
                    "z_safe": [float(x) for x in z_slots[b, :, 1].detach().cpu().tolist()],
                    "f0": float(f_scaled[b, 0].item()),
                    "f1": float(f_scaled[b, 1].item()),
                }
            )
            if max_n is not None and len(session.audit_records) >= max_n:
                return

    @contextlib.contextmanager
    def physical_session(self, session: PhysicalSessionV12) -> Iterator[PhysicalSessionV12]:
        if self._active_session is not None:
            raise RuntimeError("Nested physical_session is forbidden")
        if self.arm in ("B0", "B+") and session.oracle_p is not None:
            raise ValueError(f"Arm {self.arm} strictly forbids oracle_p in physical_session")

        self._active_session = session
        handles: list[Any] = []

        try:
            # 1. Layer 14 pre-hook: single-shot query generation at prompt_end_idx = rf_start - 1
            if session.mode != "format_only":
                earliest_layer = self.layers[self.earliest_phys_layer_idx]

                def _l14_pre(_mod: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> None:
                    if session.cached_z_slots is not None:
                        return
                    h_in = args[0] if len(args) > 0 else kwargs["hidden_states"]
                    bsz, seq_len, _ = h_in.shape
                    # prompt_end_idx in local_pos is rf_start - 1; physical index is (rf_start - 1) - seq_offset + left_pad
                    t_idx = (session.rf_start - 1) - int(session.seq_offset) + session.left_pad
                    assert bool(((t_idx >= 0) & (t_idx < seq_len)).all().item()), (
                        f"prompt_end_idx out of bounds in prefill: t_idx={t_idx.tolist()}, seq_len={seq_len}"
                    )
                    b_arange = torch.arange(bsz, device=h_in.device, dtype=torch.long)
                    h_star = h_in[b_arange, t_idx]  # (B, D)
                    p_hat, z_slots, f_scaled = self.compute_queries_and_energies(
                        h_star,
                        session.packet,
                        oracle_p=session.oracle_p,
                        mode=session.mode,
                        update_fallback_counter=True,
                    )
                    session.cached_p_hat = p_hat
                    session.cached_z_slots = z_slots
                    session.cached_f_scaled = f_scaled

                handles.append(earliest_layer.register_forward_pre_hook(_l14_pre, with_kwargs=True))

            # 2. Active layer post-hooks on {14, 22, 30}: residual R_{l,E} (RF slots) + R_{l,F} (RF..end)
            #    and Layer 30 FormatAdapterRank2 in parallel on native output h_nat (no GDN gate hooks!).
            for l_idx in self.active_layers:
                layer = self.layers[l_idx]
                also_fmt = (l_idx == self.format_layer_idx)

                def _make_post(li: int, run_fmt: bool):
                    def _post(_mod: nn.Module, _args: tuple[Any, ...], out: Any) -> Any:
                        is_tup = isinstance(out, tuple)
                        h_nat = out[0] if is_tup else out
                        bsz, seq_len, _ = h_nat.shape
                        device = h_nat.device

                        delta_total: torch.Tensor | None = None
                        if run_fmt and session.use_format_adapter:
                            delta_total = self.format_adapter(h_nat)

                        if session.mode != "format_only":
                            assert session.cached_z_slots is not None and session.cached_f_scaled is not None
                            z_slots = session.cached_z_slots
                            f_scaled = session.cached_f_scaled

                            if session.audit_records is not None:
                                self._capture_audit_record(
                                    layer_idx=li,
                                    session=session,
                                    p_hat=session.cached_p_hat,
                                    z_slots=z_slots,
                                    f_scaled=f_scaled,
                                )

                            t_arange = torch.arange(seq_len, device=device, dtype=torch.long).unsqueeze(0)
                            local_pos = (int(session.seq_offset) + t_arange) - session.left_pad.unsqueeze(1)
                            valid_tok = local_pos >= 0
                            if session.seq_lengths is not None:
                                valid_tok = valid_tok & (local_pos < session.seq_lengths.unsqueeze(1))

                            rf_start = session.rf_start.unsqueeze(1)
                            slot_idx = local_pos - rf_start
                            is_rf_slot = valid_tok & (slot_idx >= 0) & (slot_idx < NUM_RF_SLOTS)
                            is_rf_or_after = valid_tok & (local_pos >= rf_start)

                            key = f"L{li}"
                            # R_{l,E} ONLY on RF slots 0..7
                            slot_clamped = slot_idx.clamp(0, NUM_RF_SLOTS - 1)
                            z_tok = torch.gather(
                                z_slots,
                                dim=1,
                                index=slot_clamped.unsqueeze(-1).expand(-1, -1, 2),
                            )
                            z_tok = z_tok * is_rf_slot.unsqueeze(-1).float()
                            delta_E = F.linear(z_tok, self.R_E[key]) * is_rf_slot.unsqueeze(-1).float()

                            # R_{l,F} from RF slots through answer/decode tokens
                            f_tok = f_scaled.unsqueeze(1).expand(bsz, seq_len, 2) * is_rf_or_after.unsqueeze(-1).float()
                            delta_F = F.linear(f_tok, self.R_F[key]) * is_rf_or_after.unsqueeze(-1).float()

                            with torch.no_grad():
                                if bool(is_rf_slot.any().item()):
                                    session.res_norm_E_vals.append(
                                        float(delta_E[is_rf_slot].norm(dim=-1).mean().item())
                                    )
                                if bool(is_rf_or_after.any().item()):
                                    session.res_norm_F_vals.append(
                                        float(delta_F[is_rf_or_after].norm(dim=-1).mean().item())
                                    )

                            delta_phys = delta_E + delta_F
                            delta_total = delta_phys if delta_total is None else (delta_total + delta_phys)

                        if delta_total is None:
                            return out
                        h_new = h_nat + delta_total.to(device=h_nat.device, dtype=h_nat.dtype)
                        return (h_new,) + out[1:] if is_tup else h_new

                    return _post

                handles.append(layer.register_forward_hook(_make_post(l_idx, also_fmt)))

            yield session
        finally:
            for h in handles:
                h.remove()
            self._active_session = None

    # ------------------------------------------------------------------
    # Pre-Layer-14 Cached Tail & Gradient Checkpointing (Excl {14,22,30})
    # ------------------------------------------------------------------

    def _prepare_tail_masks_and_rope(
        self, attn_2d: torch.Tensor, sample_h: torch.Tensor
    ) -> tuple[dict[str, Any], Any, torch.Tensor]:
        bsz, seq_len = attn_2d.shape
        device = sample_h.device
        pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).view(1, 1, -1).expand(4, bsz, -1)
        text_pos = pos_ids[0]
        rope_pos = pos_ids[1:]

        if not self.is_mock and self._is_mrope:
            from transformers.masking_utils import create_causal_mask
            from transformers.models.qwen3_5.modeling_qwen3_5 import create_recurrent_attention_mask

            ck = "cache" if "cache" in inspect.signature(create_causal_mask).parameters else "past_key_values"
            mk = {
                "config": self.text_cfg,
                "inputs_embeds": sample_h,
                "attention_mask": attn_2d,
                ck: None,
                "position_ids": text_pos,
            }

            def _call_mask(fn: Any) -> Any:
                sig = inspect.signature(fn).parameters
                if any(p.kind == inspect.Parameter.VAR_KEYWORD for p in sig.values()):
                    return fn(**mk)
                return fn(**{k: v for k, v in mk.items() if k in sig})

            masks = {
                "full_attention": _call_mask(create_causal_mask),
                "linear_attention": _call_mask(create_recurrent_attention_mask),
            }
            pos_emb = self.text_model.rotary_emb(sample_h, rope_pos)
            return masks, pos_emb, text_pos

        pos_emb = self.text_model.rotary_emb(sample_h, rope_pos) if hasattr(self.text_model, "rotary_emb") else None
        return {"full_attention": attn_2d, "linear_attention": attn_2d}, pos_emb, text_pos

    @torch.no_grad()
    def extract_pre_earliest_hidden(self, input_ids: torch.Tensor, attention_mask: torch.Tensor) -> torch.Tensor:
        """Run frozen layers 0..13 ONCE to capture intervention-independent h_pre."""
        assert self._active_session is None
        captured: dict[str, torch.Tensor] = {}

        def _cap(_m: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> None:
            h = args[0] if len(args) > 0 else kwargs["hidden_states"]
            captured["h"] = h.detach()
            raise _StopEarlyForward()

        handle = self.layers[self.earliest_phys_layer_idx].register_forward_pre_hook(_cap, with_kwargs=True)
        try:
            try:
                self.lm(input_ids=input_ids, attention_mask=attention_mask, use_cache=False)
            except _StopEarlyForward:
                pass
        finally:
            handle.remove()
        assert "h" in captured, "Failed to capture pre-Layer-14 hidden state"
        return captured["h"]

    def forward_tail_from_earliest(
        self,
        h_pre: torch.Tensor,
        attention_mask: torch.Tensor,
        session: PhysicalSessionV12,
        *,
        use_grad_ckpt: bool | None = None,
        grad_ckpt_stride: int = 1,
    ) -> torch.Tensor:
        """Run layers[14..31] + final_norm inside physical_session, excluding {14,22,30} from grad_ckpt."""
        do_use_ckpt = self.use_grad_ckpt if use_grad_ckpt is None else bool(use_grad_ckpt)
        masks, pos_emb, text_pos = self._prepare_tail_masks_and_rope(attention_mask, h_pre)
        layer_sig = inspect.signature(self.layers[self.earliest_phys_layer_idx].forward).parameters
        lk = "cache" if "cache" in layer_sig else "past_key_values"
        has_pos_emb = "position_embeddings" in layer_sig
        has_pos_ids = "position_ids" in layer_sig
        has_use_cache = "use_cache" in layer_sig

        def _run_layer(abs_i: int, x_in: torch.Tensor) -> torch.Tensor:
            layer = self.layers[abs_i]
            lkw: dict[str, Any] = {
                "attention_mask": masks[self.layer_types[abs_i]],
                lk: None,
            }
            if has_pos_emb and pos_emb is not None:
                lkw["position_embeddings"] = pos_emb
            if has_pos_ids:
                lkw["position_ids"] = text_pos
            if has_use_cache:
                lkw["use_cache"] = False
            out = layer(x_in, **lkw)
            return out[0] if isinstance(out, tuple) else out

        hooked_layers = set(self.active_layers)
        if session.use_format_adapter:
            hooked_layers.add(self.format_layer_idx)

        with self.physical_session(session):
            h = _run_layer(self.earliest_phys_layer_idx, h_pre)
            for abs_i in range(self.earliest_phys_layer_idx + 1, self.num_layers):
                do_ckpt = (
                    do_use_ckpt
                    and grad_ckpt_stride > 0
                    and (abs_i not in hooked_layers)
                    and ((abs_i - self.earliest_phys_layer_idx) % grad_ckpt_stride == 0)
                    and torch.is_grad_enabled()
                    and h.requires_grad
                )
                if do_ckpt:
                    from torch.utils.checkpoint import checkpoint as grad_ckpt
                    h = grad_ckpt(lambda x_in, ai=abs_i: _run_layer(ai, x_in), h, use_reentrant=False)
                else:
                    h = _run_layer(abs_i, h)
        return self.final_norm(h)

    # ------------------------------------------------------------------
    # Free-Running Greedy Generation (Zero Left-Padding, Length-Bucketed)
    # ------------------------------------------------------------------

    @torch.inference_mode()
    def greedy_generate_batch(
        self,
        prompts: Sequence[str],
        packets_hex: Sequence[str],
        *,
        mode: str = "normal",
        oracle_p: Sequence[Any] | torch.Tensor | None = None,
        use_format_adapter: bool = True,
        max_new_tokens: int = MAX_NEW_TOKENS,
        use_cache: bool = True,
        max_bucket_bs: int = 32,
        example_ids: Sequence[str] | None = None,
        audit_records: list[dict[str, Any]] | None = None,
        audit_max_records: int | None = None,
        return_first_step_logits: bool = False,
    ) -> list[dict[str, Any]] | tuple[list[dict[str, Any]], list[torch.Tensor]]:
        """Length-bucketed zero-left-padding greedy generation with single-shot query caching."""
        n = len(prompts)
        assert len(packets_hex) == n, "prompts and packets_hex length mismatch"
        if self.arm in ("B0", "B+") and oracle_p is not None:
            raise ValueError(f"Arm {self.arm} strictly forbids oracle_p in greedy_generate_batch")

        results: list[dict[str, Any]] = [{} for _ in range(n)]
        first_logits: list[torch.Tensor] | None = [torch.empty(0) for _ in range(n)] if return_first_step_logits else None

        eos_ids: set[int] = set()
        newline_ids: set[int] = set()
        if self.tokenizer is not None:
            eid = getattr(self.tokenizer, "eos_token_id", None)
            if isinstance(eid, (list, tuple)):
                eos_ids.update(int(x) for x in eid)
            elif eid is not None:
                eos_ids.add(int(eid))
            nl = self.tokenizer.encode("\n", add_special_tokens=False)
            if len(nl) == 1:
                newline_ids.add(int(nl[0]))

        encoded_prompts: list[list[int]] = []
        rf_starts: list[int] = []
        carrier = list(self.carrier_token_ids)
        assert len(carrier) == NUM_RF_SLOTS

        for p in prompts:
            p_str = str(p)
            wrapped = p_str if p_str.startswith("<|im_start|>user\n") else format_physical_prompt(p_str)
            p_ids = (
                list(self.tokenizer.encode(wrapped, add_special_tokens=False))
                if self.tokenizer is not None
                else [20 + (ord(c) % 60) for c in wrapped]
            )
            full_p = p_ids + carrier
            assert len(full_p) + int(max_new_tokens) <= MAX_CTX_TOKENS, (
                f"Context budget exceeded: {len(full_p)} + {max_new_tokens} > {MAX_CTX_TOKENS}"
            )
            encoded_prompts.append(full_p)
            rf_starts.append(len(p_ids))

        buckets: dict[tuple[int, int], list[int]] = {}
        for idx, (seq, rfs) in enumerate(zip(encoded_prompts, rf_starts)):
            buckets.setdefault((len(seq), rfs), []).append(idx)

        lm_sig = inspect.signature(self.lm.forward).parameters
        lm_has_cpos = "cache_position" in lm_sig
        lm_cache_key = "cache" if "cache" in lm_sig else "past_key_values"

        for seq_len, rfs in sorted(buckets.keys()):
            indices = buckets[(seq_len, rfs)]
            for c0 in range(0, len(indices), max_bucket_bs):
                sub_idx = indices[c0 : c0 + max_bucket_bs]
                bsz = len(sub_idx)
                input_ids = torch.tensor([encoded_prompts[i] for i in sub_idx], device=self.device, dtype=torch.long)
                attn_mask = torch.ones((bsz, seq_len), device=self.device, dtype=torch.long)
                pkt_batch = decode_packet_batch_v12([packets_hex[i] for i in sub_idx], self.train_stats, device=self.device)
                sub_ex_ids = [str(example_ids[i]) for i in sub_idx] if example_ids is not None else None

                sub_oracle = None
                if oracle_p is not None:
                    if isinstance(oracle_p, torch.Tensor):
                        sub_oracle = oracle_p[sub_idx].to(device=self.device, dtype=torch.float32)
                    else:
                        sub_oracle = torch.as_tensor(
                            np.asarray([oracle_p[i] for i in sub_idx], dtype=np.float32),
                            device=self.device,
                            dtype=torch.float32,
                        )

                fb_before = self.uniform_fallback_count
                session = PhysicalSessionV12(
                    packet=pkt_batch,
                    rf_start=torch.tensor([rf_starts[i] for i in sub_idx], device=self.device, dtype=torch.long),
                    left_pad=torch.zeros((bsz,), device=self.device, dtype=torch.long),
                    seq_offset=0,
                    seq_lengths=None,
                    mode=mode,
                    oracle_p=sub_oracle,
                    use_format_adapter=use_format_adapter,
                    example_ids=sub_ex_ids,
                    audit_records=audit_records,
                    audit_max_records=audit_max_records,
                )

                gen_tokens: list[list[int]] = [[] for _ in range(bsz)]
                finished = [False] * bsz
                past = None
                cur_ids = input_ids
                cur_attn = attn_mask

                with self.physical_session(session):
                    for step_k in range(int(max_new_tokens)):
                        if use_cache:
                            session.seq_offset = 0 if step_k == 0 else (seq_len + step_k - 1)
                            cpos = (
                                torch.arange(0, seq_len, device=self.device, dtype=torch.long)
                                if step_k == 0
                                else torch.tensor([seq_len + step_k - 1], device=self.device, dtype=torch.long)
                            )
                            lkw: dict[str, Any] = {
                                "input_ids": cur_ids,
                                "attention_mask": cur_attn,
                                lm_cache_key: past,
                                "use_cache": True,
                            }
                            if lm_has_cpos:
                                lkw["cache_position"] = cpos
                            out = self.lm(**lkw)
                            past = getattr(out, "past_key_values", None)
                            if past is None:
                                past = getattr(out, "cache", None)
                        else:
                            session.seq_offset = 0
                            out = self.lm(input_ids=cur_ids, attention_mask=cur_attn, use_cache=False)

                        step_logits = out.logits[:, -1, :]
                        if step_k == 0 and first_logits is not None:
                            sl_cpu = step_logits.detach().cpu()
                            for bi, orig_i in enumerate(sub_idx):
                                first_logits[orig_i] = sl_cpu[bi]

                        next_tok = torch.argmax(step_logits, dim=-1)
                        next_list = next_tok.detach().cpu().tolist()
                        for bi, tid in enumerate(next_list):
                            if not finished[bi]:
                                gen_tokens[bi].append(int(tid))
                                if tid in eos_ids or tid in newline_ids:
                                    finished[bi] = True
                                elif self.tokenizer is not None and "\n" in self.tokenizer.decode([tid]):
                                    finished[bi] = True
                        if all(finished):
                            break
                        if use_cache:
                            cur_ids = next_tok.unsqueeze(1)
                            cur_attn = torch.cat(
                                [cur_attn, torch.ones((bsz, 1), device=self.device, dtype=torch.long)],
                                dim=1,
                            )
                        else:
                            cur_ids = torch.cat([cur_ids, next_tok.unsqueeze(1)], dim=1)
                            cur_attn = torch.ones_like(cur_ids)

                fb_delta = self.uniform_fallback_count - fb_before
                p_hat_cpu = session.cached_p_hat.detach().cpu().tolist() if session.cached_p_hat is not None else None
                for bi, orig_idx in enumerate(sub_idx):
                    toks = gen_tokens[bi]
                    text = (
                        self.tokenizer.decode(toks, skip_special_tokens=True)
                        if self.tokenizer is not None
                        else " ".join(str(t) for t in toks)
                    )
                    first_line = text.splitlines()[0].strip() if text.splitlines() else text.strip()
                    results[orig_idx] = {
                        "raw_output": first_line,
                        "raw_text": first_line,
                        "full_decoded": text,
                        "token_ids": toks,
                        "prompt_len": int(rf_starts[orig_idx]),
                        "full_prompt_len": int(seq_len),
                        "p_hat": p_hat_cpu[bi] if p_hat_cpu is not None else None,
                        "fallback_count": int(fb_delta),
                    }

        if return_first_step_logits:
            assert first_logits is not None
            return results, first_logits
        return results

    # ------------------------------------------------------------------
    # Clean Checkpoint Export & Reload
    # ------------------------------------------------------------------

    def export_checkpoint(self, path: str | Path, extra_meta: Mapping[str, Any] | None = None) -> Path:
        out_path = Path(path)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        payload: dict[str, Any] = {
            "schema_version": "stage12.bridge.ckpt.v1",
            "arm": self.arm,
            "hidden_size": int(self.hidden_size),
            "active_layers": [int(x) for x in self.active_layers],
            "train_stats": {k: float(v) for k, v in self.train_stats.items()},
            "whitelist": self.verify_whitelist(stage="frozen" if not any(p.requires_grad for p in self.R_E.parameters()) else "joint"),
            "model_meta": {k: (v if isinstance(v, (str, int, float, bool)) else str(v)) for k, v in self.model_meta.items()},
            "uniform_fallback_count": int(self.uniform_fallback_count),
            "R_E": {k: v.detach().cpu() for k, v in self.R_E.state_dict().items()},
            "R_F": {k: v.detach().cpu() for k, v in self.R_F.state_dict().items()},
            "format_adapter": {k: v.detach().cpu() for k, v in self.format_adapter.state_dict().items()},
            "P": self.P.detach().cpu() if self.P is not None else None,
            "extra_meta": dict(extra_meta) if extra_meta is not None else {},
        }
        torch.save(payload, out_path)
        return out_path

    def load_checkpoint(self, path: str | Path) -> dict[str, Any]:
        ckpt_path = Path(path)
        try:
            payload = torch.load(ckpt_path, map_location=self.device, weights_only=True)
        except Exception:
            payload = torch.load(ckpt_path, map_location=self.device, weights_only=False)
        if payload.get("arm") != self.arm:
            raise ValueError(f"Checkpoint arm {payload.get('arm')!r} != bridge arm {self.arm!r}")
        if int(payload.get("hidden_size", -1)) != self.hidden_size:
            raise ValueError(
                f"Checkpoint hidden_size {payload.get('hidden_size')} != bridge hidden_size {self.hidden_size}"
            )
        ckpt_layers = payload.get("active_layers")
        if ckpt_layers is None or [int(x) for x in ckpt_layers] != [int(x) for x in self.active_layers]:
            raise ValueError(
                f"Checkpoint active_layers {ckpt_layers!r} != bridge active_layers {list(self.active_layers)!r}"
            )
        ckpt_stats_raw = payload.get("train_stats")
        if not isinstance(ckpt_stats_raw, Mapping):
            raise ValueError("Checkpoint missing valid 'train_stats' mapping")
        ckpt_stats = _validate_train_stats(ckpt_stats_raw)
        for k, exp_v in self.train_stats.items():
            if not math.isclose(ckpt_stats[k], float(exp_v), rel_tol=1e-6, abs_tol=1e-9):
                raise ValueError(
                    f"Checkpoint train_stats[{k!r}]={ckpt_stats[k]} != bridge train_stats[{k!r}]={exp_v}"
                )
        self.R_E.load_state_dict(payload["R_E"])
        self.R_F.load_state_dict(payload["R_F"])
        self.format_adapter.load_state_dict(payload["format_adapter"])
        if self.arm in ("B0", "B+"):
            assert payload["P"] is not None and self.P is not None
            with torch.no_grad():
                self.P.copy_(payload["P"].to(device=self.device, dtype=torch.float32))
        else:
            assert payload["P"] is None
        return payload


# ---------------------------------------------------------------------------
# Lazy Backbone Loader (Real Qwen3.5-4B BF16 or CPU TinyMockCausalLM)
# ------------------------------------------------------------------

def load_stage12_backbone(
    *,
    mock_tiny: bool = False,
    mock_hidden_size: int = 64,
    thin_mock: bool = True,
    seed: int = 20261203,
    dtype_str: str = "bf16",
) -> tuple[nn.Module, Any, torch.device, torch.dtype, dict[str, Any]]:
    """Load frozen Qwen/Qwen3.5-4B (lazy transformers import) or pure-PyTorch TinyMockCausalLM."""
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

    # Lazy import of transformers ONLY for real Qwen3.5-4B execution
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

    # Clear vision encoder before moving to device to save ~1.0 GB RAM/VRAM
    if hasattr(lm, "model") and hasattr(lm.model, "visual"):
        lm.model.visual = None
    if hasattr(lm, "visual"):
        lm.visual = None
    gc.collect()

    lm = lm.to(device=device, dtype=dtype)
    lm.eval()
    for p in lm.parameters():
        p.requires_grad_(False)

    # 64-token finite logits check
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
                assert bool(torch.isfinite(test_lg2).all().item()), "BF16 fallback also produced non-finite logits"
            else:
                raise RuntimeError(f"Non-finite logits under dtype={dtype}")

    gpu_name = torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu"
    vram_gb = round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2) if device.type == "cuda" else 0.0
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
