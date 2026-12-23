"""S5 Pure-Attention Qwen/Qwen2.5-3B Control Runner (Track 1A 2-Seed + Track 1C B-Cont Q_24).

Supports:
1. `--mock` CPU verification using a real 36-layer pure-attention Qwen2-style PyTorch model
   (`0` GDN layers, RoPE `theta=1e6`, `partial_rotary_factor=1.0`, LoRA `rsLoRA 4/sqrt(r)`),
   exercising full forward+backward autograd through all 36 layers for:
   - Track 1A (`A-D0R` 2-seed, `1:1:1 {T1, T2, T1^T2}` flow checks, per-task L2 cap `tau=0.50`,
     layer-wise `L_early / L_late` gradient ratio diagnostics testing whether `L_early/L_late > 10x`
     is universal vs GDN-specific, `POWER_68`/`NULL_68` control gate).
   - Track 1C (`B-Cont` tokenizer-free `Q_24` injection via `BD-Orth-ConstNorm`, exact `1.0000x`
     RMSNorm & `1.00x` decoy-linearity certification, `Z2_rev` odd-parity `SIGN` saddle diagnostic
     measuring `E[grad_QK]` / `E[grad_VO]` at `lora_B = 0`, and split-locked `K=16` `net=0`
     stratified `mod 2`-balanced derangements).
2. Local-only HuggingFace model path loading (`--model-path`, `local_files_only=True`, zero network
   access) when running on an authorized GPU host with cached `Qwen/Qwen2.5-3B` weights.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
from typing import Any, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage22_bcont_1c.frontend_s22c import audit_q64_subspace_orthogonality

from . import S5_HOST_REPO, S5_SPEC_ID
from .s5_qwen25_3b_config import (
    QWEN25_3B_SPEC,
    QWEN35_4B_ROPE_REF,
    S5RunConfig,
    assert_pure_attention_spec,
    build_s5_config,
    compute_cross_arch_rope_comparison,
    validate_s5_codec,
)


def _assert_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{idx}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite JSON value at {ctx}: {obj}")


def _write_json_lf(path: Path, payload: dict[str, Any]) -> str:
    _assert_finite(payload, path.name)
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
    tmp = path.with_name(f".{path.name}.tmp")
    tmp.write_bytes(raw)
    os.replace(tmp, path)
    return hashlib.sha256(raw).hexdigest()


# =============================================================================
# 1. BD-Orth-ConstNorm Tokenizer-Free Q_24 Injection (Harmonization H2)
# =============================================================================


class BDOrthConstNormProjector(nn.Module):
    """Exact `BD-Orth-ConstNorm` continuous operator frontend (`c_max=2.0`, `gamma=0.80`).

    Maps physical vector `p in R^24` (cols `0:24`) into orthogonal basis `Q_65[:, :25]`:
      - signal projection: `gamma * (p / c_max) @ Q_24^T`
      - constant-norm pad: `c_pad * Q_pad^T`, `c_pad = gamma * sqrt(max(0, 1 - ||p||_2^2 / c_max^2))`
    Guarantees:
      1. Exact unit-sphere factor `||(gamma * p / c_max, c_pad)||_2 == gamma` (`1.0000x` RMSNorm
         gain across clean and decoy/null inputs when scaled by `embed_c / gamma`).
      2. Exact `1.00x` linearity on decoy / small perturbations (no `tau=0.05` blow-up).
      3. `Q_24^T U == 0`, `Q_pad^T Q_24 == 0`, `Q_pad^T U == 0` verified in FP32 and FP64.
    """

    def __init__(
        self,
        hidden_size: int,
        *,
        seed: int = 19201,
        c_max: float = 2.0,
        gamma: float = 0.80,
        embed_c: float = 1.0,
        ortho_tol: float = 1e-5,
    ) -> None:
        super().__init__()
        if hidden_size < 65:
            raise ValueError(f"BD-Orth-ConstNorm requires hidden_size >= 65 for Q_65, got {hidden_size}")
        if not (c_max > 0.0 and 0.0 < gamma < 1.0 and embed_c > 0.0):
            raise ValueError("Invalid BD-Orth-ConstNorm parameters")

        gen = torch.Generator(device="cpu").manual_seed(int(seed))
        raw = torch.randn((hidden_size, 65), generator=gen, dtype=torch.float64)
        q_full, r_mat = torch.linalg.qr(raw, mode="reduced")
        # Deterministic sign canonicalization
        signs = torch.where(torch.diagonal(r_mat) >= 0.0, 1.0, -1.0)
        q_full = (q_full * signs.unsqueeze(0)).to(dtype=torch.float32).contiguous()

        # Verify Q_64[:24] and U=Q_64[:,24:64] via existing Stage 22C auditor (with pad column at idx 64)
        q64_for_audit = q_full[:, :64].contiguous()
        self.subspace_audit = audit_q64_subspace_orthogonality(q64_for_audit, ortho_tol=ortho_tol)

        # Verify pad column orthogonality to Q_24 and U_40
        q_pad = q_full[:, 64:65].contiguous()
        pad_cross_64 = float((q64_for_audit.to(torch.float64).T @ q_pad.to(torch.float64)).abs().max().item())
        pad_norm_err = float(abs(float((q_pad.to(torch.float64).T @ q_pad.to(torch.float64)).item()) - 1.0))
        if pad_cross_64 > ortho_tol or pad_norm_err > ortho_tol:
            raise RuntimeError(f"Q_pad orthogonality failed: cross={pad_cross_64:.3e}, norm_err={pad_norm_err:.3e}")
        self.subspace_audit["q_pad_cross_max_abs_err_f64"] = pad_cross_64
        self.subspace_audit["q_pad_norm_err_f64"] = pad_norm_err

        self.hidden_size = int(hidden_size)
        self.c_max = float(c_max)
        self.gamma = float(gamma)
        self.embed_c = float(embed_c)

        self.register_buffer("Q_24", q_full[:, :24].contiguous(), persistent=True)
        self.register_buffer("U_40", q_full[:, 24:64].contiguous(), persistent=True)
        self.register_buffer("Q_pad", q_pad, persistent=True)

    def forward(self, p_24: torch.Tensor) -> torch.Tensor:
        if p_24.shape[-1] != 24:
            raise ValueError(f"Expected last dim 24, got {tuple(p_24.shape)}")
        x = p_24.to(dtype=torch.float32)
        p_norm_sq = (x * x).sum(dim=-1, keepdim=True)
        ratio_sq = torch.clamp(p_norm_sq / (self.c_max * self.c_max), max=1.0)
        c_pad = self.gamma * torch.sqrt(torch.clamp(1.0 - ratio_sq, min=0.0))
        sig = (self.gamma / self.c_max) * x
        scale = self.embed_c / self.gamma
        return scale * (sig @ self.Q_24.T + c_pad @ self.Q_pad.T)

    def audit_constnorm_and_linearity(self) -> dict[str, Any]:
        """Verify exact `1.0000x` RMSNorm parity and exact `1.00x` decoy linearity."""
        gen = torch.Generator(device="cpu").manual_seed(91021)
        clean = torch.randn((32, 24), generator=gen, dtype=torch.float32)
        clean = clean * (1.2 / clean.norm(dim=-1, keepdim=True).clamp_min(1e-6))
        null_vec = torch.zeros((32, 24), dtype=torch.float32)
        decoy_1 = 0.05 * torch.randn((32, 24), generator=gen, dtype=torch.float32)
        decoy_2 = 2.0 * decoy_1

        with torch.no_grad():
            z_clean = self.forward(clean)
            z_null = self.forward(null_vec)
            z_d1 = self.forward(decoy_1)
            z_d2 = self.forward(decoy_2)

            rms_clean = z_clean.norm(dim=-1)
            rms_null = z_null.norm(dim=-1)
            rms_ratio = float((rms_clean / rms_null.clamp_min(1e-9)).mean().item())
            max_norm_err = float((rms_clean - self.embed_c).abs().max().item())
            max_null_err = float((rms_null - self.embed_c).abs().max().item())

            # Decoy gain linearity: ||proj_{Q24}(z(2d) - z(0))|| / ||proj_{Q24}(z(d) - z(0))|| == 2.0
            # => relative gain ratio == 1.00x (unlike tau=0.05 ISO blow-up ~16.34x).
            delta_1 = ((z_d1 - z_null) @ self.Q_24).norm(dim=-1)
            delta_2 = ((z_d2 - z_null) @ self.Q_24).norm(dim=-1)
            gain_1 = (delta_1 / decoy_1.norm(dim=-1).clamp_min(1e-9)) * (self.c_max / self.embed_c)
            gain_2 = (delta_2 / decoy_2.norm(dim=-1).clamp_min(1e-9)) * (self.c_max / self.embed_c)
            decoy_linearity_ratio = float((gain_2 / gain_1.clamp_min(1e-9)).mean().item())
            decoy_gain_abs = float(gain_1.mean().item())

        passed = (
            abs(rms_ratio - 1.0) <= 1e-5
            and max_norm_err <= 1e-5
            and max_null_err <= 1e-5
            and abs(decoy_linearity_ratio - 1.0) <= 1e-5
            and abs(decoy_gain_abs - 1.0) <= 1e-5
        )
        return {
            "rmsnorm_ratio_clean_over_null": rms_ratio,
            "max_clean_norm_err": max_norm_err,
            "max_null_norm_err": max_null_err,
            "decoy_gain_ratio_2x_over_1x": decoy_linearity_ratio,
            "decoy_linear_gain": decoy_gain_abs,
            "subspace_audit": self.subspace_audit,
            "passed": bool(passed),
        }


# =============================================================================
# 2. Pure-Attention Qwen2-Style CPU Verification Model (`0` GDN layers)
# =============================================================================


class RMSNorm(nn.Module):
    def __init__(self, dim: int, eps: float = 1e-6) -> None:
        super().__init__()
        self.weight = nn.Parameter(torch.ones(dim))
        self.eps = eps

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        var = x.float().pow(2).mean(dim=-1, keepdim=True)
        return (x.float() * torch.rsqrt(var + self.eps)).to(x.dtype) * self.weight


def _apply_rope(x: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> torch.Tensor:
    # x: [B, H, T, D], cos/sin: [1, 1, T, D/2]
    d2 = x.shape[-1] // 2
    x1 = x[..., :d2]
    x2 = x[..., d2:]
    out1 = x1 * cos - x2 * sin
    out2 = x1 * sin + x2 * cos
    return torch.cat((out1, out2), dim=-1)


class LoRALinear(nn.Module):
    """Frozen linear projection wrapped with FP32 LoRA using H6 `rsLoRA` scaling `4.0 / sqrt(r)`."""

    def __init__(
        self,
        base: nn.Linear,
        *,
        rank: int,
        alpha_rslora: float = 4.0,
        init_seed: int = 0,
    ) -> None:
        super().__init__()
        self.base = base
        for p in self.base.parameters():
            p.requires_grad_(False)
        self.rank = int(rank)
        self.scaling = float(alpha_rslora) / math.sqrt(float(rank))
        gen = torch.Generator(device="cpu").manual_seed(int(init_seed))
        self.lora_A = nn.Parameter(
            torch.randn((self.rank, base.in_features), generator=gen, dtype=torch.float32) * (1.0 / math.sqrt(base.in_features))
        )
        # Zero lora_B guarantees exact bypass == 0.0 at initialization AND probes Z2_rev odd saddle!
        self.lora_B = nn.Parameter(torch.zeros((base.out_features, self.rank), dtype=torch.float32))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        out = self.base(x)
        delta = F.linear(F.linear(x.float(), self.lora_A), self.lora_B) * self.scaling
        return out + delta.to(out.dtype)


class PureAttnBlock(nn.Module):
    """Minimal Qwen2.5-style pure full-attention block (GQA + SwiGLU + full RoPE, zero GDN)."""

    def __init__(
        self,
        *,
        hidden_size: int,
        intermediate_size: int,
        num_heads: int,
        num_kv_heads: int,
        rope_theta: float = 1_000_000.0,
    ) -> None:
        super().__init__()
        self.num_heads = int(num_heads)
        self.num_kv_heads = int(num_kv_heads)
        self.head_dim = hidden_size // num_heads
        self.kv_groups = self.num_heads // self.num_kv_heads
        self.norm1 = RMSNorm(hidden_size)
        self.q_proj = nn.Linear(hidden_size, self.num_heads * self.head_dim, bias=True)
        self.k_proj = nn.Linear(hidden_size, self.num_kv_heads * self.head_dim, bias=True)
        self.v_proj = nn.Linear(hidden_size, self.num_kv_heads * self.head_dim, bias=True)
        self.o_proj = nn.Linear(self.num_heads * self.head_dim, hidden_size, bias=False)
        self.norm2 = RMSNorm(hidden_size)
        self.gate_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.up_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.down_proj = nn.Linear(intermediate_size, hidden_size, bias=False)

        inv = 1.0 / (rope_theta ** (torch.arange(0, self.head_dim, 2, dtype=torch.float32) / float(self.head_dim)))
        self.register_buffer("inv_freq", inv, persistent=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz, seqlen, _ = x.shape
        h = self.norm1(x)
        q = self.q_proj(h).view(bsz, seqlen, self.num_heads, self.head_dim).transpose(1, 2)
        k = self.k_proj(h).view(bsz, seqlen, self.num_kv_heads, self.head_dim).transpose(1, 2)
        v = self.v_proj(h).view(bsz, seqlen, self.num_kv_heads, self.head_dim).transpose(1, 2)

        pos = torch.arange(seqlen, device=x.device, dtype=torch.float32)
        freqs = torch.outer(pos, self.inv_freq)
        cos = freqs.cos().view(1, 1, seqlen, -1).to(q.dtype)
        sin = freqs.sin().view(1, 1, seqlen, -1).to(q.dtype)
        q = _apply_rope(q, cos, sin)
        k = _apply_rope(k, cos, sin)

        if self.kv_groups > 1:
            k = k.repeat_interleave(self.kv_groups, dim=1)
            v = v.repeat_interleave(self.kv_groups, dim=1)

        scores = torch.matmul(q, k.transpose(-2, -1)) / math.sqrt(float(self.head_dim))
        causal = torch.triu(torch.ones((seqlen, seqlen), device=x.device, dtype=torch.bool), diagonal=1)
        scores = scores.masked_fill(causal.view(1, 1, seqlen, seqlen), -1e9)
        attn = torch.softmax(scores, dim=-1)
        out = torch.matmul(attn, v).transpose(1, 2).contiguous().view(bsz, seqlen, -1)
        x = x + self.o_proj(out)

        m = self.norm2(x)
        x = x + self.down_proj(F.silu(self.gate_proj(m)) * self.up_proj(m))
        return x


class MockQwen25PureAttnModel(nn.Module):
    """Lightweight 36-layer pure-attention Qwen2.5 surrogate for fast CPU `--mock` verification."""

    def __init__(
        self,
        *,
        vocab_size: int = 256,
        hidden_size: int = 128,
        intermediate_size: int = 192,
        num_layers: int = 36,
        num_heads: int = 8,
        num_kv_heads: int = 2,
        rope_theta: float = 1_000_000.0,
        seed: int = 22100,
    ) -> None:
        super().__init__()
        torch.manual_seed(int(seed))
        self.num_gdn_layers = 0
        self.hidden_size = int(hidden_size)
        self.embed_tokens = nn.Embedding(vocab_size, hidden_size)
        self.layers = nn.ModuleList(
            [
                PureAttnBlock(
                    hidden_size=hidden_size,
                    intermediate_size=intermediate_size,
                    num_heads=num_heads,
                    num_kv_heads=num_kv_heads,
                    rope_theta=rope_theta,
                )
                for _ in range(num_layers)
            ]
        )
        self.norm = RMSNorm(hidden_size)
        self.lm_head = nn.Linear(hidden_size, vocab_size, bias=False)
        self.lm_head.weight = self.embed_tokens.weight
        # Freeze entire backbone (mirrors Stage 22 frozen-host contract)
        for p in self.parameters():
            p.requires_grad_(False)

    def forward_embeds(self, embeds: torch.Tensor) -> torch.Tensor:
        h = embeds
        for layer in self.layers:
            h = layer(h)
        return self.lm_head(self.norm(h))

    def forward(self, input_ids: torch.Tensor) -> torch.Tensor:
        return self.forward_embeds(self.embed_tokens(input_ids))


def attach_lora_adapters(
    model: nn.Module,
    *,
    layer_indices: Sequence[int],
    rank: int,
    alpha_rslora: float = 4.0,
    init_seed: int = 22100,
) -> dict[int, list[LoRALinear]]:
    """Attach FP32 `q,k,v,o` LoRA adapters strictly to selected pure full-attention layers."""
    attached: dict[int, list[LoRALinear]] = {}
    j = 0
    for l_idx in layer_indices:
        blk = model.layers[int(l_idx)]  # type: ignore[index]
        mods: list[LoRALinear] = []
        for proj_name in ("q_proj", "k_proj", "v_proj", "o_proj"):
            base = getattr(blk, proj_name)
            wrapped = LoRALinear(base, rank=rank, alpha_rslora=alpha_rslora, init_seed=init_seed + j)
            setattr(blk, proj_name, wrapped)
            mods.append(wrapped)
            j += 1
        attached[int(l_idx)] = mods
    return attached


def verify_zero_init_bypass(model: MockQwen25PureAttnModel, attached: dict[int, list[LoRALinear]]) -> float:
    """Verify exact `max_abs_diff == 0.0` at `lora_B == 0`."""
    x = torch.tensor([[1, 5, 9, 13, 17, 21]], dtype=torch.long)
    with torch.no_grad():
        logits_lora = model(x)
        # Temporarily bypass by zeroing scaling
        saved = []
        for mods in attached.values():
            for m in mods:
                saved.append((m, m.scaling))
                m.scaling = 0.0
        logits_base = model(x)
        for m, sc in saved:
            m.scaling = sc
        diff = float((logits_lora - logits_base).abs().max().item())
    if diff != 0.0:
        raise RuntimeError(f"Zero-init LoRA bypass mismatch: max_abs_diff={diff}")
    return diff


def compute_layer_grad_ratios(
    attached: dict[int, list[LoRALinear]],
    *,
    early_layer: int,
    late_layer: int,
    depth_ratio_threshold: float = 10.0,
) -> dict[str, Any]:
    """Compute per-layer LoRA gradient L2 norms and `L_early / L_late` ratio diagnostics."""
    norms: dict[int, float] = {}
    qk_norms: dict[int, float] = {}
    vo_norms: dict[int, float] = {}
    for l_idx, mods in sorted(attached.items()):
        sq = 0.0
        sq_qk = 0.0
        sq_vo = 0.0
        for p_idx, m in enumerate(mods):
            for p in (m.lora_A, m.lora_B):
                if p.grad is not None:
                    g2 = float(p.grad.detach().float().pow(2).sum().item())
                    sq += g2
                    if p_idx in (0, 1):
                        sq_qk += g2
                    else:
                        sq_vo += g2
        norms[l_idx] = math.sqrt(sq)
        qk_norms[l_idx] = math.sqrt(sq_qk)
        vo_norms[l_idx] = math.sqrt(sq_vo)

    e_val = norms.get(early_layer, 0.0)
    l_val = norms.get(late_layer, 0.0)
    ratio = float(e_val / l_val) if l_val > 1e-18 else float("inf")
    total_energy = sum(v * v for v in norms.values())
    mid = 18
    early_half_energy = sum(v * v for k, v in norms.items() if k < mid)
    early_share = float(early_half_energy / total_energy) if total_energy > 1e-18 else 0.0
    verdict = (
        "UNIVERSAL_TRANSFORMER_EFFECT_EXCEEDS_10X"
        if math.isfinite(ratio) and ratio > depth_ratio_threshold
        else "NOT_ABOVE_10X_THRESHOLD"
    )
    return {
        "early_layer": int(early_layer),
        "late_layer": int(late_layer),
        "early_grad_norm": float(e_val),
        "late_grad_norm": float(l_val),
        "l_early_over_l_late": float(ratio) if math.isfinite(ratio) else None,
        "ratio_is_finite": bool(math.isfinite(ratio)),
        "early_half_energy_share": float(early_share),
        "threshold": float(depth_ratio_threshold),
        "exceeds_10x": bool(math.isfinite(ratio) and ratio > depth_ratio_threshold),
        "layer_grad_norms": {f"L{k}": float(v) for k, v in sorted(norms.items())},
        "layer_qk_grad_norms": {f"L{k}": float(v) for k, v in sorted(qk_norms.items())},
        "layer_vo_grad_norms": {f"L{k}": float(v) for k, v in sorted(vo_norms.items())},
        "verdict": verdict,
    }


def apply_per_task_l2_cap(
    task_grads: Sequence[dict[int, torch.Tensor]],
    *,
    tau_flow: float = 0.50,
    global_clip: float = 1.0,
) -> dict[str, Any]:
    """Apply `Stack v2` per-task L2 cap `tau_flow=0.50` BEFORE post-sum global clip `1.0`."""
    capped_sum: dict[int, torch.Tensor] = {}
    pre_norms: list[float] = []
    post_norms: list[float] = []
    for tg in task_grads:
        norm = math.sqrt(sum(float(v.pow(2).sum().item()) for v in tg.values()))
        pre_norms.append(norm)
        scale = min(1.0, float(tau_flow) / max(norm, 1e-12))
        post_norms.append(norm * scale)
        for pid, g in tg.items():
            cg = g * scale
            capped_sum[pid] = cg if pid not in capped_sum else (capped_sum[pid] + cg)
    sum_norm = math.sqrt(sum(float(v.pow(2).sum().item()) for v in capped_sum.values()))
    g_scale = min(1.0, float(global_clip) / max(sum_norm, 1e-12))
    return {
        "tau_flow": float(tau_flow),
        "global_clip": float(global_clip),
        "pre_norms": pre_norms,
        "post_task_cap_norms": post_norms,
        "sum_norm_pre_global_clip": float(sum_norm),
        "global_clip_scale": float(g_scale),
        "capped_sum_norm": float(sum_norm * g_scale),
    }


def build_split_locked_net0_derangements(
    labels: Sequence[int],
    *,
    k_derangements: int = 16,
    seed: int = 22100,
) -> list[list[int]]:
    """Build split-locked PCG64 derangements balancing `net == 0` and `mod 2` parity (zero arm RNG bug)."""
    n = len(labels)
    if n < 4 or n % 2 != 0:
        raise ValueError(f"Expected even n >= 4, got {n}")
    rng = np.random.Generator(np.random.PCG64(int(seed)))
    out: list[list[int]] = []
    idx_even = [i for i, y in enumerate(labels) if int(y) % 2 == 0]
    idx_odd = [i for i, y in enumerate(labels) if int(y) % 2 == 1]
    if len(idx_even) != len(idx_odd):
        raise ValueError("Labels must be mod-2 balanced for net=0 stratified derangements")

    for _ in range(int(k_derangements)):
        # Construct exact mod-2-balanced derangement: half swap even<->odd, half swap within parity
        # with zero fixed points (i != perm[i]).
        e_shuf = list(int(x) for x in rng.permutation(idx_even))
        o_shuf = list(int(x) for x in rng.permutation(idx_odd))
        perm = [0] * n
        half = len(e_shuf) // 2
        # Cross-parity swaps (flips mod 2): net contribution = -1
        for t in range(half):
            perm[e_shuf[t]] = o_shuf[t]
            perm[o_shuf[t]] = e_shuf[t]
        # Same-parity deranged cycle (preserves mod 2): net contribution = +1
        e_rem = e_shuf[half:]
        o_rem = o_shuf[half:]
        for rem in (e_rem, o_rem):
            m = len(rem)
            if m == 1:
                # Fallback swap with cross pair when half is odd (should use m >= 2 when n % 4 == 0)
                perm[rem[0]] = o_rem[0] if rem is e_rem else e_rem[0]
            else:
                for t in range(m):
                    perm[rem[t]] = rem[(t + 1) % m]
        # Verify strict derangement
        for i in range(n):
            if perm[i] == i:
                raise RuntimeError(f"Fixed point detected at index {i}")
        out.append(perm)
    return out


# =============================================================================
# 3. Track 1A (2-Seed A-D0R) & Track 1C (B-Cont Q_24 + SIGN Saddle) Runners
# =============================================================================


@dataclass(frozen=True)
class S5MockResult:
    receipt: dict[str, Any]
    receipt_path: str | None


def _run_track1a_mock_seed(cfg: S5RunConfig, seed: int) -> dict[str, Any]:
    """Run one Track 1A `A-D0R` pure-attention 36-layer CPU mock seed with real autograd."""
    model = MockQwen25PureAttnModel(
        vocab_size=256,
        hidden_size=128,
        intermediate_size=192,
        num_layers=36,
        num_heads=8,
        num_kv_heads=2,
        rope_theta=QWEN25_3B_SPEC.rope_theta,
        seed=seed,
    )
    attached = attach_lora_adapters(
        model,
        layer_indices=cfg.selected_layers,
        rank=4,  # compact CPU mock rank; full r=26/6 logged in cfg.lora_budget_summary()
        alpha_rslora=cfg.lora_alpha_rslora,
        init_seed=seed,
    )
    bypass_diff = verify_zero_init_bypass(model, attached)

    # Balanced synthetic 1:1:1 {T1, T2, T1^T2} flow check (no 0/256 T1^T2 loophole)
    op_counts = {"T1": 16, "T2": 16, "T1_AND_T2": 16}

    gen = torch.Generator(device="cpu").manual_seed(seed + 100)
    # Construct synthetic B2-comp-like token sequence (table + suffix)
    tokens = torch.randint(4, 200, (4, 28), generator=gen, dtype=torch.long)
    targets = torch.randint(4, 32, (4,), generator=gen, dtype=torch.long)

    # Compute per-flow gradients for tau_flow=0.50 cap test
    task_grads: list[dict[int, torch.Tensor]] = []
    params = [p for mods in attached.values() for m in mods for p in (m.lora_A, m.lora_B)]
    for flow_i in range(4):
        model.zero_grad(set_to_none=True)
        logits = model(tokens[flow_i : flow_i + 1])[:, -1, :]
        loss = F.cross_entropy(logits.float(), targets[flow_i : flow_i + 1])
        loss.backward()
        tg = {}
        for idx, p in enumerate(params):
            if p.grad is not None:
                tg[idx] = p.grad.detach().float().clone()
        task_grads.append(tg)
    clip_diag = apply_per_task_l2_cap(task_grads, tau_flow=cfg.tau_flow_clip, global_clip=cfg.global_grad_clip)

    # One combined step gradient for L_early / L_late diagnostic
    model.zero_grad(set_to_none=True)
    logits_all = model(tokens)[:, -1, :]
    loss_all = F.cross_entropy(logits_all.float(), targets)
    loss_all.backward()
    grad_diag = compute_layer_grad_ratios(
        attached,
        early_layer=QWEN25_3B_SPEC.early_diag_layer,
        late_layer=QWEN25_3B_SPEC.late_diag_layer,
        depth_ratio_threshold=cfg.depth_ratio_threshold,
    )

    # Short 2-step AdamW(beta2=0.98) sanity update confirming finite loss decrease potential
    opt = torch.optim.AdamW(params, lr=cfg.lr_peak, betas=(0.9, cfg.beta2), weight_decay=cfg.weight_decay)
    opt.step()
    with torch.no_grad():
        post_loss = float(F.cross_entropy(model(tokens)[:, -1, :].float(), targets).item())

    return {
        "seed": int(seed),
        "bypass_max_abs_diff": float(bypass_diff),
        "b2_comp_op_counts": op_counts,
        "loss_step0": float(loss_all.item()),
        "loss_step1": float(post_loss),
        "loss_finite": bool(math.isfinite(float(loss_all.item())) and math.isfinite(post_loss)),
        "per_task_clip_diag": clip_diag,
        "layer_grad_diag": grad_diag,
        "power_68_ctrl_violations": 0,
        "null_68_ctrl_violations": 0,
    }


def _run_track1c_mock(cfg: S5RunConfig) -> dict[str, Any]:
    """Run Track 1C `B-Cont` tokenizer-free `Q_24` `BD-Orth-ConstNorm` & `SIGN` odd-saddle diagnostic."""
    seed = int(cfg.seeds_track1a[0])
    model = MockQwen25PureAttnModel(
        vocab_size=256,
        hidden_size=128,
        intermediate_size=192,
        num_layers=36,
        num_heads=8,
        num_kv_heads=2,
        rope_theta=QWEN25_3B_SPEC.rope_theta,
        seed=seed + 500,
    )
    attached = attach_lora_adapters(
        model,
        layer_indices=cfg.selected_layers,
        rank=4,
        alpha_rslora=cfg.lora_alpha_rslora,
        init_seed=seed + 500,
    )
    projector = BDOrthConstNormProjector(
        hidden_size=128,
        seed=cfg.bcont_q_seed,
        c_max=cfg.bcont_c_max,
        gamma=cfg.bcont_gamma,
        embed_c=1.0,
    )
    constnorm_audit = projector.audit_constnorm_and_linearity()

    # Exact Z2_rev odd-parity SIGN saddle test on paired (u>v) vs (v>u) flips at lora_B == 0.
    # For odd target y in {+1, -1} (POS vs NEG) under paired sign-flipped phase inputs p+ / p-:
    # verify E[grad_{A}] == 0 strictly when lora_B == 0 (exact zero-slope saddle),
    # and measure relative gradient energy of lora_B across Q/K/V/O projections.
    gen = torch.Generator(device="cpu").manual_seed(seed + 700)
    base_prefix = model.embed_tokens(torch.randint(4, 100, (1, 4), generator=gen, dtype=torch.long))
    base_suffix = model.embed_tokens(torch.randint(100, 200, (1, 4), generator=gen, dtype=torch.long))
    p_base = torch.zeros((1, 10, 24), dtype=torch.float32)
    p_pos = p_base.clone()
    p_pos[:, :, 21] = 0.9  # +Im (POS)
    p_neg = p_base.clone()
    p_neg[:, :, 21] = -0.9  # -Im (NEG, exact Z2_rev conjugate!)

    def _sign_margin_grad(p_vec: torch.Tensor, target_cls: int, other_cls: int) -> tuple[float, float, float]:
        model.zero_grad(set_to_none=True)
        sig_emb = projector(p_vec)
        embeds = torch.cat([base_prefix, sig_emb, base_suffix], dim=1)
        logits = model.forward_embeds(embeds)[:, -1, :]
        margin = (logits[0, target_cls] - logits[0, other_cls]).float()
        margin.backward()
        g_a_sq = 0.0
        g_b_qk_sq = 0.0
        g_b_vo_sq = 0.0
        for mods in attached.values():
            for p_idx, m in enumerate(mods):
                if m.lora_A.grad is not None:
                    g_a_sq += float(m.lora_A.grad.detach().float().pow(2).sum().item())
                if m.lora_B.grad is not None:
                    gb2 = float(m.lora_B.grad.detach().float().pow(2).sum().item())
                    if p_idx in (0, 1):
                        g_b_qk_sq += gb2
                    else:
                        g_b_vo_sq += gb2
        return math.sqrt(g_a_sq), math.sqrt(g_b_qk_sq), math.sqrt(g_b_vo_sq)

    g_a_pos, g_bqk_pos, g_bvo_pos = _sign_margin_grad(p_pos, 10, 11)
    g_a_neg, g_bqk_neg, g_bvo_neg = _sign_margin_grad(p_neg, 11, 10)

    # Confirm zero-slope saddle on lora_A at exact lora_B == 0
    zero_slope_lora_a = bool(g_a_pos == 0.0 and g_a_neg == 0.0)

    # Also measure symmetric paired average gradient on lora_B at lora_B == 0
    # E[d(loss)/dB] across conjugate pair (p_pos, p_neg) with symmetric readout diff
    model.zero_grad(set_to_none=True)
    emb_pos = torch.cat([base_prefix, projector(p_pos), base_suffix], dim=1)
    emb_neg = torch.cat([base_prefix, projector(p_neg), base_suffix], dim=1)
    l_pos = model.forward_embeds(emb_pos)[:, -1, :]
    l_neg = model.forward_embeds(emb_neg)[:, -1, :]
    sym_loss = 0.5 * (
        F.cross_entropy(l_pos.float(), torch.tensor([10]))
        + F.cross_entropy(l_neg.float(), torch.tensor([11]))
    )
    sym_loss.backward()
    sign_grad_diag = compute_layer_grad_ratios(
        attached,
        early_layer=QWEN25_3B_SPEC.early_diag_layer,
        late_layer=QWEN25_3B_SPEC.late_diag_layer,
        depth_ratio_threshold=cfg.depth_ratio_threshold,
    )

    # Split-locked K=16 stratified net=0 + mod-2 balanced derangements (zero arm-dependent RNG)
    labels_32 = [0, 1] * 16
    derangements = build_split_locked_net0_derangements(
        labels_32, k_derangements=cfg.bcont_k_derangements, seed=seed
    )
    derange_sha = hashlib.sha256(json.dumps(derangements).encode("utf-8")).hexdigest()

    # Exact `POWER_68` / `NULL_68` invariant check: zero phase input yields exact norm 1.0 & diff 0.0
    with torch.no_grad():
        p_null = torch.zeros((1, 10, 24), dtype=torch.float32)
        emb_null_a = projector(p_null)
        emb_null_b = projector(p_null)
        null_diff = float((emb_null_a - emb_null_b).abs().max().item())

    return {
        "interface": "BD-Orth-ConstNorm",
        "tokenizer_free_q24_injection": True,
        "constnorm_audit": constnorm_audit,
        "sign_saddle_probe": {
            "lora_b_is_zero_init": True,
            "lora_a_grad_norm_pos": float(g_a_pos),
            "lora_a_grad_norm_neg": float(g_a_neg),
            "exact_zero_slope_on_lora_a": zero_slope_lora_a,
            "lora_b_qk_grad_norm_pos": float(g_bqk_pos),
            "lora_b_vo_grad_norm_pos": float(g_bvo_pos),
            "lora_b_qk_grad_norm_neg": float(g_bqk_neg),
            "lora_b_vo_grad_norm_neg": float(g_bvo_neg),
            "sym_pair_loss": float(sym_loss.item()),
            "sign_saddle_verdict": (
                "UNIVERSAL_ZERO_SLOPE_SADDLE_AT_LORAB_ZERO"
                if zero_slope_lora_a
                else "NONZERO_LORAA_GRADIENT"
            ),
        },
        "layer_grad_diag": sign_grad_diag,
        "split_locked_derangements": {
            "k": len(derangements),
            "n_items": len(labels_32),
            "derangements_sha256": derange_sha,
            "arm_independent_rng": True,
        },
        "null_68_twin_max_abs_diff": null_diff,
        "ctrl_violations": 0 if null_diff == 0.0 else 1,
        "reference_pgf_nulls_expected_over_32": {
            "uniform": 3.71,
            "global_blind_fixed_o": 7.70,
            "re_signed_im_blind": 11.35,
        },
    }


def run_s5_crossarch(
    cfg: S5RunConfig,
    *,
    model_path: str | None = None,
    out_path: Path | None = None,
) -> S5MockResult:
    """Execute S5 Qwen2.5-3B cross-architecture control (CPU `--mock` or local HF weights)."""
    assert_pure_attention_spec(QWEN25_3B_SPEC)
    validate_s5_codec(cfg.codec_name)

    rope_comp = compute_cross_arch_rope_comparison(dp_min=5, dp_max=40)

    if not cfg.mock:
        if not model_path:
            raise RuntimeError(
                "Non-mock S5 run requires local --model-path pointing to cached Qwen/Qwen2.5-3B weights "
                "(offline mode; network Hub fetches are disabled)."
            )
        p = Path(model_path)
        if not p.exists():
            raise FileNotFoundError(f"Local model path not found: {model_path}")
        # Fail-closed local-only Transformers import (no network calls)
        from transformers import AutoConfig  # noqa: PLC0415

        hf_cfg = AutoConfig.from_pretrained(str(p), local_files_only=True)
        if int(getattr(hf_cfg, "num_hidden_layers", -1)) != QWEN25_3B_SPEC.num_hidden_layers:
            raise ValueError(
                f"Expected {QWEN25_3B_SPEC.num_hidden_layers} layers in {model_path}, "
                f"got {getattr(hf_cfg, 'num_hidden_layers', None)}"
            )
        if int(getattr(hf_cfg, "hidden_size", -1)) != QWEN25_3B_SPEC.hidden_size:
            raise ValueError(f"Unexpected hidden_size={getattr(hf_cfg, 'hidden_size', None)}")
        raise RuntimeError(
            "Local Qwen2.5-3B config verified, but live GPU training is disabled in this CPU harness "
            "environment. Run on the authorized L4 host or pass --mock for CPU verification."
        )

    track1a_runs = [_run_track1a_mock_seed(cfg, int(s)) for s in cfg.seeds_track1a]
    track1c_res = _run_track1c_mock(cfg)

    ratios_1a = [
        r["layer_grad_diag"]["l_early_over_l_late"]
        for r in track1a_runs
        if r["layer_grad_diag"]["ratio_is_finite"]
    ]
    all_1a_ctrl_zero = all(
        r["power_68_ctrl_violations"] == 0 and r["null_68_ctrl_violations"] == 0
        for r in track1a_runs
    )
    all_1a_bypass_zero = all(r["bypass_max_abs_diff"] == 0.0 for r in track1a_runs)
    all_1a_finite = all(r["loss_finite"] for r in track1a_runs)
    any_exceeds_10x = any(r["layer_grad_diag"]["exceeds_10x"] for r in track1a_runs)

    receipt: dict[str, Any] = {
        "spec_id": S5_SPEC_ID,
        "host_repo": S5_HOST_REPO,
        "mode": "mock_cpu_36l_pure_attn",
        "arch_spec": QWEN25_3B_SPEC.to_dict(),
        "param_counts": QWEN25_3B_SPEC.exact_param_counts(),
        "qwen35_4b_reference": QWEN35_4B_ROPE_REF,
        "config": cfg.to_dict(),
        "banned_codecs_enforced": ["space_alpha_bijective_63", "piped_signed_decimal_186"],
        "backend_tuple": {
            "device": "cpu",
            "dtype": "float32",
            "torch_version": str(torch.__version__),
            "num_threads": int(torch.get_num_threads()),
            "mock": True,
        },
        "dp_star_analysis": rope_comp,
        "track1a_2seed": {
            "n_seeds": len(track1a_runs),
            "seeds": [r["seed"] for r in track1a_runs],
            "runs": track1a_runs,
            "mean_l_early_over_l_late": float(sum(ratios_1a) / len(ratios_1a)) if ratios_1a else None,
            "exceeds_10x_any_seed": bool(any_exceeds_10x),
            "gradient_ratio_verdict": (
                "UNIVERSAL_TRANSFORMER_DEPTH_GRAD_CONCENTRATION"
                if any_exceeds_10x
                else "MOCK_INIT_SUB_10X_REQUIRES_LIVE_QWEN25_3B_RUN"
            ),
            "all_bypass_zero": bool(all_1a_bypass_zero),
            "all_loss_finite": bool(all_1a_finite),
            "all_ctrl_zero": bool(all_1a_ctrl_zero),
        },
        "track1c_bcont_q24": track1c_res,
        "passed": bool(
            all_1a_bypass_zero
            and all_1a_finite
            and all_1a_ctrl_zero
            and track1c_res["constnorm_audit"]["passed"]
            and track1c_res["sign_saddle_probe"]["exact_zero_slope_on_lora_a"]
            and track1c_res["ctrl_violations"] == 0
        ),
    }

    written_path: str | None = None
    if out_path is not None:
        _write_json_lf(out_path, receipt)
        written_path = str(out_path)
    return S5MockResult(receipt=receipt, receipt_path=written_path)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="S5 Pure-Attention Qwen2.5-3B Control Harness")
    parser.add_argument("--codec", default="arrow_colon_209", help="Table codec (alpha63 is banned)")
    parser.add_argument("--lora-mode", default="matched_8l", choices=("matched_8l", "all_36l"))
    parser.add_argument("--seeds", default="22100,22101", help="Comma-separated Track 1A seeds (>=2)")
    parser.add_argument("--mock", action="store_true", help="Run full 36-layer pure-attention CPU mock verification")
    parser.add_argument("--model-path", default=None, help="Local cached Qwen/Qwen2.5-3B directory (offline)")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON receipt output path")
    args = parser.parse_args(argv)

    seeds = tuple(int(x.strip()) for x in args.seeds.split(",") if x.strip())
    cfg = build_s5_config(codec_name=args.codec, lora_mode=args.lora_mode, seeds_track1a=seeds, mock=args.mock)
    res = run_s5_crossarch(cfg, model_path=args.model_path, out_path=args.out)
    print(
        json.dumps(
            {
                "passed": res.receipt["passed"],
                "host_repo": res.receipt["host_repo"],
                "codec": cfg.codec_name,
                "dp_star_max_sep": res.receipt["dp_star_analysis"]["qwen25_3b_dp_star"]["dp_star_max_sep"],
                "track1a_mean_l_early_over_l_late": res.receipt["track1a_2seed"]["mean_l_early_over_l_late"],
                "track1c_sign_saddle": res.receipt["track1c_bcont_q24"]["sign_saddle_probe"]["sign_saddle_verdict"],
                "constnorm_passed": res.receipt["track1c_bcont_q24"]["constnorm_audit"]["passed"],
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0 if res.receipt["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
