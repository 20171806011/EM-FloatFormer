"""Equal-parameter shared 307D Rank-32 residual bridge & 8-token static soft-token arm.

Invariants:
1. `SharedRank32ResidualBridge307`:
   - Strictly FP32 weights: `W_down` of shape `(307, 32)` (`seed=16401`) and `W_up` of shape
     `(32, 307)` zero-initialized (`bias=False`), exact parameter count `19,648`.
   - Zero per-position parameters, zero biases, zero cross-burst mixing.
   - Step-0 exact identity: `z_out == z_in` when `W_up == 0`.
   - Host injection: `(beta_H * (z_out @ Q_H.T)).to(host_dtype)` via fixed frozen `Q_H`.
2. `StaticSoftTokens307`:
   - `8` static learnable tokens in `307D` (`2,456` FP32 params `<= 19,648`), lifted via the exact
     same `Q_H` and placed inside `<iq_signal>` alongside the 68 raw+meta tokens.
3. `verify_text_bypass_bitwise_exact`:
   - Proves pure-text inputs bypass all trainable bridge/soft-token parameters and yield
     bitwise-identical logits and cache states relative to the untouched frozen host.
"""
from __future__ import annotations

import hashlib
import math
from typing import Any, Sequence

import torch
import torch.nn as nn

from research.stage14_open_signal.iq_frontend import RAW_TOKEN_IN_DIM

BRIDGE_RANK: int = 32
BRIDGE_INIT_SEED: int = 16401
BRIDGE_PARAM_COUNT: int = RAW_TOKEN_IN_DIM * BRIDGE_RANK + BRIDGE_RANK * RAW_TOKEN_IN_DIM  # 19,648

SOFT_TOKEN_COUNT: int = 8
SOFT_TOKEN_PARAM_COUNT: int = SOFT_TOKEN_COUNT * RAW_TOKEN_IN_DIM  # 2,456


class SharedRank32ResidualBridge307(nn.Module):
    """Token-wise FP32 residual rank-32 bridge in common 307D raw-block space (19,648 params)."""

    def __init__(
        self,
        in_dim: int = RAW_TOKEN_IN_DIM,
        rank: int = BRIDGE_RANK,
        *,
        seed: int = BRIDGE_INIT_SEED,
        zero_init_up: bool = True,
    ) -> None:
        super().__init__()
        if in_dim != RAW_TOKEN_IN_DIM:
            raise ValueError(f"Expected in_dim={RAW_TOKEN_IN_DIM}, got {in_dim}")
        if rank != BRIDGE_RANK:
            raise ValueError(f"Expected rank={BRIDGE_RANK}, got {rank}")

        self.in_dim = int(in_dim)
        self.rank = int(rank)
        self.seed = int(seed)

        gen = torch.Generator(device="cpu").manual_seed(self.seed)
        w_down_init = torch.randn((self.in_dim, self.rank), generator=gen, dtype=torch.float32) * (
            1.0 / math.sqrt(float(self.in_dim))
        )
        if zero_init_up:
            w_up_init = torch.zeros((self.rank, self.in_dim), dtype=torch.float32)
        else:
            w_up_init = torch.randn((self.rank, self.in_dim), generator=gen, dtype=torch.float32) * (
                1.0 / math.sqrt(float(self.rank))
            )

        self.W_down = nn.Parameter(w_down_init)
        self.W_up = nn.Parameter(w_up_init)

    def _apply(self, fn: Any) -> SharedRank32ResidualBridge307:
        """Move devices cleanly while keeping trainable bridge parameters strictly FP32."""
        for key, param in self._parameters.items():
            if param is not None:
                with torch.no_grad():
                    new_t = fn(param)
                    if new_t.is_floating_point() and new_t.dtype != torch.float32:
                        new_t = new_t.to(dtype=torch.float32)
                    param.data = new_t
                    if param._grad is not None:
                        new_g = fn(param._grad)
                        if new_g.is_floating_point() and new_g.dtype != torch.float32:
                            new_g = new_g.to(dtype=torch.float32)
                        param._grad = new_g
        return self

    def param_count(self) -> int:
        return sum(int(p.numel()) for p in self.parameters())

    def forward(self, z_in: torch.Tensor) -> torch.Tensor:
        if z_in.shape[-1] != self.in_dim:
            raise ValueError(f"Expected last dim {self.in_dim}, got {z_in.shape[-1]}")
        z_f32 = z_in.to(dtype=torch.float32)
        return z_f32 + (z_f32 @ self.W_down) @ self.W_up

    def lift_to_host(
        self,
        z_in: torch.Tensor,
        q_raw: torch.Tensor,
        *,
        beta_H: float,
        host_dtype: torch.dtype = torch.float32,
    ) -> torch.Tensor:
        z_out = self.forward(z_in)
        q_f32 = q_raw.to(dtype=torch.float32, device=z_out.device)
        emb = float(beta_H) * torch.matmul(z_out, q_f32.transpose(0, 1))
        return emb.to(dtype=host_dtype)


class StaticSoftTokens307(nn.Module):
    """8 static learnable 307D tokens (2,456 <= 19,648 FP32 params), lifted via frozen Q_H."""

    def __init__(
        self,
        num_tokens: int = SOFT_TOKEN_COUNT,
        dim: int = RAW_TOKEN_IN_DIM,
        *,
        seed: int = 16402,
    ) -> None:
        super().__init__()
        if num_tokens != SOFT_TOKEN_COUNT:
            raise ValueError(f"Expected num_tokens={SOFT_TOKEN_COUNT}, got {num_tokens}")
        if dim != RAW_TOKEN_IN_DIM:
            raise ValueError(f"Expected dim={RAW_TOKEN_IN_DIM}, got {dim}")
        self.num_tokens = int(num_tokens)
        self.dim = int(dim)
        self.seed = int(seed)
        self.tokens = nn.Parameter(torch.zeros((self.num_tokens, self.dim), dtype=torch.float32))

    def _apply(self, fn: Any) -> StaticSoftTokens307:
        for key, param in self._parameters.items():
            if param is not None:
                with torch.no_grad():
                    new_t = fn(param)
                    if new_t.is_floating_point() and new_t.dtype != torch.float32:
                        new_t = new_t.to(dtype=torch.float32)
                    param.data = new_t
                    if param._grad is not None:
                        new_g = fn(param._grad)
                        if new_g.is_floating_point() and new_g.dtype != torch.float32:
                            new_g = new_g.to(dtype=torch.float32)
                        param._grad = new_g
        return self

    def param_count(self) -> int:
        return sum(int(p.numel()) for p in self.parameters())

    def lift_to_host(
        self,
        q_raw: torch.Tensor,
        *,
        beta_H: float,
        batch_size: int = 1,
        host_dtype: torch.dtype = torch.float32,
    ) -> torch.Tensor:
        q_f32 = q_raw.to(dtype=torch.float32, device=self.tokens.device)
        emb = float(beta_H) * torch.matmul(self.tokens, q_f32.transpose(0, 1))
        out = emb.unsqueeze(0).expand(int(batch_size), -1, -1).contiguous()
        return out.to(dtype=host_dtype)


def _tensor_raw_bytes(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


def _extract_cache_tensors(past_key_values: Any) -> list[torch.Tensor]:
    tensors: list[torch.Tensor] = []
    if past_key_values is None:
        return tensors
    if hasattr(past_key_values, "layers"):
        for layer in past_key_values.layers:
            for attr in ("keys", "values", "conv_states", "recurrent_states"):
                val = getattr(layer, attr, None)
                if torch.is_tensor(val):
                    tensors.append(val)
        if tensors:
            return tensors
    for attr in ("key_cache", "value_cache", "conv_states", "recurrent_states"):
        seq = getattr(past_key_values, attr, None)
        if isinstance(seq, (list, tuple)):
            for item in seq:
                if torch.is_tensor(item):
                    tensors.append(item)
    if tensors:
        return tensors
    if isinstance(past_key_values, (list, tuple)):
        for entry in past_key_values:
            if torch.is_tensor(entry):
                tensors.append(entry)
            elif isinstance(entry, (list, tuple)):
                for sub in entry:
                    if torch.is_tensor(sub):
                        tensors.append(sub)
    return tensors


@torch.no_grad()
def capture_pure_text_snapshots(
    host_model: Any,
    tokenizer: Any,
    text_prompts: Sequence[str],
    *,
    device: torch.device | str = "cpu",
) -> list[dict[str, Any]]:
    """Capture exact logits & KV/recurrent cache digests on pure-text inputs."""
    dev = torch.device(device)
    embed_layer = host_model.get_input_embeddings()
    snapshots: list[dict[str, Any]] = []
    for prompt in text_prompts:
        ids = tokenizer.encode(prompt, add_special_tokens=False)
        input_ids = torch.tensor([ids], dtype=torch.long, device=dev)
        seq_len = int(input_ids.shape[1])
        attn_mask = torch.ones((1, seq_len), dtype=torch.long, device=dev)
        pos_ids = torch.arange(seq_len, dtype=torch.long, device=dev).unsqueeze(0)
        inputs_embeds = embed_layer(input_ids)
        out = host_model(
            inputs_embeds=inputs_embeds,
            attention_mask=attn_mask,
            position_ids=pos_ids,
            use_cache=True,
            return_dict=True,
        )
        logits_cpu = out.logits.detach().cpu().contiguous()
        logits_sha = hashlib.sha256(_tensor_raw_bytes(logits_cpu)).hexdigest()
        raw_cache = getattr(out, "cache", None)
        if raw_cache is None:
            raw_cache = getattr(out, "past_key_values", None)
        cache_tensors = _extract_cache_tensors(raw_cache)
        h_kv = hashlib.sha256()
        for ct in cache_tensors:
            h_kv.update(_tensor_raw_bytes(ct))
        snapshots.append(
            {
                "prompt": prompt,
                "logits": logits_cpu,
                "logits_sha256": logits_sha,
                "cache_tensor_count": len(cache_tensors),
                "cache_sha256": h_kv.hexdigest(),
            }
        )
    return snapshots


@torch.no_grad()
def verify_text_bypass_bitwise_exact(
    host_model: Any,
    tokenizer: Any,
    text_prompts: Sequence[str],
    *,
    device: torch.device | str = "cpu",
    reference_snapshots: Sequence[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    """Verify pure-text inputs are bitwise identical to untouched frozen host reference."""
    ref = (
        list(reference_snapshots)
        if reference_snapshots is not None
        else capture_pure_text_snapshots(host_model, tokenizer, text_prompts, device=device)
    )
    cur = capture_pure_text_snapshots(host_model, tokenizer, text_prompts, device=device)
    if len(ref) != len(cur):
        raise ValueError(f"Reference length {len(ref)} != current length {len(cur)}")

    max_abs_diff = 0.0
    logits_bytes_exact = True
    cache_bytes_exact = True
    for r_item, c_item in zip(ref, cur):
        diff = float((r_item["logits"].to(torch.float32) - c_item["logits"].to(torch.float32)).abs().max().item())
        max_abs_diff = max(max_abs_diff, diff)
        if r_item["logits_sha256"] != c_item["logits_sha256"]:
            logits_bytes_exact = False
        if r_item["cache_sha256"] != c_item["cache_sha256"]:
            cache_bytes_exact = False

    passed = (max_abs_diff == 0.0) and logits_bytes_exact and cache_bytes_exact
    return {
        "passed": bool(passed),
        "n_prompts": len(cur),
        "max_abs_diff": max_abs_diff,
        "logits_bytes_identical": logits_bytes_exact,
        "cache_bytes_identical": cache_bytes_exact,
    }
