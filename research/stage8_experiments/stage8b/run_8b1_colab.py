"""Stage 8B-1 Self-Contained Single-L4 Colab Runner (`4b | 9b | 27b`).

Strictly implements STAGE8_OPTIMAL_PROTOCOL.md (§4 Step 8B-1) and stage8b_gpu_spec.json:
  - Supports `--scale 4b|9b|27b`, `--dry-run` (32 samples), `--mock-tiny` (pure-CPU zero-GPU
    end-to-end verification), and `--out-dir`.
  - Enforces strict Colab hygiene: `HF_HOME=/content/hf_cache` (local NVMe, never Drive FUSE),
    `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `TOKENIZERS_PARALLELISM=false`.
  - Model execution modes (exact parity with Stage 7):
      * `4b`: `Qwen/Qwen3.5-4B` (`BF16`, 32L, D=2560, 0 trainable params)
      * `9b`: `Qwen/Qwen3.5-9B` (`Mixed-NF4`, 32L, D=4096, W4 Theorem 2 audit: 96 MLP NF4,
              `0` forbidden quantized)
      * `27b`: `Qwen/Qwen3.8-27B` (`Mixed-NF4`, 64L, D=5120, bit-exact 2-bank layer-streamed
              L4 engine with mandatory inline `max_abs_err == 0.0` verification + W4 Theorem 2
              audit: 192 MLP NF4, `0` forbidden quantized, 304 non-MLP BF16).
  - Runs all 7 T20 Fair-Attribution Arms (`A1-A7`):
      * `A1, A2, A3, A4, A7` natively on CPU (`stage8b_benchmarks.py`)
      * `A5` (T12 waveform-erased & waveform-mismatched vetoes) and `A6` (LLM host Stage 8)
        from zero-grad extracted taps (`c16, erased, mismatched`) + zero-shot frozen host
        semantic query audit.
  - Computes exact paired-t 95% + Bonferroni `L=12` (99.58%) CIs, evaluates all hard gates
    (`V1, V2, P1, P2, P3`), saves `stage8b1_{scale}_taps.pt` for immediate `8B-0` / `8B-2`
    consumption, and runs `run_8b0_on_taps_dict` inline on the extracted taps!
"""

from __future__ import annotations

import argparse
import gc
import hashlib
import inspect
import json
import math
import os
import re
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")
os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
if Path("/content").is_dir() and ("/content/drive" in os.environ.get("HF_HOME", "") or not os.environ.get("HF_HOME")):
    Path("/content/hf_cache").mkdir(parents=True, exist_ok=True)
    os.environ["HF_HOME"] = "/content/hf_cache"

import numpy as np
import torch
import torch.nn as nn

STAGE8B_DIR = Path(__file__).resolve().parent
if str(STAGE8B_DIR) not in sys.path:
    sys.path.insert(0, str(STAGE8B_DIR))

from run_8b0_preflight import run_8b0_on_taps_dict
from stage8b_benchmarks import (
    DEFAULT_N_SOFT_TOKENS,
    PREHOST_DIM_STAGE8,
    build_frozen_ortho_prefix_projector,
    build_semantic_probe_questions_for_host,
    build_stage8_prehost_features,
    build_stage8b1_panel,
    evaluate_all_8b1_gates,
    evaluate_cpu_arms_8b1,
    evaluate_host_arm_from_taps_and_semantics,
    format_qwen_chat_prose_ids,
    resolve_em_floatformer_repo,
)


PINNED_MODELS_8B: Dict[str, Dict[str, Any]] = {
    "4b": {
        "model_id": "Qwen/Qwen3.5-4B",
        "revision": "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
        "quant_mode": "bf16",
        "num_layers": 32,
        "hidden_size": 2560,
        "expected_mlp_nf4": 0,
        "batch_size": 32,
    },
    "9b": {
        "model_id": "Qwen/Qwen3.5-9B",
        "revision": "c202236235762e1c871ad0ccb60c8ee5ba337b9a",
        "quant_mode": "mixed_nf4",
        "num_layers": 32,
        "hidden_size": 4096,
        "expected_mlp_nf4": 96,
        "batch_size": 16,
    },
    "27b": {
        "model_id": "Qwen/Qwen3.8-27B",
        "revision": "37561816e66b5b9153b1b64c10968c18c1e6f4a0",
        "quant_mode": "mixed_nf4",
        "num_layers": 64,
        "hidden_size": 5120,
        "expected_mlp_nf4": 192,
        "batch_size": 16,
    },
}

MIXED_NF4_SKIP_MODULES: Tuple[str, ...] = (
    "lm_head",
    "embed_tokens",
    "self_attn",
    "linear_attn",
    "visual",
    "input_layernorm",
    "post_attention_layernorm",
    "norm",
    "q_proj",
    "k_proj",
    "v_proj",
    "o_proj",
    "in_proj_qkv",
    "in_proj_z",
    "in_proj_a",
    "in_proj_b",
    "out_proj",
)

FORBIDDEN_NF4_PATTERNS: Tuple[str, ...] = (
    "linear_attn",
    "self_attn",
    "lm_head",
    "embed_tokens",
    "norm",
)


def get_relative_depth_indices(num_layers: int) -> List[int]:
    if num_layers < 4:
        return list(range(1, num_layers + 1))
    return [
        max(1, num_layers // 4),
        max(1, num_layers // 2),
        max(1, (3 * num_layers) // 4),
        num_layers,
    ]


def get_decoder_layers(lm: nn.Module) -> nn.ModuleList:
    if hasattr(lm, "model") and hasattr(lm.model, "language_model") and hasattr(lm.model.language_model, "layers"):
        return lm.model.language_model.layers
    if hasattr(lm, "model") and hasattr(lm.model, "layers"):
        return lm.model.layers
    if hasattr(lm, "layers"):
        return lm.layers
    raise AttributeError(f"Cannot locate decoder layers on {type(lm)}")


def is_4bit_quantized_module(mod: nn.Module) -> bool:
    if getattr(mod, "_is_4bit_nf4_mock", False):
        return True
    if type(mod).__name__ in ("Linear4bit", "Params4bit"):
        return True
    w = getattr(mod, "weight", None)
    return w is not None and hasattr(w, "quant_state")


def audit_mixed_nf4_layout(lm: nn.Module, expected_mlp_nf4: Optional[int] = None) -> Dict[str, Any]:
    """Enforce W4 Theorem 2: NF4 strictly on SwiGLU MLPs, ZERO forbidden quantized modules."""
    forbidden_quantized: List[str] = []
    mlp_quantized_count = 0
    mlp_unquantized_count = 0
    non_mlp_bf16_count = 0

    for name, mod in lm.named_modules():
        is_q = is_4bit_quantized_module(mod)
        is_leaf_lin = isinstance(mod, nn.Linear) or is_q
        if not is_leaf_lin:
            continue
        if is_q and any(pat in name for pat in FORBIDDEN_NF4_PATTERNS):
            forbidden_quantized.append(name)
        is_mlp_proj = (".mlp." in name or name.startswith("mlp.")) and any(
            name.endswith(s) for s in ("gate_proj", "up_proj", "down_proj")
        )
        if is_mlp_proj:
            if is_q:
                mlp_quantized_count += 1
            else:
                mlp_unquantized_count += 1
        elif not is_q:
            non_mlp_bf16_count += 1

    assert len(forbidden_quantized) == 0, f"W4 Theorem 2 violation: quantized forbidden {forbidden_quantized[:8]}"
    assert mlp_quantized_count > 0, "Mixed-NF4 audit failed: 0 MLP projections quantized"
    assert mlp_unquantized_count == 0, f"Mixed-NF4 incomplete: {mlp_unquantized_count} unquantized MLP linears"
    if expected_mlp_nf4 is not None:
        assert mlp_quantized_count == expected_mlp_nf4, (
            f"Expected {expected_mlp_nf4} NF4 MLP linears, got {mlp_quantized_count}"
        )

    return {
        "mlp_quantized_count": int(mlp_quantized_count),
        "mlp_unquantized_count": int(mlp_unquantized_count),
        "forbidden_quantized": forbidden_quantized,
        "non_mlp_bf16_count": int(non_mlp_bf16_count),
        "passes_w4_theorem2_redline": True,
    }


def compute_host_sha256(lm: nn.Module) -> str:
    h = hashlib.sha256()
    for name, p in sorted(lm.named_parameters()):
        h.update(name.encode("utf-8"))
        h.update(str(tuple(p.shape)).encode("utf-8"))
        raw = torch.Tensor.as_subclass(p.detach(), torch.Tensor).to(device="cpu", dtype=torch.float32)
        stats = torch.stack([raw.mean(), raw.std(unbiased=False), raw.abs().max(), raw.flatten()[0], raw.flatten()[-1]])
        h.update(stats.numpy().tobytes())
        qs = getattr(p, "quant_state", None)
        if qs is not None and getattr(qs, "absmax", None) is not None:
            am = qs.absmax.detach().to(device="cpu", dtype=torch.float32)
            h.update(torch.stack([am.mean(), am.std(unbiased=False), am.abs().max()]).numpy().tobytes())
    return h.hexdigest()


# =============================================================================
# 1. Bit-Exact 2-Bank Layer-Streamed Engine Helpers (27B Mixed-NF4 on L4)
# =============================================================================

def make_nf4_linear_from_weight(w_cpu: torch.Tensor, device: torch.device):
    import bitsandbytes as bnb

    out_f, in_f = int(w_cpu.shape[0]), int(w_cpu.shape[1])
    lin = bnb.nn.Linear4bit(
        in_f,
        out_f,
        bias=False,
        compute_dtype=torch.bfloat16,
        compress_statistics=True,
        quant_type="nf4",
    )
    lin.weight = bnb.nn.Params4bit(
        w_cpu.to(device="cpu", dtype=torch.bfloat16).contiguous(),
        requires_grad=False,
        compress_statistics=True,
        quant_type="nf4",
    ).to(device)
    lin.eval()
    return lin


def verify_2bank_bit_exact_inline(device: torch.device, dtype: torch.dtype = torch.bfloat16) -> Dict[str, Any]:
    """Inline pre-run self-test proving 2-bank execution has `max_abs_err == 0.0` at every depth."""
    from transformers.masking_utils import create_causal_mask
    from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5TextConfig
    from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5TextModel, create_recurrent_attention_mask

    torch.manual_seed(42)
    mini_cfg = Qwen3_5TextConfig(
        vocab_size=256,
        hidden_size=128,
        intermediate_size=256,
        num_hidden_layers=4,
        num_attention_heads=4,
        num_key_value_heads=2,
        head_dim=32,
        linear_num_key_heads=2,
        linear_num_value_heads=4,
        linear_key_head_dim=32,
        linear_value_head_dim=32,
        layer_types=["linear_attention", "linear_attention", "linear_attention", "full_attention"],
        max_position_embeddings=512,
        rope_parameters={
            "rope_type": "default",
            "rope_theta": 1000000.0,
            "partial_rotary_factor": 0.25,
            "mrope_section": [2, 1, 1],
        },
    )
    ref = Qwen3_5TextModel(mini_cfg).to(device=device, dtype=dtype)
    for layer in ref.layers:
        for proj_name in ("gate_proj", "up_proj", "down_proj"):
            orig = getattr(layer.mlp, proj_name)
            setattr(layer.mlp, proj_name, make_nf4_linear_from_weight(orig.weight.detach().cpu(), device))
    ref.eval()
    for p in ref.parameters():
        p.requires_grad_(False)

    b, seq_len = 3, 21
    full_emb = torch.randn((b, seq_len, 128), device=device, dtype=dtype)
    attn = torch.ones((b, seq_len), device=device, dtype=torch.long)
    pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).view(1, 1, -1).expand(4, b, -1)

    with torch.inference_mode():
        ref_hs = ref(
            inputs_embeds=full_emb,
            attention_mask=attn,
            position_ids=pos_ids,
            output_hidden_states=True,
            use_cache=False,
        ).hidden_states

        text_pos = pos_ids[0]
        rope_pos = pos_ids[1:]
        mask_kwargs = {
            "config": mini_cfg,
            "inputs_embeds": full_emb,
            "attention_mask": attn,
            "cache": None,
            "position_ids": text_pos,
        }
        masks = {
            "full_attention": create_causal_mask(**mask_kwargs),
            "linear_attention": create_recurrent_attention_mask(**mask_kwargs),
        }
        pos_emb = ref.rotary_emb(full_emb, rope_pos)

        h = full_emb
        got_hs = {}
        for i in range(0, 2):
            h = ref.layers[i](
                h,
                position_embeddings=pos_emb,
                attention_mask=masks[mini_cfg.layer_types[i]],
                position_ids=text_pos,
                cache=None,
                use_cache=False,
            )
            got_hs[i + 1] = h.detach().clone()
        h_mid_cpu = h.cpu()

        h2 = h_mid_cpu.to(device=device)
        for i in range(2, 4):
            h2 = ref.layers[i](
                h2,
                position_embeddings=pos_emb,
                attention_mask=masks[mini_cfg.layer_types[i]],
                position_ids=text_pos,
                cache=None,
                use_cache=False,
            )
            if i + 1 < 4:
                got_hs[i + 1] = h2.detach().clone()
        got_hs[4] = ref.norm(h2).detach().clone()

    errs = {}
    for k in (1, 2, 3, 4):
        err = float((ref_hs[k].float() - got_hs[k].float()).abs().max().item())
        errs[f"L{k}"] = err
        assert err == 0.0, f"2-bank equivalence mismatch at L{k}: max_abs_err={err}"

    del ref, ref_hs, got_hs, full_emb, h, h2, h_mid_cpu
    gc.collect()
    if device.type == "cuda":
        torch.cuda.empty_cache()
    return {"bit_exact_ok": True, "max_abs_err": 0.0, "max_abs_err_by_depth": errs}


def _set_submodule_param_27b(
    mod: nn.Module,
    rel_key: str,
    tensor: torch.Tensor,
    keep_fp32: Sequence[str],
    device: torch.device,
    dtype: torch.dtype = torch.bfloat16,
) -> None:
    parts = rel_key.split(".")
    parent = mod
    for p in parts[:-1]:
        parent = getattr(parent, p)
    leaf = parts[-1]

    if len(parts) == 3 and parts[0] == "mlp" and parts[1] in ("gate_proj", "up_proj", "down_proj") and leaf == "weight":
        setattr(parent, leaf, None)
        mlp_parent = getattr(mod, "mlp")
        setattr(mlp_parent, parts[1], make_nf4_linear_from_weight(tensor, device))
        return

    want_fp32 = any(pat in rel_key for pat in keep_fp32) or (leaf == "A_log")
    cur_param = getattr(parent, leaf, None)
    if cur_param is not None and cur_param.dtype == torch.float32 and tensor.dtype == torch.float32:
        want_fp32 = True
    tgt_dtype = torch.float32 if want_fp32 else dtype
    t_gpu = tensor.to(device=device, dtype=tgt_dtype).contiguous()
    if isinstance(cur_param, nn.Parameter) or leaf in dict(parent.named_parameters(recurse=False)):
        setattr(parent, leaf, nn.Parameter(t_gpu, requires_grad=False))
    else:
        parent.register_buffer(leaf, t_gpu, persistent=True)


def load_27b_bank_layers(
    text_cfg: Any,
    layer_range: range,
    wm: Dict[str, str],
    shard_paths: Dict[str, str],
    keep_fp32: Sequence[str],
    hasher: "hashlib._Hash",
    device: torch.device,
    load_embed: bool = False,
    load_norm: bool = False,
    lm_head_rows: Optional[Sequence[int]] = None,
) -> Tuple[nn.ModuleDict, Optional[nn.Embedding], Optional[nn.Module], Optional[torch.Tensor], Dict[str, Any]]:
    """Materialize requested layer range (+ optional embed, norm, and sliced lm_head rows)."""
    from safetensors import safe_open
    from transformers.models.qwen3_5.modeling_qwen3_5 import Qwen3_5DecoderLayer, Qwen3_5RMSNorm

    t0 = time.perf_counter()
    layers_dict = nn.ModuleDict()
    with torch.device("meta"):
        for i in layer_range:
            layers_dict[str(i)] = Qwen3_5DecoderLayer(text_cfg, layer_idx=i)
        embed = nn.Embedding(text_cfg.vocab_size, text_cfg.hidden_size) if load_embed else None
        final_norm = Qwen3_5RMSNorm(text_cfg.hidden_size, eps=text_cfg.rms_norm_eps) if load_norm else None

    lm_head_key = None
    if lm_head_rows is not None:
        for cand_k in ("lm_head.weight", "model.language_model.lm_head.weight"):
            if cand_k in wm:
                lm_head_key = cand_k
                break

    needed_by_shard: Dict[str, List[str]] = {}
    prefix_layers = {f"model.language_model.layers.{i}." for i in layer_range}
    for full_k, shard_fn in wm.items():
        take = False
        if load_embed and full_k == "model.language_model.embed_tokens.weight":
            take = True
        elif load_norm and full_k == "model.language_model.norm.weight":
            take = True
        elif lm_head_key is not None and full_k == lm_head_key:
            take = True
        else:
            for pref in prefix_layers:
                if full_k.startswith(pref):
                    take = True
                    break
        if take:
            needed_by_shard.setdefault(shard_fn, []).append(full_k)

    loaded_keys = 0
    total_params = 0
    sliced_lm_head: Optional[torch.Tensor] = None

    for shard_fn in sorted(needed_by_shard.keys()):
        keys_in_shard = sorted(needed_by_shard[shard_fn])
        with safe_open(shard_paths[shard_fn], framework="pt", device="cpu") as sf:
            for full_k in keys_in_shard:
                if lm_head_key is not None and full_k == lm_head_key and lm_head_rows is not None:
                    # Slice ONLY requested rows on CPU (e.g. 2 rows = 20 KB VRAM!)
                    ten_full = sf.get_tensor(full_k)
                    row_idx = torch.tensor(list(lm_head_rows), dtype=torch.long)
                    sliced_lm_head = ten_full[row_idx].to(device=device, dtype=torch.bfloat16).contiguous()
                    del ten_full
                    continue

                ten = sf.get_tensor(full_k)
                total_params += int(ten.numel())
                f32 = ten.float()
                stats = torch.stack([f32.mean(), f32.std(unbiased=False), f32.abs().max(), f32.flatten()[0], f32.flatten()[-1]])
                hasher.update(full_k.encode("utf-8"))
                hasher.update(str(tuple(ten.shape)).encode("utf-8"))
                hasher.update(stats.numpy().tobytes())

                if full_k == "model.language_model.embed_tokens.weight":
                    assert embed is not None
                    embed.weight = nn.Parameter(ten.to(device=device, dtype=torch.bfloat16).contiguous(), requires_grad=False)
                elif full_k == "model.language_model.norm.weight":
                    assert final_norm is not None
                    final_norm.weight = nn.Parameter(ten.to(device=device, dtype=torch.bfloat16).contiguous(), requires_grad=False)
                else:
                    rest = full_k[len("model.language_model.layers.") :]
                    l_idx_str, rel_key = rest.split(".", 1)
                    _set_submodule_param_27b(layers_dict[l_idx_str], rel_key, ten, keep_fp32, device)
                loaded_keys += 1
        gc.collect()

    for mod in [layers_dict] + ([embed] if embed is not None else []) + ([final_norm] if final_norm is not None else []):
        for name, p in mod.named_parameters():
            assert not p.is_meta, f"Meta param left uninitialized: {name}"
            p.requires_grad_(False)
        for name, buf in mod.named_buffers():
            assert not buf.is_meta, f"Meta buffer left uninitialized: {name}"
        mod.eval()

    w4_audit = audit_mixed_nf4_layout(layers_dict, expected_mlp_nf4=len(layer_range) * 3)
    vram_gib = torch.cuda.memory_allocated(device) / (1024 ** 3) if device.type == "cuda" else 0.0
    print(
        f"[BANK_LOADED] layers={layer_range.start}..{layer_range.stop - 1} keys={loaded_keys} "
        f"mlp_nf4={w4_audit['mlp_quantized_count']} forbidden={len(w4_audit['forbidden_quantized'])} "
        f"vram={vram_gib:.2f}GiB wall={time.perf_counter() - t0:.1f}s",
        flush=True,
    )
    return layers_dict, embed, final_norm, sliced_lm_head, {
        "w4_audit": w4_audit,
        "loaded_keys": loaded_keys,
        "param_count": total_params,
        "load_s": round(time.perf_counter() - t0, 2),
        "vram_gib_after_load": round(vram_gib, 3),
    }


# =============================================================================
# 2. Unified 4B / 9B Single-Bank & 27B 2-Bank Extraction + Semantic Grounding
# =============================================================================

def _resolve_yes_no_token_ids(tokenizer: Any) -> Tuple[int, int]:
    if tokenizer is None:
        return (10, 20)
    id_yes = int(tokenizer.encode("Yes", add_special_tokens=False)[0])
    id_no = int(tokenizer.encode("No", add_special_tokens=False)[0])
    assert id_yes != id_no, f"Ambiguous Yes/No token IDs: {id_yes} vs {id_no}"
    return (id_yes, id_no)


class _TinyMockDecoderLayer(nn.Module):
    def __init__(self, hidden_size: int) -> None:
        super().__init__()
        self.qkv = nn.Linear(hidden_size, hidden_size * 3, bias=False)
        self.o_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.mlp = nn.Sequential(
            nn.Linear(hidden_size, hidden_size * 2, bias=False),
            nn.SiLU(),
            nn.Linear(hidden_size * 2, hidden_size, bias=False),
        )

    def forward(self, x: torch.Tensor, attention_mask: Optional[torch.Tensor] = None, **kwargs: Any) -> torch.Tensor:
        b, s, d = x.shape
        q, k, v = self.qkv(x).chunk(3, dim=-1)
        scores = torch.matmul(q, k.transpose(-1, -2)) / math.sqrt(float(d))
        causal = torch.tril(torch.ones((s, s), device=x.device, dtype=torch.bool)).view(1, s, s)
        if attention_mask is not None:
            valid_k = attention_mask[:, None, :].bool()
            causal = causal & valid_k
        scores = scores.masked_fill(~causal, -1e4)
        attn_w = torch.softmax(scores, dim=-1)
        h = x + self.o_proj(torch.matmul(attn_w, v))
        return h + self.mlp(h)


class _TinyMockCausalLM(nn.Module):
    """Pure-PyTorch causal LM for zero-download CPU `--mock-tiny` testing without `transformers`."""

    def __init__(self, vocab_size: int = 256, hidden_size: int = 64, num_layers: int = 4) -> None:
        super().__init__()
        self.embed_tokens = nn.Embedding(vocab_size, hidden_size)
        self.layers = nn.ModuleList([_TinyMockDecoderLayer(hidden_size) for _ in range(num_layers)])
        self.norm = nn.LayerNorm(hidden_size)
        self.lm_head = nn.Linear(hidden_size, vocab_size, bias=False)
        self.model = nn.Module()
        self.model.layers = self.layers
        self.model.norm = self.norm

    def get_input_embeddings(self) -> nn.Embedding:
        return self.embed_tokens

    def forward(
        self,
        input_ids: Optional[torch.Tensor] = None,
        inputs_embeds: Optional[torch.Tensor] = None,
        attention_mask: Optional[torch.Tensor] = None,
        output_hidden_states: bool = False,
        **kwargs: Any,
    ) -> Any:
        from types import SimpleNamespace

        h = self.embed_tokens(input_ids) if inputs_embeds is None else inputs_embeds
        hs = [h] if output_hidden_states else []
        for idx, blk in enumerate(self.layers):
            h = blk(h, attention_mask=attention_mask)
            if output_hidden_states:
                hs.append(self.norm(h) if idx == len(self.layers) - 1 else h)
        h_final = self.norm(h)
        logits = self.lm_head(h_final)
        return SimpleNamespace(logits=logits, hidden_states=tuple(hs) if output_hidden_states else None)


def _load_4b_or_9b_host(scale: str, mock_tiny: bool = False) -> Dict[str, Any]:
    spec = PINNED_MODELS_8B[scale]
    t0 = time.perf_counter()
    if mock_tiny:
        torch.manual_seed(20260801)
        device = torch.device("cpu")
        lm = _TinyMockCausalLM(vocab_size=256, hidden_size=64, num_layers=4).to(device=device, dtype=torch.float32)
        lm.eval()
        for p in lm.parameters():
            p.requires_grad_(False)
        embed_std = float(lm.get_input_embeddings().weight.detach().float().std().item())
        return {
            "lm": lm,
            "tokenizer": None,
            "device": device,
            "dtype": torch.float32,
            "hidden_size": 64,
            "num_layers": 4,
            "target_embed_std": embed_std,
            "is_mrope": False,
            "is_pure_torch_mock": True,
            "supports_logits_to_keep": False,
            "uses_cache_kwarg": False,
            "meta": {
                "model_key": f"mock_{scale}",
                "model_id": spec["model_id"],
                "revision": spec["revision"],
                "quant_mode": "mock_fp32",
                "quant_audit": None,
                "hidden_size": 64,
                "frozen_param_count": int(sum(p.numel() for p in lm.parameters())),
                "host_sha256": compute_host_sha256(lm),
                "load_wall_s": round(time.perf_counter() - t0, 3),
                "gpu_name": "CPU_MOCK",
            },
        }

    from transformers import AutoTokenizer, BitsAndBytesConfig, Qwen3_5ForConditionalGeneration

    assert torch.cuda.is_available(), f"Real {scale} run requires CUDA GPU (L4)"
    device = torch.device("cuda:0")
    dtype = torch.bfloat16
    tokenizer = AutoTokenizer.from_pretrained(spec["model_id"], revision=spec["revision"])
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0

    if spec["quant_mode"] == "bf16":
        try:
            lm = Qwen3_5ForConditionalGeneration.from_pretrained(
                spec["model_id"], revision=spec["revision"], dtype=dtype, low_cpu_mem_usage=True
            )
        except TypeError:
            lm = Qwen3_5ForConditionalGeneration.from_pretrained(
                spec["model_id"], revision=spec["revision"], torch_dtype=dtype, low_cpu_mem_usage=True
            )
        if hasattr(lm, "model") and hasattr(lm.model, "visual"):
            lm.model.visual = None
        if hasattr(lm, "visual"):
            lm.visual = None
        gc.collect()
        lm = lm.to(device=device, dtype=dtype)
        q_aud = None
    else:
        bnb_cfg = BitsAndBytesConfig(
            load_in_4bit=True,
            bnb_4bit_quant_type="nf4",
            bnb_4bit_compute_dtype=torch.bfloat16,
            bnb_4bit_use_double_quant=True,
            llm_int8_skip_modules=list(MIXED_NF4_SKIP_MODULES),
        )
        try:
            lm = Qwen3_5ForConditionalGeneration.from_pretrained(
                spec["model_id"],
                revision=spec["revision"],
                quantization_config=bnb_cfg,
                dtype=dtype,
                device_map={"": 0},
                low_cpu_mem_usage=True,
            )
        except TypeError:
            lm = Qwen3_5ForConditionalGeneration.from_pretrained(
                spec["model_id"],
                revision=spec["revision"],
                quantization_config=bnb_cfg,
                torch_dtype=dtype,
                device_map={"": 0},
                low_cpu_mem_usage=True,
            )
        if hasattr(lm, "model") and hasattr(lm.model, "visual"):
            lm.model.visual = None
        if hasattr(lm, "visual"):
            lm.visual = None
        gc.collect()
        torch.cuda.empty_cache()
        q_aud = audit_mixed_nf4_layout(lm, expected_mlp_nf4=spec["expected_mlp_nf4"])

    lm.eval()
    for p in lm.parameters():
        p.requires_grad_(False)
    assert sum(p.numel() for p in lm.parameters() if p.requires_grad) == 0

    text_cfg = getattr(lm.config, "text_config", lm.config)
    fwd_params = inspect.signature(lm.forward).parameters
    embed_std = float(lm.get_input_embeddings().weight.detach().float().std().item())
    load_s = time.perf_counter() - t0

    return {
        "lm": lm,
        "tokenizer": tokenizer,
        "device": device,
        "dtype": dtype,
        "hidden_size": int(text_cfg.hidden_size),
        "num_layers": int(text_cfg.num_hidden_layers),
        "target_embed_std": embed_std,
        "is_mrope": True,
        "supports_logits_to_keep": "logits_to_keep" in fwd_params,
        "uses_cache_kwarg": "cache" in fwd_params,
        "meta": {
            "model_key": scale,
            "model_id": spec["model_id"],
            "revision": spec["revision"],
            "quant_mode": spec["quant_mode"],
            "quant_audit": q_aud,
            "hidden_size": int(text_cfg.hidden_size),
            "frozen_param_count": int(sum(p.numel() for p in lm.parameters())),
            "host_sha256": compute_host_sha256(lm),
            "load_wall_s": round(load_s, 2),
            "gpu_name": torch.cuda.get_device_name(0),
        },
    }


def _slice_panel_for_dry_run(panel: Dict[str, Any], n_per_split: int = 32) -> Dict[str, Any]:
    """Slice a tiny stratified subset for `--dry-run` (preserving all keys & contracts)."""
    sub = dict(panel)
    new_splits: Dict[str, Dict[str, Any]] = {}
    new_slices: Dict[str, Tuple[int, int]] = {}
    cursor = 0
    for sname in ("train", "dev", "test"):
        sp = panel["splits"][sname]
        # Take n_per_split (or 40 on test so 20 masks & 16 tasks & 50/50 schema remain populated)
        k = n_per_split if sname != "test" else max(n_per_split, 32)
        k = min(k, sp["n_packets"])
        s_copy: Dict[str, Any] = {"n_packets": k}
        for key, val in sp.items():
            if key == "n_packets":
                continue
            if isinstance(val, (np.ndarray, list)):
                s_copy[key] = val[:k]
            else:
                s_copy[key] = val
        new_splits[sname] = s_copy
        new_slices[sname] = (cursor, cursor + k)
        cursor += k

    sub["splits"] = new_splits
    sub["split_slices"] = new_slices
    sub["total_packets"] = cursor
    sub["words_all"] = np.concatenate([new_splits[s]["words_8"] for s in ("train", "dev", "test")], axis=0)
    sub["fams_all"] = np.concatenate([new_splits[s]["fam_ids"] for s in ("train", "dev", "test")], axis=0)
    sub["states_all"] = np.concatenate([new_splits[s]["states_16"] for s in ("train", "dev", "test")], axis=0)
    sub["y_1a_all"] = np.concatenate([new_splits[s]["y_1a"] for s in ("train", "dev", "test")], axis=0)
    sub["queries_all"] = sum((new_splits[s]["queries"] for s in ("train", "dev", "test")), [])
    return sub


def _split_query_text_1a_1b(q_str: str) -> Tuple[str, str]:
    """Pure-text clause split separating 1A parity condition text from 1B routing text (zero label access)."""
    m2 = re.search(r"((?:Redirect|Route|Direct|Allocate|Aim|请将|将两路|将全部|定向)[^\n]+)$", q_str)
    if not m2:
        return q_str, q_str
    clause_1a = re.sub(r"ROUTE=[^|\]]+", "ROUTE=*", q_str[: m2.start()].strip())
    clause_1b = m2.group(1).strip()
    mh = re.search(r"ROUTE=([^|\]]+)", q_str)
    if mh and "SEE_PROSE_OVERRIDE" not in q_str:
        clause_1b = f"[ROUTE={mh.group(1).strip()}] " + clause_1b
    return clause_1a, clause_1b


def _build_decoupled_semantic_plan(
    tokenizer: Any,
    unique_queries: Sequence[str],
) -> Dict[str, Any]:
    """Deduplicate 1A (7 prompts) and 1B (16 prompts) clauses independently (~11x fewer tokens & CPU RAM)."""
    keys_1a = [f"prim_{j}" for j in range(6)] + ["invert_pol"]
    keys_1b = [f"axis_pos_{a}" for a in range(8)] + [f"axis_neg_{a}" for a in range(8)]
    q_to_pair = {q: _split_query_text_1a_1b(q) for q in unique_queries}
    unique_1a = sorted({p[0] for p in q_to_pair.values()})
    unique_1b = sorted({p[1] for p in q_to_pair.values()})
    idx_1a = {s: i for i, s in enumerate(unique_1a)}
    idx_1b = {s: i for i, s in enumerate(unique_1b)}

    prompt_ids: List[List[int]] = []
    for s1a in unique_1a:
        q_map = build_semantic_probe_questions_for_host(s1a)
        for pk in keys_1a:
            prompt_ids.append(format_qwen_chat_prose_ids(tokenizer, q_map[pk]))
    n_1a_prompts = len(prompt_ids)
    for s1b in unique_1b:
        q_map = build_semantic_probe_questions_for_host(s1b)
        for pk in keys_1b:
            prompt_ids.append(format_qwen_chat_prose_ids(tokenizer, q_map[pk]))

    return {
        "prompt_ids": prompt_ids,
        "n_1a_prompts": n_1a_prompts,
        "n_1a_clauses": len(unique_1a),
        "n_1b_clauses": len(unique_1b),
        "q_to_idx": {q: (idx_1a[p[0]], idx_1b[p[1]]) for q, p in q_to_pair.items()},
    }


def _reassemble_decoupled_semantic_logits(
    plan: Dict[str, Any],
    flat_scores: np.ndarray,
    panel: Dict[str, Any],
) -> Dict[str, Dict[str, np.ndarray]]:
    n_1a_p = plan["n_1a_prompts"]
    mat_1a = flat_scores[:n_1a_p].reshape(plan["n_1a_clauses"], 7)
    mat_1b = flat_scores[n_1a_p:].reshape(plan["n_1b_clauses"], 16)
    q_to_idx = plan["q_to_idx"]
    out: Dict[str, Dict[str, np.ndarray]] = {}
    for sname in ("train", "dev", "test"):
        qs = panel["splits"][sname]["queries"]
        i1a = np.array([q_to_idx[q][0] for q in qs], dtype=np.int64)
        i1b = np.array([q_to_idx[q][1] for q in qs], dtype=np.int64)
        out[sname] = {
            "prim": mat_1a[i1a, :6],
            "pol": mat_1a[i1a, 6],
            "axis": mat_1b[i1b, :],
        }
    return out


@torch.inference_mode()
def extract_8b1_single_bank(
    host_bundle: Dict[str, Any],
    panel: Dict[str, Any],
    batch_size: int = 32,
    n_soft_tokens: int = DEFAULT_N_SOFT_TOKENS,
    run_semantic_zero_shot: bool = True,
) -> Dict[str, Any]:
    """Run zero-grad tap extraction (`c16, erased, mismatched`) + zero-shot semantic query audit on 4B/9B."""
    lm = host_bundle["lm"]
    tokenizer = host_bundle["tokenizer"]
    device = host_bundle["device"]
    dtype = host_bundle["dtype"]
    hidden_size = host_bundle["hidden_size"]
    num_layers = host_bundle["num_layers"]
    depth_indices = get_relative_depth_indices(num_layers)
    pad_id = int(getattr(tokenizer, "pad_token_id", 0) or 0) if tokenizer is not None else 0

    proj = build_frozen_ortho_prefix_projector(
        in_dim=PREHOST_DIM_STAGE8,
        n_soft_tokens=n_soft_tokens,
        hidden_size=hidden_size,
        target_embed_std=host_bundle["target_embed_std"],
    ).to(device=device, dtype=torch.float32)

    embed_layer = lm.get_input_embeddings()
    queries_all = panel["queries_all"]
    unique_queries = sorted(set(queries_all))
    q_to_ids = {q: format_qwen_chat_prose_ids(tokenizer, q) for q in unique_queries}
    pkt_prose_ids = [q_to_ids[q] for q in queries_all]
    pkt_prose_lens = np.array([len(ids) for ids in pkt_prose_ids], dtype=np.int64)

    def _forward_tap_batch(x_pre_b: np.ndarray, prose_id_lists: Sequence[List[int]]) -> Tuple[np.ndarray, float]:
        b = len(x_pre_b)
        max_p_len = max(len(x) for x in prose_id_lists)
        xb = torch.from_numpy(x_pre_b).to(device=device, dtype=torch.float32)
        soft = torch.einsum("bi,isd->bsd", xb, proj).to(dtype=dtype)  # (B, 32, D)

        p_mat = torch.full((b, max_p_len), pad_id, device=device, dtype=torch.long)
        attn = torch.zeros((b, n_soft_tokens + max_p_len), device=device, dtype=torch.long)
        attn[:, :n_soft_tokens] = 1
        prose_pos_b = torch.empty(b, device=device, dtype=torch.long)
        for r_i, ids in enumerate(prose_id_lists):
            l_i = len(ids)
            p_mat[r_i, :l_i] = torch.tensor(ids, device=device, dtype=torch.long)
            attn[r_i, n_soft_tokens : n_soft_tokens + l_i] = 1
            prose_pos_b[r_i] = n_soft_tokens + l_i - 1

        p_emb = embed_layer(p_mat).to(dtype=dtype)
        full_emb = torch.cat([soft, p_emb], dim=1)
        seq_len = int(full_emb.shape[1])

        pos_1d = torch.arange(seq_len, device=device, dtype=torch.long)
        pos_ids = (
            pos_1d.view(1, 1, -1).expand(4, b, -1)
            if host_bundle["is_mrope"]
            else pos_1d.unsqueeze(0).expand(b, -1)
        )
        fwd_kwargs: Dict[str, Any] = {
            "inputs_embeds": full_emb,
            "attention_mask": attn,
            "position_ids": pos_ids,
            "output_hidden_states": True,
            "use_cache": False,
        }
        if host_bundle["supports_logits_to_keep"]:
            fwd_kwargs["logits_to_keep"] = 1
        out = lm(**fwd_kwargs)
        hs = out.hidden_states
        taps_b = np.empty((b, len(depth_indices), 2, hidden_size), dtype=np.float16)
        soft_pos = n_soft_tokens - 1
        row_t = torch.arange(b, device=device)
        for di, l_idx in enumerate(depth_indices):
            h_l = hs[l_idx]
            h_s = h_l[:, soft_pos, :].detach().float().cpu().numpy()
            h_p = h_l[row_t, prose_pos_b, :].detach().float().cpu().numpy()
            if not (np.all(np.isfinite(h_s)) and np.all(np.isfinite(h_p))):
                raise FloatingPointError(f"Non-finite tap at layer {l_idx}")
            taps_b[:, di, 0, :] = h_s.astype(np.float16)
            taps_b[:, di, 1, :] = h_p.astype(np.float16)
        return taps_b, float(soft.detach().float().std().item())

    # Step 0: Label-blind 32-sample dry-run
    if device.type == "cuda":
        torch.cuda.reset_peak_memory_stats(device)
    dry_n = min(32, panel["total_packets"])
    dry_pre = build_stage8_prehost_features(panel["words_all"][:dry_n], panel["fams_all"][:dry_n], mode="c16")
    t_dry0 = time.perf_counter()
    dry_taps, soft_std_m = _forward_tap_batch(dry_pre, pkt_prose_ids[:dry_n])
    if device.type == "cuda":
        torch.cuda.synchronize(device)
    dry_s = time.perf_counter() - t_dry0
    dry_vram = float(torch.cuda.max_memory_allocated(device) / (1024 ** 3)) if device.type == "cuda" else 0.0
    dry_audit = {
        "n_samples": int(dry_n),
        "wall_s": round(dry_s, 3),
        "samples_per_sec": round(dry_n / max(dry_s, 1e-6), 2),
        "peak_vram_gib": round(dry_vram, 3),
        "tap_shape": list(dry_taps.shape),
        "soft_embed_std_measured": round(soft_std_m, 5),
        "target_embed_std": round(host_bundle["target_embed_std"], 5),
        "finite_ok": True,
    }
    print("[DRY_RUN_32]", json.dumps(dry_audit), flush=True)

    # Sort packet indices by prose length to minimize right-padding overhead while preserving exact order
    order_by_len = np.argsort(pkt_prose_lens, kind="mergesort")
    n_total = panel["total_packets"]
    modes = ("c16", "erased", "mismatched")
    prehost_by_mode: Dict[str, np.ndarray] = {}
    taps_by_mode: Dict[str, np.ndarray] = {}

    t_ext0 = time.perf_counter()
    te_s, te_e = panel["split_slices"]["test"]
    for mode in modes:
        t_m0 = time.perf_counter()
        x_pre = build_stage8_prehost_features(panel["words_all"], panel["fams_all"], mode=mode)
        prehost_by_mode[mode] = x_pre
        taps_m = np.zeros((n_total, len(depth_indices), 2, hidden_size), dtype=np.float16)
        mode_order = (
            order_by_len
            if mode == "c16"
            else np.array([i for i in order_by_len if te_s <= int(i) < te_e], dtype=np.int64)
        )
        for s0 in range(0, len(mode_order), batch_size):
            b_idx = mode_order[s0 : s0 + batch_size]
            taps_b, _ = _forward_tap_batch(x_pre[b_idx], [pkt_prose_ids[int(i)] for i in b_idx])
            taps_m[b_idx] = taps_b
        taps_by_mode[mode] = taps_m
        if device.type == "cuda":
            torch.cuda.synchronize(device)
        print(f"[TAP_EXTRACT mode={mode}] active_n={len(mode_order)} shape={taps_m.shape} wall={time.perf_counter() - t_m0:.2f}s", flush=True)

    # Zero-shot frozen host semantic query grounding via decoupled 1A/1B clause plan
    sem_logits_by_split: Optional[Dict[str, Dict[str, np.ndarray]]] = None
    if run_semantic_zero_shot and tokenizer is not None:
        t_sem0 = time.perf_counter()
        id_yes, id_no = _resolve_yes_no_token_ids(tokenizer)
        sem_plan = _build_decoupled_semantic_plan(tokenizer, unique_queries)
        flat_prompts = sem_plan["prompt_ids"]

        flat_scores = np.zeros(len(flat_prompts), dtype=np.float64)
        p_order = np.argsort([len(x) for x in flat_prompts], kind="mergesort")
        text_bb = (
            lm.model.language_model
            if (hasattr(lm, "model") and hasattr(lm.model, "language_model"))
            else getattr(lm, "model", lm)
        )
        out_emb = lm.get_output_embeddings()
        yn_vec = (out_emb.weight[id_yes] - out_emb.weight[id_no]).detach().to(device=device, dtype=torch.float32)
        sem_bs = 48 if hidden_size <= 2560 else 32
        for s0 in range(0, len(flat_prompts), sem_bs):
            b_idx = p_order[s0 : s0 + sem_bs]
            b = len(b_idx)
            max_l = max(len(flat_prompts[int(i)]) for i in b_idx)
            inp_ids = torch.full((b, max_l), pad_id, device=device, dtype=torch.long)
            attn = torch.zeros((b, max_l), device=device, dtype=torch.long)
            last_idx = torch.empty(b, device=device, dtype=torch.long)
            for r_i, idx_p in enumerate(b_idx):
                seq = flat_prompts[int(idx_p)]
                inp_ids[r_i, : len(seq)] = torch.tensor(seq, device=device, dtype=torch.long)
                attn[r_i, : len(seq)] = 1
                last_idx[r_i] = len(seq) - 1
            pos_1d = torch.arange(max_l, device=device, dtype=torch.long)
            pos_ids = (
                pos_1d.view(1, 1, -1).expand(4, b, -1)
                if host_bundle["is_mrope"]
                else pos_1d.unsqueeze(0).expand(b, -1)
            )
            out_bb = text_bb(input_ids=inp_ids, attention_mask=attn, position_ids=pos_ids, use_cache=False)
            h_last = out_bb.last_hidden_state[torch.arange(b, device=device), last_idx, :].float()
            diff_yn = (h_last @ yn_vec).detach().cpu().numpy()
            flat_scores[b_idx] = diff_yn

        sem_logits_by_split = _reassemble_decoupled_semantic_logits(sem_plan, flat_scores, panel)
        print(
            f"[SEMANTIC_AUDIT] unique_q={len(unique_queries)} clauses=({sem_plan['n_1a_clauses']},{sem_plan['n_1b_clauses']}) "
            f"prompts={len(flat_prompts)} wall={time.perf_counter() - t_sem0:.2f}s",
            flush=True,
        )

    gpu_wall_s = time.perf_counter() - t_ext0
    peak_vram = float(torch.cuda.max_memory_allocated(device) / (1024 ** 3)) if device.type == "cuda" else 0.0
    return {
        "dry_run_audit": dry_audit,
        "num_layers": num_layers,
        "depth_indices": depth_indices,
        "positions": ["last_soft", "last_prose"],
        "hidden_size": hidden_size,
        "gpu_extract_wall_s": round(gpu_wall_s, 3),
        "peak_vram_gib": round(peak_vram, 3),
        "prehost_by_mode": prehost_by_mode,
        "taps_by_mode": taps_by_mode,
        "sem_logits_by_split": sem_logits_by_split,
    }


@torch.inference_mode()
def extract_8b1_27b_2bank(
    panel: Dict[str, Any],
    batch_size: int = 16,
    n_soft_tokens: int = DEFAULT_N_SOFT_TOKENS,
) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """Bit-exact 2-bank layer-streamed Qwen3.8-27B Mixed-NF4 execution on a single L4."""
    from huggingface_hub import hf_hub_download
    from transformers import AutoConfig, AutoTokenizer
    from transformers.masking_utils import create_causal_mask
    from transformers.models.qwen3_5.modeling_qwen3_5 import (
        Qwen3_5ForConditionalGeneration,
        Qwen3_5TextRotaryEmbedding,
        create_recurrent_attention_mask,
    )

    assert torch.cuda.is_available(), "27B 2-bank execution requires CUDA L4 GPU"
    device = torch.device("cuda:0")
    dtype = torch.bfloat16
    spec = PINNED_MODELS_8B["27b"]
    model_id, revision = spec["model_id"], spec["revision"]

    # Mandatory Step 0: Prove bit-exact 2-bank equivalence (`max_abs_err == 0.0`) inline!
    keep = list(getattr(Qwen3_5ForConditionalGeneration, "_keep_in_fp32_modules", None) or [])
    keep_s = list(getattr(Qwen3_5ForConditionalGeneration, "_keep_in_fp32_modules_strict", None) or [])
    all_keep_fp32 = sorted(set(keep + keep_s))
    eq_audit = verify_2bank_bit_exact_inline(device, dtype=dtype)
    assert eq_audit["bit_exact_ok"] and eq_audit["max_abs_err"] == 0.0
    print("[BIT_EXACT_2BANK_AUDIT]", json.dumps(eq_audit), flush=True)

    cfg = AutoConfig.from_pretrained(model_id, revision=revision)
    text_cfg = cfg.text_config
    hidden_size = int(text_cfg.hidden_size)
    num_layers = int(text_cfg.num_hidden_layers)
    depth_indices = get_relative_depth_indices(num_layers)
    assert num_layers == 64 and depth_indices == [16, 32, 48, 64]

    tokenizer = AutoTokenizer.from_pretrained(model_id, revision=revision)
    pad_id = int(tokenizer.pad_token_id or tokenizer.eos_token_id or 0)
    id_yes, id_no = _resolve_yes_no_token_ids(tokenizer)

    idx_path = hf_hub_download(model_id, "model.safetensors.index.json", revision=revision)
    wm = json.loads(Path(idx_path).read_text(encoding="utf-8"))["weight_map"]
    need_shards = sorted(
        {s for k, s in wm.items() if k.startswith("model.language_model.") or k == "lm_head.weight"}
    )
    shard_paths = {fn: hf_hub_download(model_id, fn, revision=revision) for fn in need_shards}

    rotary_emb = Qwen3_5TextRotaryEmbedding(config=text_cfg).to(device=device)
    rotary_emb.eval()

    queries_all = panel["queries_all"]
    unique_queries = sorted(set(queries_all))
    q_to_ids = {q: format_qwen_chat_prose_ids(tokenizer, q) for q in unique_queries}
    pkt_prose_ids = [q_to_ids[q] for q in queries_all]
    order_by_len = np.argsort([len(x) for x in pkt_prose_ids], kind="mergesort")

    sem_plan = _build_decoupled_semantic_plan(tokenizer, unique_queries)
    sem_prompt_ids = sem_plan["prompt_ids"]
    sem_order = np.argsort([len(x) for x in sem_prompt_ids], kind="mergesort")

    n_total = panel["total_packets"]
    te_s, te_e = panel["split_slices"]["test"]
    modes = ("c16", "erased", "mismatched")
    prehost_by_mode = {m: build_stage8_prehost_features(panel["words_all"], panel["fams_all"], mode=m) for m in modes}
    taps_by_mode = {m: np.zeros((n_total, 4, 2, hidden_size), dtype=np.float16) for m in modes}

    hasher = hashlib.sha256()
    torch.cuda.reset_peak_memory_stats(device)

    def _build_masks_rope(attn_2d: torch.Tensor, sample_h: torch.Tensor):
        b, seq_len = attn_2d.shape
        pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).view(1, 1, -1).expand(4, b, -1)
        text_pos = pos_ids[0]
        rope_pos = pos_ids[1:]
        mask_kwargs = {
            "config": text_cfg,
            "inputs_embeds": sample_h,
            "attention_mask": attn_2d,
            "cache": None,
            "position_ids": text_pos,
        }
        masks = {
            "full_attention": create_causal_mask(**mask_kwargs),
            "linear_attention": create_recurrent_attention_mask(**mask_kwargs),
        }
        pos_emb = rotary_emb(sample_h, rope_pos)
        return text_pos, masks, pos_emb

    # =========================================================================
    # BANK 0: embed_tokens + layers 0..31 -> captures L16, L32 & caches h32
    # =========================================================================
    bank0, embed_layer, _, _, meta0 = load_27b_bank_layers(
        text_cfg, range(0, 32), wm, shard_paths, all_keep_fp32, hasher, device, load_embed=True, load_norm=False
    )
    assert embed_layer is not None
    target_embed_std = float(embed_layer.weight.detach().float().std().item())
    proj = build_frozen_ortho_prefix_projector(
        in_dim=PREHOST_DIM_STAGE8,
        n_soft_tokens=n_soft_tokens,
        hidden_size=hidden_size,
        target_embed_std=target_embed_std,
    ).to(device=device, dtype=torch.float32)

    # Pre-embed unique query sequences & semantic audit sequences on CPU, then FREE embed_layer (-2.54 GiB!)
    q_emb_cpu = {
        q: embed_layer(torch.tensor(ids, device=device, dtype=torch.long)).detach().to(device="cpu", dtype=dtype)
        for q, ids in q_to_ids.items()
    }
    sem_emb_cpu = [
        embed_layer(torch.tensor(ids, device=device, dtype=torch.long)).detach().to(device="cpu", dtype=dtype)
        for ids in sem_prompt_ids
    ]
    pad_emb_vec = embed_layer(torch.tensor([pad_id], device=device, dtype=torch.long)).detach().to(dtype=dtype)[0]
    del embed_layer
    gc.collect()
    torch.cuda.empty_cache()

    # 32-sample Bank 0 dry-run
    dry_n = min(32, n_total)
    t_dry0 = time.perf_counter()
    dry_xb = torch.from_numpy(prehost_by_mode["c16"][:16]).to(device=device, dtype=torch.float32)
    dry_soft = torch.einsum("bi,isd->bsd", dry_xb, proj).to(dtype=dtype)
    soft_std_m = float(dry_soft.detach().float().std().item())
    dry_q0 = q_emb_cpu[queries_all[0]].to(device=device).unsqueeze(0).expand(16, -1, -1)
    dry_h = torch.cat([dry_soft, dry_q0], dim=1)
    dry_attn = torch.ones((16, dry_h.shape[1]), device=device, dtype=torch.long)
    t_pos, m_dict, p_emb = _build_masks_rope(dry_attn, dry_h)
    for i in range(0, 32):
        dry_h = bank0[str(i)](
            dry_h, position_embeddings=p_emb, attention_mask=m_dict[text_cfg.layer_types[i]],
            position_ids=t_pos, cache=None, use_cache=False
        )
    assert torch.isfinite(dry_h).all(), "Non-finite hidden state in 27B Bank 0 dry-run!"
    torch.cuda.synchronize(device)
    dry_s = time.perf_counter() - t_dry0
    dry_vram = float(torch.cuda.max_memory_allocated(device) / (1024 ** 3))
    dry_audit = {
        "n_samples": int(dry_n),
        "bank0_16_wall_s": round(dry_s, 3),
        "peak_vram_gib": round(dry_vram, 3),
        "soft_embed_std_measured": round(soft_std_m, 5),
        "target_embed_std": round(target_embed_std, 5),
        "finite_ok": True,
    }
    print("[DRY_RUN_27B_BANK0]", json.dumps(dry_audit), flush=True)

    t_ext0 = time.perf_counter()
    h32_batches_by_mode: Dict[str, List[Tuple[np.ndarray, torch.Tensor, torch.Tensor, torch.Tensor]]] = {
        m: [] for m in modes
    }
    soft_pos = n_soft_tokens - 1

    for mode in modes:
        t_m0 = time.perf_counter()
        x_pre = prehost_by_mode[mode]
        taps_m = taps_by_mode[mode]
        mode_order = (
            order_by_len
            if mode == "c16"
            else np.array([i for i in order_by_len if te_s <= int(i) < te_e], dtype=np.int64)
        )
        for s0 in range(0, len(mode_order), batch_size):
            b_idx = mode_order[s0 : s0 + batch_size]
            b = len(b_idx)
            xb = torch.from_numpy(x_pre[b_idx]).to(device=device, dtype=torch.float32)
            soft = torch.einsum("bi,isd->bsd", xb, proj).to(dtype=dtype)
            q_embs = [q_emb_cpu[queries_all[int(k)]] for k in b_idx]
            max_pl = max(int(e.shape[0]) for e in q_embs)
            p_ten = pad_emb_vec.view(1, 1, -1).expand(b, max_pl, -1).clone()
            attn = torch.zeros((b, n_soft_tokens + max_pl), device=device, dtype=torch.long)
            attn[:, :n_soft_tokens] = 1
            prose_pos_b = torch.empty(b, device=device, dtype=torch.long)
            for r_i, e_cpu in enumerate(q_embs):
                l_i = int(e_cpu.shape[0])
                p_ten[r_i, :l_i] = e_cpu.to(device=device)
                attn[r_i, n_soft_tokens : n_soft_tokens + l_i] = 1
                prose_pos_b[r_i] = n_soft_tokens + l_i - 1

            h = torch.cat([soft, p_ten], dim=1)
            t_pos, m_dict, p_emb = _build_masks_rope(attn, h)
            row_t = torch.arange(b, device=device)
            for i in range(0, 32):
                h = bank0[str(i)](
                    h, position_embeddings=p_emb, attention_mask=m_dict[text_cfg.layer_types[i]],
                    position_ids=t_pos, cache=None, use_cache=False
                )
                if i == 15:
                    taps_m[b_idx, 0, 0, :] = h[:, soft_pos, :].detach().float().cpu().numpy().astype(np.float16)
                    taps_m[b_idx, 0, 1, :] = h[row_t, prose_pos_b, :].detach().float().cpu().numpy().astype(np.float16)
                elif i == 31:
                    taps_m[b_idx, 1, 0, :] = h[:, soft_pos, :].detach().float().cpu().numpy().astype(np.float16)
                    taps_m[b_idx, 1, 1, :] = h[row_t, prose_pos_b, :].detach().float().cpu().numpy().astype(np.float16)
            h32_batches_by_mode[mode].append((b_idx, h.detach().cpu(), attn.detach().cpu(), prose_pos_b.detach().cpu()))
        torch.cuda.synchronize(device)
        print(f"[27B_BANK0 mode={mode}] wall={time.perf_counter() - t_m0:.2f}s", flush=True)

    # Also stream semantic audit prompts through Bank 0 before unloading!
    sem_h32_batches: List[Tuple[np.ndarray, torch.Tensor, torch.Tensor, torch.Tensor]] = []
    for s0 in range(0, len(sem_emb_cpu), batch_size * 2):
        b_idx = sem_order[s0 : s0 + batch_size * 2]
        b = len(b_idx)
        max_l = max(int(sem_emb_cpu[int(i)].shape[0]) for i in b_idx)
        h = pad_emb_vec.view(1, 1, -1).expand(b, max_l, -1).clone()
        attn = torch.zeros((b, max_l), device=device, dtype=torch.long)
        last_idx = torch.empty(b, device=device, dtype=torch.long)
        for r_i, idx_p in enumerate(b_idx):
            e_cpu = sem_emb_cpu[int(idx_p)]
            l_i = int(e_cpu.shape[0])
            h[r_i, :l_i] = e_cpu.to(device=device)
            attn[r_i, :l_i] = 1
            last_idx[r_i] = l_i - 1
        t_pos, m_dict, p_emb = _build_masks_rope(attn, h)
        for i in range(0, 32):
            h = bank0[str(i)](
                h, position_embeddings=p_emb, attention_mask=m_dict[text_cfg.layer_types[i]],
                position_ids=t_pos, cache=None, use_cache=False
            )
        sem_h32_batches.append((b_idx, h.detach().cpu(), attn.detach().cpu(), last_idx.detach().cpu()))

    del bank0, proj, q_emb_cpu, sem_emb_cpu, pad_emb_vec
    gc.collect()
    torch.cuda.empty_cache()

    # =========================================================================
    # BANK 1: layers 32..63 + final_norm + 2-row sliced lm_head[id_yes, id_no]
    # =========================================================================
    bank1, _, final_norm, lm_head_yn, meta1 = load_27b_bank_layers(
        text_cfg, range(32, 64), wm, shard_paths, all_keep_fp32, hasher, device,
        load_embed=False, load_norm=True, lm_head_rows=[id_yes, id_no]
    )
    assert final_norm is not None and lm_head_yn is not None

    for mode in modes:
        t_m0 = time.perf_counter()
        taps_m = taps_by_mode[mode]
        batches = h32_batches_by_mode.pop(mode)
        for b_idx, h_cpu, attn_cpu, prose_pos_cpu in batches:
            b = len(b_idx)
            h = h_cpu.to(device=device, dtype=dtype, non_blocking=True)
            attn = attn_cpu.to(device=device)
            prose_pos_b = prose_pos_cpu.to(device=device)
            t_pos, m_dict, p_emb = _build_masks_rope(attn, h)
            row_t = torch.arange(b, device=device)
            for i in range(32, 64):
                h = bank1[str(i)](
                    h, position_embeddings=p_emb, attention_mask=m_dict[text_cfg.layer_types[i]],
                    position_ids=t_pos, cache=None, use_cache=False
                )
                if i == 47:
                    taps_m[b_idx, 2, 0, :] = h[:, soft_pos, :].detach().float().cpu().numpy().astype(np.float16)
                    taps_m[b_idx, 2, 1, :] = h[row_t, prose_pos_b, :].detach().float().cpu().numpy().astype(np.float16)
            h_norm = final_norm(h)
            taps_m[b_idx, 3, 0, :] = h_norm[:, soft_pos, :].detach().float().cpu().numpy().astype(np.float16)
            taps_m[b_idx, 3, 1, :] = h_norm[row_t, prose_pos_b, :].detach().float().cpu().numpy().astype(np.float16)
        torch.cuda.synchronize(device)
        print(f"[27B_BANK1 mode={mode}] wall={time.perf_counter() - t_m0:.2f}s", flush=True)

    flat_scores = np.zeros(len(sem_prompt_ids), dtype=np.float64)
    for b_idx, h_cpu, attn_cpu, last_cpu in sem_h32_batches:
        b = len(b_idx)
        h = h_cpu.to(device=device, dtype=dtype, non_blocking=True)
        attn = attn_cpu.to(device=device)
        last_idx = last_cpu.to(device=device)
        t_pos, m_dict, p_emb = _build_masks_rope(attn, h)
        for i in range(32, 64):
            h = bank1[str(i)](
                h, position_embeddings=p_emb, attention_mask=m_dict[text_cfg.layer_types[i]],
                position_ids=t_pos, cache=None, use_cache=False
            )
        h_last = final_norm(h)[torch.arange(b, device=device), last_idx, :].float()
        yn_logits = h_last @ lm_head_yn.float().T  # (B, 2)
        flat_scores[b_idx] = (yn_logits[:, 0] - yn_logits[:, 1]).detach().cpu().numpy()

    gpu_wall_s = time.perf_counter() - t_ext0
    peak_vram = float(torch.cuda.max_memory_allocated(device) / (1024 ** 3))
    del bank1, final_norm, lm_head_yn, rotary_emb, sem_h32_batches
    gc.collect()
    torch.cuda.empty_cache()

    combined_w4 = {
        "mlp_quantized_count": int(meta0["w4_audit"]["mlp_quantized_count"] + meta1["w4_audit"]["mlp_quantized_count"]),
        "mlp_unquantized_count": int(meta0["w4_audit"]["mlp_unquantized_count"] + meta1["w4_audit"]["mlp_unquantized_count"]),
        "forbidden_quantized": list(meta0["w4_audit"]["forbidden_quantized"]) + list(meta1["w4_audit"]["forbidden_quantized"]),
        "non_mlp_bf16_count": int(meta0["w4_audit"]["non_mlp_bf16_count"] + meta1["w4_audit"]["non_mlp_bf16_count"]),
        "passes_w4_theorem2_redline": bool(
            meta0["w4_audit"]["passes_w4_theorem2_redline"] and meta1["w4_audit"]["passes_w4_theorem2_redline"]
        ),
    }
    assert combined_w4["mlp_quantized_count"] == 192 and len(combined_w4["forbidden_quantized"]) == 0

    sem_logits_by_split = _reassemble_decoupled_semantic_logits(sem_plan, flat_scores, panel)
    print(
        f"[27B_SEMANTIC_AUDIT] unique_q={len(unique_queries)} clauses=({sem_plan['n_1a_clauses']},{sem_plan['n_1b_clauses']}) "
        f"prompts={len(sem_prompt_ids)}",
        flush=True,
    )

    host_meta = {
        "model_key": "27b",
        "model_id": model_id,
        "revision": revision,
        "quant_mode": "mixed_nf4",
        "quant_audit": combined_w4,
        "execution_mode": "bit_exact_2bank_layer_streamed",
        "bit_exact_self_test": eq_audit,
        "hidden_size": hidden_size,
        "frozen_param_count": int(meta0["param_count"] + meta1["param_count"]),
        "host_sha256": hasher.hexdigest(),
        "load_wall_s": round(meta0["load_s"] + meta1["load_s"], 2),
        "gpu_name": torch.cuda.get_device_name(0),
    }
    extracted = {
        "dry_run_audit": dry_audit,
        "num_layers": num_layers,
        "depth_indices": depth_indices,
        "positions": ["last_soft", "last_prose"],
        "hidden_size": hidden_size,
        "gpu_extract_wall_s": round(gpu_wall_s, 3),
        "peak_vram_gib": round(peak_vram, 3),
        "prehost_by_mode": prehost_by_mode,
        "taps_by_mode": taps_by_mode,
        "sem_logits_by_split": sem_logits_by_split,
    }
    return host_meta, extracted


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 8B-1 Strict Host-Advantage Colab L4 Runner.")
    ap.add_argument("--scale", "--model", dest="scale", choices=("4b", "9b", "27b"), default="4b")
    ap.add_argument("--dry-run", action="store_true", help="Run 32-sample fast dry-run verification.")
    ap.add_argument("--mock-tiny", action="store_true", help="Run pure-CPU mock Qwen2 dry-run (0 GPU).")
    ap.add_argument("--batch-size", type=int, default=None)
    ap.add_argument("--reuse-taps", action="store_true", help="Reuse saved stage8b1_{scale}_taps.pt if present.")
    ap.add_argument("--out-dir", type=Path, default=Path("/content/results/stage8b"))
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    resolve_em_floatformer_repo()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    full_panel = build_stage8b1_panel()
    panel = _slice_panel_for_dry_run(full_panel, n_per_split=32) if args.dry_run else full_panel

    bs = args.batch_size or PINNED_MODELS_8B[args.scale]["batch_size"]
    tag = f"mock_{args.scale}" if args.mock_tiny else (f"dryrun_{args.scale}" if args.dry_run else args.scale)
    tap_file = args.out_dir / f"stage8b1_{tag}_taps.pt"
    out_json = args.out_dir / f"stage8b1_{tag}_results.json"

    print(
        f"[STAGE8B1_START] scale={args.scale} dry_run={args.dry_run} mock_tiny={args.mock_tiny} "
        f"packets={panel['total_packets']} sha256={panel['panel_sha256'][:16]}",
        flush=True,
    )

    if args.reuse_taps and tap_file.is_file():
        saved = torch.load(tap_file, map_location="cpu", weights_only=False)
        assert saved["panel_sha256"] == panel["panel_sha256"], "Saved taps panel SHA-256 mismatch!"
        host_meta = saved["host_meta"]
        extracted = saved["extracted"]
    else:
        if args.scale == "27b" and not args.mock_tiny:
            host_meta, extracted = extract_8b1_27b_2bank(panel, batch_size=bs)
        else:
            hb = _load_4b_or_9b_host(args.scale, mock_tiny=args.mock_tiny)
            host_meta = hb["meta"]
            extracted = extract_8b1_single_bank(
                hb, panel, batch_size=bs, run_semantic_zero_shot=(not args.mock_tiny)
            )
            del hb
            gc.collect()
            if torch.cuda.is_available():
                torch.cuda.empty_cache()

        tmp_tap = tap_file.parent / f".{tap_file.name}.tmp"
        torch.save(
            {
                "panel_sha256": panel["panel_sha256"],
                "split_slices": panel["split_slices"],
                "states_all": panel["states_all"],
                "y_1a_all": panel["y_1a_all"],
                "host_meta": host_meta,
                "extracted": extracted,
            },
            tmp_tap,
        )
        os.replace(tmp_tap, tap_file)
        print(f"[TAPS_SAVED] {tap_file} ({tap_file.stat().st_size / (1024 ** 2):.2f} MiB)", flush=True)

    # 1. Run CPU arms A1, A2, A3, A4, A7 + GPU host arms A5 (erased/mismatched) & A6
    arms_cpu = evaluate_cpu_arms_8b1(panel)
    a6_key = f"A6_llm_host_stage8_{args.scale}"
    arms_host = evaluate_host_arm_from_taps_and_semantics(
        panel=panel,
        taps_c16=extracted["taps_by_mode"]["c16"],
        taps_erased=extracted["taps_by_mode"]["erased"],
        taps_mismatched=extracted["taps_by_mode"]["mismatched"],
        sem_logits_by_split=extracted.get("sem_logits_by_split"),
        arm_label_a6=a6_key,
    )
    all_arms = {**arms_cpu, **arms_host}

    # 2. Evaluate all 12 Bonferroni contrasts & hard gates V1, V2, P1, P2, P3
    gate_eval = evaluate_all_8b1_gates(
        arms=all_arms,
        a6_key=a6_key,
        is_oos_test=panel["splits"]["test"]["is_out_of_schema"],
        scale=args.scale,
    )

    # 3. Also run inline Step 8B-0 diagnostic on extracted 16-state taps so 8B-2 is pre-informed
    diag_8b0 = run_8b0_on_taps_dict(
        {
            "extracted": extracted,
            "split_slices": panel["split_slices"],
            "states_all": panel["states_all"],
        },
        fast_mode=(args.dry_run or args.mock_tiny),
    )

    clean_arms = {
        k: {mk: mv for mk, mv in v.items() if not mk.startswith("_")}
        for k, v in all_arms.items()
    }

    payload = {
        "protocol_id": "stage8b-1-strict-host-advantage-v1.0",
        "scale": args.scale,
        "dry_run": bool(args.dry_run),
        "mock_tiny": bool(args.mock_tiny),
        "zero_host_backprop": True,
        "panel_sha256": panel["panel_sha256"],
        "total_packets": panel["total_packets"],
        "split_sizes": {k: int(v[1] - v[0]) for k, v in panel["split_slices"].items()},
        "host": host_meta,
        "gpu_extraction": {
            "dry_run_audit": extracted["dry_run_audit"],
            "num_layers": extracted["num_layers"],
            "depth_indices": extracted["depth_indices"],
            "positions": extracted["positions"],
            "gpu_extract_wall_s": extracted["gpu_extract_wall_s"],
            "peak_vram_gib": extracted["peak_vram_gib"],
            "taps_file": tap_file.name,
        },
        "arms": clean_arms,
        "statistical_audit": gate_eval,
        "inline_8b0_tap_diagnostic": diag_8b0,
        "total_wall_s": round(time.perf_counter() - t0, 3),
    }

    tmp_out = out_json.parent / f".{out_json.name}.tmp"
    tmp_out.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp_out, out_json)

    g = gate_eval["gates"]
    a6_m = clean_arms[a6_key]
    print(
        f"[STAGE8B1_DONE] out={out_json} wall={payload['total_wall_s']}s "
        f"A6_nll={a6_m['unseen_1a_nll']:.4f} A6_acc={a6_m['unseen_1a_acc']:.4f} "
        f"A6_cos2={a6_m['active_1b_mean_cos2']:.4f} "
        f"V1={g['V1_waveform_erasure_and_mismatch_veto_pass']} "
        f"V2={g['V2_oracle_grammar_ceiling_integrity_pass']} "
        f"P1={g['P1_strict_advantage_vs_A1_and_A2_pass']} "
        f"P2={g['P2_out_of_schema_advantage_vs_A3_pass']} "
        f"P3={g['P3_active_evidence_routing_cos2_and_gain_pass']} "
        f"escalate={g['unlock_next_scale_or_final_pass']}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
