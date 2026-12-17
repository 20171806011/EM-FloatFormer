"""Stage 9B-0 & Stage 9B-1 Runner for Qwen/Qwen3.5-4B (Colab L4 + CPU --mock-tiny).

Implements:
  - Stage 9B-0: Un-gated & prefix hard-gated S3 reproduction (seed=20260850),
    saved .pt shortcut weights & stratified (k_t, alpha_t, beta_t, v_t, q_t) trajectories,
    HF-vs-replay verification, component-isolated + closed-loop single-factor counterfactuals,
    FP64 W_{a:b} dissipation matrix differences, and full-vocab chunked KL (KL == 0.000000 nat).
  - Stage 9B-1: Clean leak-free non-commutative Task A + Task C soft-feature windowing +
    exploratory Task B under matched budgets vs L8_last_prose, S2, and A3, with real A5
    execution and Tolerance-Relaxed Gate evaluation.
"""
from __future__ import annotations

import argparse
import copy
import gc
import hashlib
import inspect
import json
import math
import os
import shutil
import sys
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")
os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
if Path("/content").is_dir() and ("/content/drive" in os.environ.get("HF_HOME", "") or not os.environ.get("HF_HOME")):
    Path("/content/hf_cache").mkdir(parents=True, exist_ok=True)
    os.environ["HF_HOME"] = "/content/hf_cache"

import numpy as np
from scipy.special import logsumexp
import torch
import torch.nn as nn
import torch.nn.functional as F

PKG_DIR = Path(__file__).resolve().parent
REPO_ROOT = PKG_DIR.parents[1]
STAGE8B_DIR = REPO_ROOT / "research" / "stage8_experiments" / "stage8b"
for _p in (str(PKG_DIR), str(STAGE8B_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import clean_task_a as cta  # noqa: E402
import deltanet_dissection as dd  # noqa: E402
import stage9b1_baselines as s9b1  # noqa: E402
from run_8b0_preflight import _fit_probe_logits_cpu, _logits_nll_and_acc, fit_temperature_scaling  # noqa: E402
from run_8b1_colab import PINNED_MODELS_8B, get_decoder_layers, get_relative_depth_indices  # noqa: E402
from run_8b2_colab import _score_s7_and_s8_prose_readouts, build_or_fallback_stage7_panel  # noqa: E402
from stage8b_benchmarks import (  # noqa: E402
    DEFAULT_N_SOFT_TOKENS,
    PREHOST_DIM_STAGE8,
    STAGE7_N_SOFT_TOKENS,
    STAGE7_PREHOST_DIM,
    build_clean_nl_guard_prompts,
    build_frozen_ortho_prefix_projector,
    build_stage7_prehost_features,
    build_stage8_prehost_features,
    build_stage8b1_panel,
    format_qwen_chat_prose_ids,
)

MAX_PT_BYTES = 20 * 1024 * 1024  # Target <= 20 MiB (< 25 MiB CI cap)


# =============================================================================
# 1. Mock-Tiny Model with Real GatedDeltaNet Submodule (CPU Self-Test)
# =============================================================================

class _MockRMSNormGated(nn.Module):
    def __init__(self, head_v_dim: int, eps: float = 1e-6) -> None:
        super().__init__()
        self.weight = nn.Parameter(torch.ones(head_v_dim))
        self.eps = eps

    def forward(self, x: torch.Tensor, gate: torch.Tensor) -> torch.Tensor:
        xf = x.float()
        normed = xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + self.eps) * self.weight.float()
        return (normed * F.silu(gate.float())).to(x.dtype)


class _MockQwen35GatedDeltaNet(nn.Module):
    def __init__(self, hidden_size: int = 64, num_k_heads: int = 2, num_v_heads: int = 4, head_dim: int = 16) -> None:
        super().__init__()
        self.num_k_heads = num_k_heads
        self.num_v_heads = num_v_heads
        self.head_k_dim = head_dim
        self.head_v_dim = head_dim
        self.key_dim = num_k_heads * head_dim
        self.value_dim = num_v_heads * head_dim
        self.conv_kernel_size = 4
        conv_dim = 2 * self.key_dim + self.value_dim
        self.in_proj_qkv = nn.Linear(hidden_size, conv_dim, bias=False)
        self.conv1d = nn.Conv1d(conv_dim, conv_dim, kernel_size=4, padding=3, groups=conv_dim, bias=True)
        self.in_proj_a = nn.Linear(hidden_size, num_v_heads, bias=False)
        self.in_proj_b = nn.Linear(hidden_size, num_v_heads, bias=False)
        self.in_proj_z = nn.Linear(hidden_size, self.value_dim, bias=False)
        self.A_log = nn.Parameter(torch.zeros(num_v_heads))
        self.dt_bias = nn.Parameter(torch.ones(num_v_heads) * -1.0)
        self.norm = _MockRMSNormGated(head_dim)
        self.out_proj = nn.Linear(self.value_dim, hidden_size, bias=False)

    def forward(self, hidden_states: torch.Tensor, attention_mask: Optional[torch.Tensor] = None) -> torch.Tensor:
        res = dd.extract_qwen35_gdn_factors(self, hidden_states, attention_mask=attention_mask, compute_dtype=torch.float32)
        return res["y_out"].to(hidden_states.dtype)


class _MockDecoderLayer(nn.Module):
    def __init__(self, hidden_size: int, layer_type: str) -> None:
        super().__init__()
        self.layer_type = layer_type
        self.input_layernorm = nn.RMSNorm(hidden_size, eps=1e-6)
        self.post_attention_layernorm = nn.RMSNorm(hidden_size, eps=1e-6)
        if layer_type == "linear_attention":
            self.linear_attn = _MockQwen35GatedDeltaNet(hidden_size=hidden_size)
        else:
            self.self_attn = nn.Linear(hidden_size, hidden_size, bias=False)
        self.mlp = nn.Sequential(nn.Linear(hidden_size, hidden_size * 2, bias=False), nn.SiLU(), nn.Linear(hidden_size * 2, hidden_size, bias=False))

    def forward(self, hidden_states: torch.Tensor, attention_mask: Optional[torch.Tensor] = None, **_: Any) -> torch.Tensor:
        normed = self.input_layernorm(hidden_states)
        if self.layer_type == "linear_attention":
            attn_out = self.linear_attn(normed, attention_mask=attention_mask)
        else:
            attn_out = self.self_attn(normed)
        h = hidden_states + attn_out
        return h + self.mlp(self.post_attention_layernorm(h))


class _MockCausalLM(nn.Module):
    def __init__(self, vocab_size: int = 256, hidden_size: int = 64, num_layers: int = 4) -> None:
        super().__init__()
        layer_types = ["linear_attention", "full_attention", "linear_attention", "linear_attention"][:num_layers]
        self.config = type("Cfg", (), {"hidden_size": hidden_size, "num_hidden_layers": num_layers, "layer_types": layer_types})()
        self.embed = nn.Embedding(vocab_size, hidden_size)
        self.layers = nn.ModuleList([_MockDecoderLayer(hidden_size, lt) for lt in layer_types])
        self.norm = nn.RMSNorm(hidden_size, eps=1e-6)
        self.lm_head = nn.Linear(hidden_size, vocab_size, bias=False)

    def get_input_embeddings(self) -> nn.Embedding:
        return self.embed

    def forward(self, inputs_embeds: torch.Tensor, attention_mask: Optional[torch.Tensor] = None, **_: Any):
        h = inputs_embeds
        hs = [h]
        for layer in self.layers:
            h = layer(h, attention_mask=attention_mask)
            hs.append(h)
        hs[-1] = self.norm(hs[-1])
        return type("Out", (), {"hidden_states": tuple(hs)})()


def _slice_panel(panel: Dict[str, Any], n_per_split: int = 32) -> Dict[str, Any]:
    sub = dict(panel)
    new_splits: Dict[str, Dict[str, Any]] = {}
    new_slices: Dict[str, Tuple[int, int]] = {}
    cursor = 0
    for sname in ("train", "dev", "test"):
        sp = panel["splits"][sname]
        k = min(n_per_split if sname != "test" else max(n_per_split, 40), sp["n_packets"])
        s_copy: Dict[str, Any] = {"n_packets": k}
        for key, val in sp.items():
            if key == "n_packets":
                continue
            if isinstance(val, np.ndarray) or isinstance(val, list):
                s_copy[key] = val[:k]
            else:
                s_copy[key] = val
        if "same_query_swap_partner" in s_copy:
            sw_p = np.asarray(s_copy["same_query_swap_partner"], dtype=np.int64)
            s_copy["same_query_swap_partner"] = np.where((sw_p >= 0) & (sw_p < k), sw_p, np.arange(k))
        if "same_query_pairs" in s_copy:
            s_copy["same_query_pairs"] = [(i0, i1) for i0, i1 in sp["same_query_pairs"] if i0 < k and i1 < k]
        new_splits[sname] = s_copy
        new_slices[sname] = (cursor, cursor + k)
        cursor += k
    sub["splits"] = new_splits
    sub["split_slices"] = new_slices
    sub["total_packets"] = cursor
    sub["words_all"] = np.concatenate([new_splits[s]["words_8"] for s in ("train", "dev", "test")], axis=0)
    sub["fams_all"] = np.concatenate([new_splits[s]["fam_ids"] for s in ("train", "dev", "test")], axis=0)
    sub["y_1a_all"] = np.concatenate([new_splits[s]["y_1a"] for s in ("train", "dev", "test")], axis=0)
    sub["queries_all"] = sum((new_splits[s]["queries"] for s in ("train", "dev", "test")), [])
    if "states_all" in panel:
        sub["states_all"] = np.concatenate([new_splits[s]["states_16"] for s in ("train", "dev", "test")], axis=0)
    return sub


# =============================================================================
# 2. Host Loader & Unified State Caching (Stage 9B-0 + Stage 9B-1)
# =============================================================================

def load_4b_host(mock_tiny: bool = False) -> Dict[str, Any]:
    t0 = time.perf_counter()
    if mock_tiny:
        torch.manual_seed(20260901)
        lm = _MockCausalLM(vocab_size=256, hidden_size=64, num_layers=4)
        lm.eval()
        for p in lm.parameters():
            p.requires_grad_(False)
        return {
            "lm": lm,
            "tokenizer": None,
            "device": torch.device("cpu"),
            "dtype": torch.float32,
            "hidden_size": 64,
            "num_layers": 4,
            "target_embed_std": float(lm.get_input_embeddings().weight.detach().float().std().item()),
            "is_mrope": False,
            "meta": {"model_key": "mock_4b", "quant_mode": "mock_fp32", "load_wall_s": round(time.perf_counter() - t0, 3)},
        }

    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration

    spec = PINNED_MODELS_8B["4b"]
    assert torch.cuda.is_available(), "Real 4B run requires CUDA L4 GPU"
    device = torch.device("cuda:0")
    dtype = torch.bfloat16
    tokenizer = AutoTokenizer.from_pretrained(spec["model_id"], revision=spec["revision"])
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0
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
    lm.eval()
    for p in lm.parameters():
        p.requires_grad_(False)

    text_cfg = getattr(lm.config, "text_config", lm.config)
    return {
        "lm": lm,
        "tokenizer": tokenizer,
        "device": device,
        "dtype": dtype,
        "hidden_size": int(text_cfg.hidden_size),
        "num_layers": int(text_cfg.num_hidden_layers),
        "target_embed_std": float(lm.get_input_embeddings().weight.detach().float().std().item()),
        "is_mrope": True,
        "meta": {
            "model_key": "4b",
            "model_id": spec["model_id"],
            "revision": spec["revision"],
            "quant_mode": "bf16",
            "hidden_size": int(text_cfg.hidden_size),
            "frozen_param_count": int(sum(p.numel() for p in lm.parameters())),
            "gpu_name": torch.cuda.get_device_name(0),
            "load_wall_s": round(time.perf_counter() - t0, 3),
        },
    }


def _build_tail_runner_factory(
    hb: Dict[str, Any],
    tail_layers: Sequence[nn.Module],
    text_model: Any,
    l_precliff: int,
) -> Callable[[torch.Tensor, torch.Tensor], Callable[[int, torch.Tensor], torch.Tensor]]:
    device = hb["device"]
    if hb["is_mrope"]:
        from transformers.masking_utils import create_causal_mask
        from transformers.models.qwen3_5.modeling_qwen3_5 import create_recurrent_attention_mask

        t_cfg = text_model.config
        _ck = "cache" if "cache" in inspect.signature(create_causal_mask).parameters else "past_key_values"
        _lk = "cache" if "cache" in inspect.signature(tail_layers[0].forward).parameters else "past_key_values"
        _prep_cache: Dict[Tuple[Tuple[int, ...], bytes, str], Tuple[Dict[str, Any], Any, torch.Tensor]] = {}

        def _make_runner(attn_2d: torch.Tensor, sample_h: torch.Tensor) -> Callable[[int, torch.Tensor], torch.Tensor]:
            b, seq_len = attn_2d.shape
            ckey = (tuple(attn_2d.shape), attn_2d.detach().cpu().numpy().tobytes(), str(sample_h.dtype))
            cached = _prep_cache.get(ckey)
            if cached is None:
                pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).view(1, 1, -1).expand(4, b, -1)
                text_pos = pos_ids[0]
                rope_pos = pos_ids[1:]
                mk = {"config": t_cfg, "inputs_embeds": sample_h, "attention_mask": attn_2d, _ck: None, "position_ids": text_pos}
                masks = {"full_attention": create_causal_mask(**mk), "linear_attention": create_recurrent_attention_mask(**mk)}
                pos_emb = text_model.rotary_emb(sample_h, rope_pos)
                if len(_prep_cache) < 256:
                    _prep_cache[ckey] = (masks, pos_emb, text_pos)
            else:
                masks, pos_emb, text_pos = cached

            def _call(rel_i: int, x_in: torch.Tensor) -> torch.Tensor:
                abs_i = l_precliff + rel_i
                lkw = {
                    "position_embeddings": pos_emb,
                    "attention_mask": masks[t_cfg.layer_types[abs_i]],
                    "position_ids": text_pos,
                    _lk: None,
                    "use_cache": False,
                }
                out_l = tail_layers[rel_i](x_in, **lkw)
                return out_l[0] if isinstance(out_l, tuple) else out_l

            return _call

        return _make_runner

    def _make_mock_runner(attn_2d: torch.Tensor, sample_h: torch.Tensor) -> Callable[[int, torch.Tensor], torch.Tensor]:
        def _call(rel_i: int, x_in: torch.Tensor) -> torch.Tensor:
            return tail_layers[rel_i](x_in, attention_mask=attn_2d)

        return _call

    return _make_mock_runner


def _log_mem(tag: str) -> None:
    parts = [f"[MEM {tag}]"]
    if torch.cuda.is_available():
        alloc = torch.cuda.memory_allocated() / (1024 ** 3)
        resv = torch.cuda.memory_reserved() / (1024 ** 3)
        parts.append(f"cuda_alloc={alloc:.2f}GiB cuda_resv={resv:.2f}GiB")
    meminfo = Path("/proc/meminfo")
    if meminfo.is_file():
        kv = {}
        for line in meminfo.read_text(encoding="utf-8", errors="replace").splitlines():
            if ":" in line:
                k, v = line.split(":", 1)
                toks = v.strip().split()
                if toks and toks[0].isdigit():
                    kv[k] = int(toks[0]) / (1024 ** 2)
        tot = kv.get("MemTotal", 0.0)
        avail = kv.get("MemAvailable", 0.0)
        parts.append(f"cpu_avail={avail:.2f}/{tot:.2f}GiB")
    try:
        with open("/proc/self/status", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmRSS:"):
                    rss = int(line.split()[1]) / (1024 ** 2)
                    parts.append(f"rss={rss:.2f}GiB")
                    break
    except OSError:
        pass
    print(" ".join(parts), flush=True)


@torch.no_grad()
def cache_all_states_and_free_early_layers(
    hb: Dict[str, Any],
    s7_panel: Dict[str, Any],
    s8_panel: Dict[str, Any],
    nl_prompts: Sequence[str],
    clean_panel: Dict[str, Any],
    task_c_pack: Optional[Dict[str, Any]],
    batch_size: int = 32,
    cache_dir: Optional[Path] = None,
    only_stage9b1: bool = False,
) -> Dict[str, Any]:
    """Run frozen 4B once on all Stage 9B-0 and Stage 9B-1 inputs, then release layers[:l_precliff]."""
    if cache_dir is not None:
        cache_dir.mkdir(parents=True, exist_ok=True)
    lm = hb["lm"]
    tokenizer = hb["tokenizer"]
    device = hb["device"]
    dtype = hb["dtype"]
    hidden_size = hb["hidden_size"]
    num_layers = hb["num_layers"]
    depth_indices = get_relative_depth_indices(num_layers)
    l_early = depth_indices[0]
    l_precliff = depth_indices[2]
    pad_id = int(getattr(tokenizer, "pad_token_id", 0) or 0) if tokenizer is not None else 0
    embed_layer = lm.get_input_embeddings()
    text_bb = lm.model.language_model if (hasattr(lm, "model") and hasattr(lm.model, "language_model")) else getattr(lm, "model", lm)

    proj_s7 = build_frozen_ortho_prefix_projector(STAGE7_PREHOST_DIM, STAGE7_N_SOFT_TOKENS, hidden_size, hb["target_embed_std"], seed=20260707).to(device=device, dtype=torch.float32)
    proj_s8 = build_frozen_ortho_prefix_projector(PREHOST_DIM_STAGE8, DEFAULT_N_SOFT_TOKENS, hidden_size, hb["target_embed_std"]).to(device=device, dtype=torch.float32)
    proj_clean = torch.from_numpy(
        cta.build_ortho_prefix_projector_np(cta.CLEAN_PREHOST_DIM, cta.N_SOFT_TOKENS_TASK_A, hidden_size, hb["target_embed_std"], seed=cta.CLEAN_PREFIX_SEED)
    ).to(device=device, dtype=torch.float32)
    proj_tc = torch.from_numpy(
        cta.build_ortho_prefix_projector_np(4, 4, hidden_size, hb["target_embed_std"], seed=20260931)
    ).to(device=device, dtype=torch.float32)

    def _run_seq(
        x_pre: Optional[np.ndarray],
        prose_ids: Sequence[List[int]],
        proj: Optional[torch.Tensor],
        n_soft: int,
        keep_full: bool = True,
        keep_final: bool = True,
        keep_taps: bool = True,
        bs_override: Optional[int] = None,
    ) -> Dict[str, Any]:
        n = len(prose_ids)
        bs_use = bs_override or batch_size
        taps_4d = np.empty((n, 4, 2, hidden_size), dtype=np.float16) if (keep_taps and n_soft > 0) else None
        seq_batches: List[Dict[str, Any]] = []
        order = np.argsort([len(x) for x in prose_ids], kind="mergesort")
        for s0 in range(0, n, bs_use):
            b_idx = order[s0 : s0 + bs_use]
            b = len(b_idx)
            max_pl = max(len(prose_ids[int(i)]) for i in b_idx)
            p_mat = torch.full((b, max_pl), pad_id, device=device, dtype=torch.long)
            attn = torch.zeros((b, n_soft + max_pl), device=device, dtype=torch.long)
            if n_soft > 0:
                attn[:, :n_soft] = 1
            prose_pos_b = torch.empty(b, device=device, dtype=torch.long)
            for r_i, idx_p in enumerate(b_idx):
                ids = prose_ids[int(idx_p)]
                l_i = len(ids)
                p_mat[r_i, :l_i] = torch.tensor(ids, device=device, dtype=torch.long)
                attn[r_i, n_soft : n_soft + l_i] = 1
                prose_pos_b[r_i] = n_soft + l_i - 1

            p_emb = embed_layer(p_mat).to(dtype=dtype)
            if n_soft > 0:
                xb = torch.from_numpy(x_pre[b_idx]).to(device=device, dtype=torch.float32)
                soft = torch.einsum("bi,isd->bsd", xb, proj).to(dtype=dtype)
                full_emb = torch.cat([soft, p_emb], dim=1)
            else:
                full_emb = p_emb

            seq_len = int(full_emb.shape[1])
            pos_1d = torch.arange(seq_len, device=device, dtype=torch.long)
            pos_ids = pos_1d.view(1, 1, -1).expand(4, b, -1) if hb["is_mrope"] else pos_1d.unsqueeze(0).expand(b, -1)
            out = text_bb(inputs_embeds=full_emb, attention_mask=attn, position_ids=pos_ids, output_hidden_states=True, use_cache=False)
            hs = out.hidden_states
            row_t = torch.arange(b, device=device)
            if taps_4d is not None:
                soft_pos = n_soft - 1
                for di, l_idx in enumerate(depth_indices):
                    hl = hs[l_idx]
                    taps_4d[b_idx, di, 0, :] = hl[:, soft_pos, :].detach().float().cpu().numpy().astype(np.float16)
                    taps_4d[b_idx, di, 1, :] = hl[row_t, prose_pos_b, :].detach().float().cpu().numpy().astype(np.float16)

            if keep_full:
                rec: Dict[str, Any] = {
                    "b_idx": b_idx,
                    "h_early": hs[l_early].detach().to(device="cpu", dtype=dtype),
                    "h_precliff": hs[l_precliff].detach().to(device="cpu", dtype=dtype),
                    "attn": attn.detach().cpu(),
                    "prose_pos": prose_pos_b.detach().cpu(),
                    "n_soft": n_soft,
                }
                if keep_final:
                    rec["h_final"] = hs[num_layers].detach().to(device="cpu", dtype=dtype)
                if n_soft == 0:
                    rec["input_ids"] = p_mat.detach().cpu()
                seq_batches.append(rec)

        return {"taps_4d": taps_4d, "seq_batches": seq_batches}

    # --- Stage 9B-0 Sequences ---
    if not only_stage9b1:
        if "catalogue" in s7_panel:
            from research.stage4_math_and_design.M5 import verify_m5
            fam_texts = [f"公有信息家族：{g.name}。\n{verify_m5.FROZEN_QUERY}" for g in s7_panel["catalogue"]]
        else:
            fam_texts = s7_panel["prose_by_fam"]
        fam_ids_s7 = [
            (tokenizer.encode(t, add_special_tokens=False) if tokenizer is not None else format_qwen_chat_prose_ids(None, t))
            for t in fam_texts
        ]
        s7_prose = [fam_ids_s7[int(fid)] for fid in s7_panel["fams_all"]]
        s7_pre_c16 = build_stage7_prehost_features(s7_panel["words_all"], s7_panel["fams_all"], mode="c16")
        s7_c16 = _run_seq(s7_pre_c16, s7_prose, proj_s7, STAGE7_N_SOFT_TOKENS, keep_full=True, keep_final=True)

        u_q8 = sorted(set(s8_panel["queries_all"]))
        q8_map = {q: format_qwen_chat_prose_ids(tokenizer, q) for q in u_q8}
        s8_prose = [q8_map[q] for q in s8_panel["queries_all"]]
        s8_pre_c16 = build_stage8_prehost_features(s8_panel["words_all"], s8_panel["fams_all"], mode="c16")
        s8_c16 = _run_seq(s8_pre_c16, s8_prose, proj_s8, DEFAULT_N_SOFT_TOKENS, keep_full=True, keep_final=False, keep_taps=False)

        nl_ids = [format_qwen_chat_prose_ids(tokenizer, p) for p in nl_prompts]
        nl_eval = _run_seq(None, nl_ids, None, 0, keep_full=True, keep_final=True, keep_taps=False)
        anc_texts = [f"[Anchor #{k}] Linear systems preserve superposition across orthogonal modes." for k in range(32)]
        anc_ids = [format_qwen_chat_prose_ids(tokenizer, p) for p in anc_texts]
        nl_anchor = _run_seq(None, anc_ids, None, 0, keep_full=True, keep_final=True, keep_taps=False)
    else:
        s7_c16 = {"taps_4d": None, "seq_batches": None}
        s8_c16 = {"seq_batches": None}
        nl_eval = {"seq_batches": None}
        nl_anchor = {"seq_batches": None}

    def _maybe_offload(name: str, obj: Any) -> Any:
        if cache_dir is None or obj is None:
            return obj
        p = cache_dir / f"{name}.pt"
        torch.save(obj, p)
        return p

    # --- Stage 9B-1 Clean Task A Sequences (offloaded to cache_dir on Colab to keep RAM low) ---
    u_qc = sorted(set(clean_panel["queries_all"]))
    qc_map = {q: format_qwen_chat_prose_ids(tokenizer, q, system_prompt=cta.SYSTEM_PROMPT_CLEAN) for q in u_qc}
    clean_prose = [qc_map[q] for q in clean_panel["queries_all"]]
    clean_pre_c16 = cta.build_clean_prehost_features(clean_panel["words_all"], clean_panel["fams_all"], mode="c16")
    clean_c16 = _run_seq(clean_pre_c16, clean_prose, proj_clean, cta.N_SOFT_TOKENS_TASK_A, keep_full=True, keep_final=False, keep_taps=True)
    clean_taps_c16 = clean_c16["taps_4d"]
    clean_seq_ref = _maybe_offload("clean_seq", clean_c16["seq_batches"])
    del clean_c16
    gc.collect()

    te_c = clean_panel["splits"]["test"]
    clean_te_prose = [qc_map[q] for q in te_c["queries"]]
    clean_er_pre = cta.build_clean_prehost_features(te_c["words_8"], te_c["fam_ids"], mode="erased")
    clean_mm_pre = cta.build_clean_prehost_features(te_c["words_8"], te_c["fam_ids"], mode="mismatched")
    clean_sw_pre = cta.build_clean_prehost_features(te_c["words_8"], te_c["fam_ids"], mode="swap", swap_perm=te_c["same_query_swap_partner"])
    clean_er = _run_seq(clean_er_pre, clean_te_prose, proj_clean, cta.N_SOFT_TOKENS_TASK_A, keep_full=True, keep_final=False, keep_taps=True)
    clean_er_taps = clean_er["taps_4d"]
    clean_er_ref = _maybe_offload("clean_er", clean_er["seq_batches"])
    del clean_er
    clean_mm = _run_seq(clean_mm_pre, clean_te_prose, proj_clean, cta.N_SOFT_TOKENS_TASK_A, keep_full=True, keep_final=False, keep_taps=True)
    clean_mm_taps = clean_mm["taps_4d"]
    clean_mm_ref = _maybe_offload("clean_mm", clean_mm["seq_batches"])
    del clean_mm
    clean_sw = _run_seq(clean_sw_pre, clean_te_prose, proj_clean, cta.N_SOFT_TOKENS_TASK_A, keep_full=True, keep_final=False, keep_taps=True)
    clean_sw_taps = clean_sw["taps_4d"]
    clean_sw_ref = _maybe_offload("clean_sw", clean_sw["seq_batches"])
    del clean_sw
    gc.collect()

    # --- Stage 9B-1 Task C Soft-Feature Sequences (offloaded to cache_dir on Colab) ---
    tc_cache = None
    if task_c_pack is not None:
        tc_q_ids = [format_qwen_chat_prose_ids(tokenizer, q, system_prompt=cta.SYSTEM_PROMPT_CLEAN) for q in task_c_pack["prompts"]]
        tc_run = _run_seq(task_c_pack["soft_x"], tc_q_ids, proj_tc, 4, keep_full=True, keep_final=False, keep_taps=True, bs_override=max(batch_size, 64))
        tc_cache = {"taps_4d": tc_run["taps_4d"], "seq_batches": _maybe_offload("task_c_seq", tc_run["seq_batches"])}
        del tc_run
        gc.collect()

    # --- Extract tail layers & release early layers 0..l_precliff-1 ---
    all_layers = get_decoder_layers(lm)
    tail_layers = [all_layers[i] for i in range(l_precliff, num_layers)]
    if hasattr(lm, "model") and hasattr(lm.model, "language_model") and hasattr(lm.model.language_model, "norm"):
        text_model = lm.model.language_model
        final_norm = text_model.norm
    elif hasattr(lm, "model") and hasattr(lm.model, "norm"):
        text_model = lm.model
        final_norm = text_model.norm
    elif hasattr(lm, "norm"):
        text_model = lm
        final_norm = lm.norm
    else:
        raise AttributeError("Cannot locate final_norm")
    out_emb = lm.lm_head if hasattr(lm, "lm_head") else lm.get_output_embeddings()
    lm_head_weight = out_emb.weight.detach().cpu()

    t_cfg = getattr(text_model, "config", getattr(lm, "config", None))
    layer_types = list(getattr(t_cfg, "layer_types", ["linear_attention"] * num_layers))
    gdn_tail_abs = [i for i in range(l_precliff, num_layers) if layer_types[i] == "linear_attention"]
    make_tail_runner = _build_tail_runner_factory(hb, tail_layers, text_model, l_precliff)

    for i in range(0, l_precliff):
        all_layers[i] = nn.Identity()
    if hasattr(embed_layer, "to"):
        embed_layer.to("cpu")
    if hasattr(out_emb, "to"):
        out_emb.to("cpu")
    del embed_layer, out_emb, lm
    gc.collect()
    if device.type == "cuda":
        torch.cuda.empty_cache()
        torch.cuda.reset_peak_memory_stats(device)

    _log_mem("after_cache_and_free_early")

    return {
        "device": device,
        "dtype": dtype,
        "cache_dir": cache_dir,
        "hidden_size": hidden_size,
        "num_layers": num_layers,
        "depth_indices": depth_indices,
        "l_early": l_early,
        "l_precliff": l_precliff,
        "gdn_tail_abs": gdn_tail_abs,
        "tail_layers": tail_layers,
        "final_norm": final_norm,
        "lm_head_weight": _maybe_offload("lm_head_weight", lm_head_weight),
        "make_tail_runner": make_tail_runner,
        "host_meta": hb["meta"],
        "s7_taps_c16": s7_c16["taps_4d"],
        "s7_seq_batches": s7_c16["seq_batches"],
        "s8_seq_batches": s8_c16["seq_batches"],
        "nl_eval_batches": nl_eval["seq_batches"],
        "nl_anchor_batches": nl_anchor["seq_batches"],
        "clean_taps_c16": clean_taps_c16,
        "clean_seq_batches": clean_seq_ref,
        "clean_er_batches": clean_er_ref,
        "clean_er_taps": clean_er_taps,
        "clean_mm_batches": clean_mm_ref,
        "clean_mm_taps": clean_mm_taps,
        "clean_sw_batches": clean_sw_ref,
        "clean_sw_taps": clean_sw_taps,
        "task_c_cache": tc_cache,
    }


def _make_em_mask(rec: Dict[str, Any], device: torch.device, prefix_gated: bool) -> Optional[torch.Tensor]:
    if not prefix_gated:
        return None
    b, seq_len = rec["attn"].shape
    mask = torch.zeros((b, seq_len), device=device, dtype=torch.float32)
    n_s = int(rec["n_soft"])
    if n_s > 0:
        mask[:, :n_s] = 1.0
    return mask


def _forward_tail_sequence(
    h_inj: torch.Tensor,
    rec: Dict[str, Any],
    ctx: Dict[str, Any],
    use_ckpt: bool = False,
) -> torch.Tensor:
    device = ctx["device"]
    attn = rec["attn"].to(device=device)
    runner = ctx["make_tail_runner"](attn, h_inj)
    h = h_inj
    for rel_i in range(len(ctx["tail_layers"])):
        if use_ckpt and torch.is_grad_enabled() and h.requires_grad:
            from torch.utils.checkpoint import checkpoint as grad_ckpt
            h = grad_ckpt(lambda x_in, ri=rel_i: runner(ri, x_in), h, use_reentrant=False)
        else:
            h = runner(rel_i, h)
    return ctx["final_norm"](h)


# =============================================================================
# 3. Stage 9B-0: Reproduction, Replay Verification, Trajectories, W_{a:b}, KL
# =============================================================================

def verify_hf_vs_replay_equivalence(ctx: Dict[str, Any], mock_tiny: bool = False) -> Dict[str, float]:
    """Assert HF Qwen3_5GatedDeltaNet output matches our exact replay within 1e-3 (BF16) & 1e-5 (FP32)."""
    gdn_abs = ctx["gdn_tail_abs"][0]
    rel_i = gdn_abs - ctx["l_precliff"]
    layer_mod = ctx["tail_layers"][rel_i]
    gdn_mod = layer_mod.linear_attn
    device = ctx["device"]
    dtype = ctx["dtype"]

    rec = ctx["s7_seq_batches"][0]
    h_in = rec["h_precliff"][:2].to(device=device, dtype=dtype)
    attn_2d = rec["attn"][:2].to(device=device)
    runner = ctx["make_tail_runner"](attn_2d, h_in)

    # Walk up to rel_i
    h = h_in
    for r in range(rel_i):
        h = runner(r, h)

    captured: Dict[str, torch.Tensor] = {}

    def _pre_hook(_mod, args, kwargs):
        hs_in = args[0] if args else kwargs["hidden_states"]
        captured["in"] = hs_in.detach()
        captured["mask"] = kwargs.get("attention_mask")

    def _post_hook(_mod, _args, out):
        y = out[0] if isinstance(out, tuple) else out
        captured["hf_out"] = y.detach()

    h1 = gdn_mod.register_forward_pre_hook(_pre_hook, with_kwargs=True)
    h2 = gdn_mod.register_forward_hook(_post_hook)
    try:
        with torch.no_grad():
            _ = runner(rel_i, h)
    finally:
        h1.remove()
        h2.remove()

    rep = dd.extract_qwen35_gdn_factors(gdn_mod, captured["in"], attention_mask=captured["mask"], compute_dtype=torch.float32)
    diff_bf16 = (rep["y_out"].float() - captured["hf_out"].float()).abs()
    bf16_max_err = float(diff_bf16.max().item())
    bf16_mean_err = float(diff_bf16.mean().item())
    hf_max_abs = float(captured["hf_out"].float().abs().max().item())
    bf16_rel_err = bf16_max_err / max(1e-6, hf_max_abs)

    # Exact FP32 diagnostic check on cloned single GDN submodule (zero BF16 ULP discretization)
    gdn_fp32 = copy.deepcopy(gdn_mod).to(device=device, dtype=torch.float32)
    with torch.no_grad():
        x_f32 = captured["in"][:, :12].float()
        m_f32 = captured["mask"][:, :12] if captured["mask"] is not None else None
        hf_f32_out = gdn_fp32(x_f32, attention_mask=m_f32)
        if isinstance(hf_f32_out, tuple):
            hf_f32_out = hf_f32_out[0]
        fac = dd.extract_qwen35_gdn_factors(gdn_fp32, x_f32, attention_mask=m_f32, compute_dtype=torch.float32)
        fp32_y_out_err = float((fac["y_out"] - hf_f32_out).abs().max().item())
        col_ref = dd.hf_column_deltanet_np(
            fac["k_t"].cpu().numpy(),
            fac["alpha_t"].cpu().numpy(),
            fac["beta_t"].cpu().numpy(),
            fac["v_t"].cpu().numpy(),
            fac["q_t"].cpu().numpy(),
        )
        fp32_core_err = float(np.max(np.abs(fac["y_core"].cpu().numpy() - col_ref["y"])))
    del gdn_fp32
    assert fp32_y_out_err <= 1e-5, f"FP32 full GDN module replay mismatch {fp32_y_out_err} > 1e-5"
    assert fp32_core_err <= 1e-5, f"FP32 core replay mismatch {fp32_core_err} > 1e-5"
    assert bf16_mean_err <= 1e-3 and bf16_rel_err <= 1e-2, (
        f"BF16 replay mismatch max={bf16_max_err}, mean={bf16_mean_err}, rel={bf16_rel_err}"
    )
    return {
        "bf16_max_abs_y_err": bf16_max_err,
        "bf16_mean_abs_y_err": bf16_mean_err,
        "bf16_rel_max_err": bf16_rel_err,
        "hf_out_max_abs": hf_max_abs,
        "fp32_max_abs_y_out_err": fp32_y_out_err,
        "fp32_max_abs_core_err": fp32_core_err,
        "verified_layer": int(gdn_abs),
    }


def train_stage9b0_shortcut(
    ctx: Dict[str, Any],
    s7_panel: Dict[str, Any],
    s8_panel: Dict[str, Any],
    prefix_gated: bool,
    epochs: int = 12,
    lr: float = 2.5e-3,
    seed: int = 20260850,
    use_ckpt: bool = False,
) -> Dict[str, Any]:
    """Reproduce Stage 8B-2 S3 (`seed=20260850`) in un-gated or prefix hard-gated mode."""
    torch.manual_seed(seed)
    device = ctx["device"]
    dtype = ctx["dtype"]
    hidden_size = ctx["hidden_size"]
    r_tap = min(64, hidden_size)
    shortcut = dd.PreCliffBF16Shortcut(hidden_size=hidden_size, r_tap=r_tap).to(device=device)
    head_s7 = nn.Linear(hidden_size, 16, device=device, dtype=torch.float32)
    head_s8 = nn.Linear(hidden_size, 8, device=device, dtype=torch.float32)
    opt_s = dd.BF16MasterAdamW(shortcut, lr=lr, weight_decay=1e-2)
    opt_h = torch.optim.AdamW(list(head_s7.parameters()) + list(head_s8.parameters()), lr=5e-3, weight_decay=1e-1)

    tr7_0, tr7_1 = s7_panel["split_slices"]["train"]
    dv7_0, dv7_1 = s7_panel["split_slices"]["dev"]
    y7_all = s7_panel["states_all"]
    tr8_0, tr8_1 = s8_panel["split_slices"]["train"]
    h1b_all = np.concatenate([s8_panel["splits"][s]["h_1b"] for s in ("train", "dev", "test")], axis=0)
    anchor_batches = ctx["nl_anchor_batches"]

    def _run_batch(rec: Dict[str, Any]) -> torch.Tensor:
        h_pre = rec["h_precliff"].to(device=device, dtype=dtype)
        h_ear = rec["h_early"].to(device=device, dtype=dtype)
        em_m = _make_em_mask(rec, device, prefix_gated)
        h_inj = shortcut(h_pre, h_ear, em_mask=em_m)
        return _forward_tail_sequence(h_inj, rec, ctx, use_ckpt=use_ckpt and torch.is_grad_enabled())

    best_dv = float("inf")
    best_sd = {k: v.detach().cpu().clone() for k, v in shortcut.state_dict().items()}
    t0 = time.perf_counter()

    for _ep in range(epochs):
        shortcut.train()
        head_s7.train()
        head_s8.train()
        for step_i, rec in enumerate(ctx["s7_seq_batches"]):
            b_idx = rec["b_idx"]
            in_tr = (b_idx >= tr7_0) & (b_idx < tr7_1)
            if not np.any(in_tr):
                continue
            opt_s.zero_grad()
            opt_h.zero_grad(set_to_none=True)
            h_out = _run_batch(rec)
            pp = rec["prose_pos"].to(device=device)
            h_p = h_out[torch.arange(len(b_idx), device=device), pp, :].float()
            mask_t = torch.from_numpy(in_tr).to(device=device)
            rm_h = h_p[mask_t] * torch.rsqrt(h_p[mask_t].pow(2).mean(dim=-1, keepdim=True) + 1e-6)
            y_t = torch.from_numpy(y7_all[b_idx[in_tr]]).to(device=device, dtype=torch.long)
            loss = F.cross_entropy(head_s7(rm_h), y_t)
            if not prefix_gated and len(anchor_batches) > 0 and (step_i % 2 == 0):
                anc = anchor_batches[step_i % len(anchor_batches)]
                h_anc = _run_batch(anc).float()
                loss = loss + 2.5 * F.mse_loss(h_anc, anc["h_final"].to(device=device, dtype=torch.float32))
            loss.backward()
            opt_h.step()
            opt_s.step()

        for rec in ctx["s8_seq_batches"]:
            b_idx = rec["b_idx"]
            in_tr = (b_idx >= tr8_0) & (b_idx < tr8_1)
            if not np.any(in_tr):
                continue
            opt_s.zero_grad()
            opt_h.zero_grad(set_to_none=True)
            h_out = _run_batch(rec)
            pp = rec["prose_pos"].to(device=device)
            h_p = h_out[torch.arange(len(b_idx), device=device), pp, :].float()
            mask_t = torch.from_numpy(in_tr).to(device=device)
            rm_h = h_p[mask_t] * torch.rsqrt(h_p[mask_t].pow(2).mean(dim=-1, keepdim=True) + 1e-6)
            tgt_h = torch.from_numpy(h1b_all[b_idx[in_tr]]).to(device=device, dtype=torch.float32)
            loss_8 = F.mse_loss(F.normalize(head_s8(rm_h), dim=-1), tgt_h)
            loss_8.backward()
            opt_h.step()
            opt_s.step()

        shortcut.eval()
        head_s7.eval()
        dv_losses: List[float] = []
        with torch.no_grad():
            for rec in ctx["s7_seq_batches"]:
                b_idx = rec["b_idx"]
                in_dv = (b_idx >= dv7_0) & (b_idx < dv7_1)
                if not np.any(in_dv):
                    continue
                h_out = _run_batch(rec)
                pp = rec["prose_pos"].to(device=device)
                h_p = h_out[torch.arange(len(b_idx), device=device), pp, :].float()
                mask_d = torch.from_numpy(in_dv).to(device=device)
                rm_d = h_p[mask_d] * torch.rsqrt(h_p[mask_d].pow(2).mean(dim=-1, keepdim=True) + 1e-6)
                y_d = torch.from_numpy(y7_all[b_idx[in_dv]]).to(device=device, dtype=torch.long)
                dv_losses.append(float(F.cross_entropy(head_s7(rm_d), y_d).item()))
        mean_dv = float(np.mean(dv_losses)) if dv_losses else 0.0
        if mean_dv < best_dv:
            best_dv = mean_dv
            best_sd = {k: v.detach().cpu().clone() for k, v in shortcut.state_dict().items()}
        print(
            f"[9B-0 train gated={prefix_gated} ep={_ep + 1}/{epochs}] dev_ce={mean_dv:.4f} best={best_dv:.4f} elapsed={time.perf_counter() - t0:.1f}s",
            flush=True,
        )

    shortcut.load_state_dict({k: v.to(device=device, dtype=torch.bfloat16) for k, v in best_sd.items()})
    shortcut.eval()
    return {
        "shortcut": shortcut,
        "state_dict_cpu": best_sd,
        "param_count": shortcut.param_count(),
        "bf16_bytes": shortcut.bf16_bytes(),
        "alpha_gate_final": float(shortcut.alpha_gate.detach().float().item()),
        "best_dev_ce": float(best_dv),
        "train_wall_s": round(time.perf_counter() - t0, 3),
    }


@torch.no_grad()
def extract_tail_gdn_trajectories_and_final(
    ctx: Dict[str, Any],
    shortcut: Optional[nn.Module],
    prefix_gated: bool,
    batches: Sequence[Dict[str, Any]],
    indices_mask_fn: Optional[Callable[[np.ndarray], np.ndarray]] = None,
    include_z: bool = True,
    include_qv: bool = True,
    include_h_inj: bool = True,
    include_h_final: bool = True,
) -> Dict[str, Any]:
    """Run L24..L_final capturing per-batch tail GDN factors."""
    device = ctx["device"]
    dtype = ctx["dtype"]
    gdn_abs = ctx["gdn_tail_abs"]
    l_pre = ctx["l_precliff"]
    tail_layers = ctx["tail_layers"]

    records: List[Dict[str, Any]] = []
    for rec in batches:
        b_idx = rec["b_idx"]
        keep = np.ones(len(b_idx), dtype=bool) if indices_mask_fn is None else indices_mask_fn(b_idx)
        if not np.any(keep):
            continue
        k_t = torch.from_numpy(keep)
        h_pre = rec["h_precliff"][k_t].to(device=device, dtype=dtype)
        h_ear = rec["h_early"][k_t].to(device=device, dtype=dtype)
        attn = rec["attn"][k_t].to(device=device)
        if shortcut is None:
            h_inj = h_pre
        else:
            em_m = _make_em_mask({"attn": attn, "n_soft": rec["n_soft"]}, device, prefix_gated)
            h_inj = shortcut(h_pre, h_ear, em_mask=em_m)

        runner = ctx["make_tail_runner"](attn, h_inj)
        gdn_inputs: Dict[int, Tuple[torch.Tensor, Optional[torch.Tensor]]] = {}
        hooks = []

        for abs_l in gdn_abs:
            gdn_mod = tail_layers[abs_l - l_pre].linear_attn

            def _make_pre(l_id: int):
                def _pre(_mod, args, kwargs):
                    hs_in = args[0] if args else kwargs["hidden_states"]
                    gdn_inputs[l_id] = (hs_in.detach(), kwargs.get("attention_mask"))
                return _pre

            hooks.append(gdn_mod.register_forward_pre_hook(_make_pre(abs_l), with_kwargs=True))

        try:
            h = h_inj
            for rel_i in range(len(tail_layers)):
                h = runner(rel_i, h)
            h_fin = ctx["final_norm"](h) if include_h_final else None
        finally:
            for hk in hooks:
                hk.remove()

        per_layer_cpu: Dict[int, Dict[str, torch.Tensor]] = {}
        for abs_l in gdn_abs:
            gdn_mod = tail_layers[abs_l - l_pre].linear_attn
            hs_in, mask_in = gdn_inputs[abs_l]
            fac = dd.extract_qwen35_gdn_factors(gdn_mod, hs_in, attention_mask=mask_in, return_output=False)
            ld: Dict[str, torch.Tensor] = {
                "k_t": fac["k_t"].to(device="cpu", dtype=torch.bfloat16),
                "alpha_t": fac["alpha_t"].to(device="cpu", dtype=torch.float32),
                "beta_t": fac["beta_t"].to(device="cpu", dtype=torch.float32),
            }
            if include_qv:
                ld["q_t"] = fac["q_t"].to(device="cpu", dtype=torch.bfloat16)
                ld["v_t"] = fac["v_t"].to(device="cpu", dtype=torch.bfloat16)
            if include_z:
                ld["z_t"] = fac["z_t"].to(device="cpu", dtype=torch.bfloat16)
            per_layer_cpu[abs_l] = ld

        item: Dict[str, Any] = {
            "b_idx": b_idx[keep],
            "attn": rec["attn"][k_t].cpu(),
            "prose_pos": rec["prose_pos"][k_t].cpu(),
            "n_soft": int(rec["n_soft"]),
            "layers": per_layer_cpu,
        }
        if include_h_inj:
            item["h_inj"] = h_inj.detach().cpu()
        if include_h_final and h_fin is not None:
            item["h_final"] = h_fin.detach().cpu()
        if "input_ids" in rec:
            item["input_ids"] = rec["input_ids"][k_t].cpu()
        records.append(item)

    return {"records": records}


def save_stratified_probe_trajectories(
    out_dir: Path,
    stem: str,
    traj_s7_recs: Optional[Sequence[Dict[str, Any]]],
    traj_nl_recs: Optional[Sequence[Dict[str, Any]]],
    s7_te_start: int,
    s7_states: np.ndarray,
    regime_name: str,
) -> List[Dict[str, Any]]:
    """Save stratified EM and NL (k_t, alpha_t, beta_t, v_t, q_t) trajectories across all tail GDN layers (<= 20 MiB each)."""
    keep_keys = ("k_t", "alpha_t", "beta_t", "v_t", "q_t")
    saved_meta: List[Dict[str, Any]] = []

    if traj_s7_recs is not None:
        picked_em: List[Dict[str, Any]] = []
        for rec in traj_s7_recs:
            for i_loc, g_idx in enumerate(rec["b_idx"]):
                cls = int(s7_states[int(g_idx)])
                if cls == 0 or not picked_em:
                    vlen = int(rec["attn"][i_loc].sum().item())
                    picked_em.append({
                        "packet_idx": int(g_idx),
                        "class_label": cls,
                        "n_soft": int(rec["n_soft"]),
                        "valid_len": vlen,
                        "layers": {
                            l: {fk: fd[fk][i_loc : i_loc + 1, :vlen].clone() for fk in keep_keys}
                            for l, fd in rec["layers"].items()
                        },
                    })
                    break
            if picked_em:
                break
        out_em = out_dir / f"{stem}_em.pt"
        torch.save({"regime": regime_name, "kind": "em", "probes": picked_em}, out_em)
        sz_em = int(out_em.stat().st_size)
        assert sz_em <= MAX_PT_BYTES, f"{out_em.name} exceeded {MAX_PT_BYTES} bytes: {sz_em}"
        saved_meta.append({"file": out_em.name, "bytes": sz_em, "n_probes": len(picked_em)})

    if traj_nl_recs is not None:
        picked_nl: List[Dict[str, Any]] = []
        for rec in traj_nl_recs:
            for i_loc, g_idx in enumerate(rec["b_idx"]):
                if len(picked_nl) < 2:
                    vlen = int(rec["attn"][i_loc].sum().item())
                    picked_nl.append({
                        "prompt_idx": int(g_idx),
                        "valid_len": vlen,
                        "layers": {
                            l: {fk: fd[fk][i_loc : i_loc + 1, :vlen].clone() for fk in keep_keys}
                            for l, fd in rec["layers"].items()
                        },
                    })
            if len(picked_nl) >= 2:
                break
        out_nl = out_dir / f"{stem}_nl.pt"
        torch.save({"regime": regime_name, "kind": "nl", "probes": picked_nl}, out_nl)
        sz_nl = int(out_nl.stat().st_size)
        assert sz_nl <= MAX_PT_BYTES, f"{out_nl.name} exceeded {MAX_PT_BYTES} bytes: {sz_nl}"
        saved_meta.append({"file": out_nl.name, "bytes": sz_nl, "n_probes": len(picked_nl)})

    return saved_meta


def _resolve_obj(obj: Any) -> Any:
    if isinstance(obj, Path):
        return torch.load(obj, weights_only=False)
    return obj


@torch.no_grad()
def fit_e_basis_streaming(
    ctx: Dict[str, Any],
    s7_seq_batches: Sequence[Dict[str, Any]],
    tr7_0: int,
    tr7_1: int,
    states_all: np.ndarray,
    num_classes: int = 16,
) -> Dict[int, np.ndarray]:
    """Streaming FP64 class-centroid SVD equivalent to fit_physical_discriminant_basis_np without storing train trajectories."""
    device = ctx["device"]
    dtype = ctx["dtype"]
    gdn_abs = ctx["gdn_tail_abs"]
    l_pre = ctx["l_precliff"]
    tail_layers = ctx["tail_layers"]

    class_sum: Dict[int, np.ndarray] = {}
    class_cnt = np.zeros(num_classes, dtype=np.int64)

    for rec in s7_seq_batches:
        b_idx = rec["b_idx"]
        keep = (b_idx >= tr7_0) & (b_idx < tr7_1)
        if not np.any(keep):
            continue
        k_t = torch.from_numpy(keep)
        h_pre = rec["h_precliff"][k_t].to(device=device, dtype=dtype)
        attn = rec["attn"][k_t].to(device=device)
        n_s = int(rec["n_soft"])
        y_b = states_all[b_idx[keep]].astype(np.int64)
        for c in range(num_classes):
            class_cnt[c] += int(np.sum(y_b == c))

        runner = ctx["make_tail_runner"](attn, h_pre)
        gdn_inputs: Dict[int, Tuple[torch.Tensor, Optional[torch.Tensor]]] = {}
        hooks = []
        for abs_l in gdn_abs:
            gdn_mod = tail_layers[abs_l - l_pre].linear_attn

            def _make_pre(l_id: int):
                def _pre(_mod, args, kwargs):
                    hs_in = args[0] if args else kwargs["hidden_states"]
                    gdn_inputs[l_id] = (hs_in.detach(), kwargs.get("attention_mask"))
                return _pre

            hooks.append(gdn_mod.register_forward_pre_hook(_make_pre(abs_l), with_kwargs=True))
        try:
            h = h_pre
            for rel_i in range(len(tail_layers)):
                h = runner(rel_i, h)
        finally:
            for hk in hooks:
                hk.remove()

        for abs_l in gdn_abs:
            gdn_mod = tail_layers[abs_l - l_pre].linear_attn
            hs_in, mask_in = gdn_inputs[abs_l]
            fac = dd.extract_qwen35_gdn_factors(gdn_mod, hs_in, attention_mask=mask_in, return_output=False)
            rep = dd.replay_deltanet_torch(
                fac["k_t"][:, :n_s], fac["alpha_t"][:, :n_s], fac["beta_t"][:, :n_s],
                fac["v_t"][:, :n_s], fac["q_t"][:, :n_s], compute_dtype=torch.float32
            )
            s_fin = rep["s_final"].double().cpu().numpy()  # (b_tr, H_v, d_v, d_k)
            if abs_l not in class_sum:
                _, h_v, d_v, d_k = s_fin.shape
                class_sum[abs_l] = np.zeros((num_classes, h_v, d_v, d_k), dtype=np.float64)
            for c in range(num_classes):
                m_c = y_b == c
                if np.any(m_c):
                    class_sum[abs_l][c] += np.sum(s_fin[m_c], axis=0)

    total_n = int(np.sum(class_cnt))
    e_basis_by_layer_head: Dict[int, np.ndarray] = {}
    for abs_l in gdn_abs:
        csum = class_sum[abs_l]
        _, h_v, _, d_k = csum.shape
        rank_e = min(15, d_k)
        e_lh = np.empty((h_v, d_k, rank_e), dtype=np.float64)
        global_s = np.sum(csum, axis=0) / max(1, total_n)
        for h_i in range(h_v):
            diffs = []
            for c in range(num_classes):
                cnt = int(class_cnt[c])
                if cnt > 0:
                    p_c = float(cnt) / float(total_n)
                    diffs.append(math.sqrt(p_c) * (csum[c, h_i] / float(cnt) - global_s[h_i]))
            mat = np.concatenate(diffs, axis=0)
            _, _, vt = np.linalg.svd(mat, full_matrices=False)
            r_use = min(rank_e, vt.shape[0], vt.shape[1])
            e_lh[h_i] = vt[:r_use].T.copy()
        e_basis_by_layer_head[abs_l] = e_lh
    return e_basis_by_layer_head


@torch.no_grad()
def compute_dissipation_windows(
    ctx: Dict[str, Any],
    recs0: Sequence[Dict[str, Any]],
    recs1: Sequence[Dict[str, Any]],
    e_basis_by_layer_head: Dict[int, np.ndarray],
    win_specs: Sequence[Tuple[str, Callable[[int, int], int], Callable[[int, int], int], bool]],
) -> Dict[str, Any]:
    """Compute exact FP64 W_bar - W_base across specified windows and physical subspace E^T Delta_W E."""
    device = ctx["device"]
    gdn_abs = ctx["gdn_tail_abs"]
    results: Dict[str, Any] = {}

    def _agg_window(
        win_name: str,
        a_fn: Callable[[int, int], int],
        b_fn: Callable[[int, int], int],
        use_subspace: bool,
    ) -> Dict[str, Any]:
        lam_max_all: List[float] = []
        pos_mass_all: List[float] = []
        frob_all: List[float] = []
        sub_lam_max_all: List[float] = []
        sub_tr_mean_all: List[float] = []
        max_frob_id_err = 0.0
        per_layer_lam_max: Dict[str, float] = {}

        for abs_l in gdn_abs:
            l_lams: List[float] = []
            e_lh_np = e_basis_by_layer_head.get(abs_l)  # (H_v, d_k, r)
            e_lh_t = torch.from_numpy(e_lh_np).to(device=device, dtype=torch.float64) if (use_subspace and e_lh_np is not None) else None

            for r0, r1 in zip(recs0, recs1):
                l0 = r0["layers"][abs_l]
                l1 = r1["layers"][abs_l]
                n_s = int(r0["n_soft"])
                valid_lens = r0["attn"].sum(dim=1).tolist()
                for vlen_val in sorted(set(int(x) for x in valid_lens)):
                    sub_idx = [i for i, vl in enumerate(valid_lens) if int(vl) == vlen_val]
                    a = a_fn(n_s, vlen_val)
                    b = b_fn(n_s, vlen_val)
                    if a > b or b >= vlen_val:
                        continue
                    idx_t = torch.tensor(sub_idx, dtype=torch.long)
                    w0_res = dd.compute_dissipation_batch_fp64_torch(
                        l0["k_t"][idx_t].to(device), l0["alpha_t"][idx_t].to(device), l0["beta_t"][idx_t].to(device), a, b
                    )
                    w1_res = dd.compute_dissipation_batch_fp64_torch(
                        l1["k_t"][idx_t].to(device), l1["alpha_t"][idx_t].to(device), l1["beta_t"][idx_t].to(device), a, b
                    )
                    max_frob_id_err = max(max_frob_id_err, w0_res["max_identity_frob_err"], w1_res["max_identity_frob_err"])
                    dw = 0.5 * ((w1_res["W"] - w0_res["W"]) + (w1_res["W"] - w0_res["W"]).transpose(-1, -2))
                    eigs = torch.linalg.eigvalsh(dw)
                    lam_max_vals = eigs[..., -1].cpu().numpy().ravel()
                    pos_mass_vals = torch.clamp(eigs, min=0.0).sum(dim=-1).cpu().numpy().ravel()
                    frob_vals = torch.linalg.matrix_norm(dw, ord="fro").cpu().numpy().ravel()
                    lam_max_all.extend(lam_max_vals.tolist())
                    l_lams.extend(lam_max_vals.tolist())
                    pos_mass_all.extend(pos_mass_vals.tolist())
                    frob_all.extend(frob_vals.tolist())

                    if e_lh_t is not None:
                        sub_dw = torch.matmul(e_lh_t.unsqueeze(0).transpose(-1, -2), torch.matmul(dw, e_lh_t.unsqueeze(0)))
                        sub_dw = 0.5 * (sub_dw + sub_dw.transpose(-1, -2))
                        sub_eigs = torch.linalg.eigvalsh(sub_dw)
                        sub_lam_max_all.extend(sub_eigs[..., -1].cpu().numpy().ravel().tolist())
                        sub_tr_mean_all.extend(sub_eigs.mean(dim=-1).cpu().numpy().ravel().tolist())

            per_layer_lam_max[f"L{abs_l}"] = float(np.mean(l_lams)) if l_lams else 0.0

        out = {
            "window": win_name,
            "mean_lambda_max": float(np.mean(lam_max_all)) if lam_max_all else 0.0,
            "max_lambda_max": float(np.max(lam_max_all)) if lam_max_all else 0.0,
            "mean_pos_spectral_mass": float(np.mean(pos_mass_all)) if pos_mass_all else 0.0,
            "mean_frob_norm": float(np.mean(frob_all)) if frob_all else 0.0,
            "max_telescoping_vs_gram_err": float(max_frob_id_err),
            "per_layer_mean_lambda_max": per_layer_lam_max,
        }
        if use_subspace and sub_lam_max_all:
            out["subspace_mean_lambda_max"] = float(np.mean(sub_lam_max_all))
            out["subspace_max_lambda_max"] = float(np.max(sub_lam_max_all))
            out["subspace_mean_trace_avg"] = float(np.mean(sub_tr_mean_all))
            out["accelerated_erasure_fraction"] = float(np.mean(np.array(sub_lam_max_all) > 1e-10))
        return out

    for win_name, a_fn, b_fn, use_sub in win_specs:
        results[win_name] = _agg_window(win_name, a_fn, b_fn, use_sub)
    return results


@torch.no_grad()
def compute_dissipation_suite(
    ctx: Dict[str, Any],
    s0_s7: Sequence[Dict[str, Any]],
    s3_s7: Sequence[Dict[str, Any]],
    s0_nl: Sequence[Dict[str, Any]],
    s3_nl: Sequence[Dict[str, Any]],
    e_basis_by_layer_head: Dict[int, np.ndarray],
) -> Dict[str, Any]:
    """Compute exact FP64 W_bar - W_base across all 5 windows and physical subspace E^T Delta_W E."""
    res_s7 = compute_dissipation_windows(
        ctx, s0_s7, s3_s7, e_basis_by_layer_head,
        [
            ("W_prefix", lambda _ns, _vl: 0, lambda ns, _vl: max(0, ns - 1), True),
            ("W_post_prefix", lambda ns, _vl: ns, lambda _ns, vl: vl - 1, True),
            ("W_post_conv", lambda ns, _vl: ns + 3, lambda _ns, vl: vl - 1, True),
            ("W_full_em", lambda _ns, _vl: 0, lambda _ns, vl: vl - 1, True),
        ],
    )
    res_nl = compute_dissipation_windows(
        ctx, s0_nl, s3_nl, e_basis_by_layer_head,
        [("W_pure_nl", lambda _ns, _vl: 0, lambda _ns, vl: vl - 1, False)],
    )
    return {**res_s7, **res_nl}


def _select_cf_factors(
    base_l: Dict[str, torch.Tensor],
    donor_l: Dict[str, torch.Tensor],
    fac_name: str,
    suffix_only: bool,
    n_soft: int,
) -> Dict[str, torch.Tensor]:
    out = {k: v.clone() for k, v in base_l.items()}
    keys = ("k_t", "alpha_t", "beta_t") if fac_name == "k_alpha_beta" else (fac_name,)
    s_idx = n_soft if suffix_only else 0
    for fk in keys:
        out[fk][:, s_idx:] = donor_l[fk][:, s_idx:]
    return out


@torch.no_grad()
def _reforward_cf_pair(
    ctx: Dict[str, Any],
    r0: Dict[str, Any],
    r1: Dict[str, Any],
    is_forward_inj: bool,
    fac_name: str,
    suffix_only: bool,
) -> torch.Tensor:
    device = ctx["device"]
    tail_layers = ctx["tail_layers"]
    l_pre = ctx["l_precliff"]
    gdn_abs = ctx["gdn_tail_abs"]
    base_r, donor_r = (r0, r1) if is_forward_inj else (r1, r0)
    h_start = base_r["h_inj"].to(device=device, dtype=ctx["dtype"])
    attn = base_r["attn"].to(device=device)
    n_s = int(base_r["n_soft"])
    runner = ctx["make_tail_runner"](attn, h_start)

    cf_outs: Dict[int, torch.Tensor] = {}
    for abs_l in gdn_abs:
        cf_fac = _select_cf_factors(base_r["layers"][abs_l], donor_r["layers"][abs_l], fac_name, suffix_only, n_s)
        rep = dd.replay_deltanet_torch(
            cf_fac["k_t"].to(device), cf_fac["alpha_t"].to(device), cf_fac["beta_t"].to(device),
            cf_fac["v_t"].to(device), cf_fac["q_t"].to(device), compute_dtype=torch.float32
        )
        gdn_mod = tail_layers[abs_l - l_pre].linear_attn
        cf_outs[abs_l] = dd.apply_gdn_output_proj(gdn_mod, rep["y"], cf_fac["z_t"].to(device)).to(dtype=ctx["dtype"])

    hooks = []
    for abs_l in gdn_abs:
        gdn_mod = tail_layers[abs_l - l_pre].linear_attn
        y_sub = cf_outs[abs_l]

        def _make_post(y_rep: torch.Tensor):
            def _post(_mod, _args, _out):
                return y_rep
            return _post

        hooks.append(gdn_mod.register_forward_hook(_make_post(y_sub)))

    try:
        h = h_start
        for rel_i in range(len(tail_layers)):
            h = runner(rel_i, h)
        return ctx["final_norm"](h)
    finally:
        for hk in hooks:
            hk.remove()


@torch.no_grad()
def run_counterfactual_s7(
    ctx: Dict[str, Any],
    s0_s7: Sequence[Dict[str, Any]],
    s3_s7: Sequence[Dict[str, Any]],
    s7_panel: Dict[str, Any],
    s0_probe_weights: Dict[str, Any],
    fast_mode: bool = False,
) -> Dict[str, Any]:
    """Run S7 component-isolated + closed-loop downstream counterfactuals without holding NL trajectories."""
    device = ctx["device"]
    gdn_abs = ctx["gdn_tail_abs"]
    te7_0, te7_1 = s7_panel["split_slices"]["test"]
    y7_te = s7_panel["states_all"][te7_0:te7_1]
    factors_single = ("k_t", "alpha_t", "beta_t", "v_t", "q_t", "k_alpha_beta")

    component_isolated: Dict[str, Any] = {}
    probe_layer = gdn_abs[0]
    t_cf = time.perf_counter()

    # Precompute frozen S0 reference final state & prefix base states once across all 24 counterfactual loops
    s0_ref_cache: List[torch.Tensor] = []
    prefix_base_cache: Dict[bool, List[Optional[torch.Tensor]]] = {True: [], False: []}
    for r0, r1 in zip(s0_s7, s3_s7):
        l_ref = r0["layers"][probe_layer]
        n_s = int(r0["n_soft"])
        ref_rep = dd.replay_deltanet_torch(
            l_ref["k_t"].to(device), l_ref["alpha_t"].to(device), l_ref["beta_t"].to(device),
            l_ref["v_t"].to(device), l_ref["q_t"].to(device), compute_dtype=torch.float32
        )
        s0_ref_cache.append(ref_rep["s_final"].detach())
        for is_fwd in (True, False):
            base_r = r0 if is_fwd else r1
            l_base = base_r["layers"][probe_layer]
            if n_s > 0:
                init_src = dd.replay_deltanet_torch(
                    l_base["k_t"][:, :n_s].to(device), l_base["alpha_t"][:, :n_s].to(device),
                    l_base["beta_t"][:, :n_s].to(device), l_base["v_t"][:, :n_s].to(device),
                    l_base["q_t"][:, :n_s].to(device), compute_dtype=torch.float32
                )
                prefix_base_cache[is_fwd].append(init_src["s_final"].detach())
            else:
                prefix_base_cache[is_fwd].append(None)

    for mode_label, is_forward_inj in (("forward_injection_S0_to_S3", True), ("leave_one_out_restore_S3_to_S0", False)):
        for suffix_only in (False, True):
            win_tag = "suffix_only" if suffix_only else "full_seq"
            sub_res: Dict[str, Any] = {}
            for fac in factors_single:
                rel_errs, cosines = [], []
                for bi, (r0, r1) in enumerate(zip(s0_s7, s3_s7)):
                    base_r, donor_r = (r0, r1) if is_forward_inj else (r1, r0)
                    l_base = base_r["layers"][probe_layer]
                    l_don = donor_r["layers"][probe_layer]
                    n_s = int(r0["n_soft"])

                    cf_fac = _select_cf_factors(l_base, l_don, fac, suffix_only, n_s)
                    if suffix_only and n_s > 0:
                        cf_rep = dd.replay_deltanet_torch(
                            cf_fac["k_t"][:, n_s:].to(device), cf_fac["alpha_t"][:, n_s:].to(device),
                            cf_fac["beta_t"][:, n_s:].to(device), cf_fac["v_t"][:, n_s:].to(device),
                            cf_fac["q_t"][:, n_s:].to(device), s_init=prefix_base_cache[is_forward_inj][bi], compute_dtype=torch.float32
                        )
                    else:
                        cf_rep = dd.replay_deltanet_torch(
                            cf_fac["k_t"].to(device), cf_fac["alpha_t"].to(device), cf_fac["beta_t"].to(device),
                            cf_fac["v_t"].to(device), cf_fac["q_t"].to(device), compute_dtype=torch.float32
                        )

                    s0_fin = s0_ref_cache[bi]
                    scf_fin = cf_rep["s_final"]
                    diff_norm = torch.linalg.matrix_norm(scf_fin - s0_fin, ord="fro")
                    base_norm = torch.clamp(torch.linalg.matrix_norm(s0_fin, ord="fro"), min=1e-8)
                    rel_errs.extend((diff_norm / base_norm).cpu().numpy().ravel().tolist())
                    dot = (scf_fin * s0_fin).sum(dim=(-1, -2))
                    n_cf = torch.clamp(torch.linalg.matrix_norm(scf_fin, ord="fro"), min=1e-8)
                    cosines.extend((dot / (n_cf * base_norm)).cpu().numpy().ravel().tolist())

                sub_res[fac] = {
                    "mean_rel_delta_S_norm_vs_S0": float(np.mean(rel_errs)),
                    "mean_state_cos_vs_S0": float(np.mean(cosines)),
                }
            component_isolated[f"{mode_label}__{win_tag}"] = sub_res
            print(f"[9B-0 cf_s7_iso] {mode_label}__{win_tag} elapsed={time.perf_counter() - t_cf:.1f}s", flush=True)

    closed_loop_s7: Dict[str, Any] = {}
    cf_factors = ("k_t", "alpha_t", "beta_t", "v_t", "q_t", "z_t", "k_alpha_beta") if not fast_mode else ("k_t", "alpha_t", "v_t", "q_t", "k_alpha_beta")
    w_p, b_p, temp_p = s0_probe_weights["w"], s0_probe_weights["b"], s0_probe_weights["T"]
    for mode_label, is_fwd in (("forward_injection_S0_to_S3", True), ("leave_one_out_restore_S3_to_S0", False)):
        closed_loop_s7[mode_label] = {}
        for fac in cf_factors:
            s7_prose_out = np.empty((te7_1 - te7_0, ctx["hidden_size"]), dtype=np.float32)
            for r0, r1 in zip(s0_s7, s3_s7):
                h_fin = _reforward_cf_pair(ctx, r0, r1, is_fwd, fac, suffix_only=False)
                pp = r0["prose_pos"].to(device=device)
                rel_idx = r0["b_idx"] - te7_0
                s7_prose_out[rel_idx] = h_fin[torch.arange(len(rel_idx), device=device), pp, :].float().cpu().numpy()
            x_rm = s9b1.rmsnorm_np(s7_prose_out).astype(np.float64)
            logits_cf = (x_rm @ w_p.T + b_p) / temp_p
            nll_cf, acc_cf = _logits_nll_and_acc(logits_cf, y7_te)
            closed_loop_s7[mode_label][fac] = {
                "s7_frozen_probe_nll": float(np.mean(nll_cf)),
                "s7_frozen_probe_acc": float(np.mean(acc_cf)),
            }
            print(f"[9B-0 cf_s7_closed] {mode_label} fac={fac} acc={np.mean(acc_cf):.4f} elapsed={time.perf_counter() - t_cf:.1f}s", flush=True)

    return {"component_isolated": component_isolated, "closed_loop_s7": closed_loop_s7}


@torch.no_grad()
def run_counterfactual_nl(
    ctx: Dict[str, Any],
    s0_nl: Sequence[Dict[str, Any]],
    s3_nl: Sequence[Dict[str, Any]],
    lm_head_weight: torch.Tensor,
    fast_mode: bool = False,
) -> Dict[str, Any]:
    """Run NL closed-loop downstream counterfactuals & full-vocab KL without holding S7 trajectories."""
    device = ctx["device"]
    cf_factors = ("k_t", "alpha_t", "beta_t", "v_t", "q_t", "z_t", "k_alpha_beta") if not fast_mode else ("k_t", "alpha_t", "v_t", "q_t", "k_alpha_beta")
    nl_base_list = [(r0["h_final"], r0["input_ids"], r0["attn"]) for r0 in s0_nl]
    closed_loop_nl: Dict[str, Any] = {}
    t_nl = time.perf_counter()
    for mode_label, is_fwd in (("forward_injection_S0_to_S3", True), ("leave_one_out_restore_S3_to_S0", False)):
        closed_loop_nl[mode_label] = {}
        for fac in cf_factors:
            nl_cf_list: List[Tuple[torch.Tensor, torch.Tensor, torch.Tensor]] = []
            for r0, r1 in zip(s0_nl, s3_nl):
                h_fin = _reforward_cf_pair(ctx, r0, r1, is_fwd, fac, suffix_only=False)
                nl_cf_list.append((h_fin.detach().cpu(), r0["input_ids"], r0["attn"]))
            kl_res = dd.compute_chunked_vocab_kl_torch(nl_base_list, nl_cf_list, lm_head_weight, device)
            closed_loop_nl[mode_label][fac] = {
                "nl_mean_token_kl_nat": kl_res["mean_token_kl_nat"],
                "nl_abs_nll_drift_nat": kl_res["abs_nll_drift_nat"],
            }
            print(f"[9B-0 cf_nl_closed] {mode_label} fac={fac} kl={kl_res['mean_token_kl_nat']:.6f} elapsed={time.perf_counter() - t_nl:.1f}s", flush=True)
    return closed_loop_nl


@torch.no_grad()
def run_counterfactual_dissection(
    ctx: Dict[str, Any],
    s0_s7: Sequence[Dict[str, Any]],
    s3_s7: Sequence[Dict[str, Any]],
    s0_nl: Sequence[Dict[str, Any]],
    s3_nl: Sequence[Dict[str, Any]],
    s7_panel: Dict[str, Any],
    s0_probe_weights: Dict[str, Any],
    fast_mode: bool = False,
) -> Dict[str, Any]:
    """Run offline component-isolated & closed-loop counterfactual single-factor replacement."""
    s7_res = run_counterfactual_s7(ctx, s0_s7, s3_s7, s7_panel, s0_probe_weights, fast_mode=fast_mode)
    lm_w = _resolve_obj(ctx["lm_head_weight"])
    nl_res = run_counterfactual_nl(ctx, s0_nl, s3_nl, lm_w, fast_mode=fast_mode)
    closed_loop: Dict[str, Any] = {}
    for mode_label in s7_res["closed_loop_s7"]:
        closed_loop[mode_label] = {}
        for fac in s7_res["closed_loop_s7"][mode_label]:
            closed_loop[mode_label][fac] = {
                **s7_res["closed_loop_s7"][mode_label][fac],
                **nl_res[mode_label][fac],
            }
    return {"component_isolated": s7_res["component_isolated"], "closed_loop_tail_gdn": closed_loop}


def _fit_frozen_s0_probe_weights(s7_prose_all: np.ndarray, s7_panel: Dict[str, Any], seed: int = 20260880) -> Dict[str, Any]:
    tr7_0, tr7_1 = s7_panel["split_slices"]["train"]
    dv7_0, dv7_1 = s7_panel["split_slices"]["dev"]
    y7 = s7_panel["states_all"]
    x_tr = torch.from_numpy(s9b1.rmsnorm_np(s7_prose_all[tr7_0:tr7_1]))
    x_dv = torch.from_numpy(s9b1.rmsnorm_np(s7_prose_all[dv7_0:dv7_1]))
    y_tr_t = torch.from_numpy(y7[tr7_0:tr7_1].astype(np.int64))
    y_dv_np = y7[dv7_0:dv7_1].astype(np.int64)

    best_l = float("inf")
    best_sd = None
    for wd in (0.1, 1.0, 5.0):
        torch.manual_seed(seed)
        lin = nn.Linear(int(x_tr.shape[1]), 16)
        nn.init.zeros_(lin.weight)
        nn.init.zeros_(lin.bias)
        opt = torch.optim.AdamW(lin.parameters(), lr=3e-2, weight_decay=wd)
        for _ in range(80):
            opt.zero_grad(set_to_none=True)
            F.cross_entropy(lin(x_tr), y_tr_t).backward()
            opt.step()
        with torch.no_grad():
            dv_z = lin(x_dv).numpy().astype(np.float64)
            tcal = fit_temperature_scaling(dv_z, y_dv_np)
        if tcal["temp_cal_dev_nll"] < best_l:
            best_l = tcal["temp_cal_dev_nll"]
            best_sd = (lin.weight.detach().numpy().astype(np.float64), lin.bias.detach().numpy().astype(np.float64), tcal["optimal_temperature_T"])
    assert best_sd is not None
    return {"w": best_sd[0], "b": best_sd[1], "T": best_sd[2]}


# =============================================================================
# 4. Stage 9B-1: Train Prefix Hard-Gated 4B on Clean Task A, Task C, Task B
# =============================================================================

def train_and_eval_s3_clean_task_a(
    ctx: Dict[str, Any],
    clean_panel: Dict[str, Any],
    epochs: int = 12,
    lr: float = 2.5e-3,
    seed: int = 20260930,
    use_ckpt: bool = False,
) -> Dict[str, Any]:
    """Train prefix hard-gated S3 + L32_last_prose heads end-to-end on clean Task A & score A5."""
    torch.manual_seed(seed)
    device = ctx["device"]
    dtype = ctx["dtype"]
    hidden_size = ctx["hidden_size"]
    r_tap = min(64, hidden_size)
    shortcut = dd.PreCliffBF16Shortcut(hidden_size=hidden_size, r_tap=r_tap).to(device=device)
    cls_head = nn.Linear(hidden_size, 2, device=device, dtype=torch.float32)
    route_head = nn.Linear(hidden_size, 8, device=device, dtype=torch.float32)
    opt_s = dd.BF16MasterAdamW(shortcut, lr=lr, weight_decay=1e-2)
    opt_h = torch.optim.AdamW(list(cls_head.parameters()) + list(route_head.parameters()), lr=5e-3, weight_decay=1e-2)

    tr_s, tr_e = clean_panel["split_slices"]["train"]
    dv_s, dv_e = clean_panel["split_slices"]["dev"]
    te_s, te_e = clean_panel["split_slices"]["test"]
    y_all = clean_panel["y_1a_all"]
    h_joint_all = np.concatenate([clean_panel["splits"][s]["h_joint"] for s in ("train", "dev", "test")], axis=0)

    def _run_batch(rec: Dict[str, Any]) -> torch.Tensor:
        h_pre = rec["h_precliff"].to(device=device, dtype=dtype)
        h_ear = rec["h_early"].to(device=device, dtype=dtype)
        em_m = _make_em_mask(rec, device, prefix_gated=True)
        h_inj = shortcut(h_pre, h_ear, em_mask=em_m)
        return _forward_tail_sequence(h_inj, rec, ctx, use_ckpt=use_ckpt and torch.is_grad_enabled())

    best_dv_loss = float("inf")
    best_sc_sd = {k: v.detach().cpu().clone() for k, v in shortcut.state_dict().items()}
    best_cls_sd = {k: v.detach().cpu().clone() for k, v in cls_head.state_dict().items()}
    best_rt_sd = {k: v.detach().cpu().clone() for k, v in route_head.state_dict().items()}
    clean_seq_batches = _resolve_obj(ctx["clean_seq_batches"])
    t0 = time.perf_counter()

    for _ep in range(epochs):
        shortcut.train()
        cls_head.train()
        route_head.train()
        for rec in clean_seq_batches:
            b_idx = rec["b_idx"]
            in_tr = (b_idx >= tr_s) & (b_idx < tr_e)
            if not np.any(in_tr):
                continue
            opt_s.zero_grad()
            opt_h.zero_grad(set_to_none=True)
            h_out = _run_batch(rec)
            pp = rec["prose_pos"].to(device=device)
            h_p = h_out[torch.arange(len(b_idx), device=device), pp, :].float()
            mask_t = torch.from_numpy(in_tr).to(device=device)
            rm_h = h_p[mask_t] * torch.rsqrt(h_p[mask_t].pow(2).mean(dim=-1, keepdim=True) + 1e-6)
            y_t = torch.from_numpy(y_all[b_idx[in_tr]]).to(device=device, dtype=torch.long)
            h_t = torch.from_numpy(h_joint_all[b_idx[in_tr]]).to(device=device, dtype=torch.float32)

            loss_cls = F.cross_entropy(cls_head(rm_h), y_t)
            loss_rt = F.mse_loss(F.normalize(route_head(rm_h), dim=-1), h_t)
            (loss_cls + 0.5 * loss_rt).backward()
            opt_h.step()
            opt_s.step()

        shortcut.eval()
        cls_head.eval()
        dv_losses: List[float] = []
        with torch.no_grad():
            for rec in clean_seq_batches:
                b_idx = rec["b_idx"]
                in_dv = (b_idx >= dv_s) & (b_idx < dv_e)
                if not np.any(in_dv):
                    continue
                h_out = _run_batch(rec)
                pp = rec["prose_pos"].to(device=device)
                h_p = h_out[torch.arange(len(b_idx), device=device), pp, :].float()
                mask_d = torch.from_numpy(in_dv).to(device=device)
                rm_d = h_p[mask_d] * torch.rsqrt(h_p[mask_d].pow(2).mean(dim=-1, keepdim=True) + 1e-6)
                y_d = torch.from_numpy(y_all[b_idx[in_dv]]).to(device=device, dtype=torch.long)
                dv_losses.append(float(F.cross_entropy(cls_head(rm_d), y_d).item()))
        mean_dv = float(np.mean(dv_losses)) if dv_losses else 0.0
        if mean_dv < best_dv_loss:
            best_dv_loss = mean_dv
            best_sc_sd = {k: v.detach().cpu().clone() for k, v in shortcut.state_dict().items()}
            best_cls_sd = {k: v.detach().cpu().clone() for k, v in cls_head.state_dict().items()}
            best_rt_sd = {k: v.detach().cpu().clone() for k, v in route_head.state_dict().items()}
        print(
            f"[9B-1 train task_a ep={_ep + 1}/{epochs}] dev_ce={mean_dv:.4f} best={best_dv_loss:.4f} elapsed={time.perf_counter() - t0:.1f}s",
            flush=True,
        )

    shortcut.load_state_dict({k: v.to(device=device, dtype=torch.bfloat16) for k, v in best_sc_sd.items()})
    cls_head.load_state_dict({k: v.to(device=device) for k, v in best_cls_sd.items()})
    route_head.load_state_dict({k: v.to(device=device) for k, v in best_rt_sd.items()})
    shortcut.eval()
    cls_head.eval()
    route_head.eval()
    train_wall = round(time.perf_counter() - t0, 3)

    @torch.no_grad()
    def _eval_batches(batches: Sequence[Dict[str, Any]], n_tot: int, idx_offset: int = 0) -> Tuple[np.ndarray, np.ndarray]:
        logits = np.empty((n_tot, 2), dtype=np.float64)
        u_pred = np.empty((n_tot, 8), dtype=np.float64)
        for rec in batches:
            b_idx = rec["b_idx"] - idx_offset
            h_out = _run_batch(rec)
            pp = rec["prose_pos"].to(device=device)
            h_p = h_out[torch.arange(len(b_idx), device=device), pp, :].float()
            rm_h = h_p * torch.rsqrt(h_p.pow(2).mean(dim=-1, keepdim=True) + 1e-6)
            logits[b_idx] = cls_head(rm_h).cpu().numpy().astype(np.float64)
            u_pred[b_idx] = route_head(rm_h).cpu().numpy().astype(np.float64)
        return logits, u_pred

    all_logits, all_u = _eval_batches(clean_seq_batches, clean_panel["total_packets"], 0)
    del clean_seq_batches
    ctx["clean_seq_batches"] = None
    gc.collect()
    dv_logits = all_logits[dv_s:dv_e]
    te_logits = all_logits[te_s:te_e]
    te_u = all_u[te_s:te_e]

    te_c = clean_panel["splits"]["test"]
    n_te = te_c["n_packets"]
    er_batches = _resolve_obj(ctx["clean_er_batches"])
    er_logits, er_u = _eval_batches(er_batches, n_te, 0)
    del er_batches
    ctx["clean_er_batches"] = None
    gc.collect()
    mm_batches = _resolve_obj(ctx["clean_mm_batches"])
    mm_logits, mm_u = _eval_batches(mm_batches, n_te, 0)
    del mm_batches
    ctx["clean_mm_batches"] = None
    gc.collect()
    sw_batches = _resolve_obj(ctx["clean_sw_batches"])
    sw_logits, sw_u = _eval_batches(sw_batches, n_te, 0)
    del sw_batches
    ctx["clean_sw_batches"] = None
    gc.collect()

    tcal = s9b1.fit_temperature_scaling_dev(
        dv_logits,
        clean_panel["splits"]["dev"]["y_1a"],
        {"test": te_logits, "erased": er_logits, "mismatched": mm_logits, "swap": sw_logits},
    )

    param_total = shortcut.param_count() + int(sum(p.numel() for p in cls_head.parameters()))
    s3_res = s9b1._summarize_task_a_eval(
        "S3_prefix_hard_gated", tcal["eval"]["test"]["logits_cal"], te_u, te_c,
        param_count=param_total, frozen_layers_run=ctx["num_layers"],
        extra={
            "shortcut_param_count": shortcut.param_count(),
            "cls_head_param_count": int(sum(p.numel() for p in cls_head.parameters())),
            "route_head_param_count": int(sum(p.numel() for p in route_head.parameters())),
            "train_wall_s": train_wall,
            "optimal_T": tcal["optimal_T"],
            "alpha_gate_final": float(shortcut.alpha_gate.detach().float().item()),
        },
    )
    a5_er = s9b1._summarize_task_a_eval("A5_erased", tcal["eval"]["erased"]["logits_cal"], er_u, te_c, param_count=param_total, frozen_layers_run=ctx["num_layers"])
    a5_mm = s9b1._summarize_task_a_eval("A5_mismatched", tcal["eval"]["mismatched"]["logits_cal"], mm_u, te_c, param_count=param_total, frozen_layers_run=ctx["num_layers"])

    # Same-query waveform swap: predictions on swapped waveforms compared against swapped ground truth AND original truth
    sw_partner = te_c["same_query_swap_partner"]
    y_sw_true = te_c["y_1a"][sw_partner]
    logits_sw = tcal["eval"]["swap"]["logits_cal"]
    pred_orig = np.argmax(tcal["eval"]["test"]["logits_cal"], axis=-1)
    pred_sw = np.argmax(logits_sw, axis=-1)
    pairs = te_c["same_query_pairs"]
    pair_flip_rate = float(np.mean([int(pred_orig[i0] != pred_sw[i0]) for i0, _ in pairs])) if pairs else 0.0
    sw_acc = float(np.mean(pred_sw == y_sw_true))
    sw_rout = cta.score_routing_vectors(te_c["h_joint"][sw_partner], sw_u, te_c["xi_fresh"], te_c["active_eps"], te_c["y_route"])

    return {
        "shortcut_state_dict_cpu": best_sc_sd,
        "S3_prefix_hard_gated": s3_res,
        "A5_erased": a5_er,
        "A5_mismatched": a5_mm,
        "A5_same_query_swap": {
            "n_pairs": len(pairs),
            "swapped_target_acc": sw_acc,
            "prediction_flip_rate_under_fixed_Q": pair_flip_rate,
            "swapped_routing_cos2": sw_rout["mean_cos2"],
        },
    }


def _prepare_task_c_pack(m1_dir: Path, max_rows: Optional[int] = None) -> Dict[str, Any]:
    """Build sanitized Task C prompts & soft-feature vectors from M1 (zero truth access during inference)."""
    tc = cta.load_task_c_from_m1(m1_dir)
    host_rows = tc["host_rows"]
    truth_by_id = tc["truth_by_id"]

    # Select stratified sample across all Arm 1 captures and Arm 2 regimes if max_rows specified
    if max_rows is not None and len(host_rows) > max_rows:
        by_stratum: Dict[str, List[Dict[str, Any]]] = {}
        for r in host_rows:
            by_stratum.setdefault(str(r["stratum"]), []).append(r)
        per_s = max(2, max_rows // len(by_stratum))
        picked: List[Dict[str, Any]] = []
        for st in sorted(by_stratum):
            picked.extend(by_stratum[st][:per_s])
        host_rows = picked

    # Build train/test acquisition-disjoint mask using M1 strata / capture_ids (only for train/test split assignment!)
    prompts: List[str] = []
    soft_x: List[List[float]] = []
    meta_rows: List[Tuple[str, str, int, str]] = []  # (id, qname, qi, arm)
    for r in host_rows:
        pol = "4bit_model_b" if "4bit_model_b" in r["soft_by_policy"] else "4bit_model_a"
        svec = [float(x) for x in r["soft_by_policy"][pol]]
        for qi, qname in enumerate(tc["queries"]):
            prompts.append(f"[TASK_C_SDR | QUERY={qname}] Select optimal phase window (minus vs plus) from cached Q1 soft evidence.")
            soft_x.append(svec)
            meta_rows.append((str(r["id"]), qname, qi, str(r["arm"])))

    return {
        "prompts": prompts,
        "soft_x": np.asarray(soft_x, dtype=np.float32),
        "meta_rows": meta_rows,
        "truth_by_id": truth_by_id,
        "queries": tc["queries"],
    }


def evaluate_task_c_on_4b(ctx: Dict[str, Any], tc_pack: Dict[str, Any], s3_shortcut_sd: Dict[str, torch.Tensor]) -> Dict[str, Any]:
    """Evaluate Task C Q1 soft-feature windowing on frozen L8, S2-F3, and prefix-gated S3."""
    tc_cache = ctx["task_c_cache"]
    assert tc_cache is not None
    taps = tc_cache["taps_4d"]  # (N_tc, 4, 2, D)
    meta_rows = tc_pack["meta_rows"]
    truth_by_id = tc_pack["truth_by_id"]

    # Build acquisition-disjoint train/test split using truth metadata ONLY for fold split + offline scoring
    is_tr = np.zeros(len(meta_rows), dtype=bool)
    y_opt = np.zeros(len(meta_rows), dtype=np.int64)
    y_fix = np.zeros(len(meta_rows), dtype=np.int64)
    for i, (rid, _qn, qi, arm) in enumerate(meta_rows):
        tr_row = truth_by_id[rid]
        c_pair = tr_row["correct"][qi]
        y_opt[i] = 1 if int(c_pair[1]) >= int(c_pair[0]) else 0
        y_fix[i] = int(tr_row["train_fixed_action"][qi])
        if arm == "arm1_natural":
            is_tr[i] = str(tr_row["capture_group"]) in ("f2450_snr20_QPSK", "f2450_snr10_QPSK", "f708_snr20_QPSK", "f433_snr20_QPSK")
        else:
            is_tr[i] = (i % 4) == 0
    if not np.any(is_tr):
        is_tr[::4] = True
    if np.all(is_tr):
        is_tr[1::2] = False

    # Extract L32_last_prose under prefix hard-gated S3 shortcut
    device = ctx["device"]
    dtype = ctx["dtype"]
    shortcut = dd.PreCliffBF16Shortcut(hidden_size=ctx["hidden_size"], r_tap=min(64, ctx["hidden_size"])).to(device=device)
    shortcut.load_state_dict({k: v.to(device=device, dtype=torch.bfloat16) for k, v in s3_shortcut_sd.items()})
    shortcut.eval()
    s3_prose = np.empty((len(meta_rows), ctx["hidden_size"]), dtype=np.float32)
    tc_seq_batches = _resolve_obj(tc_cache["seq_batches"])
    with torch.no_grad():
        for rec in tc_seq_batches:
            b_idx = rec["b_idx"]
            h_inj = shortcut(rec["h_precliff"].to(device=device, dtype=dtype), rec["h_early"].to(device=device, dtype=dtype), em_mask=_make_em_mask(rec, device, True))
            h_out = _forward_tail_sequence(h_inj, rec, ctx, use_ckpt=False)
            pp = rec["prose_pos"].to(device=device)
            s3_prose[b_idx] = h_out[torch.arange(len(b_idx), device=device), pp, :].float().cpu().numpy()
    del tc_seq_batches
    tc_cache["seq_batches"] = None
    gc.collect()

    l8_feat = s9b1.rmsnorm_np(taps[:, 0, 1, :])
    s2_feat = np.concatenate([s9b1.rmsnorm_np(taps[:, 0, 0, :]), s9b1.rmsnorm_np(taps[:, 0, 1, :]), s9b1.rmsnorm_np(taps[:, 1, 0, :]), s9b1.rmsnorm_np(taps[:, 2, 0, :])], axis=-1)
    s3_feat = s9b1.rmsnorm_np(s3_prose)

    out_scores: Dict[str, Any] = {}
    te_idx = np.flatnonzero(~is_tr)
    te_truth = {meta_rows[i][0]: truth_by_id[meta_rows[i][0]] for i in te_idx}

    # 0-bit train-fixed baseline
    act_0bit = {(meta_rows[i][0], meta_rows[i][1]): int(y_fix[i]) for i in te_idx}
    out_scores["0bit_train_fixed"] = cta.score_task_c_predictions(act_0bit, te_truth, tc_pack["queries"])

    for arm_tag, feat in (("L8_last_prose", l8_feat), ("S2_F3_multitap", s2_feat), ("S3_prefix_hard_gated", s3_feat)):
        xt = torch.from_numpy(feat[is_tr])
        yt = torch.from_numpy(y_opt[is_tr])
        xe = torch.from_numpy(feat[te_idx])
        torch.manual_seed(20260940)
        lin = nn.Linear(int(feat.shape[1]), 2)
        opt = torch.optim.AdamW(lin.parameters(), lr=2e-2, weight_decay=1.0)
        for _ in range(80):
            opt.zero_grad(set_to_none=True)
            F.cross_entropy(lin(xt), yt).backward()
            opt.step()
        with torch.no_grad():
            preds = np.argmax(lin(xe).numpy(), axis=-1)
        act_map = {(meta_rows[te_idx[k]][0], meta_rows[te_idx[k]][1]): int(preds[k]) for k in range(len(te_idx))}
        out_scores[arm_tag] = cta.score_task_c_predictions(act_map, te_truth, tc_pack["queries"])

    return out_scores


# =============================================================================
# 5. Main Pipeline Orchestration
# =============================================================================

def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--mock-tiny", action="store_true")
    ap.add_argument("--epochs", type=int, default=None)
    ap.add_argument("--batch-size", type=int, default=None)
    ap.add_argument("--out-dir", type=Path, default=PKG_DIR)
    ap.add_argument("--cache-dir", type=Path, default=None)
    ap.add_argument("--stage9b0-json", type=Path, default=None, help="Reuse verified Stage 9B-0 JSON and run Stage 9B-1 only.")
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    fast = bool(args.dry_run or args.mock_tiny)
    bs = args.batch_size or (16 if fast else 32)
    epochs = args.epochs or (2 if fast else 12)
    only_9b1 = args.stage9b0_json is not None

    if not only_9b1:
        s7_panel, _ = build_or_fallback_stage7_panel(dry_run=args.dry_run, mock_tiny=args.mock_tiny)
        full_s8 = build_stage8b1_panel()
        s8_panel = _slice_panel(full_s8, 32) if fast else full_s8
        nl_prompts = build_clean_nl_guard_prompts(16 if fast else 256)
    else:
        s7_panel, s8_panel, nl_prompts = {}, {"queries_all": []}, []

    full_clean = cta.build_clean_task_a_panel()
    clean_panel = _slice_panel(full_clean, 32) if fast else full_clean

    m1_dir = REPO_ROOT / "research" / "stage9b_sdr_soft_routing"
    tc_pack = _prepare_task_c_pack(m1_dir, max_rows=38 if fast else 1140)

    cache_dir = args.cache_dir if args.cache_dir is not None else (Path("/content/tmp_cache") if (not args.mock_tiny and Path("/content").is_dir()) else None)
    hb = load_4b_host(mock_tiny=args.mock_tiny)
    ctx = cache_all_states_and_free_early_layers(
        hb, s7_panel, s8_panel, nl_prompts, clean_panel, tc_pack,
        batch_size=bs, cache_dir=cache_dir, only_stage9b1=only_9b1,
    )
    del hb
    gc.collect()

    use_ckpt = not args.mock_tiny
    if only_9b1:
        s9b0_prev = json.loads(args.stage9b0_json.read_text(encoding="utf-8"))
        kl_gated_nl = s9b0_prev["s3_prefix_hard_gated"]["nl_sequence_kl"]
        assert kl_gated_nl["mean_seq_kl_nat"] == 0.0 and kl_gated_nl["max_abs_logit_diff"] == 0.0
        print(f"[9B-0 REUSED] {args.stage9b0_json} KL_gated={kl_gated_nl['mean_seq_kl_nat']}", flush=True)
    else:
        # =========================================================================
        # STAGE 9B-0: Mechanistic Dissection
        # =========================================================================
        hf_replay_check = verify_hf_vs_replay_equivalence(ctx, mock_tiny=args.mock_tiny)
        print(f"[9B-0 HF_REPLAY_OK] {hf_replay_check}", flush=True)
        _log_mem("before_9b0_train")
        s3_ungated = train_stage9b0_shortcut(ctx, s7_panel, s8_panel, prefix_gated=False, epochs=epochs, seed=20260850, use_ckpt=use_ckpt)
        torch.save(s3_ungated["state_dict_cpu"], args.out_dir / "s3_ungated_shortcut.pt")
        _log_mem("after_s3_ungated_train")

        s3_gated = train_stage9b0_shortcut(ctx, s7_panel, s8_panel, prefix_gated=True, epochs=epochs, seed=20260850, use_ckpt=use_ckpt)
        torch.save(s3_gated["state_dict_cpu"], args.out_dir / "s3_prefix_gated_shortcut.pt")
        _log_mem("after_s3_gated_train")

        te7_0, te7_1 = s7_panel["split_slices"]["test"]
        tr7_0, tr7_1 = s7_panel["split_slices"]["train"]
        is_te7 = lambda b_idx: (b_idx >= te7_0) & (b_idx < te7_1)

        # Fit per-layer per-head physical discriminant subspace E on S0 S7 train ONLY via streaming SVD (zero train traj RAM)
        e_basis_by_layer_head = fit_e_basis_streaming(ctx, ctx["s7_seq_batches"], tr7_0, tr7_1, s7_panel["states_all"], num_classes=16)
        _log_mem("after_fit_e_basis")

        # Fit S0 frozen linear probe for closed-loop S7 state evaluation, then drop unused h_final from s7_seq_batches
        s0_s7_prose_all = np.empty((s7_panel["total_packets"], ctx["hidden_size"]), dtype=np.float32)
        for rec in ctx["s7_seq_batches"]:
            s0_s7_prose_all[rec["b_idx"]] = rec["h_final"][torch.arange(len(rec["b_idx"])), rec["prose_pos"], :].float().numpy()
            rec.pop("h_final", None)
        s0_probe_w = _fit_frozen_s0_probe_weights(s0_s7_prose_all, s7_panel)
        del s0_s7_prose_all
        gc.collect()

        s7_win_specs = [
            ("W_prefix", lambda _ns, _vl: 0, lambda ns, _vl: max(0, ns - 1), True),
            ("W_post_prefix", lambda ns, _vl: ns, lambda _ns, vl: vl - 1, True),
            ("W_post_conv", lambda ns, _vl: ns + 3, lambda _ns, vl: vl - 1, True),
            ("W_full_em", lambda _ns, _vl: 0, lambda _ns, vl: vl - 1, True),
        ]
        nl_win_specs = [("W_pure_nl", lambda _ns, _vl: 0, lambda _ns, vl: vl - 1, False)]

        # --- Phase 9B-0-A: S7 EM test dissection (process S7 separate from NL so RAM stays <8 GiB) ---
        s0_s7_te = extract_tail_gdn_trajectories_and_final(ctx, None, False, ctx["s7_seq_batches"], is_te7)["records"]
        traj_meta_s0_em = save_stratified_probe_trajectories(args.out_dir, "traj_probe_s0", s0_s7_te, None, te7_0, s7_panel["states_all"], "S0")
        s0_s7_ref = s0_s7_te
        if cache_dir is not None:
            s0_s7_ref = cache_dir / "s0_s7_te.pt"
            torch.save(s0_s7_te, s0_s7_ref)
        _log_mem("after_s0_s7_te")

        s3u_s7_te = extract_tail_gdn_trajectories_and_final(ctx, s3_ungated["shortcut"], False, ctx["s7_seq_batches"], is_te7)["records"]
        traj_meta_s3u_em = save_stratified_probe_trajectories(args.out_dir, "traj_probe_s3_ungated", s3u_s7_te, None, te7_0, s7_panel["states_all"], "S3_ungated")
        diss_u_s7 = compute_dissipation_windows(ctx, s0_s7_te, s3u_s7_te, e_basis_by_layer_head, s7_win_specs)
        cf_u_s7 = run_counterfactual_s7(ctx, s0_s7_te, s3u_s7_te, s7_panel, s0_probe_w, fast_mode=fast)
        del s3u_s7_te
        if cache_dir is not None:
            del s0_s7_te
        gc.collect()
        _log_mem("after_s3u_s7_cf")

        s3g_s7_te = extract_tail_gdn_trajectories_and_final(
            ctx, s3_gated["shortcut"], True, ctx["s7_seq_batches"], is_te7,
            include_z=False, include_h_inj=False, include_h_final=False,
        )["records"]
        traj_meta_s3g_em = save_stratified_probe_trajectories(args.out_dir, "traj_probe_s3_prefix_gated", s3g_s7_te, None, te7_0, s7_panel["states_all"], "S3_prefix_hard_gated")
        s0_s7_loaded = _resolve_obj(s0_s7_ref)
        diss_g_s7 = compute_dissipation_windows(ctx, s0_s7_loaded, s3g_s7_te, e_basis_by_layer_head, s7_win_specs)
        del s3g_s7_te, s0_s7_loaded
        if cache_dir is None:
            del s0_s7_te
        elif isinstance(s0_s7_ref, Path) and s0_s7_ref.exists():
            s0_s7_ref.unlink()
        gc.collect()
        _log_mem("after_s3g_s7")

        # Drop s7_seq_batches and s8_seq_batches before NL extraction
        ctx["s7_seq_batches"] = None
        ctx["s8_seq_batches"] = None
        ctx["nl_anchor_batches"] = None
        gc.collect()

        # --- Phase 9B-0-B: Pure-NL guard dissection & exact KL == 0.000000 nat ---
        lm_head_w = _resolve_obj(ctx["lm_head_weight"])
        s0_nl = extract_tail_gdn_trajectories_and_final(ctx, None, False, ctx["nl_eval_batches"])["records"]
        traj_meta_s0_nl = save_stratified_probe_trajectories(args.out_dir, "traj_probe_s0", None, s0_nl, te7_0, s7_panel["states_all"], "S0")
        s0_nl_ref = s0_nl
        if cache_dir is not None:
            s0_nl_ref = cache_dir / "s0_nl.pt"
            torch.save(s0_nl, s0_nl_ref)
        _log_mem("after_s0_nl")

        s3u_nl = extract_tail_gdn_trajectories_and_final(ctx, s3_ungated["shortcut"], False, ctx["nl_eval_batches"])["records"]
        traj_meta_s3u_nl = save_stratified_probe_trajectories(args.out_dir, "traj_probe_s3_ungated", None, s3u_nl, te7_0, s7_panel["states_all"], "S3_ungated")
        kl_ungated_nl = dd.compute_chunked_vocab_kl_torch(
            [(r["h_final"], r["input_ids"], r["attn"]) for r in s0_nl],
            [(r["h_final"], r["input_ids"], r["attn"]) for r in s3u_nl],
            lm_head_w, ctx["device"],
        )
        diss_u_nl = compute_dissipation_windows(ctx, s0_nl, s3u_nl, e_basis_by_layer_head, nl_win_specs)
        cf_u_nl = run_counterfactual_nl(ctx, s0_nl, s3u_nl, lm_head_w, fast_mode=fast)
        del s3u_nl
        if cache_dir is not None:
            del s0_nl
        gc.collect()
        _log_mem("after_s3u_nl_cf")

        s3g_nl = extract_tail_gdn_trajectories_and_final(
            ctx, s3_gated["shortcut"], True, ctx["nl_eval_batches"],
            include_z=False, include_h_inj=False, include_h_final=True,
        )["records"]
        traj_meta_s3g_nl = save_stratified_probe_trajectories(args.out_dir, "traj_probe_s3_prefix_gated", None, s3g_nl, te7_0, s7_panel["states_all"], "S3_prefix_hard_gated")
        s0_nl_loaded = _resolve_obj(s0_nl_ref)
        kl_gated_nl = dd.compute_chunked_vocab_kl_torch(
            [(r["h_final"], r["input_ids"], r["attn"]) for r in s0_nl_loaded],
            [(r["h_final"], r["input_ids"], r["attn"]) for r in s3g_nl],
            lm_head_w, ctx["device"],
        )
        assert kl_gated_nl["max_abs_h_diff"] == 0.0, f"Pure-text h_final diff under hard-gating: {kl_gated_nl['max_abs_h_diff']}"
        assert kl_gated_nl["max_abs_logit_diff"] == 0.0, f"Pure-text logit diff under hard-gating: {kl_gated_nl['max_abs_logit_diff']}"
        assert kl_gated_nl["mean_seq_kl_nat"] == 0.0, f"Pure-text KL != 0 under hard-gating: {kl_gated_nl['mean_seq_kl_nat']}"
        diss_g_nl = compute_dissipation_windows(ctx, s0_nl_loaded, s3g_nl, e_basis_by_layer_head, nl_win_specs)
        del s3g_nl, s0_nl_loaded, lm_head_w
        if cache_dir is None:
            del s0_nl
        elif isinstance(s0_nl_ref, Path) and s0_nl_ref.exists():
            s0_nl_ref.unlink()
        ctx["nl_eval_batches"] = None
        ctx["lm_head_weight"] = None
        gc.collect()
        _log_mem("after_9b0_cleanup")

        diss_ungated = {**diss_u_s7, **diss_u_nl}
        diss_gated = {**diss_g_s7, **diss_g_nl}
        cf_closed = {}
        for mode_label in cf_u_s7["closed_loop_s7"]:
            cf_closed[mode_label] = {}
            for fac in cf_u_s7["closed_loop_s7"][mode_label]:
                cf_closed[mode_label][fac] = {
                    **cf_u_s7["closed_loop_s7"][mode_label][fac],
                    **cf_u_nl[mode_label][fac],
                }
        cf_ungated = {"component_isolated": cf_u_s7["component_isolated"], "closed_loop_tail_gdn": cf_closed}
        traj_meta_s0 = [*traj_meta_s0_em, *traj_meta_s0_nl]
        traj_meta_s3u = [*traj_meta_s3u_em, *traj_meta_s3u_nl]
        traj_meta_s3g = [*traj_meta_s3g_em, *traj_meta_s3g_nl]

        stage9b0_payload = {
            "protocol_id": "stage9b0-4b-mechanistic-dissection-v1.0",
            "mock_tiny": bool(args.mock_tiny),
            "dry_run": bool(args.dry_run),
            "host": ctx["host_meta"],
            "gdn_tail_layers": ctx["gdn_tail_abs"],
            "hf_vs_replay_verification": hf_replay_check,
            "saved_artifacts": {
                "s3_ungated_shortcut_bytes": int((args.out_dir / "s3_ungated_shortcut.pt").stat().st_size),
                "s3_prefix_gated_shortcut_bytes": int((args.out_dir / "s3_prefix_gated_shortcut.pt").stat().st_size),
                "trajectories": [*traj_meta_s0, *traj_meta_s3u, *traj_meta_s3g],
            },
            "s3_ungated": {
                "param_count": s3_ungated["param_count"],
                "alpha_gate_final": s3_ungated["alpha_gate_final"],
                "best_dev_ce": s3_ungated["best_dev_ce"],
                "train_wall_s": s3_ungated["train_wall_s"],
                "nl_sequence_kl": kl_ungated_nl,
                "dissipation_delta_W": diss_ungated,
                "counterfactual_dissection": cf_ungated,
            },
            "s3_prefix_hard_gated": {
                "param_count": s3_gated["param_count"],
                "alpha_gate_final": s3_gated["alpha_gate_final"],
                "best_dev_ce": s3_gated["best_dev_ce"],
                "train_wall_s": s3_gated["train_wall_s"],
                "nl_sequence_kl": kl_gated_nl,
                "pure_text_kl_zero_verified": True,
                "dissipation_delta_W": diss_gated,
            },
        }
        (args.out_dir / "stage9b0_dissection_results.json").write_bytes(
            (json.dumps(stage9b0_payload, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
        )
        print(f"[9B-0 DONE] KL_ungated={kl_ungated_nl['mean_token_kl_nat']:.6f} KL_gated={kl_gated_nl['mean_token_kl_nat']:.6f}", flush=True)

    # =========================================================================
    # STAGE 9B-1: Clean Task A, Task C, Exploratory Task B, & Tolerance-Relaxed Gate
    # =========================================================================
    zero_int = s9b1.evaluate_zero_intrusion_baselines_task_a(
        clean_panel, ctx["clean_taps_c16"], ctx["clean_er_taps"], ctx["clean_mm_taps"], ctx["clean_sw_taps"], ctx["depth_indices"], fast_mode=fast
    )
    s3_ta = train_and_eval_s3_clean_task_a(ctx, clean_panel, epochs=epochs, seed=20260930, use_ckpt=use_ckpt)
    torch.save(s3_ta["shortcut_state_dict_cpu"], args.out_dir / "s3_task_a_prefix_gated_shortcut.pt")

    # Select strongest L8_last_prose, strongest S2, and strongest A3 (by dev_nll_cal / unseen_nll cleanly)
    best_l8_key = min([k for k in zero_int if k.startswith("L8_last_prose")], key=lambda k: zero_int[k]["dev_nll_cal"])
    best_s2_key = min([k for k in zero_int if k.startswith("S2_F3")], key=lambda k: zero_int[k]["dev_nll_cal"])
    best_a3_key = min([k for k in zero_int if k.startswith("A3_fixed_rule")], key=lambda k: zero_int[k]["dev_nll_cal"])

    gate_res = cta.evaluate_tolerance_relaxed_gate(
        pure_text_kl_nat=kl_gated_nl["mean_seq_kl_nat"],
        pure_text_abs_nll_drift=kl_gated_nl["abs_nll_drift_nat"],
        s3_acc_arr=s3_ta["S3_prefix_hard_gated"]["_acc_arr"],
        s3_nll_arr=s3_ta["S3_prefix_hard_gated"]["_nll_arr"],
        a5_erased_acc_arr=s3_ta["A5_erased"]["_acc_arr"],
        a5_erased_nll_arr=s3_ta["A5_erased"]["_nll_arr"],
        baselines={
            best_l8_key: {"acc": zero_int[best_l8_key]["_acc_arr"], "nll": zero_int[best_l8_key]["_nll_arr"]},
            best_s2_key: {"acc": zero_int[best_s2_key]["_acc_arr"], "nll": zero_int[best_s2_key]["_nll_arr"]},
            best_a3_key: {"acc": zero_int[best_a3_key]["_acc_arr"], "nll": zero_int[best_a3_key]["_nll_arr"]},
        },
    )

    task_c_res = evaluate_task_c_on_4b(ctx, tc_pack, s3_ta["shortcut_state_dict_cpu"])
    task_b_res = cta.run_exploratory_task_b_panel(prefix_1shot_acc=s3_ta["S3_prefix_hard_gated"]["unseen_acc"])

    def _strip(d: Dict[str, Any]) -> Dict[str, Any]:
        return {k: v for k, v in d.items() if not k.startswith("_") and not isinstance(v, np.ndarray)}

    stage9b1_payload = {
        "protocol_id": "stage9b1-clean-task-a-and-gate-v1.0",
        "mock_tiny": bool(args.mock_tiny),
        "dry_run": bool(args.dry_run),
        "clean_panel_sha256": clean_panel["panel_sha256"],
        "split_sizes": {k: int(v[1] - v[0]) for k, v in clean_panel["split_slices"].items()},
        "task_a_arms": {
            **{k: _strip(v) for k, v in zero_int.items()},
            "S3_prefix_hard_gated": _strip(s3_ta["S3_prefix_hard_gated"]),
            "A5_erased": _strip(s3_ta["A5_erased"]),
            "A5_mismatched": _strip(s3_ta["A5_mismatched"]),
            "A5_same_query_swap": s3_ta["A5_same_query_swap"],
        },
        "selected_baselines_for_gate": {
            "L8_last_prose": best_l8_key,
            "S2_multitap": best_s2_key,
            "A3_fixed_rule": best_a3_key,
        },
        "gate_evaluation": gate_res,
        "task_c_soft_feature_windowing": task_c_res,
        "task_b_exploratory": task_b_res,
        "total_wall_s": round(time.perf_counter() - t0, 3),
    }
    (args.out_dir / "stage9b1_gate_results.json").write_bytes(
        (json.dumps(stage9b1_payload, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")
    )
    if cache_dir is not None:
        shutil.rmtree(cache_dir, ignore_errors=True)
    print(
        f"[9B-1 DONE] gate={gate_res['gate_decision']} branch={gate_res['triggered_branch']} "
        f"S3_acc={gate_res['s3_unseen_acc']:.4f} dAcc={gate_res['delta_acc_vs_leading']:+.4f} "
        f"dNLL={gate_res['delta_nll_gain_vs_leading']:+.4f} wall={stage9b1_payload['total_wall_s']}s",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
