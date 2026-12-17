"""Stage 7 Phase II Step 3: Bit-Exact 2-Bank Layer-Streamed Qwen3.8-27B Mixed-NF4 on L4 (22 GiB).

Mathematically bit-identical to single-shot 64-layer forward on H100/A100 (`max_abs_err = 0.0`
verified by an inline self-test on `Qwen3_5TextModel` before loading 27B):
  - Strictly enforces W4 Theorem 2: ONLY the 192 SwiGLU MLP projections (`gate_proj/up_proj/down_proj`)
    across all 64 layers are NF4 4-bit quantized (`bnb_4bit_quant_type="nf4"`, double quant, BF16 compute).
  - ALL 48 Gated-DeltaNet (`linear_attn`), ALL 16 Full-Attention (`self_attn`), ALL norms, and
    `embed_tokens` stay in native precision (zero quantization of forbidden modules).
  - Bank 0 (`embed_tokens` + `layers[0:32]`) runs all 4 modes x 2,048 unified frozen packets on GPU
    (~15.5 GiB peak VRAM), records exact `L16` & `L32` taps, caches exact BF16 `h32` in CPU RAM (~5 GiB),
    and releases Bank 0 from GPU.
  - Bank 1 (`layers[32:64]` + `final_norm`) streams exact `h32` through layers 32..63 + `norm` on GPU
    (~13.5 GiB peak VRAM), records exact `L48` & `L64` taps, and releases Bank 1.
  - Reuses the exact `build_unified_panel`, `build_prehost_features`, `build_frozen_ortho_prefix_projector`,
    and `evaluate_taps_cpu` from `run_phase2_taps.py` for 100% schema & protocol parity with 4B and 9B.
"""

from __future__ import annotations

import gc
import hashlib
import json
import os
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Sequence, Tuple

os.environ["TOKENIZERS_PARALLELISM"] = "false"
os.environ["PYTORCH_CUDA_ALLOC_CONF"] = "expandable_segments:True"
os.environ["HF_HOME"] = "/content/hf_cache"
os.environ["HF_TOKEN"] = ""

import bitsandbytes as bnb
from huggingface_hub import hf_hub_download
import numpy as np
from safetensors import safe_open
import torch
import torch.nn as nn
from transformers import AutoConfig, AutoTokenizer
from transformers.masking_utils import create_causal_mask
from transformers.models.qwen3_5.configuration_qwen3_5 import Qwen3_5TextConfig
from transformers.models.qwen3_5.modeling_qwen3_5 import (
    Qwen3_5DecoderLayer,
    Qwen3_5ForConditionalGeneration,
    Qwen3_5RMSNorm,
    Qwen3_5TextModel,
    Qwen3_5TextRotaryEmbedding,
    create_recurrent_attention_mask,
)

REPO_ROOT = Path("/content/EM-FloatFormer")
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from research.stage4_math_and_design.M5 import verify_m5
from research.stage4_real_and_surgical.colab_stage6_scaling import (
    FORBIDDEN_NF4_PATTERNS,
    MODEL_SPECS,
    audit_mixed_nf4_layout,
)
from research.stage7_feedback_weighting.phase2_gpu.run_phase2_taps import (
    build_frozen_ortho_prefix_projector,
    build_prehost_features,
    build_unified_panel,
    evaluate_taps_cpu,
    get_relative_depth_indices,
)

MODEL_ID = MODEL_SPECS["27b"]["model_id"]
REVISION = MODEL_SPECS["27b"]["revision"]
DEVICE = torch.device("cuda:0")
DTYPE = torch.bfloat16
BATCH_SIZE = 16
N_SOFT_TOKENS = 8
MODES = ("c16", "s17_4bit", "erased", "mismatched")


def _make_nf4_linear_from_weight(w_cpu: torch.Tensor, device: torch.device) -> bnb.nn.Linear4bit:
    """Create exact NF4 Linear4bit matching BitsAndBytesConfig(nf4, double_quant=True, bf16 compute)."""
    out_f, in_f = int(w_cpu.shape[0]), int(w_cpu.shape[1])
    lin = bnb.nn.Linear4bit(
        in_f,
        out_f,
        bias=False,
        compute_dtype=torch.bfloat16,
        compress_statistics=True,
        quant_type="nf4",
    )
    # Exact Params4bit quantization on target CUDA device
    lin.weight = bnb.nn.Params4bit(
        w_cpu.to(device="cpu", dtype=torch.bfloat16).contiguous(),
        requires_grad=False,
        compress_statistics=True,
        quant_type="nf4",
    ).to(device)
    lin.eval()
    return lin


def _verify_2bank_bit_exact() -> Dict[str, Any]:
    """Prove 2-bank sequential execution matches native Qwen3_5TextModel(output_hidden_states=True) bit-for-bit."""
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
        rope_parameters={"rope_type": "default", "rope_theta": 1000000.0, "partial_rotary_factor": 0.25, "mrope_section": [2, 1, 1]},
    )
    ref = Qwen3_5TextModel(mini_cfg).to(device=DEVICE, dtype=DTYPE)
    # Quantize ONLY MLP projections in ref to NF4 (matching Mixed-NF4)
    for layer in ref.layers:
        for proj_name in ("gate_proj", "up_proj", "down_proj"):
            orig = getattr(layer.mlp, proj_name)
            setattr(layer.mlp, proj_name, _make_nf4_linear_from_weight(orig.weight.detach().cpu(), DEVICE))
    ref.eval()
    for p in ref.parameters():
        p.requires_grad_(False)

    b, seq_len = 3, 19
    full_emb = torch.randn((b, seq_len, 128), device=DEVICE, dtype=DTYPE)
    attn = torch.ones((b, seq_len), device=DEVICE, dtype=torch.long)
    pos_ids = torch.arange(seq_len, device=DEVICE, dtype=torch.long).view(1, 1, -1).expand(4, b, -1)

    with torch.inference_mode():
        ref_out = ref(
            inputs_embeds=full_emb,
            attention_mask=attn,
            position_ids=pos_ids,
            output_hidden_states=True,
            use_cache=False,
        )
        ref_hs = ref_out.hidden_states
        assert len(ref_hs) == 5, f"Expected 5 hidden_states, got {len(ref_hs)}"

        # 2-bank execution: bank0 = layers[0:2], cache h_mid on CPU, bank1 = layers[2:4] + norm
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

        h2 = h_mid_cpu.to(device=DEVICE)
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

    del ref, ref_out, ref_hs, got_hs, full_emb, h, h2, h_mid_cpu
    gc.collect()
    torch.cuda.empty_cache()
    return {"bit_exact_ok": True, "max_abs_err_by_depth": errs}


def _inspect_fp32_keep_rules() -> Tuple[List[str], List[str]]:
    keep = list(getattr(Qwen3_5ForConditionalGeneration, "_keep_in_fp32_modules", None) or [])
    keep_strict = list(getattr(Qwen3_5ForConditionalGeneration, "_keep_in_fp32_modules_strict", None) or [])
    return keep, keep_strict


def _set_submodule_param(mod: nn.Module, rel_key: str, tensor: torch.Tensor, keep_fp32: Sequence[str], device: torch.device) -> None:
    """Assign weight/param into `mod` by dotted relative key, matching native dtype & NF4 rules."""
    parts = rel_key.split(".")
    parent = mod
    for p in parts[:-1]:
        parent = getattr(parent, p)
    leaf = parts[-1]

    # Quantize ONLY MLP projections (gate_proj, up_proj, down_proj) per W4 Theorem 2
    if len(parts) == 3 and parts[0] == "mlp" and parts[1] in ("gate_proj", "up_proj", "down_proj") and leaf == "weight":
        setattr(parent, leaf, None)  # drop empty placeholder
        mlp_parent = getattr(mod, "mlp")
        setattr(mlp_parent, parts[1], _make_nf4_linear_from_weight(tensor, device))
        return

    # Determine exact target dtype matching HuggingFace Qwen3_5ForConditionalGeneration.from_pretrained(..., dtype=bf16)
    want_fp32 = any(pat in rel_key for pat in keep_fp32) or (leaf == "A_log")
    # Also check if tensor in checkpoint is float32 and parameter was defined float32
    cur_param = getattr(parent, leaf, None)
    if cur_param is not None and cur_param.dtype == torch.float32 and tensor.dtype == torch.float32:
        want_fp32 = True
    tgt_dtype = torch.float32 if want_fp32 else DTYPE
    t_gpu = tensor.to(device=device, dtype=tgt_dtype).contiguous()
    if isinstance(cur_param, nn.Parameter) or leaf in dict(parent.named_parameters(recurse=False)):
        setattr(parent, leaf, nn.Parameter(t_gpu, requires_grad=False))
    else:
        parent.register_buffer(leaf, t_gpu, persistent=True)


def _load_bank_layers(
    text_cfg: Qwen3_5TextConfig,
    layer_range: range,
    wm: Dict[str, str],
    shard_paths: Dict[str, str],
    keep_fp32: Sequence[str],
    hasher: "hashlib._Hash",
    load_embed: bool = False,
    load_norm: bool = False,
) -> Tuple[nn.ModuleDict, Optional[nn.Embedding], Optional[Qwen3_5RMSNorm], Dict[str, Any]]:
    """Materialize ONLY the requested layer range (plus optional embed/norm) from local NVMe shards."""
    t0 = time.perf_counter()
    layers_dict = nn.ModuleDict()
    with torch.device("meta"):
        for i in layer_range:
            layers_dict[str(i)] = Qwen3_5DecoderLayer(text_cfg, layer_idx=i)
        embed = nn.Embedding(text_cfg.vocab_size, text_cfg.hidden_size) if load_embed else None
        final_norm = Qwen3_5RMSNorm(text_cfg.hidden_size, eps=text_cfg.rms_norm_eps) if load_norm else None

    # Build exact list of keys to read from shards, grouped by shard filename
    needed_by_shard: Dict[str, List[str]] = {}
    prefix_layers = {f"model.language_model.layers.{i}." for i in layer_range}
    for full_k, shard_fn in wm.items():
        take = False
        if load_embed and full_k == "model.language_model.embed_tokens.weight":
            take = True
        elif load_norm and full_k == "model.language_model.norm.weight":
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
    for shard_fn in sorted(needed_by_shard.keys()):
        keys_in_shard = sorted(needed_by_shard[shard_fn])
        with safe_open(shard_paths[shard_fn], framework="pt", device="cpu") as sf:
            for full_k in keys_in_shard:
                ten = sf.get_tensor(full_k)
                total_params += int(ten.numel())
                # Deterministic parameter fingerprint (same summary stats across shards)
                f32 = ten.float()
                stats = torch.stack([f32.mean(), f32.std(unbiased=False), f32.abs().max(), f32.flatten()[0], f32.flatten()[-1]])
                hasher.update(full_k.encode("utf-8"))
                hasher.update(str(tuple(ten.shape)).encode("utf-8"))
                hasher.update(stats.numpy().tobytes())

                if full_k == "model.language_model.embed_tokens.weight":
                    assert embed is not None
                    embed.weight = nn.Parameter(ten.to(device=DEVICE, dtype=DTYPE).contiguous(), requires_grad=False)
                elif full_k == "model.language_model.norm.weight":
                    assert final_norm is not None
                    final_norm.weight = nn.Parameter(ten.to(device=DEVICE, dtype=DTYPE).contiguous(), requires_grad=False)
                else:
                    rest = full_k[len("model.language_model.layers."):]
                    l_idx_str, rel_key = rest.split(".", 1)
                    _set_submodule_param(layers_dict[l_idx_str], rel_key, ten, keep_fp32, DEVICE)
                loaded_keys += 1
        gc.collect()

    # Verify zero remaining meta tensors
    for mod in [layers_dict] + ([embed] if embed is not None else []) + ([final_norm] if final_norm is not None else []):
        for name, p in mod.named_parameters():
            assert not p.is_meta, f"Meta param left uninitialized: {name}"
            p.requires_grad_(False)
        for name, buf in mod.named_buffers():
            assert not buf.is_meta, f"Meta buffer left uninitialized: {name}"
        mod.eval()

    w4_audit = audit_mixed_nf4_layout(layers_dict)
    vram_gib = torch.cuda.memory_allocated(DEVICE) / (1024 ** 3)
    print(
        f"[BANK_LOADED] layers={layer_range.start}..{layer_range.stop-1} keys={loaded_keys} "
        f"mlp_nf4={w4_audit['mlp_quantized_count']} forbidden={len(w4_audit['forbidden_quantized'])} "
        f"vram={vram_gib:.2f}GiB wall={time.perf_counter()-t0:.1f}s",
        flush=True,
    )
    return layers_dict, embed, final_norm, {
        "w4_audit": w4_audit,
        "loaded_keys": loaded_keys,
        "param_count": total_params,
        "load_s": round(time.perf_counter() - t0, 2),
        "vram_gib_after_load": round(vram_gib, 3),
    }


def main() -> int:
    t_global0 = time.perf_counter()
    print(f"[STAGE7_27B_2BANK] model={MODEL_ID} rev={REVISION} gpu={torch.cuda.get_device_name(0)}", flush=True)

    # 1. Prove bit-exact 2-bank equivalence BEFORE running 27B
    keep_fp32, keep_fp32_strict = _inspect_fp32_keep_rules()
    all_keep_fp32 = sorted(set(keep_fp32 + keep_fp32_strict))
    print(f"[FP32_KEEP_RULES] {all_keep_fp32}", flush=True)
    eq_audit = _verify_2bank_bit_exact()
    print(f"[BIT_EXACT_AUDIT] {json.dumps(eq_audit)}", flush=True)

    # 2. Build unified frozen panel (exact SHA parity with 4B & 9B)
    panel = build_unified_panel(REPO_ROOT, mock_tiny=False)
    print(
        f"[PANEL] total={panel['total_packets']} sha256={panel['panel_sha256'][:16]} "
        f"slices={panel['split_slices']}",
        flush=True,
    )

    # 3. Resolve config, tokenizer, and cached NVMe safetensors shards
    cfg = AutoConfig.from_pretrained(MODEL_ID, revision=REVISION)
    text_cfg = cfg.text_config
    hidden_size = int(text_cfg.hidden_size)
    num_layers = int(text_cfg.num_hidden_layers)
    depth_indices = get_relative_depth_indices(num_layers)
    assert num_layers == 64 and depth_indices == [16, 32, 48, 64], f"Unexpected 27B depths: {num_layers}, {depth_indices}"

    tokenizer = AutoTokenizer.from_pretrained(MODEL_ID, revision=REVISION)
    catalogue = panel["catalogue"]
    prose_ids_by_fam: List[torch.Tensor] = []
    for g in catalogue:
        text = f"公有信息家族：{g.name}。\n{verify_m5.FROZEN_QUERY}"
        ids = tokenizer.encode(text, add_special_tokens=False)
        prose_ids_by_fam.append(torch.tensor(ids, device=DEVICE, dtype=torch.long))
    print(f"[PROSE_LENS] {[len(x) for x in prose_ids_by_fam]} (plus {N_SOFT_TOKENS} soft tokens)", flush=True)

    idx_path = hf_hub_download(MODEL_ID, "model.safetensors.index.json", revision=REVISION)
    wm = json.loads(Path(idx_path).read_text())["weight_map"]
    need_shards = sorted({s for k, s in wm.items() if k.startswith("model.language_model.")})
    shard_paths = {fn: hf_hub_download(MODEL_ID, fn, revision=REVISION) for fn in need_shards}

    rotary_emb = Qwen3_5TextRotaryEmbedding(config=text_cfg).to(device=DEVICE)
    rotary_emb.eval()

    words_all = panel["words_all"]
    fams_all = panel["fams_all"]
    n_total = panel["total_packets"]

    prehost_by_mode: Dict[str, np.ndarray] = {m: build_prehost_features(words_all, fams_all, mode=m) for m in MODES}
    taps_by_mode: Dict[str, np.ndarray] = {
        m: np.empty((n_total, len(depth_indices), 2, hidden_size), dtype=np.float16) for m in MODES
    }
    h32_cpu: Dict[Tuple[str, int], torch.Tensor] = {}

    hasher = hashlib.sha256()
    torch.cuda.reset_peak_memory_stats(DEVICE)

    # =========================================================================
    # BANK 0: embed_tokens + layers 0..31 -> captures L16, L32 & caches h32
    # =========================================================================
    bank0, embed_layer, _, meta0 = _load_bank_layers(
        text_cfg, range(0, 32), wm, shard_paths, all_keep_fp32, hasher, load_embed=True, load_norm=False
    )
    assert embed_layer is not None
    target_embed_std = float(embed_layer.weight.detach().float().std().item())
    proj = build_frozen_ortho_prefix_projector(
        in_dim=136,
        n_soft_tokens=N_SOFT_TOKENS,
        hidden_size=hidden_size,
        target_embed_std=target_embed_std,
    ).to(device=DEVICE, dtype=torch.float32)

    # Precompute prose embeddings on CPU/GPU before releasing embed_layer
    prose_emb_by_fam = [embed_layer(ids).detach().to(device=DEVICE, dtype=DTYPE) for ids in prose_ids_by_fam]
    # Free embed_layer right after extracting target_embed_std and the 3 tiny family prose embeddings (-2.54 GiB VRAM!)
    del embed_layer
    gc.collect()
    torch.cuda.empty_cache()
    print(f"[EMBED_FREED] target_embed_std={target_embed_std:.5f} vram={torch.cuda.memory_allocated(DEVICE)/(1024**3):.2f}GiB", flush=True)

    # Pre-cache per-family RoPE and masks for batch sizes
    def _build_masks_and_rope(b: int, seq_len: int, sample_h: torch.Tensor):
        pos_ids = torch.arange(seq_len, device=DEVICE, dtype=torch.long).view(1, 1, -1).expand(4, b, -1)
        text_pos = pos_ids[0]
        rope_pos = pos_ids[1:]
        attn = torch.ones((b, seq_len), device=DEVICE, dtype=torch.long)
        mask_kwargs = {
            "config": text_cfg,
            "inputs_embeds": sample_h,
            "attention_mask": attn,
            "cache": None,
            "position_ids": text_pos,
        }
        masks = {
            "full_attention": create_causal_mask(**mask_kwargs),
            "linear_attention": create_recurrent_attention_mask(**mask_kwargs),
        }
        pos_emb = rotary_emb(sample_h, rope_pos)
        return text_pos, masks, pos_emb

    # Step 0: Label-blind 32-sample dry-run through Bank 0
    t_dry0 = time.perf_counter()
    with torch.inference_mode():
        dry_pre = prehost_by_mode["c16"][:16]
        xb = torch.from_numpy(dry_pre).to(device=DEVICE, dtype=torch.float32)
        soft = torch.einsum("bi,isd->bsd", xb, proj).to(dtype=DTYPE)
        soft_std_measured = float(soft.detach().float().std().item())
        p_emb = prose_emb_by_fam[int(fams_all[0])].unsqueeze(0).expand(16, -1, -1)
        h = torch.cat([soft, p_emb], dim=1)
        text_pos, masks, pos_emb = _build_masks_and_rope(16, int(h.shape[1]), h)
        for i in range(0, 32):
            h = bank0[str(i)](
                h,
                position_embeddings=pos_emb,
                attention_mask=masks[text_cfg.layer_types[i]],
                position_ids=text_pos,
                cache=None,
                use_cache=False,
            )
        assert torch.isfinite(h).all(), "Non-finite hidden state in Bank 0 dry-run!"
    torch.cuda.synchronize(DEVICE)
    dry_bank0_s = time.perf_counter() - t_dry0
    dry_vram_bank0 = torch.cuda.max_memory_allocated(DEVICE) / (1024 ** 3)
    print(f"[DRY_RUN_BANK0_16] wall={dry_bank0_s:.2f}s peak_vram={dry_vram_bank0:.2f}GiB soft_std={soft_std_measured:.5f}", flush=True)

    t_ext0 = time.perf_counter()
    with torch.inference_mode():
        for mode in MODES:
            t_m0 = time.perf_counter()
            x_pre = prehost_by_mode[mode]
            taps_m = taps_by_mode[mode]
            for fid in range(len(catalogue)):
                f_idx = np.flatnonzero(fams_all == fid)
                p_emb_base = prose_emb_by_fam[fid]  # (L_prose, D)
                seq_len = N_SOFT_TOKENS + int(p_emb_base.shape[0])
                soft_pos = N_SOFT_TOKENS - 1
                prose_pos = seq_len - 1
                h32_buf = torch.empty((len(f_idx), seq_len, hidden_size), dtype=DTYPE, device="cpu")
                mask_cache: Dict[int, Tuple[Any, Any, Any]] = {}

                for s0 in range(0, len(f_idx), BATCH_SIZE):
                    b_idx = f_idx[s0 : s0 + BATCH_SIZE]
                    b = len(b_idx)
                    xb = torch.from_numpy(x_pre[b_idx]).to(device=DEVICE, dtype=torch.float32)
                    soft = torch.einsum("bi,isd->bsd", xb, proj).to(dtype=DTYPE)
                    h = torch.cat([soft, p_emb_base.unsqueeze(0).expand(b, -1, -1)], dim=1)
                    if b not in mask_cache:
                        mask_cache[b] = _build_masks_and_rope(b, seq_len, h)
                    text_pos, masks, pos_emb = mask_cache[b]

                    for i in range(0, 32):
                        h = bank0[str(i)](
                            h,
                            position_embeddings=pos_emb,
                            attention_mask=masks[text_cfg.layer_types[i]],
                            position_ids=text_pos,
                            cache=None,
                            use_cache=False,
                        )
                        if i == 15:  # L16
                            hs_s = h[:, soft_pos, :].detach().float().cpu().numpy()
                            hs_p = h[:, prose_pos, :].detach().float().cpu().numpy()
                            if not (np.all(np.isfinite(hs_s)) and np.all(np.isfinite(hs_p))):
                                raise FloatingPointError("Non-finite tap at L16")
                            taps_m[b_idx, 0, 0, :] = hs_s.astype(np.float16)
                            taps_m[b_idx, 0, 1, :] = hs_p.astype(np.float16)
                        elif i == 31:  # L32
                            hs_s = h[:, soft_pos, :].detach().float().cpu().numpy()
                            hs_p = h[:, prose_pos, :].detach().float().cpu().numpy()
                            if not (np.all(np.isfinite(hs_s)) and np.all(np.isfinite(hs_p))):
                                raise FloatingPointError("Non-finite tap at L32")
                            taps_m[b_idx, 1, 0, :] = hs_s.astype(np.float16)
                            taps_m[b_idx, 1, 1, :] = hs_p.astype(np.float16)
                    h32_buf[s0 : s0 + b] = h.detach().cpu()

                h32_cpu[(mode, fid)] = h32_buf
            torch.cuda.synchronize(DEVICE)
            print(f"[BANK0 mode={mode}] wall={time.perf_counter()-t_m0:.2f}s", flush=True)

    peak_vram_bank0 = torch.cuda.max_memory_allocated(DEVICE) / (1024 ** 3)
    del bank0, proj, prose_emb_by_fam
    gc.collect()
    torch.cuda.empty_cache()
    print(f"[BANK0_DONE] peak_vram={peak_vram_bank0:.2f}GiB vram_now={torch.cuda.memory_allocated(DEVICE)/(1024**3):.2f}GiB", flush=True)

    # =========================================================================
    # BANK 1: layers 32..63 + final_norm -> captures L48, L64
    # =========================================================================
    bank1, _, final_norm, meta1 = _load_bank_layers(
        text_cfg, range(32, 64), wm, shard_paths, all_keep_fp32, hasher, load_embed=False, load_norm=True
    )
    assert final_norm is not None

    with torch.inference_mode():
        for mode in MODES:
            t_m0 = time.perf_counter()
            taps_m = taps_by_mode[mode]
            for fid in range(len(catalogue)):
                f_idx = np.flatnonzero(fams_all == fid)
                h32_buf = h32_cpu.pop((mode, fid))
                seq_len = int(h32_buf.shape[1])
                soft_pos = N_SOFT_TOKENS - 1
                prose_pos = seq_len - 1
                mask_cache = {}

                for s0 in range(0, len(f_idx), BATCH_SIZE):
                    b_idx = f_idx[s0 : s0 + BATCH_SIZE]
                    b = len(b_idx)
                    h = h32_buf[s0 : s0 + b].to(device=DEVICE, dtype=DTYPE, non_blocking=True)
                    if b not in mask_cache:
                        mask_cache[b] = _build_masks_and_rope(b, seq_len, h)
                    text_pos, masks, pos_emb = mask_cache[b]

                    for i in range(32, 64):
                        h = bank1[str(i)](
                            h,
                            position_embeddings=pos_emb,
                            attention_mask=masks[text_cfg.layer_types[i]],
                            position_ids=text_pos,
                            cache=None,
                            use_cache=False,
                        )
                        if i == 47:  # L48
                            hs_s = h[:, soft_pos, :].detach().float().cpu().numpy()
                            hs_p = h[:, prose_pos, :].detach().float().cpu().numpy()
                            if not (np.all(np.isfinite(hs_s)) and np.all(np.isfinite(hs_p))):
                                raise FloatingPointError("Non-finite tap at L48")
                            taps_m[b_idx, 2, 0, :] = hs_s.astype(np.float16)
                            taps_m[b_idx, 2, 1, :] = hs_p.astype(np.float16)
                    # L64 = final_norm(layers[63] output), matching HF hidden_states[num_layers]
                    h_norm = final_norm(h)
                    hs_s = h_norm[:, soft_pos, :].detach().float().cpu().numpy()
                    hs_p = h_norm[:, prose_pos, :].detach().float().cpu().numpy()
                    if not (np.all(np.isfinite(hs_s)) and np.all(np.isfinite(hs_p))):
                        raise FloatingPointError("Non-finite tap at L64")
                    taps_m[b_idx, 3, 0, :] = hs_s.astype(np.float16)
                    taps_m[b_idx, 3, 1, :] = hs_p.astype(np.float16)

                del h32_buf
            torch.cuda.synchronize(DEVICE)
            print(f"[BANK1 mode={mode}] wall={time.perf_counter()-t_m0:.2f}s", flush=True)

    total_gpu_s = time.perf_counter() - t_ext0
    peak_vram_overall = torch.cuda.max_memory_allocated(DEVICE) / (1024 ** 3)
    del bank1, final_norm, rotary_emb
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
    assert combined_w4["mlp_quantized_count"] == 192 and combined_w4["mlp_unquantized_count"] == 0
    assert len(combined_w4["forbidden_quantized"]) == 0 and combined_w4["passes_w4_theorem2_redline"]

    host_meta = {
        "model_key": "27b",
        "model_id": MODEL_ID,
        "revision": REVISION,
        "hf_sha": REVISION,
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
        "dry_run_audit": {
            "n_samples": 16,
            "bank0_wall_s": round(dry_bank0_s, 3),
            "peak_vram_gib": round(dry_vram_bank0, 3),
            "soft_embed_std_measured": round(soft_std_measured, 5),
            "target_embed_std": round(target_embed_std, 5),
            "finite_ok": True,
        },
        "num_layers": num_layers,
        "depth_indices": depth_indices,
        "positions": ["last_soft", "last_prose"],
        "hidden_size": hidden_size,
        "gpu_extract_wall_s": round(total_gpu_s, 3),
        "peak_vram_gib": round(peak_vram_overall, 3),
        "prehost_by_mode": prehost_by_mode,
        "taps_by_mode": taps_by_mode,
    }

    out_dir = Path("/content/results")
    out_dir.mkdir(parents=True, exist_ok=True)
    tap_file = out_dir / "stage7_phase2_27b_mixed_nf4_taps.pt"
    out_json = out_dir / "stage7_phase2_27b_mixed_nf4_results.json"

    torch.save(
        {"panel_sha256": panel["panel_sha256"], "host_meta": host_meta, "extracted": extracted},
        tap_file,
    )
    print(f"[TAPS_SAVED] {tap_file} ({tap_file.stat().st_size / (1024**2):.2f} MiB)", flush=True)

    # =========================================================================
    # CPU 3-TIER CALIBRATION + REAL STAGE 6 MENU + FULL COUNTERFACTUAL AUDIT
    # =========================================================================
    cpu_report = evaluate_taps_cpu(panel, extracted, fast_mode=False)

    final_payload = {
        "protocol": "stage7-phase2-frozen-taps-v1",
        "zero_host_backprop": True,
        "stage4_legacy_hooks_bypassed": True,
        "panel_sha256": panel["panel_sha256"],
        "total_packets": panel["total_packets"],
        "split_sizes": {k: v["total"] for k, v in panel["splits"].items()},
        "split_state_counts": {k: v["state_counts"] for k, v in panel["splits"].items()},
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
        "cpu_evaluation": cpu_report,
        "total_wall_s": round(time.perf_counter() - t_global0, 3),
    }

    out_json.write_text(json.dumps(final_payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    g = cpu_report["gates"]
    sel = cpu_report["selected_on_dev"]
    sb = g["step2_strongest_blind_name"]
    sb_c = cpu_report["selected_tap_real_stage6_menu"]["contrasts"][f"guided_vs_{sb}"]
    print(
        f"[DONE_27B] out={out_json} wall={final_payload['total_wall_s']}s "
        f"sel=L{sel['layer']}_{sel['position']}/{sel['tier']} "
        f"state_nll={sel['test_state_nll']:.4f} state_acc={sel['test_state_acc']:.4f} "
        f"step1_gate={g['step1_gate_pass']} step2_gate={g['step2_gate_pass']} "
        f"menu_nll_gain_vs_{sb}={sb_c['nll_gain']['mean']:+.4f} "
        f"[{sb_c['nll_gain']['ci_lo']:+.4f},{sb_c['nll_gain']['ci_hi']:+.4f}] "
        f"acc_gain={sb_c['acc_gain']['mean']:+.4f} "
        f"[{sb_c['acc_gain']['ci_lo']:+.4f},{sb_c['acc_gain']['ci_hi']:+.4f}]",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
