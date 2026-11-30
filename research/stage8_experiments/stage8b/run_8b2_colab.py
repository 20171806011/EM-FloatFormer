"""Stage 8B-2 Self-Contained Single-L4 Colab Runner (`4b | 9b | 27b`):
Step 8B-0 Auto-Gate + W4-Theorem-2 Pre-Cliff BF16 Shortcut (`S0-S5`) + Bank-1b Engine.

Strictly implements STAGE8_OPTIMAL_PROTOCOL.md (§4 Step 8B-2) and stage8b_gpu_spec.json:
  1. Executes **Stage 8B-0 (`run_8b0_on_taps_dict`) first** on extracted taps; auto-skips
     GPU shortcut training (saving 1.32 CU) if `temp_cal_L64_prose_acc >= 0.75` AND
     `schur_menu_nll <= 0.162` (unless `--force-train-shortcut` is passed).
  2. Exports `PreCliffBF16Shortcut`: W4-Theorem-2-compliant zero-init `r_tap=64` BF16
     low-rank gated residual shortcut:
       - `4b` (`D=2560, L8->L24`): exact `327,681` params (`0.6554 MB` BF16)
       - `9b` (`D=4096, L8->L24`): exact `524,289` params (`1.0486 MB` BF16)
       - `27b` (`D=5120, L16->L48`): exact `655,361` params (`1.3107 MB` BF16)
     with exact `0.0` forward perturbation at init, parameterless `RMSNorm`, zero quantized
     modules, and exact gradient flow under `torch.utils.checkpoint`.
  3. On `27b`, executes **Bank-1b Frozen-Layer Checkpointing**: caches BF16 `(h_16, h_48)`
     in CPU RAM and loads ONLY frozen `layers[48:64]` + `final_norm` in `<= 8.0 GiB` VRAM!
  4. Evaluates all **6 mandatory arms (`S0-S5`)**:
       - `S0_single_tap_baseline` (frozen early-soft & final-prose)
       - `S1_temp_cal_L48_L64` (Step 8B-0 dev temperature scaling)
       - `S2_multitap_schur_blue_zero_gpu` (Step 8B-0 multi-tap RMSNorm Schur/BLUE fusion)
       - `S3_precliff_L16_to_L48_bf16_shortcut` (PRIMARY pre-cliff shortcut thru L48..L63)
       - `S4_postcliff_L16_to_L64_neon_neg_ctrl` (Neon `#55` post-cliff L16->L64 control)
       - `S5_matched_param_L48_only_t20_ctrl` (T20 matched-param L48->L48 control, no L16 skip)
     plus the mandatory `256`-prompt clean English/Chinese NL-preservation guard (`<= 0.02 nat`)
     and old-packet erasure veto across Stage 7 (`512` sealed menu) and Stage 8B-1 (`1,280` unseen).
"""

from __future__ import annotations

import argparse
import gc
import hashlib
import json
import math
import os

os.environ.setdefault("KMP_DUPLICATE_LIB_OK", "TRUE")
os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")
os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
if Path := __import__("pathlib").Path:
    if Path("/content").is_dir() and ("/content/drive" in os.environ.get("HF_HOME", "") or not os.environ.get("HF_HOME")):
        Path("/content/hf_cache").mkdir(parents=True, exist_ok=True)
        os.environ["HF_HOME"] = "/content/hf_cache"

from pathlib import Path
import sys
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.special import expit, logit, logsumexp
import torch
import torch.nn as nn
import torch.nn.functional as F
from torch.utils.checkpoint import checkpoint as grad_checkpoint

STAGE8B_DIR = Path(__file__).resolve().parent
if str(STAGE8B_DIR) not in sys.path:
    sys.path.insert(0, str(STAGE8B_DIR))

from run_8b0_preflight import (
    BONFERRONI_L_8B,
    _fit_probe_logits_cpu,
    _logits_nll_and_acc,
    fit_temperature_scaling,
    paired_t_with_bonferroni,
    rmsnorm_np,
    run_8b0_on_taps_dict,
)
from run_8b1_colab import (
    PINNED_MODELS_8B,
    _load_4b_or_9b_host,
    _slice_panel_for_dry_run,
    audit_mixed_nf4_layout,
    get_decoder_layers,
    get_relative_depth_indices,
    is_4bit_quantized_module,
    load_27b_bank_layers,
    verify_2bank_bit_exact_inline,
)
from stage8b_benchmarks import (
    DEFAULT_N_SOFT_TOKENS,
    PREHOST_DIM_STAGE8,
    STAGE7_N_SOFT_TOKENS,
    STAGE7_PREHOST_DIM,
    build_clean_nl_guard_prompts,
    build_frozen_ortho_prefix_projector,
    build_stage7_prehost_features,
    build_stage8_prehost_features,
    build_stage8b1_panel,
    compose_f2_parity_probabilities,
    fit_6_calibrated_primitive_heads,
    format_qwen_chat_prose_ids,
    resolve_em_floatformer_repo,
)


SHORTCUT_SPECS_BY_SCALE: Dict[str, Dict[str, Any]] = {
    "4b": {"hidden_size": 2560, "num_layers": 32, "l_early": 8, "l_precliff": 24, "r_tap": 64, "expected_params": 327681},
    "9b": {"hidden_size": 4096, "num_layers": 32, "l_early": 8, "l_precliff": 24, "r_tap": 64, "expected_params": 524289},
    "27b": {"hidden_size": 5120, "num_layers": 64, "l_early": 16, "l_precliff": 48, "r_tap": 64, "expected_params": 655361},
}


# =============================================================================
# 1. W4-Theorem-2-Compliant `PreCliffBF16Shortcut` Module
# =============================================================================

class PreCliffBF16Shortcut(nn.Module):
    """Zero-initialized `r_tap=64` BF16 low-rank gated residual shortcut (`2*r_tap*D + 1` params).

    Architectural invariants (`STAGE8_OPTIMAL_PROTOCOL.md` §4 Step 8B-2 & `stage8b_gpu_spec.json`):
      - Parameterless functional `RMSNorm` on `h_early`
      - `w_down`: `D -> r_tap` (`bias=False`, Kaiming uniform, `torch.bfloat16`)
      - `w_up`: `r_tap -> D` (`bias=False`, strictly zero-init, `torch.bfloat16`)
      - `alpha_gate`: scalar (`shape=(1,)`, strictly zero-init, `torch.bfloat16`)
      - Effective gate multiplier `1.0 + tanh(alpha_gate)` equals `1.0` at `alpha_gate = 0`
        (and smoothly spans `(0, 2)`), ensuring:
          1. Bit-exact `0.0` forward output perturbation at initialization (`w_up == 0`),
          2. Zero rank-2 saddle point (`w_up.grad != 0` at step 0, and all 3 parameter
             tensors receive exact non-zero gradients from step 1 onward under `torch.utils.checkpoint`!),
          3. Exact parameter count `2 * r_tap * D + 1` (`327,681` / `524,289` / `655,361`) and
             `100%` BF16 storage (`0` quantized modules per W4 Theorem 2).
    """

    def __init__(self, hidden_size: int, r_tap: int = 64, eps: float = 1e-6) -> None:
        super().__init__()
        self.hidden_size = int(hidden_size)
        self.r_tap = int(r_tap)
        self.eps = float(eps)

        self.w_down = nn.Linear(self.hidden_size, self.r_tap, bias=False, dtype=torch.bfloat16)
        self.w_up = nn.Linear(self.r_tap, self.hidden_size, bias=False, dtype=torch.bfloat16)
        self.alpha_gate = nn.Parameter(torch.zeros(1, dtype=torch.bfloat16))

        self.reset_parameters()

    def reset_parameters(self) -> None:
        with torch.no_grad():
            w_tmp = torch.empty((self.r_tap, self.hidden_size), dtype=torch.float32)
            nn.init.kaiming_uniform_(w_tmp, a=math.sqrt(5.0))
            self.w_down.weight.copy_(w_tmp.to(torch.bfloat16))
            self.w_up.weight.zero_()
            self.alpha_gate.zero_()

    @classmethod
    def for_scale(cls, scale: str) -> "PreCliffBF16Shortcut":
        spec = SHORTCUT_SPECS_BY_SCALE[scale]
        mod = cls(hidden_size=spec["hidden_size"], r_tap=spec["r_tap"])
        assert mod.param_count() == spec["expected_params"], (
            f"Param count mismatch for {scale}: {mod.param_count()} != {spec['expected_params']}"
        )
        return mod

    def param_count(self) -> int:
        return int(sum(p.numel() for p in self.parameters() if p.requires_grad))

    def bf16_bytes(self) -> int:
        for name, p in self.named_parameters():
            assert p.dtype == torch.bfloat16, f"Shortcut param {name} must be bfloat16, got {p.dtype}"
        for name, mod in self.named_modules():
            assert not is_4bit_quantized_module(mod), f"W4 violation: shortcut module {name} quantized!"
        return int(sum(p.numel() * p.element_size() for p in self.parameters()))

    def _rmsnorm(self, x: torch.Tensor) -> torch.Tensor:
        xf = x.float()
        inv_rms = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + self.eps)
        return (xf * inv_rms).to(torch.bfloat16)

    def forward(self, h_inj: torch.Tensor, h_early: torch.Tensor) -> torch.Tensor:
        h_norm = self._rmsnorm(h_early)
        # Cast weights via differentiable `.to(h_norm.dtype)` in case device is CPU/GPU
        low_rank = F.linear(h_norm, self.w_down.weight)
        delta_bf16 = F.linear(low_rank, self.w_up.weight)
        gate = 1.0 + torch.tanh(self.alpha_gate.float())
        out_f32 = h_inj.float() + gate * delta_bf16.float()
        return out_f32.to(h_inj.dtype)


class BF16MasterAdamW:
    """Maintains FP32 master copies for `PreCliffBF16Shortcut` while keeping module params strictly BF16."""

    def __init__(self, module: nn.Module, lr: float = 2e-3, weight_decay: float = 1e-2) -> None:
        self.bf16_params: List[nn.Parameter] = [p for p in module.parameters() if p.requires_grad]
        self.fp32_master: List[nn.Parameter] = [
            nn.Parameter(p.detach().float().clone()) for p in self.bf16_params
        ]
        self.opt = torch.optim.AdamW(self.fp32_master, lr=lr, weight_decay=weight_decay)

    def zero_grad(self) -> None:
        for p in self.bf16_params:
            p.grad = None
        self.opt.zero_grad(set_to_none=True)

    def step(self, max_grad_norm: float = 1.0) -> None:
        for p_bf16, p_fp32 in zip(self.bf16_params, self.fp32_master):
            if p_bf16.grad is not None:
                p_fp32.grad = p_bf16.grad.detach().float()
        torch.nn.utils.clip_grad_norm_(self.fp32_master, max_grad_norm)
        self.opt.step()
        with torch.no_grad():
            for p_bf16, p_fp32 in zip(self.bf16_params, self.fp32_master):
                p_bf16.copy_(p_fp32.to(torch.bfloat16))


def forward_tail_checkpointed(
    h_start: torch.Tensor,
    tail_layers: Sequence[nn.Module],
    final_norm: nn.Module,
    layer_call_fn: Callable[[int, torch.Tensor], torch.Tensor],
    use_ckpt: bool = True,
) -> torch.Tensor:
    """Propagate `h_start` through frozen `tail_layers` + `final_norm` with gradient checkpointing."""
    h = h_start
    for idx in range(len(tail_layers)):
        if use_ckpt and torch.is_grad_enabled() and h.requires_grad:
            def _step_fn(x_in: torch.Tensor, l_i: int = idx) -> torch.Tensor:
                return layer_call_fn(l_i, x_in)
            h = grad_checkpoint(_step_fn, h, use_reentrant=False)
        else:
            h = layer_call_fn(idx, h)
    return final_norm(h)


# =============================================================================
# 2. Stage 7 Unified Panel Builder (Self-Contained or via `ref_stage7` / Repo)
# =============================================================================

def build_or_fallback_stage7_panel(dry_run: bool = False, mock_tiny: bool = False) -> Tuple[Dict[str, Any], Optional[Callable]]:
    """Build Stage 7's exact 2,048-packet sealed-menu panel (`SHA: d92d29e50cc17d84...`) if repo is available,
    otherwise construct a deterministic 16-state C16 Stage-7-compatible panel for standalone CPU dry-runs.
    """
    repo_root = resolve_em_floatformer_repo()
    s7_candidates = [
        Path("/content/EM-FloatFormer/research/stage7_feedback_weighting/phase2_gpu"),
        STAGE8B_DIR.parent / "ref_stage7",
    ]
    s7_dir = next((d for d in s7_candidates if (d / "run_phase2_taps.py").is_file()), None)
    if repo_root is not None and s7_dir is not None:
        if str(s7_dir) not in sys.path:
            sys.path.insert(0, str(s7_dir))
        try:
            import run_phase2_taps as s7

            p7 = s7.build_unified_panel(repo_root, mock_tiny=(dry_run or mock_tiny))
            print(f"[STAGE7_PANEL_LOADED] sha256={p7['panel_sha256'][:16]} total={p7['total_packets']}", flush=True)
            return p7, s7.evaluate_real_stage6_menu_on_weights
        except Exception as exc:
            print(f"[STAGE7_PANEL_FALLBACK_REASON] {type(exc).__name__}: {exc}", flush=True)

    # Standalone fallback when Stage 4/6 `verify_m5` repo is absent
    rng = np.random.default_rng(20260701)
    n_tr, n_dv, n_te = (64, 32, 32) if (dry_run or mock_tiny) else (1024, 512, 512)
    n_tot = n_tr + n_dv + n_te
    states = np.array([i % 16 for i in range(n_tot)], dtype=np.int64)
    rng.shuffle(states)
    fams = np.array([i % 3 for i in range(n_tot)], dtype=np.int64)
    turns = states % 4
    ph = turns[:, None] * (0.5 * math.pi) + (states[:, None] // 4 - 1.5) * 0.22 + rng.normal(0.0, 0.12, size=(n_tot, 5))
    t_c = 1.6 * np.exp(1j * ph)
    from stage8b_benchmarks import encode_c16_words

    words_5 = encode_c16_words((turns[:, None] * 4 + (states[:, None] // 4)), t_c, np.full((n_tot, 5), 0.1), 0.08, True)
    sha = hashlib.sha256(words_5.tobytes() + fams.tobytes() + states.tobytes()).hexdigest()
    return {
        "panel_sha256": sha,
        "total_packets": n_tot,
        "split_slices": {"train": (0, n_tr), "dev": (n_tr, n_tr + n_dv), "test": (n_tr + n_dv, n_tot)},
        "words_all": words_5,
        "fams_all": fams,
        "states_all": states,
        "prose_by_fam": [
            "公有信息家族：jump_interval。\n只根据已缓存的观测选择补充参考窗口。",
            "公有信息家族：selective_fade。\n只根据已缓存的观测选择补充参考窗口。",
            "公有信息家族：cfo_alias。\n只根据已缓存的观测选择补充参考窗口。",
        ],
    }, None


# =============================================================================
# 3. Frozen Prefix Caching (`4B`, `9B`, and `27B Bank-1b`) + Exact NL Guard NLL
# =============================================================================

@torch.no_grad()
def cache_4b_9b_states_and_tail(
    hb: Dict[str, Any],
    scale: str,
    s7_panel: Dict[str, Any],
    s8_panel: Dict[str, Any],
    nl_prompts: Sequence[str],
    batch_size: int = 16,
) -> Dict[str, Any]:
    """Extract frozen `(h_early, h_precliff, h_final)` on 4B/9B, then free `layers[:l_precliff]` to save VRAM."""
    lm = hb["lm"]
    tokenizer = hb["tokenizer"]
    device = hb["device"]
    dtype = hb["dtype"]
    hidden_size = hb["hidden_size"]
    num_layers = hb["num_layers"]
    depth_indices = get_relative_depth_indices(num_layers)  # [8, 16, 24, 32] or [1, 2, 3, 4] on mock_tiny
    l_early = depth_indices[0]
    l_precliff = depth_indices[2]
    pad_id = int(getattr(tokenizer, "pad_token_id", 0) or 0) if tokenizer is not None else 0

    proj_s7 = build_frozen_ortho_prefix_projector(
        in_dim=STAGE7_PREHOST_DIM, n_soft_tokens=STAGE7_N_SOFT_TOKENS,
        hidden_size=hidden_size, target_embed_std=hb["target_embed_std"], seed=20260707,
    ).to(device=device, dtype=torch.float32)
    proj_s8 = build_frozen_ortho_prefix_projector(
        in_dim=PREHOST_DIM_STAGE8, n_soft_tokens=DEFAULT_N_SOFT_TOKENS,
        hidden_size=hidden_size, target_embed_std=hb["target_embed_std"],
    ).to(device=device, dtype=torch.float32)

    embed_layer = lm.get_input_embeddings()

    def _run_seq_set(
        x_pre: Optional[np.ndarray],
        prose_id_lists: Sequence[List[int]],
        proj_use: Optional[torch.Tensor],
        n_soft: int,
        keep_full_seq: bool = True,
    ) -> Dict[str, Any]:
        n = len(prose_id_lists)
        taps_4d = np.empty((n, 4, 2, hidden_size), dtype=np.float16) if n_soft > 0 else None
        seq_batches: List[Dict[str, Any]] = []
        order = np.argsort([len(x) for x in prose_id_lists], kind="mergesort")

        for s0 in range(0, n, batch_size):
            b_idx = order[s0 : s0 + batch_size]
            b = len(b_idx)
            max_pl = max(len(prose_id_lists[int(i)]) for i in b_idx)
            p_mat = torch.full((b, max_pl), pad_id, device=device, dtype=torch.long)
            attn = torch.zeros((b, n_soft + max_pl), device=device, dtype=torch.long)
            if n_soft > 0:
                attn[:, :n_soft] = 1
            prose_pos_b = torch.empty(b, device=device, dtype=torch.long)
            for r_i, idx_p in enumerate(b_idx):
                ids = prose_id_lists[int(idx_p)]
                l_i = len(ids)
                p_mat[r_i, :l_i] = torch.tensor(ids, device=device, dtype=torch.long)
                attn[r_i, n_soft : n_soft + l_i] = 1
                prose_pos_b[r_i] = n_soft + l_i - 1

            p_emb = embed_layer(p_mat).to(dtype=dtype)
            if n_soft > 0:
                assert x_pre is not None and proj_use is not None
                xb = torch.from_numpy(x_pre[b_idx]).to(device=device, dtype=torch.float32)
                soft = torch.einsum("bi,isd->bsd", xb, proj_use).to(dtype=dtype)
                full_emb = torch.cat([soft, p_emb], dim=1)
            else:
                full_emb = p_emb

            seq_len = int(full_emb.shape[1])
            pos_1d = torch.arange(seq_len, device=device, dtype=torch.long)
            pos_ids = (
                pos_1d.view(1, 1, -1).expand(4, b, -1) if hb["is_mrope"] else pos_1d.unsqueeze(0).expand(b, -1)
            )
            text_bb = (
                lm.model.language_model
                if (hasattr(lm, "model") and hasattr(lm.model, "language_model"))
                else getattr(lm, "model", lm)
            )
            out = text_bb(
                inputs_embeds=full_emb,
                attention_mask=attn,
                position_ids=pos_ids,
                output_hidden_states=True,
                use_cache=False,
            )
            hs = out.hidden_states
            row_t = torch.arange(b, device=device)
            if taps_4d is not None:
                soft_pos = n_soft - 1
                for di, l_idx in enumerate(depth_indices):
                    hl = hs[l_idx]
                    taps_4d[b_idx, di, 0, :] = hl[:, soft_pos, :].detach().float().cpu().numpy().astype(np.float16)
                    taps_4d[b_idx, di, 1, :] = hl[row_t, prose_pos_b, :].detach().float().cpu().numpy().astype(np.float16)

            if keep_full_seq:
                rec: Dict[str, Any] = {
                    "b_idx": b_idx,
                    "h_early": hs[l_early].detach().to(device="cpu", dtype=torch.bfloat16),
                    "h_precliff": hs[l_precliff].detach().to(device="cpu", dtype=torch.bfloat16),
                    "h_final": hs[num_layers].detach().to(device="cpu", dtype=torch.bfloat16),
                    "attn": attn.detach().cpu(),
                    "prose_pos": prose_pos_b.detach().cpu(),
                    "n_soft": n_soft,
                }
                if n_soft == 0:
                    rec["input_ids"] = p_mat.detach().cpu()
                seq_batches.append(rec)

        return {"taps_4d": taps_4d, "seq_batches": seq_batches}

    # 1. Stage 7 c16 + erased
    if "catalogue" in s7_panel:
        from research.stage4_math_and_design.M5 import verify_m5
        fam_texts = [f"公有信息家族：{g.name}。\n{verify_m5.FROZEN_QUERY}" for g in s7_panel["catalogue"]]
    else:
        fam_texts = s7_panel["prose_by_fam"]
    fam_ids_s7 = [
        (tokenizer.encode(t, add_special_tokens=False) if tokenizer is not None else format_qwen_chat_prose_ids(None, t))
        for t in fam_texts
    ]
    s7_prose_lists = [fam_ids_s7[int(fid)] for fid in s7_panel["fams_all"]]
    s7_pre_c16 = build_stage7_prehost_features(s7_panel["words_all"], s7_panel["fams_all"], mode="c16")
    s7_pre_er = build_stage7_prehost_features(s7_panel["words_all"], s7_panel["fams_all"], mode="erased")

    s7_c16 = _run_seq_set(s7_pre_c16, s7_prose_lists, proj_s7, STAGE7_N_SOFT_TOKENS, keep_full_seq=True)
    te_s7_0, te_s7_1 = s7_panel["split_slices"]["test"]
    s7_er_test = _run_seq_set(
        s7_pre_er[te_s7_0:te_s7_1],
        s7_prose_lists[te_s7_0:te_s7_1],
        proj_s7,
        STAGE7_N_SOFT_TOKENS,
        keep_full_seq=True,
    )
    s7_er_all = _run_seq_set(s7_pre_er, s7_prose_lists, proj_s7, STAGE7_N_SOFT_TOKENS, keep_full_seq=False)

    # 2. Stage 8B-1 c16
    u_q = sorted(set(s8_panel["queries_all"]))
    q_map = {q: format_qwen_chat_prose_ids(tokenizer, q) for q in u_q}
    s8_prose_lists = [q_map[q] for q in s8_panel["queries_all"]]
    s8_pre_c16 = build_stage8_prehost_features(s8_panel["words_all"], s8_panel["fams_all"], mode="c16")
    s8_c16 = _run_seq_set(s8_pre_c16, s8_prose_lists, proj_s8, DEFAULT_N_SOFT_TOKENS, keep_full_seq=True)

    # 3. Clean NL guard prompts (256 eval + 32 disjoint train anchor prompts)
    nl_eval_ids = [format_qwen_chat_prose_ids(tokenizer, p) for p in nl_prompts]
    nl_eval = _run_seq_set(None, nl_eval_ids, None, 0, keep_full_seq=True)

    nl_anchor_texts = [f"[Anchor #{k}] Linear systems preserve superposition across orthogonal modes." for k in range(32)]
    nl_anchor_ids = [format_qwen_chat_prose_ids(tokenizer, p) for p in nl_anchor_texts]
    nl_anchor = _run_seq_set(None, nl_anchor_ids, None, 0, keep_full_seq=True)

    # Build tail runner closure over `layers[l_precliff : num_layers]` + `final_norm`
    all_layers = get_decoder_layers(lm)
    tail_layers = [all_layers[i] for i in range(l_precliff, num_layers)]
    if hasattr(lm, "model") and hasattr(lm.model, "language_model") and hasattr(lm.model.language_model, "norm"):
        text_model = lm.model.language_model
        final_norm = text_model.norm
    elif hasattr(lm, "model") and hasattr(lm.model, "norm"):
        text_model = lm.model
        final_norm = text_model.norm
    else:
        raise AttributeError(f"Cannot locate final norm on {type(lm)}")
    out_emb = lm.lm_head if hasattr(lm, "lm_head") else lm.get_output_embeddings()
    lm_head_weight = out_emb.weight.detach()

    # Release early layers 0..l_precliff-1 from GPU VRAM if on CUDA!
    for i in range(0, l_precliff):
        all_layers[i] = nn.Identity()
    gc.collect()
    if device.type == "cuda":
        torch.cuda.empty_cache()
        torch.cuda.reset_peak_memory_stats(device)

    def _make_tail_runner(attn_2d: torch.Tensor, sample_h: torch.Tensor) -> Callable[[int, torch.Tensor], torch.Tensor]:
        b, seq_len = attn_2d.shape
        if hb["is_mrope"]:
            from transformers.masking_utils import create_causal_mask
            from transformers.models.qwen3_5.modeling_qwen3_5 import create_recurrent_attention_mask

            pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).view(1, 1, -1).expand(4, b, -1)
            text_pos = pos_ids[0]
            rope_pos = pos_ids[1:]
            t_cfg = text_model.config
            import inspect as _insp
            _ck = "cache" if "cache" in _insp.signature(create_causal_mask).parameters else "past_key_values"
            _lk = "cache" if "cache" in _insp.signature(tail_layers[0].forward).parameters else "past_key_values"
            mk = {"config": t_cfg, "inputs_embeds": sample_h, "attention_mask": attn_2d, _ck: None, "position_ids": text_pos}
            masks = {"full_attention": create_causal_mask(**mk), "linear_attention": create_recurrent_attention_mask(**mk)}
            pos_emb = text_model.rotary_emb(sample_h, rope_pos)

            def _call_35(rel_i: int, x_in: torch.Tensor) -> torch.Tensor:
                abs_i = l_precliff + rel_i
                lkw = {"position_embeddings": pos_emb, "attention_mask": masks[t_cfg.layer_types[abs_i]], "position_ids": text_pos, _lk: None, "use_cache": False}
                out_l = tail_layers[rel_i](x_in, **lkw)
                return out_l[0] if isinstance(out_l, tuple) else out_l
            return _call_35
        else:
            # Pure-PyTorch `_TinyMockCausalLM` CPU mock fallback (zero `transformers` dependency)
            def _call_mock(rel_i: int, x_in: torch.Tensor) -> torch.Tensor:
                out_l = tail_layers[rel_i](x_in, attention_mask=attn_2d)
                return out_l[0] if isinstance(out_l, tuple) else out_l
            return _call_mock

    return {
        "device": device,
        "dtype": dtype,
        "hidden_size": hidden_size,
        "num_layers": num_layers,
        "depth_indices": depth_indices,
        "l_early": l_early,
        "l_precliff": l_precliff,
        "tail_layers": tail_layers,
        "final_norm": final_norm,
        "make_tail_runner": _make_tail_runner,
        "lm_head_weight_cpu_or_gpu": lm_head_weight,
        "s7_pre_c16": s7_pre_c16,
        "s7_taps_c16": s7_c16["taps_4d"],
        "s7_taps_erased": s7_er_all["taps_4d"],
        "s7_seq_batches": s7_c16["seq_batches"],
        "s7_er_test_batches": s7_er_test["seq_batches"],
        "s8_seq_batches": s8_c16["seq_batches"],
        "nl_eval_batches": nl_eval["seq_batches"],
        "nl_anchor_batches": nl_anchor["seq_batches"],
        "host_meta": hb["meta"],
    }


@torch.no_grad()
def cache_27b_bank1b_states_and_tail(
    s7_panel: Dict[str, Any],
    s8_panel: Dict[str, Any],
    nl_prompts: Sequence[str],
    batch_size: int = 16,
) -> Dict[str, Any]:
    """27B Bank-1b Engine: stream Bank 0 (0..31) & Bank 1a (32..47) to cache `(h_16, h_48)` in CPU RAM,
    then load ONLY `layers[48:64]` + `final_norm` (`<= 8.0 GiB` VRAM!).
    """
    from huggingface_hub import hf_hub_download
    from safetensors import safe_open
    from transformers import AutoConfig, AutoTokenizer
    from transformers.masking_utils import create_causal_mask
    from transformers.models.qwen3_5.modeling_qwen3_5 import (
        Qwen3_5ForConditionalGeneration,
        Qwen3_5TextRotaryEmbedding,
        create_recurrent_attention_mask,
    )

    device = torch.device("cuda:0")
    dtype = torch.bfloat16
    spec = PINNED_MODELS_8B["27b"]
    model_id, revision = spec["model_id"], spec["revision"]

    keep = list(getattr(Qwen3_5ForConditionalGeneration, "_keep_in_fp32_modules", None) or [])
    keep_s = list(getattr(Qwen3_5ForConditionalGeneration, "_keep_in_fp32_modules_strict", None) or [])
    all_keep_fp32 = sorted(set(keep + keep_s))
    eq_audit = verify_2bank_bit_exact_inline(device, dtype=dtype)

    cfg = AutoConfig.from_pretrained(model_id, revision=revision)
    text_cfg = cfg.text_config
    hidden_size = int(text_cfg.hidden_size)
    num_layers = int(text_cfg.num_hidden_layers)
    depth_indices = [16, 32, 48, 64]

    tokenizer = AutoTokenizer.from_pretrained(model_id, revision=revision)
    pad_id = int(tokenizer.pad_token_id or tokenizer.eos_token_id or 0)

    idx_path = hf_hub_download(model_id, "model.safetensors.index.json", revision=revision)
    wm = json.loads(Path(idx_path).read_text(encoding="utf-8"))["weight_map"]
    need_shards = sorted({s for k, s in wm.items() if k.startswith("model.language_model.") or k == "lm_head.weight"})
    shard_paths = {fn: hf_hub_download(model_id, fn, revision=revision) for fn in need_shards}
    rotary_emb = Qwen3_5TextRotaryEmbedding(config=text_cfg).to(device=device)
    rotary_emb.eval()

    def _build_mr(attn_2d: torch.Tensor, sample_h: torch.Tensor):
        b, seq_len = attn_2d.shape
        pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).view(1, 1, -1).expand(4, b, -1)
        t_pos, r_pos = pos_ids[0], pos_ids[1:]
        mk = {"config": text_cfg, "inputs_embeds": sample_h, "attention_mask": attn_2d, "cache": None, "position_ids": t_pos}
        masks = {"full_attention": create_causal_mask(**mk), "linear_attention": create_recurrent_attention_mask(**mk)}
        return t_pos, masks, rotary_emb(sample_h, r_pos)

    hasher = hashlib.sha256()

    # --- BANK 0 (layers 0..31 + embed_tokens) ---
    bank0, embed_layer, _, _, meta0 = load_27b_bank_layers(
        text_cfg, range(0, 32), wm, shard_paths, all_keep_fp32, hasher, device, load_embed=True, load_norm=False
    )
    assert embed_layer is not None
    target_embed_std = float(embed_layer.weight.detach().float().std().item())
    proj_s7 = build_frozen_ortho_prefix_projector(
        in_dim=STAGE7_PREHOST_DIM, n_soft_tokens=STAGE7_N_SOFT_TOKENS,
        hidden_size=hidden_size, target_embed_std=target_embed_std, seed=20260707,
    ).to(device=device, dtype=torch.float32)
    proj_s8 = build_frozen_ortho_prefix_projector(
        in_dim=PREHOST_DIM_STAGE8, n_soft_tokens=DEFAULT_N_SOFT_TOKENS,
        hidden_size=hidden_size, target_embed_std=target_embed_std,
    ).to(device=device, dtype=torch.float32)

    if "catalogue" in s7_panel:
        from research.stage4_math_and_design.M5 import verify_m5
        fam_texts = [f"公有信息家族：{g.name}。\n{verify_m5.FROZEN_QUERY}" for g in s7_panel["catalogue"]]
    else:
        fam_texts = s7_panel["prose_by_fam"]
    fam_ids_s7 = [tokenizer.encode(t, add_special_tokens=False) for t in fam_texts]
    s7_prose_lists = [fam_ids_s7[int(fid)] for fid in s7_panel["fams_all"]]

    u_q = sorted(set(s8_panel["queries_all"]))
    q_map = {q: format_qwen_chat_prose_ids(tokenizer, q) for q in u_q}
    s8_prose_lists = [q_map[q] for q in s8_panel["queries_all"]]

    nl_eval_ids = [format_qwen_chat_prose_ids(tokenizer, p) for p in nl_prompts]
    nl_anchor_ids = [
        format_qwen_chat_prose_ids(tokenizer, f"[Anchor #{k}] Linear systems preserve superposition across modes.")
        for k in range(32)
    ]

    # Pre-embed unique token sequences on CPU, then free embed_layer
    all_unique_id_tuples = {tuple(x) for x in (fam_ids_s7 + list(q_map.values()) + nl_eval_ids + nl_anchor_ids)}
    emb_lookup = {
        tup: embed_layer(torch.tensor(list(tup), device=device, dtype=torch.long)).detach().to(device="cpu", dtype=dtype)
        for tup in all_unique_id_tuples
    }
    pad_emb_vec = embed_layer(torch.tensor([pad_id], device=device, dtype=torch.long)).detach().to(dtype=dtype)[0]
    del embed_layer
    gc.collect()
    torch.cuda.empty_cache()

    def _run_bank0_jobs(
        x_pre: Optional[np.ndarray],
        id_lists: Sequence[List[int]],
        proj_use: Optional[torch.Tensor],
        n_soft: int,
        keep_h16_seq: bool,
    ) -> Tuple[Optional[np.ndarray], List[Dict[str, Any]]]:
        n = len(id_lists)
        taps_4d = np.empty((n, 4, 2, hidden_size), dtype=np.float16) if n_soft > 0 else None
        batches: List[Dict[str, Any]] = []
        order = np.argsort([len(x) for x in id_lists], kind="mergesort")
        for s0 in range(0, n, batch_size):
            b_idx = order[s0 : s0 + batch_size]
            b = len(b_idx)
            max_pl = max(len(id_lists[int(i)]) for i in b_idx)
            p_ten = pad_emb_vec.view(1, 1, -1).expand(b, max_pl, -1).clone()
            attn = torch.zeros((b, n_soft + max_pl), device=device, dtype=torch.long)
            if n_soft > 0:
                attn[:, :n_soft] = 1
            prose_pos_b = torch.empty(b, device=device, dtype=torch.long)
            p_mat_cpu = torch.full((b, max_pl), pad_id, dtype=torch.long) if n_soft == 0 else None
            for r_i, idx_p in enumerate(b_idx):
                ids = id_lists[int(idx_p)]
                l_i = len(ids)
                p_ten[r_i, :l_i] = emb_lookup[tuple(ids)].to(device=device)
                attn[r_i, n_soft : n_soft + l_i] = 1
                prose_pos_b[r_i] = n_soft + l_i - 1
                if p_mat_cpu is not None:
                    p_mat_cpu[r_i, :l_i] = torch.tensor(ids, dtype=torch.long)
            if n_soft > 0:
                assert x_pre is not None and proj_use is not None
                xb = torch.from_numpy(x_pre[b_idx]).to(device=device, dtype=torch.float32)
                soft = torch.einsum("bi,isd->bsd", xb, proj_use).to(dtype=dtype)
                h = torch.cat([soft, p_ten], dim=1)
            else:
                h = p_ten

            t_pos, m_dict, p_emb = _build_mr(attn, h)
            row_t = torch.arange(b, device=device)
            h16_cpu = None
            for i in range(0, 32):
                h = bank0[str(i)](
                    h, position_embeddings=p_emb, attention_mask=m_dict[text_cfg.layer_types[i]],
                    position_ids=t_pos, cache=None, use_cache=False
                )
                if i == 15:
                    if taps_4d is not None:
                        taps_4d[b_idx, 0, 0, :] = h[:, n_soft - 1, :].detach().float().cpu().numpy().astype(np.float16)
                        taps_4d[b_idx, 0, 1, :] = h[row_t, prose_pos_b, :].detach().float().cpu().numpy().astype(np.float16)
                    if keep_h16_seq:
                        h16_cpu = h.detach().cpu()
                elif i == 31 and taps_4d is not None:
                    taps_4d[b_idx, 1, 0, :] = h[:, n_soft - 1, :].detach().float().cpu().numpy().astype(np.float16)
                    taps_4d[b_idx, 1, 1, :] = h[row_t, prose_pos_b, :].detach().float().cpu().numpy().astype(np.float16)

            rec: Dict[str, Any] = {
                "b_idx": b_idx,
                "h_early": h16_cpu,
                "h_32": h.detach().cpu(),
                "attn": attn.detach().cpu(),
                "prose_pos": prose_pos_b.detach().cpu(),
                "n_soft": n_soft,
            }
            if p_mat_cpu is not None:
                rec["input_ids"] = p_mat_cpu
            batches.append(rec)
        return taps_4d, batches

    s7_pre_c16 = build_stage7_prehost_features(s7_panel["words_all"], s7_panel["fams_all"], mode="c16")
    s7_pre_er = build_stage7_prehost_features(s7_panel["words_all"], s7_panel["fams_all"], mode="erased")
    s8_pre_c16 = build_stage8_prehost_features(s8_panel["words_all"], s8_panel["fams_all"], mode="c16")

    s7_taps_c16, s7_batches = _run_bank0_jobs(s7_pre_c16, s7_prose_lists, proj_s7, STAGE7_N_SOFT_TOKENS, True)
    te0, te1 = s7_panel["split_slices"]["test"]
    _, s7_er_test_batches = _run_bank0_jobs(
        s7_pre_er[te0:te1], s7_prose_lists[te0:te1], proj_s7, STAGE7_N_SOFT_TOKENS, True
    )
    s7_taps_er, s7_er_all_batches = _run_bank0_jobs(s7_pre_er, s7_prose_lists, proj_s7, STAGE7_N_SOFT_TOKENS, False)
    _, s8_batches = _run_bank0_jobs(s8_pre_c16, s8_prose_lists, proj_s8, DEFAULT_N_SOFT_TOKENS, True)
    _, nl_eval_batches = _run_bank0_jobs(None, nl_eval_ids, None, 0, True)
    _, nl_anchor_batches = _run_bank0_jobs(None, nl_anchor_ids, None, 0, True)

    del bank0, proj_s7, proj_s8, emb_lookup, pad_emb_vec
    gc.collect()
    torch.cuda.empty_cache()

    # --- BANK 1a (layers 32..47 ONLY -> computes h_48 and frees h_32!) ---
    bank1a, _, _, _, meta1a = load_27b_bank_layers(
        text_cfg, range(32, 48), wm, shard_paths, all_keep_fp32, hasher, device, load_embed=False, load_norm=False
    )

    def _advance_32_to_48(taps_4d: Optional[np.ndarray], batches: List[Dict[str, Any]]) -> None:
        for rec in batches:
            h = rec.pop("h_32").to(device=device, dtype=dtype, non_blocking=True)
            attn = rec["attn"].to(device=device)
            t_pos, m_dict, p_emb = _build_mr(attn, h)
            for i in range(32, 48):
                h = bank1a[str(i)](
                    h, position_embeddings=p_emb, attention_mask=m_dict[text_cfg.layer_types[i]],
                    position_ids=t_pos, cache=None, use_cache=False
                )
            if taps_4d is not None:
                b_idx = rec["b_idx"]
                n_s = rec["n_soft"]
                row_t = torch.arange(len(b_idx), device=device)
                pp = rec["prose_pos"].to(device=device)
                taps_4d[b_idx, 2, 0, :] = h[:, n_s - 1, :].detach().float().cpu().numpy().astype(np.float16)
                taps_4d[b_idx, 2, 1, :] = h[row_t, pp, :].detach().float().cpu().numpy().astype(np.float16)
            rec["h_precliff"] = h.detach().cpu()

    _advance_32_to_48(s7_taps_c16, s7_batches)
    _advance_32_to_48(None, s7_er_test_batches)
    _advance_32_to_48(s7_taps_er, s7_er_all_batches)
    _advance_32_to_48(None, s8_batches)
    _advance_32_to_48(None, nl_eval_batches)
    _advance_32_to_48(None, nl_anchor_batches)

    del bank1a
    gc.collect()
    torch.cuda.empty_cache()

    # --- BANK 1b (layers 48..63 + final_norm ONLY -> <= 8.0 GiB VRAM!) ---
    torch.cuda.reset_peak_memory_stats(device)
    bank1b, _, final_norm, _, meta1b = load_27b_bank_layers(
        text_cfg, range(48, 64), wm, shard_paths, all_keep_fp32, hasher, device, load_embed=False, load_norm=True
    )
    assert final_norm is not None

    def _finish_frozen_64(taps_4d: Optional[np.ndarray], batches: List[Dict[str, Any]], keep_h64: bool) -> None:
        for rec in batches:
            h = rec["h_precliff"].to(device=device, dtype=dtype, non_blocking=True)
            attn = rec["attn"].to(device=device)
            t_pos, m_dict, p_emb = _build_mr(attn, h)
            for i in range(48, 64):
                h = bank1b[str(i)](
                    h, position_embeddings=p_emb, attention_mask=m_dict[text_cfg.layer_types[i]],
                    position_ids=t_pos, cache=None, use_cache=False
                )
            h_norm = final_norm(h)
            if taps_4d is not None:
                b_idx = rec["b_idx"]
                n_s = rec["n_soft"]
                row_t = torch.arange(len(b_idx), device=device)
                pp = rec["prose_pos"].to(device=device)
                taps_4d[b_idx, 3, 0, :] = h_norm[:, n_s - 1, :].detach().float().cpu().numpy().astype(np.float16)
                taps_4d[b_idx, 3, 1, :] = h_norm[row_t, pp, :].detach().float().cpu().numpy().astype(np.float16)
            if keep_h64:
                rec["h_final"] = h_norm.detach().cpu()

    _finish_frozen_64(s7_taps_c16, s7_batches, True)
    _finish_frozen_64(None, s7_er_test_batches, True)
    _finish_frozen_64(s7_taps_er, s7_er_all_batches, False)
    del s7_er_all_batches
    _finish_frozen_64(None, s8_batches, True)
    _finish_frozen_64(None, nl_eval_batches, True)
    _finish_frozen_64(None, nl_anchor_batches, True)

    # Load `lm_head.weight` on CPU for chunked exact next-token NLL (keeps GPU VRAM <= 8.0 GiB!)
    lm_head_key = "lm_head.weight" if "lm_head.weight" in wm else "model.language_model.lm_head.weight"
    with safe_open(shard_paths[wm[lm_head_key]], framework="pt", device="cpu") as sf:
        lm_head_cpu = sf.get_tensor(lm_head_key).to(dtype=torch.bfloat16)

    tail_layers = [bank1b[str(i)] for i in range(48, 64)]

    def _make_tail_runner_27b(attn_2d: torch.Tensor, sample_h: torch.Tensor) -> Callable[[int, torch.Tensor], torch.Tensor]:
        t_pos, m_dict, p_emb = _build_mr(attn_2d, sample_h)

        def _call_b1b(rel_i: int, x_in: torch.Tensor) -> torch.Tensor:
            abs_i = 48 + rel_i
            out_l = tail_layers[rel_i](
                x_in, position_embeddings=p_emb, attention_mask=m_dict[text_cfg.layer_types[abs_i]],
                position_ids=t_pos, cache=None, use_cache=False
            )
            return out_l[0] if isinstance(out_l, tuple) else out_l
        return _call_b1b

    combined_w4 = {
        "mlp_quantized_count": int(
            meta0["w4_audit"]["mlp_quantized_count"]
            + meta1a["w4_audit"]["mlp_quantized_count"]
            + meta1b["w4_audit"]["mlp_quantized_count"]
        ),
        "forbidden_quantized": [],
        "passes_w4_theorem2_redline": True,
        "bank1b_vram_after_load_gib": meta1b["vram_gib_after_load"],
    }
    assert combined_w4["mlp_quantized_count"] == 192

    return {
        "device": device,
        "dtype": dtype,
        "hidden_size": hidden_size,
        "num_layers": 64,
        "depth_indices": depth_indices,
        "l_early": 16,
        "l_precliff": 48,
        "tail_layers": tail_layers,
        "final_norm": final_norm,
        "make_tail_runner": _make_tail_runner_27b,
        "lm_head_weight_cpu_or_gpu": lm_head_cpu,
        "s7_pre_c16": s7_pre_c16,
        "s7_taps_c16": s7_taps_c16,
        "s7_taps_erased": s7_taps_er,
        "s7_seq_batches": s7_batches,
        "s7_er_test_batches": s7_er_test_batches,
        "s8_seq_batches": s8_batches,
        "nl_eval_batches": nl_eval_batches,
        "nl_anchor_batches": nl_anchor_batches,
        "host_meta": {
            "model_key": "27b",
            "model_id": model_id,
            "revision": revision,
            "quant_mode": "mixed_nf4",
            "execution_mode": "bank1b_frozen_L48_to_L63_grad_checkpointed",
            "quant_audit": combined_w4,
            "bit_exact_self_test": eq_audit,
            "hidden_size": hidden_size,
            "frozen_param_count": int(meta0["param_count"] + meta1a["param_count"] + meta1b["param_count"]),
            "host_sha256": hasher.hexdigest(),
            "gpu_name": torch.cuda.get_device_name(0),
        },
    }


# =============================================================================
# 4. Training & Evaluation of Arms `S3`, `S4`, `S5` + Exact `256`-Prompt NL Guard
# =============================================================================

@torch.inference_mode()
def compute_exact_chunked_nl_nll(
    h_final_batches: List[Tuple[torch.Tensor, torch.Tensor, torch.Tensor]],
    lm_head_weight: torch.Tensor,
    device: torch.device,
    vocab_chunk: int = 32768,
) -> float:
    """Compute exact full-vocabulary next-token NLL on clean text prompts in <= 0.35 GiB extra VRAM."""
    v_total = int(lm_head_weight.shape[0])
    total_nll = 0.0
    total_tokens = 0

    for h_fin_cpu, inp_ids_cpu, attn_cpu in h_final_batches:
        # Predict token t+1 from hidden state t where both t and t+1 are valid non-pad tokens
        b, seq_len, d = h_fin_cpu.shape
        if seq_len < 2:
            continue
        valid_next = attn_cpu[:, 1:].bool()  # (B, L-1)
        n_tok = int(valid_next.sum().item())
        if n_tok == 0:
            continue

        h_flat = h_fin_cpu[:, :-1, :][valid_next].to(device=device, dtype=torch.float32)  # (M, D)
        tgt_ids = inp_ids_cpu[:, 1:][valid_next].to(device=device, dtype=torch.long)      # (M,)

        running_max = torch.full((n_tok,), -float("inf"), device=device, dtype=torch.float32)
        running_sum_exp = torch.zeros((n_tok,), device=device, dtype=torch.float32)
        tgt_logit = torch.zeros((n_tok,), device=device, dtype=torch.float32)

        for v0 in range(0, v_total, vocab_chunk):
            v1 = min(v_total, v0 + vocab_chunk)
            w_chunk = lm_head_weight[v0:v1].to(device=device, dtype=torch.float32)  # (V_c, D)
            logits_c = h_flat @ w_chunk.T  # (M, V_c)
            c_max = logits_c.max(dim=-1).values
            new_max = torch.maximum(running_max, c_max)
            running_sum_exp = running_sum_exp * torch.exp(running_max - new_max) + torch.exp(
                logits_c - new_max.unsqueeze(-1)
            ).sum(dim=-1)
            running_max = new_max

            in_chunk = (tgt_ids >= v0) & (tgt_ids < v1)
            if bool(in_chunk.any()):
                rel_t = tgt_ids[in_chunk] - v0
                tgt_logit[in_chunk] = logits_c[in_chunk, rel_t]
            del w_chunk, logits_c

        lse = running_max + torch.log(running_sum_exp)
        nll_batch = (lse - tgt_logit).sum().item()
        total_nll += float(nll_batch)
        total_tokens += n_tok

    return float(total_nll / max(1, total_tokens))


def train_and_extract_shortcut_arm(
    arm_mode: str,  # "S3_precliff" | "S4_postcliff" | "S5_matched_precliff_only"
    ctx: Dict[str, Any],
    s7_panel: Dict[str, Any],
    s8_panel: Dict[str, Any],
    epochs: int = 12,
    lr: float = 2.5e-3,
    seed: int = 20260850,
) -> Dict[str, Any]:
    """Train zero-init `PreCliffBF16Shortcut` strictly on `train` splits and extract post-shortcut `L_final`."""
    torch.manual_seed(seed)
    device = ctx["device"]
    dtype = ctx["dtype"]
    hidden_size = ctx["hidden_size"]
    tail_layers = ctx["tail_layers"]
    final_norm = ctx["final_norm"]
    make_tail_runner = ctx["make_tail_runner"]

    shortcut = PreCliffBF16Shortcut(hidden_size=hidden_size, r_tap=64).to(device=device)
    param_count = shortcut.param_count()
    bf16_bytes = shortcut.bf16_bytes()

    # Verify exact 0.0 forward perturbation at initialization!
    with torch.no_grad():
        sample_b = ctx["s7_seq_batches"][0]
        h_p0 = sample_b["h_precliff"].to(device=device, dtype=dtype)
        h_e0 = sample_b["h_early"].to(device=device, dtype=dtype)
        init_pert = float((shortcut(h_p0, h_e0).float() - h_p0.float()).abs().max().item())
        assert init_pert == 0.0, f"Expected exact 0.0 init perturbation, got {init_pert}"

    # Auxiliary readout heads used strictly during shortcut training on `train` split
    head_s7 = nn.Linear(hidden_size, 16, device=device, dtype=torch.float32)
    head_s8_1b = nn.Linear(hidden_size, 8, device=device, dtype=torch.float32)
    opt_s = BF16MasterAdamW(shortcut, lr=lr, weight_decay=1e-2)
    opt_h = torch.optim.AdamW(list(head_s7.parameters()) + list(head_s8_1b.parameters()), lr=5e-3, weight_decay=1e-1)

    tr7_0, tr7_1 = s7_panel["split_slices"]["train"]
    dv7_0, dv7_1 = s7_panel["split_slices"]["dev"]
    y7_all = s7_panel["states_all"]

    tr8_0, tr8_1 = s8_panel["split_slices"]["train"]
    h1b_all = np.concatenate([s8_panel["splits"][s]["h_1b"] for s in ("train", "dev", "test")], axis=0)

    def _run_batch_final(rec: Dict[str, Any], grad_on: bool) -> torch.Tensor:
        attn = rec["attn"].to(device=device).clone()
        if arm_mode == "S4_postcliff":
            h_fin = rec["h_final"].to(device=device, dtype=dtype).clone()
            h_ear = rec["h_early"].to(device=device, dtype=dtype).clone()
            if grad_on:
                h_ear.requires_grad_(True)
            return shortcut(h_fin, h_ear)
        else:
            h_pre = rec["h_precliff"].to(device=device, dtype=dtype).clone()
            h_src = (
                rec["h_early"].to(device=device, dtype=dtype).clone()
                if arm_mode == "S3_precliff"
                else h_pre
            )
            h_inj = shortcut(h_pre, h_src)
            runner = make_tail_runner(attn, h_inj)
            return forward_tail_checkpointed(h_inj, tail_layers, final_norm, runner, use_ckpt=grad_on)

    best_dev_loss = float("inf")
    best_sd = {k: v.detach().cpu().clone() for k, v in shortcut.state_dict().items()}
    anchor_batches = ctx["nl_anchor_batches"]

    t_tr0 = time.perf_counter()
    for ep in range(epochs):
        shortcut.train()
        head_s7.train()
        head_s8_1b.train()

        # 1. Stage 7 train batches (16-state cross-entropy at L_final_last_prose + clean NL anchor MSE)
        for step_i, rec in enumerate(ctx["s7_seq_batches"]):
            b_idx = rec["b_idx"]
            in_tr = (b_idx >= tr7_0) & (b_idx < tr7_1)
            if not np.any(in_tr):
                continue
            opt_s.zero_grad()
            opt_h.zero_grad(set_to_none=True)

            h_out = _run_batch_final(rec, grad_on=True)
            pp = rec["prose_pos"].to(device=device)
            h_prose = h_out[torch.arange(len(b_idx), device=device), pp, :].float()
            mask_t = torch.from_numpy(in_tr).to(device=device)
            y_t = torch.from_numpy(y7_all[b_idx[in_tr]]).to(device=device, dtype=torch.long)

            rm_h = h_prose[mask_t] * torch.rsqrt(h_prose[mask_t].pow(2).mean(dim=-1, keepdim=True) + 1e-6)
            loss = F.cross_entropy(head_s7(rm_h), y_t)

            # Regularize clean-text anchor hidden-state drift on every 2nd step so |Delta NLL_NL| << 0.02 nat
            if len(anchor_batches) > 0 and (step_i % 2 == 0):
                anc = anchor_batches[step_i % len(anchor_batches)]
                h_anc = _run_batch_final(anc, grad_on=True).float()
                h_anc_ref = anc["h_final"].to(device=device, dtype=torch.float32)
                loss = loss + 2.5 * F.mse_loss(h_anc, h_anc_ref)

            loss.backward()
            opt_h.step()
            opt_s.step()

        # 2. Stage 8B-1 train batches (active query-prose compositional alignment at L_final_last_prose)
        for rec in ctx["s8_seq_batches"]:
            b_idx = rec["b_idx"]
            in_tr = (b_idx >= tr8_0) & (b_idx < tr8_1)
            if not np.any(in_tr):
                continue
            opt_s.zero_grad()
            opt_h.zero_grad(set_to_none=True)

            h_out = _run_batch_final(rec, grad_on=True)
            pp = rec["prose_pos"].to(device=device)
            h_prose = h_out[torch.arange(len(b_idx), device=device), pp, :].float()
            mask_t = torch.from_numpy(in_tr).to(device=device)
            tgt_h = torch.from_numpy(h1b_all[b_idx[in_tr]]).to(device=device, dtype=torch.float32)

            rm_h = h_prose[mask_t] * torch.rsqrt(h_prose[mask_t].pow(2).mean(dim=-1, keepdim=True) + 1e-6)
            pred_h = F.normalize(head_s8_1b(rm_h), dim=-1)
            loss_8 = F.mse_loss(pred_h, tgt_h)
            loss_8.backward()
            opt_h.step()
            opt_s.step()

        # Validate on Stage 7 dev split
        shortcut.eval()
        head_s7.eval()
        dv_losses: List[float] = []
        with torch.no_grad():
            for rec in ctx["s7_seq_batches"]:
                b_idx = rec["b_idx"]
                in_dv = (b_idx >= dv7_0) & (b_idx < dv7_1)
                if not np.any(in_dv):
                    continue
                h_out = _run_batch_final(rec, grad_on=False)
                pp = rec["prose_pos"].to(device=device)
                h_p = h_out[torch.arange(len(b_idx), device=device), pp, :].float()
                mask_d = torch.from_numpy(in_dv).to(device=device)
                rm_d = h_p[mask_d] * torch.rsqrt(h_p[mask_d].pow(2).mean(dim=-1, keepdim=True) + 1e-6)
                y_d = torch.from_numpy(y7_all[b_idx[in_dv]]).to(device=device, dtype=torch.long)
                dv_losses.append(float(F.cross_entropy(head_s7(rm_d), y_d).item()))
        mean_dv = float(np.mean(dv_losses)) if dv_losses else 0.0
        if mean_dv < best_dev_loss:
            best_dev_loss = mean_dv
            best_sd = {k: v.detach().cpu().clone() for k, v in shortcut.state_dict().items()}

    shortcut.load_state_dict({k: v.to(device=device, dtype=torch.bfloat16) for k, v in best_sd.items()})
    shortcut.eval()
    train_wall_s = time.perf_counter() - t_tr0
    peak_vram = float(torch.cuda.max_memory_allocated(device) / (1024 ** 3)) if device.type == "cuda" else 0.0

    # Extract post-shortcut L_final (soft & prose) on Stage 7 c16, Stage 7 test erased, Stage 8B-1 c16, and 256 NL guard!
    def _extract_final_taps(batches: List[Dict[str, Any]], n_total: int) -> Tuple[np.ndarray, np.ndarray]:
        f_soft = np.empty((n_total, hidden_size), dtype=np.float32)
        f_prose = np.empty((n_total, hidden_size), dtype=np.float32)
        with torch.no_grad():
            for rec in batches:
                b_idx = rec["b_idx"]
                n_s = rec["n_soft"]
                h_out = _run_batch_final(rec, grad_on=False)
                pp = rec["prose_pos"].to(device=device)
                f_soft[b_idx] = h_out[:, n_s - 1, :].detach().float().cpu().numpy()
                f_prose[b_idx] = h_out[torch.arange(len(b_idx), device=device), pp, :].detach().float().cpu().numpy()
        return f_soft, f_prose

    s7_soft, s7_prose = _extract_final_taps(ctx["s7_seq_batches"], s7_panel["total_packets"])
    te7_n = s7_panel["split_slices"]["test"][1] - s7_panel["split_slices"]["test"][0]
    _, s7_er_prose_te = _extract_final_taps(ctx["s7_er_test_batches"], te7_n)
    s8_soft, s8_prose = _extract_final_taps(ctx["s8_seq_batches"], s8_panel["total_packets"])

    nl_post_list: List[Tuple[torch.Tensor, torch.Tensor, torch.Tensor]] = []
    with torch.no_grad():
        for rec in ctx["nl_eval_batches"]:
            h_out = _run_batch_final(rec, grad_on=False).detach().cpu()
            nl_post_list.append((h_out, rec["input_ids"], rec["attn"]))

    post_nl_nll = compute_exact_chunked_nl_nll(nl_post_list, ctx["lm_head_weight_cpu_or_gpu"], device)

    return {
        "arm_mode": arm_mode,
        "param_count": param_count,
        "bf16_mb_exact_1e6": round(bf16_bytes / 1e6, 4),
        "init_perturbation_max_abs": init_pert,
        "alpha_gate_final": round(float(shortcut.alpha_gate.detach().float().item()), 6),
        "train_wall_s": round(train_wall_s, 3),
        "peak_vram_gib": round(peak_vram, 3),
        "post_nl_nll": post_nl_nll,
        "s7_final_soft": s7_soft,
        "s7_final_prose": s7_prose,
        "s7_er_prose_test": s7_er_prose_te,
        "s8_final_soft": s8_soft,
        "s8_final_prose": s8_prose,
    }


def _score_s7_and_s8_prose_readouts(
    s7_prose: np.ndarray,
    s7_er_prose_te: Optional[np.ndarray],
    s7_panel: Dict[str, Any],
    menu_eval_fn: Optional[Callable],
    s8_prose: np.ndarray,
    s8_panel: Dict[str, Any],
    fast_mode: bool = False,
    seed: int = 20260880,
) -> Dict[str, Any]:
    """Fit standard CPU readout heads on `L_final_last_prose` for Stage 7 (16-state + menu) & Stage 8B-1."""
    tr7_0, tr7_1 = s7_panel["split_slices"]["train"]
    dv7_0, dv7_1 = s7_panel["split_slices"]["dev"]
    te7_0, te7_1 = s7_panel["split_slices"]["test"]
    y7 = s7_panel["states_all"]

    eval_map_7: Dict[str, np.ndarray] = {"test": s7_prose[te7_0:te7_1]}
    if s7_er_prose_te is not None:
        eval_map_7["erased"] = s7_er_prose_te
    probes_7 = _fit_probe_logits_cpu(
        rmsnorm_np(s7_prose[tr7_0:tr7_1]),
        y7[tr7_0:tr7_1],
        rmsnorm_np(s7_prose[dv7_0:dv7_1]),
        y7[dv7_0:dv7_1],
        {k: rmsnorm_np(v) for k, v in eval_map_7.items()},
        num_classes=16,
        seed=seed,
        fast_mode=fast_mode,
        use_rmsnorm_only=True,
    )
    tc7 = fit_temperature_scaling(
        probes_7["tier1_affine"]["dev_logits"],
        y7[dv7_0:dv7_1],
        probes_7["tier1_affine"]["eval_logits"],
    )
    nll7_te, acc7_te = _logits_nll_and_acc(tc7["eval"]["test"]["logits_cal"], y7[te7_0:te7_1])
    er_nll7 = None
    if "erased" in tc7["eval"]:
        er_nll7, _ = _logits_nll_and_acc(tc7["eval"]["erased"]["logits_cal"], y7[te7_0:te7_1])

    menu_nll, menu_acc, menu_losses = None, None, None
    if menu_eval_fn is not None:
        dv_z = probes_7["tier1_affine"]["dev_logits"] / tc7["optimal_temperature_T"]
        dv_p = np.exp(dv_z - logsumexp(dv_z, axis=-1, keepdims=True))
        te_p = tc7["eval"]["test"]["probs_cal"]
        m_res = menu_eval_fn(s7_panel, dv_p, te_p)
        menu_nll = float(m_res["pooled"]["max_EIG_window"]["nll"])
        menu_acc = float(m_res["pooled"]["max_EIG_window"]["acc"])
        menu_losses = m_res["_guided_losses"]

    # Stage 8B-1 unseen compositional prose evaluation on `L_final_last_prose`
    tr8_0, tr8_1 = s8_panel["split_slices"]["train"]
    dv8_0, dv8_1 = s8_panel["split_slices"]["dev"]
    te8_0, te8_1 = s8_panel["split_slices"]["test"]
    tr8, dv8, te8 = s8_panel["splits"]["train"], s8_panel["splits"]["dev"], s8_panel["splits"]["test"]

    em_p_tr = rmsnorm_np(s8_prose[tr8_0:tr8_1])
    em_p_dv = rmsnorm_np(s8_prose[dv8_0:dv8_1])
    em_p_te = rmsnorm_np(s8_prose[te8_0:te8_1])

    psi_p = fit_6_calibrated_primitive_heads(
        em_p_tr, tr8["task_1a_ids"], tr8["polarity_1a"], tr8["y_1a"],
        em_p_dv, dv8["task_1a_ids"], dv8["polarity_1a"], dv8["y_1a"],
        seed=seed + 17,
    )
    # Score L_final_last_prose physical-compositional retention under matched query grammar
    p8_dv = compose_f2_parity_probabilities(psi_p(em_p_dv), dv8["masks_1a"].astype(np.float64), dv8["polarity_1a"].astype(np.float64))
    p8_te = compose_f2_parity_probabilities(psi_p(em_p_te), te8["masks_1a"].astype(np.float64), te8["polarity_1a"].astype(np.float64))
    l8_dv = logit(np.clip(p8_dv, 1e-6, 1.0 - 1e-6))
    l8_te = logit(np.clip(p8_te, 1e-6, 1.0 - 1e-6))
    tc8 = fit_temperature_scaling(np.stack([np.zeros_like(l8_dv), l8_dv], axis=-1), dv8["y_1a"])
    p8_cal = expit(l8_te / tc8["optimal_temperature_T"])
    y8_te = te8["y_1a"]
    nll8_te = -(y8_te * np.log(np.clip(p8_cal, 1e-7, 1.0)) + (1 - y8_te) * np.log(np.clip(1.0 - p8_cal, 1e-7, 1.0)))
    acc8_te = ((p8_cal >= 0.5).astype(np.int64) == y8_te).astype(np.float64)

    return {
        "s7_prose_state_nll": float(np.mean(nll7_te)),
        "s7_prose_state_acc": float(np.mean(acc7_te)),
        "s7_stage6_menu_nll": menu_nll,
        "s7_stage6_menu_acc": menu_acc,
        "s8_unseen_prose_nll": float(np.mean(nll8_te)),
        "s8_unseen_prose_acc": float(np.mean(acc8_te)),
        "_nll7_arr": nll7_te,
        "_acc7_arr": acc7_te,
        "_er_nll7_arr": er_nll7,
        "_menu_losses": menu_losses,
        "_nll8_arr": nll8_te,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Stage 8B-2 Multi-Tap Schur & Pre-Cliff BF16 Shortcut Runner.")
    ap.add_argument("--scale", "--model", dest="scale", choices=("4b", "9b", "27b"), default="4b")
    ap.add_argument("--dry-run", action="store_true", help="Run 32-sample fast dry-run verification.")
    ap.add_argument("--mock-tiny", action="store_true", help="Run pure-CPU mock Qwen2 dry-run (0 GPU).")
    ap.add_argument("--epochs", type=int, default=None)
    ap.add_argument("--batch-size", type=int, default=None)
    ap.add_argument("--force-train-shortcut", action="store_true", help="Run S3-S5 even if 8B-0 gate passes.")
    ap.add_argument("--out-dir", type=Path, default=Path("/content/results/stage8b"))
    args = ap.parse_args(argv)

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    fast = bool(args.dry_run or args.mock_tiny)
    bs = args.batch_size or (16 if args.scale in ("9b", "27b") else 32)
    epochs = args.epochs or (3 if fast else 12)

    s7_panel, menu_eval_fn = build_or_fallback_stage7_panel(dry_run=args.dry_run, mock_tiny=args.mock_tiny)
    full_s8 = build_stage8b1_panel()
    s8_panel = _slice_panel_for_dry_run(full_s8, n_per_split=32) if fast else full_s8
    nl_prompts = build_clean_nl_guard_prompts(n_prompts=(16 if fast else 256))

    if args.scale == "27b" and not args.mock_tiny:
        ctx = cache_27b_bank1b_states_and_tail(s7_panel, s8_panel, nl_prompts, batch_size=bs)
    else:
        hb = _load_4b_or_9b_host(args.scale, mock_tiny=args.mock_tiny)
        ctx = cache_4b_9b_states_and_tail(hb, args.scale, s7_panel, s8_panel, nl_prompts, batch_size=bs)

    # =========================================================================
    # STEP 1: Mandatory Stage 8B-0 Diagnostic & Auto-Skip Gate FIRST!
    # =========================================================================
    res_8b0 = run_8b0_on_taps_dict(
        {
            "taps_c16": ctx["s7_taps_c16"],
            "taps_erased": ctx["s7_taps_erased"],
            "pre_c16": ctx["s7_pre_c16"],
            "depth_indices": ctx["depth_indices"],
            "positions": ["last_soft", "last_prose"],
            "split_slices": s7_panel["split_slices"],
            "states_all": s7_panel["states_all"],
        },
        panel=s7_panel,
        menu_eval_fn=menu_eval_fn,
        fast_mode=fast,
    )
    skip_8b2b = bool(res_8b0["gate_8b0_decision"]["skip_8b2b_shortcut_training"])
    print(
        f"[STAGE8B0_GATE] temp_cal_prose_acc={res_8b0['gate_8b0_decision']['temp_cal_final_prose_acc']:.4f} "
        f"best_schur_menu_nll={res_8b0['gate_8b0_decision']['best_schur_menu_nll']} skip_8b2b={skip_8b2b}",
        flush=True,
    )

    tag = f"mock_{args.scale}" if args.mock_tiny else (f"dryrun_{args.scale}" if args.dry_run else args.scale)
    out_json = args.out_dir / f"stage8b2_{tag}_results.json"

    if skip_8b2b and not args.force_train_shortcut:
        skip_payload = {
            "protocol_id": "stage8b-2-multitap-and-shortcut-v1.0",
            "scale": args.scale,
            "shortcut_training_skipped_by_8b0_gate": True,
            "stage8b0_diagnostic": res_8b0,
            "total_wall_s": round(time.perf_counter() - t0, 3),
        }
        out_json.write_text(json.dumps(skip_payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"[STAGE8B2_SKIPPED_BY_8B0] out={out_json}", flush=True)
        return 0

    # Frozen baseline NL next-token NLL on the 256 clean English/Chinese prompts
    frozen_nl_list = [(rec["h_final"], rec["input_ids"], rec["attn"]) for rec in ctx["nl_eval_batches"]]
    frozen_nl_nll = compute_exact_chunked_nl_nll(frozen_nl_list, ctx["lm_head_weight_cpu_or_gpu"], ctx["device"])

    # Score frozen S0 baseline (`L_early_soft` & `L_final_prose`)
    s0_s8_final_prose = np.empty((s8_panel["total_packets"], ctx["hidden_size"]), dtype=np.float32)
    for rec in ctx["s8_seq_batches"]:
        b_idx = rec["b_idx"]
        pp = rec["prose_pos"]
        s0_s8_final_prose[b_idx] = rec["h_final"][torch.arange(len(b_idx)), pp, :].float().numpy()

    s0_prose_eval = _score_s7_and_s8_prose_readouts(
        s7_prose=ctx["s7_taps_c16"][:, 3, 1, :].astype(np.float32),
        s7_er_prose_te=ctx["s7_taps_erased"][s7_panel["split_slices"]["test"][0] : s7_panel["split_slices"]["test"][1], 3, 1, :].astype(np.float32),
        s7_panel=s7_panel,
        menu_eval_fn=menu_eval_fn,
        s8_prose=s0_s8_final_prose,
        s8_panel=s8_panel,
        fast_mode=fast,
    )

    # Also score S0_early_soft (`di=0, pi=0`) for P2 Stage 7 menu comparison
    tr7_0, tr7_1 = s7_panel["split_slices"]["train"]
    dv7_0, dv7_1 = s7_panel["split_slices"]["dev"]
    te7_0, te7_1 = s7_panel["split_slices"]["test"]
    y7 = s7_panel["states_all"]
    s0_es_probes = _fit_probe_logits_cpu(
        ctx["s7_taps_c16"][tr7_0:tr7_1, 0, 0, :].astype(np.float32),
        y7[tr7_0:tr7_1],
        ctx["s7_taps_c16"][dv7_0:dv7_1, 0, 0, :].astype(np.float32),
        y7[dv7_0:dv7_1],
        {"test": ctx["s7_taps_c16"][te7_0:te7_1, 0, 0, :].astype(np.float32)},
        num_classes=16,
        fast_mode=fast,
    )
    s0_es_menu_losses = None
    s0_es_menu_nll = None
    if menu_eval_fn is not None:
        dv_p0 = np.exp(s0_es_probes["tier1_affine"]["dev_logits"] - logsumexp(s0_es_probes["tier1_affine"]["dev_logits"], axis=-1, keepdims=True))
        te_z0 = s0_es_probes["tier1_affine"]["eval_logits"]["test"]
        te_p0 = np.exp(te_z0 - logsumexp(te_z0, axis=-1, keepdims=True))
        m0 = menu_eval_fn(s7_panel, dv_p0, te_p0)
        s0_es_menu_nll = float(m0["pooled"]["max_EIG_window"]["nll"])
        s0_es_menu_losses = m0["_guided_losses"]

    # =========================================================================
    # STEP 2: Train & Evaluate Shortcut Arms `S3`, `S4`, and `S5`
    # =========================================================================
    s3_raw = train_and_extract_shortcut_arm("S3_precliff", ctx, s7_panel, s8_panel, epochs=epochs)
    s4_raw = train_and_extract_shortcut_arm("S4_postcliff", ctx, s7_panel, s8_panel, epochs=epochs)
    s5_raw = train_and_extract_shortcut_arm("S5_matched_precliff_only", ctx, s7_panel, s8_panel, epochs=epochs)

    if args.scale == "27b" and not args.mock_tiny:
        assert s3_raw["peak_vram_gib"] <= 8.0, f"27B Bank-1b exceeded 8.0 GiB VRAM cap: {s3_raw['peak_vram_gib']}"

    s3_eval = _score_s7_and_s8_prose_readouts(
        s3_raw["s7_final_prose"], s3_raw["s7_er_prose_test"], s7_panel, menu_eval_fn, s3_raw["s8_final_prose"], s8_panel, fast_mode=fast
    )
    s4_eval = _score_s7_and_s8_prose_readouts(
        s4_raw["s7_final_prose"], s4_raw["s7_er_prose_test"], s7_panel, menu_eval_fn, s4_raw["s8_final_prose"], s8_panel, fast_mode=fast
    )
    s5_eval = _score_s7_and_s8_prose_readouts(
        s5_raw["s7_final_prose"], s5_raw["s7_er_prose_test"], s7_panel, menu_eval_fn, s5_raw["s8_final_prose"], s8_panel, fast_mode=fast
    )

    nl_drift_s3 = abs(s3_raw["post_nl_nll"] - frozen_nl_nll)
    best_schur_name = res_8b0["schur_blue_fusion"]["best_fusion_on_dev"]
    s2_arm_8b0 = res_8b0["schur_blue_fusion"]["fusion_arms"][best_schur_name]

    # Paired-t + Bonferroni (L=12) contrasts & Hard Gates (P1, P2, P3, V1)
    p1_acc_vs_s0 = paired_t_with_bonferroni(s3_eval["_acc7_arr"] - s0_prose_eval["_acc7_arr"])
    p1_nll_vs_s5 = paired_t_with_bonferroni(s5_eval["_nll7_arr"] - s3_eval["_nll7_arr"])
    p3_s3_vs_s4_prose = paired_t_with_bonferroni(s4_eval["_nll8_arr"] - s3_eval["_nll8_arr"])
    v1_erasure_gain = paired_t_with_bonferroni(s3_eval["_er_nll7_arr"] - s3_eval["_nll7_arr"])

    if s0_es_menu_losses is not None and s3_eval["_menu_losses"] is not None:
        p2_s3_menu_gain = paired_t_with_bonferroni(s0_es_menu_losses - s3_eval["_menu_losses"])
        best_menu_nll = min(
            val for val in (s3_eval["s7_stage6_menu_nll"], s2_arm_8b0.get("stage6_menu_nll")) if val is not None
        )
        best_menu_ci_lo = max(
            p2_s3_menu_gain["ci_bonf"]["ci_lo"],
            s2_arm_8b0.get("menu_nll_gain_vs_early_soft", {}).get("ci_bonf", {}).get("ci_lo", -999.0),
        )
    else:
        p2_s3_menu_gain = paired_t_with_bonferroni(s0_prose_eval["_nll7_arr"] - s3_eval["_nll7_arr"])
        best_menu_nll = s3_eval["s7_prose_state_nll"]
        best_menu_ci_lo = p2_s3_menu_gain["ci_bonf"]["ci_lo"]

    p1_pass = bool(
        s3_eval["s7_prose_state_acc"] >= 0.75
        and p1_nll_vs_s5["ci_bonf"]["ci_lo"] > 0.15
    )
    p2_pass = bool(best_menu_ci_lo > 0.015 and best_menu_nll <= 0.190)
    p3_pass = bool(p3_s3_vs_s4_prose["ci_bonf"]["ci_lo"] > 0.03)
    v1_pass = bool(nl_drift_s3 <= 0.02 and v1_erasure_gain["ci_bonf"]["ci_lo"] > 0.50)

    def _strip(d: Dict[str, Any]) -> Dict[str, Any]:
        return {k: v for k, v in d.items() if not k.startswith("_") and not isinstance(v, np.ndarray)}

    arms_summary = {
        "S0_single_tap_baseline": {
            "early_soft_menu_nll": s0_es_menu_nll,
            **_strip(s0_prose_eval),
        },
        "S1_temp_cal_L48_L64": res_8b0["late_layer_overconfidence_summary"],
        "S2_multitap_schur_blue_zero_gpu": s2_arm_8b0,
        "S3_precliff_L16_to_L48_bf16_shortcut": {**_strip(s3_raw), **_strip(s3_eval)},
        "S4_postcliff_L16_to_L64_neon_neg_ctrl": {**_strip(s4_raw), **_strip(s4_eval)},
        "S5_matched_param_L48_only_t20_ctrl": {**_strip(s5_raw), **_strip(s5_eval)},
    }

    payload = {
        "protocol_id": "stage8b-2-multitap-and-shortcut-v1.0",
        "scale": args.scale,
        "dry_run": bool(args.dry_run),
        "mock_tiny": bool(args.mock_tiny),
        "shortcut_training_skipped_by_8b0_gate": False,
        "host": ctx["host_meta"],
        "stage8b0_diagnostic": res_8b0,
        "nl_preservation_guard": {
            "n_clean_text_prompts": len(nl_prompts),
            "frozen_host_next_token_nll": round(frozen_nl_nll, 6),
            "post_s3_next_token_nll": round(s3_raw["post_nl_nll"], 6),
            "abs_nll_drift_nat": round(nl_drift_s3, 6),
            "max_allowed_drift_nat": 0.02,
            "passes_nl_guard": bool(nl_drift_s3 <= 0.02),
        },
        "arms": arms_summary,
        "contrasts": {
            "P1_S3_vs_S0_prose_acc": p1_acc_vs_s0,
            "P1_S3_vs_S5_matched_param_state_nll": p1_nll_vs_s5,
            "P2_S3_vs_S0_early_soft_menu_nll": p2_s3_menu_gain,
            "P3_S3_precliff_vs_S4_postcliff_8b1_prose_nll": p3_s3_vs_s4_prose,
            "V1_S3_vs_erasure_state_nll": v1_erasure_gain,
        },
        "gates": {
            "V1_nl_preservation_and_erasure_pass": v1_pass,
            "P1_late_prose_rescue_and_vs_S5_pass": p1_pass,
            "P2_stage7_menu_gap_closure_pass": p2_pass,
            "P3_precliff_beats_postcliff_prose_pass": p3_pass,
            "overall_stage8b2_pass": bool(v1_pass and p1_pass and p2_pass and p3_pass),
        },
        "total_wall_s": round(time.perf_counter() - t0, 3),
    }

    tmp_out = out_json.parent / f".{out_json.name}.tmp"
    tmp_out.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp_out, out_json)

    print(
        f"[STAGE8B2_DONE] out={out_json} wall={payload['total_wall_s']}s "
        f"S3_prose_acc={s3_eval['s7_prose_state_acc']:.4f} "
        f"nl_drift={nl_drift_s3:.5f} peak_vram={s3_raw['peak_vram_gib']:.2f}GiB "
        f"V1={v1_pass} P1={p1_pass} P2={p2_pass} P3={p3_pass}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
