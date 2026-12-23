"""P2-1 Conditional Scale & Depth-vs-Scale Ablation Runner (`scale_ladder_runner.py`).

Directly reuses:
- `research.stage22_l4_engine.l4_accel_primitives`: `ActiveOnlyQProjLoRA`, `FP32FusedSwiGLULoRA`,
  `RSLaRAS20LoRALinear`, `lock_backend_tuple`, `assert_backend_tuple_match`, `compute_rslora_scaling`,
  `validate_qproj_flags`, `build_right_padded_batch`, `create_fused_adamw`,
  `fast_grad_norm_and_fused_adamw`, `frozen_weights_sha256`.
- `research.stage22_l4_engine.wave_b_l4_plan`: `GpuStopSafetyGuard`.
- `research.stage22_host_1a_v2.train_eval_s22a_v2`: `DynamicEMAFieldWeighter`, `WSDController`,
  `cap_and_sum_flow_grads`, `evaluate_a_s2_gate_v2`, `get_w2_for_stage`, `write_json_lf_v2`.
- `research.stage20_rcg_rnd.lora_cache_s20`: `_locate_text_layers`, `build_causal_gate_mask`,
  `get_active_gate_state`, `modality_gate_context`.

Capabilities:
1. Exact analytical & live-`nn.Module` parameter-count assertions (including `E3a` vs `E3b`
   within `0.1%`, actual `0.0735%`).
2. Fail-closed conditional trigger gate (`evaluate_p2_1_trigger`): runs P2-1 ONLY when
   `P0_act` + winning signed codec scores `< 60/64` on `A-S2` (or secondary gate miss with clean
   controls), skipping cleanly with `0.0 CU` when `>= 60/64` and all gates pass.
3. Prefix-latched `GDNGateLoRALinear` (`in_proj_{a,b}`, `alpha=8.0, r=4`, `lr_gdn=5e-5, clip=0.5`,
   `alpha_t`/`beta_t` telemetry) and `PrefixLatchedFP32SwiGLUMLP` (wrapping `FP32FusedSwiGLULoRA`
   + FP32-residual `down_proj` LoRA = exact `3*(H+I)*r` params per MLP layer, bit-exact
   `clean_bypass == 0.0`, non-zero grad at `|dg|=1e-4`).
4. Full `--mock` CPU verification exercising real `32`-layer `4B` and `24`-layer `0.8B` hybrid
   surrogates across Rungs 1-4 (right-padded `B=4`, `tau_flow=0.50`, `WSD-512`, `DynamicEMAFieldWeighter`,
   `frozen_weights_sha256`, `g_bool[0:187] == False`, byte-exact bypass, pure-LF finite JSON receipts).
"""
from __future__ import annotations

import argparse
from collections import OrderedDict
import gc
import json
import math
from pathlib import Path
import time
from typing import Any, Mapping, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage20_rcg_rnd.lora_cache_s20 import (
    S20PrefixLatchedLoRALinear,
    _locate_text_layers,
    build_causal_gate_mask,
    get_active_gate_state,
    modality_gate_context,
)
from research.stage22_host_1a_v2 import (
    S22A_V2_S2_FLOWS,
    S22A_V2_SPEC_ID,
)
from research.stage22_host_1a_v2.train_eval_s22a_v2 import (
    DynamicEMAFieldWeighter,
    S22AV2TrainConfig,
    WSDController,
    _assert_finite,
    cap_and_sum_flow_grads,
    evaluate_a_s2_gate_v2,
    get_w2_for_stage,
    write_json_lf_v2,
)
from research.stage22_l4_engine.l4_accel_primitives import (
    ActiveOnlyQProjLoRA,
    BackendTuple,
    FP32FusedSwiGLULoRA,
    RSLaRAS20LoRALinear,
    assert_backend_tuple_match,
    build_right_padded_batch,
    compute_rslora_scaling,
    create_fused_adamw,
    fast_grad_norm_and_fused_adamw,
    frozen_weights_sha256,
    lock_backend_tuple,
    validate_qproj_flags,
)
from research.stage22_l4_engine.wave_b_l4_plan import GpuStopSafetyGuard

from . import (
    E3_MAX_REL_PARAM_DIFF,
    P0_ACT_TRIGGER_DENOM,
    P0_ACT_TRIGGER_THRESH,
    SCALE_08B_DOMAIN_PREFIX,
    SCALE_08B_SPEC_ID,
)
from .scale_ladder_config import (
    MODEL_SPECS,
    PRIMARY_RUNG_GROUPS,
    QWEN35_08B_SPEC,
    QWEN35_4B_SPEC,
    RUNG2_E3A_GDN_AB_R4_4B,
    RUNG2_E3B_FA_EARLY_R18_4B,
    RUNG3_FA8_ACT_R30_4B,
    RUNG3_P2_ACT_4B,
    SCALE_LADDER_ARMS,
    ModelFamilySpec,
    RungArmConfig,
    ScaleLadderPolicyError,
    assert_all_scale_ladder_param_counts,
    assert_method_allowed_on_device,
    build_scale_ladder_catalog,
    compute_arm_param_breakdown,
    compute_pair_param_mismatch,
    evaluate_stage23_pause_trigger,
    get_arm_config,
    validate_scale_ladder_codec,
)

FORBIDDEN_FROZEN_PATTERNS: tuple[str, ...] = (
    "conv1d",
    "a_log",
    "dt_bias",
    "q_norm",
    "k_norm",
    "embed_tokens",
    "lm_head",
    "visual",
    "vision_tower",
    "vision_model",
    "multi_modal_projector",
)


# ---------------------------------------------------------------------------
# 1. Prefix-Latched GDN Gate LoRA & Full FP32-Fused SwiGLU MLP Wrapper
# ---------------------------------------------------------------------------

class GDNGateLoRALinear(RSLaRAS20LoRALinear):
    """Prefix-latched LoRA for `linear_attn.{in_proj_a, in_proj_b}` (`lora_B=0` init).

    Uses explicit `alpha/r` scaling (default `alpha=8.0, r=4 -> scaling=2.0`), keeps
    `clean_bypass == 0.0` byte-exact, and exposes decay/write gate diagnostics.
    """

    def __init__(
        self,
        base_layer: nn.Linear,
        *,
        rank: int = 4,
        alpha: float = 8.0,
        layer_idx: int = -1,
        proj_name: str = "in_proj_a",
        order_index: int = -1,
        seed: int = 22400,
    ) -> None:
        if proj_name not in ("in_proj_a", "in_proj_b"):
            raise ScaleLadderPolicyError(
                f"GDNGateLoRALinear strictly permits in_proj_a/in_proj_b, got {proj_name!r}"
            )
        super().__init__(
            base_layer,
            rank=rank,
            use_rslora=False,
            alpha=alpha,
            dropout=0.0,
            layer_idx=layer_idx,
            proj_name=proj_name,
            order_index=order_index,
            output_channel_mask=None,
            seed=seed,
        )
        self.adapter_group = "gdn_ab"


@torch.no_grad()
def compute_gdn_gate_stats(
    a_logits: torch.Tensor,
    b_logits: torch.Tensor,
    *,
    a_log: torch.Tensor | None = None,
    dt_bias: torch.Tensor | None = None,
) -> dict[str, float]:
    """Compute bounded `alpha_t` (decay) and `beta_t` (write) diagnostics for GDN `in_proj_{a,b}`."""
    a_f = a_logits.detach().to(dtype=torch.float32)
    b_f = b_logits.detach().to(dtype=torch.float32)
    if dt_bias is not None:
        a_f = a_f + dt_bias.detach().to(dtype=torch.float32)
    scale = torch.exp(a_log.detach().to(dtype=torch.float32)) if a_log is not None else torch.ones_like(a_f[0, 0] if a_f.ndim == 3 else a_f[0])
    # alpha_t = exp(-exp(A_log) * softplus(a_t + dt_bias)) in (0, 1]
    alpha_t = torch.exp(-scale * F.softplus(a_f)).clamp(min=0.0, max=1.0)
    beta_t = torch.sigmoid(b_f)
    stats = {
        "mean_alpha_t": float(alpha_t.mean().item()),
        "min_alpha_t": float(alpha_t.min().item()),
        "mean_beta_t": float(beta_t.mean().item()),
        "max_beta_t": float(beta_t.max().item()),
    }
    _assert_finite(stats, "gdn_gate_stats")
    return stats


class PrefixLatchedFP32SwiGLUMLP(nn.Module):
    """Prefix-latched SwiGLU MLP LoRA (`gate_proj, up_proj, down_proj` = exact `3*(H+I)*r`).

    Directly wraps `FP32FusedSwiGLULoRA` from `stage22_l4_engine.l4_accel_primitives` for
    `(gate_proj, up_proj)` to defeat the BF16 `+-3.91e-3` half-ULP deadzone on `dg * du`,
    plus FP32-residual `lora_A_d, lora_B_d` on `down_proj`, preserving bit-exact
    `clean_bypass == 0.0` and zero drift on prefix tokens (`g_bool=False`).
    """

    def __init__(
        self,
        mlp_block: nn.Module,
        *,
        rank: int,
        layer_idx: int,
        use_rslora: bool = True,
        rslora_numerator: float = 4.0,
        seed: int = 22300,
    ) -> None:
        super().__init__()
        gate_proj = getattr(mlp_block, "gate_proj", None)
        up_proj = getattr(mlp_block, "up_proj", None)
        down_proj = getattr(mlp_block, "down_proj", None)
        if not all(isinstance(m, nn.Linear) for m in (gate_proj, up_proj, down_proj)):
            raise TypeError(
                f"Layer {layer_idx} mlp must expose nn.Linear gate_proj/up_proj/down_proj"
            )
        assert isinstance(gate_proj, nn.Linear)
        assert isinstance(up_proj, nn.Linear)
        assert isinstance(down_proj, nn.Linear)

        self.swiglu_lora = FP32FusedSwiGLULoRA(
            gate_proj,
            up_proj,
            down_proj=None,
            rank=rank,
            use_rslora=use_rslora,
            rslora_numerator=rslora_numerator,
            alpha=(None if use_rslora else float(rslora_numerator)),
            seed=seed,
        )
        self.down_proj = down_proj
        for p in self.down_proj.parameters():
            p.requires_grad_(False)

        self.layer_idx = int(layer_idx)
        self.rank = int(rank)
        self.intermediate_size = int(down_proj.in_features)
        self.hidden_size = int(down_proj.out_features)
        self.scaling = compute_rslora_scaling(
            rank,
            use_rslora=use_rslora,
            rslora_numerator=rslora_numerator,
            alpha=(None if use_rslora else float(rslora_numerator)),
        )
        self.adapter_group = "mlp"

        dev = down_proj.weight.device
        bound = 1.0 / math.sqrt(float(self.intermediate_size))
        gen_d = torch.Generator(device="cpu").manual_seed(int(seed) + 2)
        ad = torch.empty((self.rank, self.intermediate_size), dtype=torch.float32).uniform_(-bound, bound, generator=gen_d)
        bd = torch.zeros((self.hidden_size, self.rank), dtype=torch.float32)
        self.lora_A_d = nn.Parameter(ad.to(device=dev))
        self.lora_B_d = nn.Parameter(bd.to(device=dev))

    @property
    def gate_proj(self) -> nn.Linear:
        return self.swiglu_lora.gate_proj

    @property
    def up_proj(self) -> nn.Linear:
        return self.swiglu_lora.up_proj

    def lora_param_count(self) -> int:
        return int(
            self.swiglu_lora.lora_A_g.numel()
            + self.swiglu_lora.lora_B_g.numel()
            + self.swiglu_lora.lora_A_u.numel()
            + self.swiglu_lora.lora_B_u.numel()
            + self.lora_A_d.numel()
            + self.lora_B_d.numel()
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        g0 = self.swiglu_lora.gate_proj(x)
        u0 = self.swiglu_lora.up_proj(x)
        base_act = F.silu(g0) * u0
        base_y = self.down_proj(base_act)

        state = get_active_gate_state()
        if state is None or state.mode == "frozen" or state.clean_bypass:
            return base_y

        act_delta = self.swiglu_lora.compute_delta(x, g0=g0, u0=u0, out_dtype=base_act.dtype)
        # Keep small BF16 cross-terms alive by projecting delta separately before residual sum
        down_delta = self.down_proj(act_delta)
        act_pert_f32 = base_act.to(dtype=torch.float32) + act_delta.to(dtype=torch.float32)
        lora_d_f32 = F.linear(F.linear(act_pert_f32, self.lora_A_d), self.lora_B_d) * self.scaling
        total_delta = down_delta + lora_d_f32.to(dtype=base_y.dtype)

        if state.mode == "ungated":
            return base_y + total_delta
        g_bool = state.resolve_bool_mask(x)
        if g_bool is None:
            return base_y + total_delta
        return torch.where(g_bool, base_y + total_delta, base_y)


# ---------------------------------------------------------------------------
# 2. Scale-Ladder LoRA Injection & Strict Whitelist / Param-Count Audit
# ---------------------------------------------------------------------------

def _is_lora_param_name(pname: str) -> bool:
    return any(
        pname.endswith(suf)
        for suf in (".lora_A", ".lora_B", ".lora_A_g", ".lora_B_g", ".lora_A_u", ".lora_B_u", ".lora_A_d", ".lora_B_d")
    )


def collect_scale_ladder_param_groups(model: nn.Module) -> dict[str, list[tuple[str, nn.Parameter]]]:
    """Partition trainable LoRA params into decoupled `fa`, `mlp`, and `gdn_ab` groups."""
    groups: dict[str, list[tuple[str, nn.Parameter]]] = {"fa": [], "mlp": [], "gdn_ab": []}
    for mod_name, mod in model.named_modules():
        if isinstance(mod, GDNGateLoRALinear):
            groups["gdn_ab"].append((f"{mod_name}.lora_A", mod.lora_A))
            groups["gdn_ab"].append((f"{mod_name}.lora_B", mod.lora_B))
        elif isinstance(mod, (ActiveOnlyQProjLoRA, RSLaRAS20LoRALinear, S20PrefixLatchedLoRALinear)):
            groups["fa"].append((f"{mod_name}.lora_A", mod.lora_A))
            groups["fa"].append((f"{mod_name}.lora_B", mod.lora_B))
        elif isinstance(mod, PrefixLatchedFP32SwiGLUMLP):
            groups["mlp"].append((f"{mod_name}.swiglu_lora.lora_A_g", mod.swiglu_lora.lora_A_g))
            groups["mlp"].append((f"{mod_name}.swiglu_lora.lora_B_g", mod.swiglu_lora.lora_B_g))
            groups["mlp"].append((f"{mod_name}.swiglu_lora.lora_A_u", mod.swiglu_lora.lora_A_u))
            groups["mlp"].append((f"{mod_name}.swiglu_lora.lora_B_u", mod.swiglu_lora.lora_B_u))
            groups["mlp"].append((f"{mod_name}.lora_A_d", mod.lora_A_d))
            groups["mlp"].append((f"{mod_name}.lora_B_d", mod.lora_B_d))
    return groups


def inject_scale_ladder_lora(
    model: nn.Module,
    arm_cfg: RungArmConfig,
    *,
    init_seed: int = 22100,
    model_spec: ModelFamilySpec | None = None,
    enforce_exact_full_dim_count: bool = True,
) -> dict[str, Any]:
    """Inject exact P2-1 LoRA config into a Qwen3.5-4B / 0.8B (or proportional mock) model."""
    spec = MODEL_SPECS[arm_cfg.model_id] if model_spec is None else model_spec
    assert_method_allowed_on_device(
        arm_cfg.method,
        model_spec=spec,
        target_device=arm_cfg.target_device,
    )
    validate_qproj_flags(compact_q_only=arm_cfg.compact_q_only, isolate_q_gate=arm_cfg.isolate_q_gate)

    for p in model.parameters():
        p.requires_grad_(False)

    prefix, layers = _locate_text_layers(model)
    if len(layers) != spec.num_hidden_layers:
        raise ScaleLadderPolicyError(
            f"Layer count mismatch for {arm_cfg.arm_id}: model has {len(layers)}, expected {spec.num_hidden_layers}"
        )

    fa_map = arm_cfg.fa_rank_map()
    mlp_map = arm_cfg.mlp_rank_map()
    cfg_obj = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
    cfg_head_dim = int(getattr(cfg_obj, "head_dim", spec.head_dim))

    records: list[dict[str, Any]] = []
    mod_idx = 0

    # 1. Full-attention q,k,v,o adapters (active-only q_proj OR unmasked q_gate per layer)
    for layer_idx in sorted(fa_map.keys()):
        rank = fa_map[layer_idx]
        c_only, iso_gate = arm_cfg.q_layer_mode(layer_idx)
        validate_qproj_flags(compact_q_only=c_only, isolate_q_gate=iso_gate)
        layer = layers[layer_idx]
        attn = getattr(layer, "self_attn", None)
        if attn is None:
            raise ScaleLadderPolicyError(f"FA layer {layer_idx} missing self_attn block")
        block_head_dim = int(getattr(attn, "head_dim", cfg_head_dim))
        for proj_name in ("q_proj", "k_proj", "v_proj", "o_proj"):
            child = getattr(attn, proj_name, None)
            if not isinstance(child, nn.Linear):
                raise ScaleLadderPolicyError(f"FA layer {layer_idx}.{proj_name} must be nn.Linear")
            if proj_name == "q_proj":
                o_proj = getattr(attn, "o_proj", None)
                has_gate = isinstance(o_proj, nn.Linear) and child.out_features == 2 * o_proj.in_features
                if not has_gate and spec.attn_output_gate:
                    raise ScaleLadderPolicyError(
                        f"FA layer {layer_idx}.q_proj lacks interleaved gate (out={child.out_features})"
                    )
                wrapped: nn.Module = ActiveOnlyQProjLoRA(
                    child,
                    rank=rank,
                    head_dim=block_head_dim,
                    compact_q_only=c_only,
                    isolate_q_gate=iso_gate,
                    use_rslora=arm_cfg.use_rslora,
                    rslora_numerator=arm_cfg.rslora_numerator,
                    alpha=(None if arm_cfg.use_rslora else float(arm_cfg.rslora_numerator)),
                    layer_idx=layer_idx,
                    proj_name=proj_name,
                    order_index=mod_idx,
                    seed=int(init_seed) + mod_idx,
                )
            else:
                wrapped = RSLaRAS20LoRALinear(
                    child,
                    rank=rank,
                    use_rslora=arm_cfg.use_rslora,
                    rslora_numerator=arm_cfg.rslora_numerator,
                    alpha=(None if arm_cfg.use_rslora else float(arm_cfg.rslora_numerator)),
                    layer_idx=layer_idx,
                    proj_name=proj_name,
                    order_index=mod_idx,
                    output_channel_mask=None,
                    seed=int(init_seed) + mod_idx,
                )
            setattr(attn, proj_name, wrapped)
            records.append({
                "name": f"{prefix}.{layer_idx}.self_attn.{proj_name}",
                "group": "fa",
                "layer_idx": layer_idx,
                "rank": rank,
                "scaling": float(getattr(wrapped, "scaling")),
                "compact_q_only": bool(c_only if proj_name == "q_proj" else False),
                "lora_params": int(getattr(wrapped, "lora_A").numel() + getattr(wrapped, "lora_B").numel()),
            })
            mod_idx += 1

    # 2. Early GDN in_proj_{a,b} gate adapters (never conv1d / A_log / dt_bias!)
    for layer_idx in arm_cfg.gdn_gate_layers:
        layer = layers[layer_idx]
        lin_attn = getattr(layer, "linear_attn", None)
        if lin_attn is None:
            raise ScaleLadderPolicyError(f"GDN layer {layer_idx} missing linear_attn block")
        for proj_name in arm_cfg.gdn_gate_targets:
            child = getattr(lin_attn, proj_name, None)
            if not isinstance(child, nn.Linear):
                raise ScaleLadderPolicyError(f"GDN layer {layer_idx}.{proj_name} must be nn.Linear")
            gdn_wrap = GDNGateLoRALinear(
                child,
                rank=arm_cfg.gdn_gate_rank,
                alpha=arm_cfg.gdn_alpha,
                layer_idx=layer_idx,
                proj_name=proj_name,
                order_index=mod_idx,
                seed=int(init_seed) + 1000 + mod_idx,
            )
            setattr(lin_attn, proj_name, gdn_wrap)
            records.append({
                "name": f"{prefix}.{layer_idx}.linear_attn.{proj_name}",
                "group": "gdn_ab",
                "layer_idx": layer_idx,
                "rank": arm_cfg.gdn_gate_rank,
                "scaling": float(gdn_wrap.scaling),
                "lora_params": int(gdn_wrap.lora_A.numel() + gdn_wrap.lora_B.numel()),
            })
            mod_idx += 1

    # 3. FP32-fused SwiGLU MLP adapters (gate_proj, up_proj, down_proj)
    for layer_idx in sorted(mlp_map.keys()):
        rank = mlp_map[layer_idx]
        layer = layers[layer_idx]
        mlp_blk = getattr(layer, "mlp", None)
        if mlp_blk is None:
            raise ScaleLadderPolicyError(f"Layer {layer_idx} missing mlp block")
        mlp_wrap = PrefixLatchedFP32SwiGLUMLP(
            mlp_blk,
            rank=rank,
            layer_idx=layer_idx,
            use_rslora=arm_cfg.use_rslora,
            rslora_numerator=arm_cfg.rslora_numerator,
            seed=int(init_seed) + 2000 + mod_idx,
        )
        setattr(layer, "mlp", mlp_wrap)
        records.append({
            "name": f"{prefix}.{layer_idx}.mlp",
            "group": "mlp",
            "layer_idx": layer_idx,
            "rank": rank,
            "scaling": float(mlp_wrap.scaling),
            "fp32_fused_swiglu": True,
            "lora_params": mlp_wrap.lora_param_count(),
        })
        mod_idx += 1

    # Fail-closed whitelist & forbidden-parameter check
    trainable_params = 0
    non_lora_trainable: list[str] = []
    forbidden_hits: list[str] = []
    for pname, p in model.named_parameters():
        if not p.requires_grad:
            continue
        trainable_params += int(p.numel())
        low = pname.lower()
        if any(pat in low for pat in FORBIDDEN_FROZEN_PATTERNS):
            forbidden_hits.append(pname)
        if not _is_lora_param_name(pname):
            non_lora_trainable.append(pname)
    if forbidden_hits or non_lora_trainable:
        raise RuntimeError(
            f"Scale-ladder whitelist violation on {arm_cfg.arm_id}: "
            f"forbidden={forbidden_hits}, non_lora={non_lora_trainable}"
        )

    # Check L0..L2 strictly zero-autograd when config does not touch them
    l0_l2_touched = sorted({r["layer_idx"] for r in records if int(r["layer_idx"]) < 3})
    if arm_cfg.arm_id in ("p0_act", "rung1_qgate_unmasked", "e3a_gdn_ab_r4", "e3b_fa_early_r18", "p2_act", "fa8_act_r30"):
        if l0_l2_touched:
            raise RuntimeError(f"Arm {arm_cfg.arm_id} unexpectedly touches L0..L2: {l0_l2_touched}")

    expected_bd = compute_arm_param_breakdown(arm_cfg, spec)
    if enforce_exact_full_dim_count and trainable_params != int(expected_bd["total_nominal_params"]):
        raise AssertionError(
            f"Live trainable param count mismatch on {arm_cfg.arm_id}: "
            f"got {trainable_params}, expected {expected_bd['total_nominal_params']}"
        )

    return {
        "arm_id": arm_cfg.arm_id,
        "rung_id": arm_cfg.rung_id,
        "model_id": spec.model_id,
        "num_wrapped_entries": len(records),
        "live_trainable_params": trainable_params,
        "expected_active_params": expected_bd["total_active_params"],
        "expected_nominal_params": expected_bd["total_nominal_params"],
        "l0_l2_touched_layers": l0_l2_touched,
        "l0_l2_zero_autograd": len(l0_l2_touched) == 0,
        "forbidden_hits": forbidden_hits,
        "non_lora_trainable": non_lora_trainable,
        "exact_full_dim_verified": bool(enforce_exact_full_dim_count),
        "wrapped_entries": records,
    }


def create_scale_ladder_optimizer(
    model: nn.Module,
    arm_cfg: RungArmConfig,
    *,
    device_type: str = "cpu",
) -> tuple[torch.optim.AdamW, dict[str, list[nn.Parameter]], bool]:
    """Create decoupled AdamW (`FA` / `MLP` at `lr_peak`, `GDN_ab` at `lr_gdn=5e-5`)."""
    named_groups = collect_scale_ladder_param_groups(model)
    group_params: dict[str, list[nn.Parameter]] = {
        k: [p for _, p in v] for k, v in named_groups.items() if v
    }
    param_groups_spec: list[dict[str, Any]] = []
    if group_params.get("fa"):
        param_groups_spec.append({"params": group_params["fa"], "lr": float(arm_cfg.lr_peak), "name": "fa"})
    if group_params.get("mlp"):
        param_groups_spec.append({"params": group_params["mlp"], "lr": float(arm_cfg.lr_peak), "name": "mlp"})
    if group_params.get("gdn_ab"):
        param_groups_spec.append({"params": group_params["gdn_ab"], "lr": float(arm_cfg.gdn_lr), "name": "gdn_ab"})
    if not param_groups_spec:
        raise RuntimeError(f"No trainable parameters found for arm {arm_cfg.arm_id!r}")

    all_params = [p for plist in group_params.values() for p in plist]
    # Reuse stage22_l4_engine fused AdamW detection helper, then construct multi-group AdamW
    _probe_opt, fused_ok = create_fused_adamw(
        all_params[:1],
        lr=arm_cfg.lr_peak,
        betas=arm_cfg.betas,
        eps=arm_cfg.eps,
        weight_decay=arm_cfg.weight_decay,
        try_fused=(device_type == "cuda"),
    )
    del _probe_opt
    kw: dict[str, Any] = {
        "betas": arm_cfg.betas,
        "eps": arm_cfg.eps,
        "weight_decay": arm_cfg.weight_decay,
    }
    if fused_ok:
        kw["fused"] = True
    opt = torch.optim.AdamW(param_groups_spec, **kw)
    return opt, group_params, fused_ok


def clip_gdn_group_and_step(
    group_params: Mapping[str, Sequence[nn.Parameter]],
    optimizer: torch.optim.AdamW,
    arm_cfg: RungArmConfig,
) -> dict[str, Any]:
    """Clip `GDN_ab` group at `gdn_clip=0.5`, then run `_foreach_norm` global clip + fused step."""
    all_params = [p for plist in group_params.values() for p in plist]
    per_task_caps: list[tuple[Sequence[torch.Tensor], float]] = []
    if group_params.get("gdn_ab"):
        gdn_grads = [p.grad for p in group_params["gdn_ab"] if p.grad is not None]
        if gdn_grads:
            per_task_caps.append((gdn_grads, float(arm_cfg.gdn_clip)))
    return fast_grad_norm_and_fused_adamw(
        all_params,
        optimizer,
        max_grad_norm=float(arm_cfg.max_grad_norm),
        apply_step=True,
        zero_grad=True,
        raise_on_nonfinite=True,
        per_task_caps=(per_task_caps if per_task_caps else None),
    )


# ---------------------------------------------------------------------------
# 3. Fail-Closed Conditional Trigger Gate & Per-Rung Falsification Rules
# ---------------------------------------------------------------------------

def _extract_int_field(receipt: Mapping[str, Any], key: str, *, required: bool = False) -> int | None:
    if key not in receipt or receipt[key] is None:
        if required:
            raise ValueError(f"Missing required field {key!r} in P0_act receipt")
        return None
    val = receipt[key]
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"Field {key!r} must be numeric, got {type(val).__name__}")
    if isinstance(val, float) and not math.isfinite(val):
        raise ValueError(f"Field {key!r} is non-finite: {val}")
    if int(val) != val:
        raise ValueError(f"Field {key!r} must be an integer, got {val}")
    return int(val)


def evaluate_p2_1_trigger(
    p0_receipt: Mapping[str, Any],
    *,
    trigger_thresh: int = P0_ACT_TRIGGER_THRESH,
    expected_denom: int = P0_ACT_TRIGGER_DENOM,
) -> dict[str, Any]:
    """Automatic conditional P2-1 trigger: runs ONLY if `P0_act` + codec `< 60/64` on `A-S2`."""
    _assert_finite(dict(p0_receipt), "p0_receipt")

    codec_name = p0_receipt.get("codec_name") or p0_receipt.get("primary_codec")
    if codec_name is not None:
        validate_scale_ladder_codec(str(codec_name))

    # Support both flat summary dicts and nested `a_s2_v2_receipt.json` payloads
    b2_block = None
    if isinstance(p0_receipt.get("dev_gate64_eval"), Mapping):
        b2_block = p0_receipt["dev_gate64_eval"].get("B2")
    elif isinstance(p0_receipt.get("a_s2_val64_eval"), Mapping):
        b2_block = p0_receipt["a_s2_val64_eval"].get("B2")

    if "b2_comp_strict_roots" in p0_receipt:
        b2_strict = _extract_int_field(p0_receipt, "b2_comp_strict_roots", required=True)
        b2_n = _extract_int_field(p0_receipt, "b2_n")
        if b2_n is None:
            b2_n = int(expected_denom)
    elif isinstance(b2_block, Mapping) and "comp_strict_roots" in b2_block:
        b2_strict = _extract_int_field(b2_block, "comp_strict_roots", required=True)
        b2_n = _extract_int_field(b2_block, "n_roots", required=True)
    else:
        raise ValueError(
            "P0_act receipt missing 'b2_comp_strict_roots' (or nested B2.comp_strict_roots)"
        )

    assert b2_strict is not None and b2_n is not None
    if b2_n != int(expected_denom):
        raise ValueError(
            f"Fail-closed denominator check failed: b2_n={b2_n} != expected_denom={expected_denom}"
        )
    if not (0 <= b2_strict <= b2_n):
        raise ValueError(f"Invalid b2_comp_strict_roots={b2_strict} for denom={b2_n}")

    power_68 = _extract_int_field(p0_receipt, "power_68_count")
    null_68 = _extract_int_field(p0_receipt, "null_68_count")
    cf64 = _extract_int_field(p0_receipt, "cf64_strict")
    nd64 = _extract_int_field(p0_receipt, "nondeg64_strict")
    t12 = _extract_int_field(p0_receipt, "t12_strict")

    if (power_68 is not None and power_68 != 0) or (null_68 is not None and null_68 != 0):
        return {
            "run_ladder": False,
            "status": "HOLD_CONTROLS_FAILED",
            "b2_comp_strict_roots": b2_strict,
            "b2_n": b2_n,
            "trigger_thresh": int(trigger_thresh),
            "power_68_count": power_68,
            "null_68_count": null_68,
            "reason": "Negative controls non-zero; fix harness/leakage before escalating capacity.",
        }

    # Check primary < 60/64 condition AND secondary A-S2 gate completeness when supplied
    a_s2_gate: dict[str, Any] | None = None
    if cf64 is not None and nd64 is not None and t12 is not None:
        a_s2_gate = evaluate_a_s2_gate_v2(
            b2_comp_strict=b2_strict,
            cf64_strict=cf64,
            nondeg64_strict=nd64,
            t12_strict=t12,
            power_68_count=(0 if power_68 is None else power_68),
            null_68_count=(0 if null_68 is None else null_68),
            b2_n=b2_n,
            t12_n=16,
        )

    if b2_strict >= int(trigger_thresh):
        if a_s2_gate is not None and not a_s2_gate["passed"]:
            return {
                "run_ladder": True,
                "status": "TRIGGER_RUN_P2_1_SECONDARY_GATE_MISS",
                "b2_comp_strict_roots": b2_strict,
                "b2_n": b2_n,
                "trigger_thresh": int(trigger_thresh),
                "a_s2_gate": a_s2_gate,
                "reason": "b2_comp >= 60/64 but secondary A-S2 gate (CF64/ND64/T12) missed threshold.",
            }
        return {
            "run_ladder": False,
            "status": "SKIP_TRIGGER_SATISFIED",
            "b2_comp_strict_roots": b2_strict,
            "b2_n": b2_n,
            "trigger_thresh": int(trigger_thresh),
            "a_s2_gate": a_s2_gate,
            "reason": f"P0_act cleared {b2_strict}/{b2_n} (>= {trigger_thresh}/{b2_n}); P2-1 stays at 0.0 CU.",
        }

    return {
        "run_ladder": True,
        "status": "TRIGGER_RUN_P2_1",
        "b2_comp_strict_roots": b2_strict,
        "b2_n": b2_n,
        "trigger_thresh": int(trigger_thresh),
        "a_s2_gate": a_s2_gate,
        "reason": f"P0_act stalled at {b2_strict}/{b2_n} (< {trigger_thresh}/{b2_n}); trigger P2-1 escalation.",
    }


def evaluate_rung1_promotion(*, err_a_delta_32: int, nd64_delta_pp: float) -> dict[str, Any]:
    """Promote Rung 1 (`isolate_q_gate=False`) iff `ERR_A <= -2/32` or `ND64 >= +4.0 pp`."""
    promote = bool(int(err_a_delta_32) <= -2 or float(nd64_delta_pp) >= 4.0)
    return {
        "rung": "rung1",
        "promote": promote,
        "decision": "PROMOTE_QGATE_UNMASKED" if promote else "KEEP_P0_ACT",
        "err_a_delta_32": int(err_a_delta_32),
        "nd64_delta_pp": float(nd64_delta_pp),
    }


def evaluate_rung2_gdn_causality(
    *, e3a_nd64_pp_seeds: Sequence[float], e3b_nd64_pp_seeds: Sequence[float]
) -> dict[str, Any]:
    """Declare GDN decay causal iff mean `(E3a - E3b) >= +4.0 pp` across >= 2 seeds."""
    if len(e3a_nd64_pp_seeds) != len(e3b_nd64_pp_seeds) or len(e3a_nd64_pp_seeds) < 2:
        raise ValueError("Rung 2 causality check requires >= 2 paired seeds for E3a and E3b")
    diffs = [float(a) - float(b) for a, b in zip(e3a_nd64_pp_seeds, e3b_nd64_pp_seeds)]
    mean_diff = sum(diffs) / float(len(diffs))
    gdn_causal = mean_diff >= 4.0
    return {
        "rung": "rung2",
        "gdn_decay_causal": gdn_causal,
        "decision": "GDN_DECAY_CAUSAL" if gdn_causal else "FA_RANK_WINS_OR_TIE",
        "mean_e3a_minus_e3b_pp": mean_diff,
        "paired_diffs_pp": diffs,
    }


def evaluate_rung3_promotion(*, p2_nd64_strict: int, fa30_nd64_strict: int, n_roots: int = 64) -> dict[str, Any]:
    """Promote `P2_act` iff `ND64 >= 58/64` AND `>= +4.0 pp` over active-matched `8FA_act r=30`."""
    p2_pp = 100.0 * float(p2_nd64_strict) / float(n_roots)
    fa30_pp = 100.0 * float(fa30_nd64_strict) / float(n_roots)
    diff_pp = p2_pp - fa30_pp
    min_abs_ok = (p2_nd64_strict >= 58) if n_roots == 64 else (p2_pp >= 100.0 * 58.0 / 64.0)
    promote = bool(min_abs_ok and diff_pp >= 4.0)
    return {
        "rung": "rung3",
        "promote": promote,
        "decision": "PROMOTE_P2_ACT" if promote else "REJECT_P2_ACT",
        "p2_nd64_strict": int(p2_nd64_strict),
        "fa30_nd64_strict": int(fa30_nd64_strict),
        "delta_pp": diff_pp,
    }


def evaluate_rung4_scale_verdict(
    *, qwen08b_b1a_strict_16: int, qwen4b_shallow_strict_16: int, denom: int = 16
) -> dict[str, Any]:
    """If `0.8B B1a >= 14/16` while shallow `4B < 14/16`, depth/MLP beats 5x parameter scale."""
    b08_ok = (qwen08b_b1a_strict_16 >= 14) if denom == 16 else (qwen08b_b1a_strict_16 / denom >= 14.0 / 16.0)
    f4b_low = (qwen4b_shallow_strict_16 < 14) if denom == 16 else (qwen4b_shallow_strict_16 / denom < 14.0 / 16.0)
    depth_beats_scale = bool(b08_ok and f4b_low)
    return {
        "rung": "rung4",
        "depth_mlp_beats_5x_scale": depth_beats_scale,
        "decision": (
            "DEPTH_MLP_DOMINATES_5X_SCALE" if depth_beats_scale else "SCALE_OR_INDUCTIVE_BIAS_REQUIRED"
        ),
        "qwen08b_b1a_strict": int(qwen08b_b1a_strict_16),
        "qwen4b_shallow_strict": int(qwen4b_shallow_strict_16),
        "denom": int(denom),
    }


# ---------------------------------------------------------------------------
# 4. Hybrid Qwen3.5 Surrogate Model (Real 32L/24L Topology for CPU --mock)
# ---------------------------------------------------------------------------

class _MockRMSNorm(nn.Module):
    def __init__(self, dim: int, eps: float = 1e-6) -> None:
        super().__init__()
        self.weight = nn.Parameter(torch.ones(dim))
        self.eps = float(eps)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        xf = x.float()
        rms = torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + self.eps)
        return (xf * rms * self.weight.float()).to(dtype=x.dtype)


class _MockSwiGLUMLP(nn.Module):
    def __init__(self, hidden_size: int, intermediate_size: int) -> None:
        super().__init__()
        self.gate_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.up_proj = nn.Linear(hidden_size, intermediate_size, bias=False)
        self.down_proj = nn.Linear(intermediate_size, hidden_size, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.down_proj(F.silu(self.gate_proj(x)) * self.up_proj(x))


class _MockFullAttnBlock(nn.Module):
    """Interleaved `[head, 2, head_dim]` gated Qwen3.5-style full-attention block."""

    def __init__(self, hidden_size: int, n_q: int, n_kv: int, head_dim: int) -> None:
        super().__init__()
        self.num_heads = int(n_q)
        self.num_kv_heads = int(n_kv)
        self.head_dim = int(head_dim)
        q_active = self.num_heads * self.head_dim
        kv_out = self.num_kv_heads * self.head_dim
        self.q_proj = nn.Linear(hidden_size, 2 * q_active, bias=False)
        self.k_proj = nn.Linear(hidden_size, kv_out, bias=False)
        self.v_proj = nn.Linear(hidden_size, kv_out, bias=False)
        self.o_proj = nn.Linear(q_active, hidden_size, bias=False)
        self.q_norm = _MockRMSNorm(self.head_dim)
        self.k_norm = _MockRMSNorm(self.head_dim)

    def forward(self, x: torch.Tensor, attention_mask: torch.Tensor | None = None) -> torch.Tensor:
        bsz, seq_len, _ = x.shape
        qg = self.q_proj(x).view(bsz, seq_len, self.num_heads, 2, self.head_dim)
        q = self.q_norm(qg[..., 0, :])
        gate = torch.sigmoid(qg[..., 1, :])
        k = self.k_norm(self.k_proj(x).view(bsz, seq_len, self.num_kv_heads, self.head_dim))
        v = self.v_proj(x).view(bsz, seq_len, self.num_kv_heads, self.head_dim)
        # Repeat KV heads for GQA
        rep = self.num_heads // self.num_kv_heads
        if rep > 1:
            k = k.repeat_interleave(rep, dim=2)
            v = v.repeat_interleave(rep, dim=2)
        q_t = q.transpose(1, 2)  # [B, H, L, D]
        k_t = k.transpose(1, 2)
        v_t = v.transpose(1, 2)
        scores = torch.matmul(q_t.float(), k_t.float().transpose(-2, -1)) / math.sqrt(float(self.head_dim))
        causal = torch.triu(torch.ones((seq_len, seq_len), dtype=torch.bool, device=x.device), diagonal=1)
        scores = scores.masked_fill(causal.unsqueeze(0).unsqueeze(0), -1e9)
        if attention_mask is not None:
            pad_mask = (attention_mask == 0).unsqueeze(1).unsqueeze(2)
            scores = scores.masked_fill(pad_mask, -1e9)
        probs = torch.softmax(scores, dim=-1).to(dtype=v_t.dtype)
        ctx = torch.matmul(probs, v_t).transpose(1, 2)  # [B, L, H, D]
        gated = (ctx * gate).reshape(bsz, seq_len, self.num_heads * self.head_dim)
        return self.o_proj(gated)


class _MockGDNBlock(nn.Module):
    """Lightweight causal GatedDeltaNet surrogate exposing `in_proj_{a,b,qkv}`, `conv1d`, `A_log`, `dt_bias`."""

    def __init__(self, hidden_size: int, gdn_gate_dim: int) -> None:
        super().__init__()
        self.gdn_gate_dim = int(gdn_gate_dim)
        self.in_proj_a = nn.Linear(hidden_size, gdn_gate_dim, bias=False)
        self.in_proj_b = nn.Linear(hidden_size, gdn_gate_dim, bias=False)
        self.in_proj_qkv = nn.Linear(hidden_size, hidden_size, bias=False)
        self.out_proj = nn.Linear(hidden_size, hidden_size, bias=False)
        self.conv1d = nn.Conv1d(hidden_size, hidden_size, kernel_size=4, padding=3, groups=hidden_size, bias=False)
        self.A_log = nn.Parameter(torch.zeros(gdn_gate_dim))
        self.dt_bias = nn.Parameter(torch.zeros(gdn_gate_dim))
        self.last_gate_stats: dict[str, float] | None = None

    def forward(self, x: torch.Tensor, attention_mask: torch.Tensor | None = None) -> torch.Tensor:
        seq_len = x.shape[1]
        a_log = self.in_proj_a(x)
        b_log = self.in_proj_b(x)
        alpha = torch.exp(-torch.exp(self.A_log.float()) * F.softplus(a_log.float() + self.dt_bias.float()))
        beta = torch.sigmoid(b_log.float())
        if not self.training:
            self.last_gate_stats = compute_gdn_gate_stats(a_log, b_log, a_log=self.A_log, dt_bias=self.dt_bias)
        else:
            self.last_gate_stats = compute_gdn_gate_stats(a_log.detach(), b_log.detach(), a_log=self.A_log, dt_bias=self.dt_bias)
        qkv = self.in_proj_qkv(x)
        conv = self.conv1d(qkv.transpose(1, 2))[..., :seq_len].transpose(1, 2)
        gate_scalar = (alpha.mean(dim=-1, keepdim=True) * beta.mean(dim=-1, keepdim=True)).to(dtype=conv.dtype)
        y = self.out_proj(F.silu(conv) * gate_scalar)
        if attention_mask is not None:
            y = y * attention_mask.unsqueeze(-1).to(dtype=y.dtype)
        return y


class _MockDecoderLayer(nn.Module):
    def __init__(self, *, is_full_attn: bool, hidden_size: int, intermediate_size: int, n_q: int, n_kv: int, head_dim: int, gdn_gate_dim: int) -> None:
        super().__init__()
        self.input_layernorm = _MockRMSNorm(hidden_size)
        self.post_attention_layernorm = _MockRMSNorm(hidden_size)
        self.is_full_attn = bool(is_full_attn)
        if is_full_attn:
            self.self_attn: _MockFullAttnBlock | None = _MockFullAttnBlock(hidden_size, n_q, n_kv, head_dim)
            self.linear_attn: _MockGDNBlock | None = None
        else:
            self.self_attn = None
            self.linear_attn = _MockGDNBlock(hidden_size, gdn_gate_dim)
        self.mlp = _MockSwiGLUMLP(hidden_size, intermediate_size)

    def forward(self, x: torch.Tensor, attention_mask: torch.Tensor | None = None) -> torch.Tensor:
        h = self.input_layernorm(x)
        if self.self_attn is not None:
            x = x + self.self_attn(h, attention_mask=attention_mask)
        else:
            assert self.linear_attn is not None
            x = x + self.linear_attn(h, attention_mask=attention_mask)
        x = x + self.mlp(self.post_attention_layernorm(x))
        return x


class HybridQwen35MockModel(nn.Module):
    """Real `32L (24/8)` or `24L (18/6)` PyTorch hybrid surrogate for fast CPU / meta verification."""

    def __init__(
        self,
        spec: ModelFamilySpec,
        *,
        hidden_size: int | None = None,
        intermediate_size: int | None = None,
        n_q: int | None = None,
        n_kv: int | None = None,
        head_dim: int | None = None,
        gdn_gate_dim: int | None = None,
        vocab_size: int = 128,
        seed: int = 22801,
        dtype: torch.dtype = torch.float32,
        device: str = "cpu",
    ) -> None:
        super().__init__()
        torch.manual_seed(int(seed))
        h = int(spec.hidden_size if hidden_size is None else hidden_size)
        inter = int(spec.intermediate_size if intermediate_size is None else intermediate_size)
        nq = int(spec.num_attention_heads if n_q is None else n_q)
        nkv = int(spec.num_key_value_heads if n_kv is None else n_kv)
        hd = int(spec.head_dim if head_dim is None else head_dim)
        gd = int(spec.gdn_gate_out_dim if gdn_gate_dim is None else gdn_gate_dim)
        fa_set = set(spec.full_attn_layers)

        self.config = type(
            "MockTextCfg",
            (),
            {"head_dim": hd, "num_attention_heads": nq, "num_key_value_heads": nkv, "mamba_ssm_dtype": spec.mamba_ssm_dtype},
        )()
        self.spec = spec
        self.vocab_size = int(vocab_size)
        self.hidden_size = h
        with torch.device(device):
            self.embed_tokens = nn.Embedding(self.vocab_size, h, dtype=dtype)
            self.layers = nn.ModuleList([
                _MockDecoderLayer(
                    is_full_attn=(i in fa_set),
                    hidden_size=h,
                    intermediate_size=inter,
                    n_q=nq,
                    n_kv=nkv,
                    head_dim=hd,
                    gdn_gate_dim=gd,
                )
                for i in range(spec.num_hidden_layers)
            ])
            self.norm = _MockRMSNorm(h)
            self.lm_head = nn.Linear(h, self.vocab_size, bias=False, dtype=dtype)
        if device != "meta":
            self.to(device=device, dtype=dtype)
            for p in self.parameters():
                with torch.no_grad():
                    p.mul_(0.5) if p.ndim >= 2 else None
        else:
            for p in self.parameters():
                p.data = p.data.to(device="meta", dtype=dtype)
        for p in self.parameters():
            p.requires_grad_(False)

    def forward(
        self,
        input_ids: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
    ) -> torch.Tensor:
        x = self.embed_tokens(input_ids)
        for layer in self.layers:
            x = layer(x, attention_mask=attention_mask)
        return self.lm_head(self.norm(x))


def build_meta_full_dim_model(spec: ModelFamilySpec) -> HybridQwen35MockModel:
    """Instantiate exact full-dimension `4B`/`0.8B` topology on `meta` device (0 bytes RAM)."""
    return HybridQwen35MockModel(spec, vocab_size=32, device="meta", dtype=torch.bfloat16)


def verify_live_meta_param_counts(arm_ids: Sequence[str] | None = None) -> dict[str, Any]:
    """Verify exact live `nn.Module` `.numel()` sums on full-dim `meta` models for every arm."""
    targets = list(SCALE_LADDER_ARMS.keys()) if arm_ids is None else list(arm_ids)
    results: dict[str, Any] = {}
    for aid in targets:
        cfg = get_arm_config(aid)
        spec = MODEL_SPECS[cfg.model_id]
        m = build_meta_full_dim_model(spec)
        aud = inject_scale_ladder_lora(m, cfg, init_seed=22100, model_spec=spec, enforce_exact_full_dim_count=True)
        results[aid] = {
            "live_trainable_params": aud["live_trainable_params"],
            "expected_active_params": aud["expected_active_params"],
            "expected_nominal_params": aud["expected_nominal_params"],
            "l0_l2_zero_autograd": aud["l0_l2_zero_autograd"],
            "exact_match": True,
        }
        del m
    e3_rel = compute_pair_param_mismatch(RUNG2_E3A_GDN_AB_R4_4B, RUNG2_E3B_FA_EARLY_R18_4B, use_active=True)
    assert e3_rel["rel_diff"] <= E3_MAX_REL_PARAM_DIFF
    return {"passed": True, "arms": results, "e3a_vs_e3b_match": e3_rel}


# ---------------------------------------------------------------------------
# 5. Mock CPU Arm Execution (Bypass, Prefix Mask, Decoupled Opt, Tau-Flow)
# ---------------------------------------------------------------------------

def _make_mock_scaled_model(spec: ModelFamilySpec, *, seed: int) -> HybridQwen35MockModel:
    # Preserve EXACT layer count & 3:1 GDN:FA layout while keeping CPU --mock sub-second
    if spec.model_id == "qwen35_4b":
        return HybridQwen35MockModel(
            spec, hidden_size=32, intermediate_size=64, n_q=4, n_kv=2, head_dim=8, gdn_gate_dim=8,
            vocab_size=96, seed=seed, dtype=torch.float32, device="cpu",
        )
    return HybridQwen35MockModel(
        spec, hidden_size=24, intermediate_size=48, n_q=4, n_kv=2, head_dim=6, gdn_gate_dim=8,
        vocab_size=96, seed=seed, dtype=torch.float32, device="cpu",
    )


def run_mock_arm_verification(
    arm_cfg: RungArmConfig,
    *,
    init_seed: int = 22100,
    steps: int = 2,
    micro_batch_size: int = 4,
    backend_tuple: BackendTuple | None = None,
) -> dict[str, Any]:
    """Run one P2-1 arm end-to-end on a real `32L`/`24L` hybrid CPU surrogate."""
    t0 = time.monotonic()
    bt = lock_backend_tuple("cpu") if backend_tuple is None else backend_tuple
    spec = MODEL_SPECS[arm_cfg.model_id]
    model = _make_mock_scaled_model(spec, seed=init_seed)
    model.train()

    # Right-padded B=4 sequence batch with simulated prefix [0:187] (compressed proportionally to [0:6])
    prefix_len = 6
    seqs = [
        [(i * 7 + j * 3) % 90 + 1 for j in range(12 + (i % 3))]
        for i in range(micro_batch_size)
    ]
    sig_masks = [[False] * prefix_len + [True] * (len(s) - prefix_len) for s in seqs]
    batch = build_right_padded_batch(
        seqs,
        pad_token_id=0,
        padding_side="right",
        is_hybrid_gdn=True,
        signal_token_masks=sig_masks,
        device="cpu",
    )
    assert batch.input_ids is not None and batch.signal_token_mask is not None

    # Capture frozen baseline logits BEFORE injection for byte-exact bypass check
    with torch.no_grad():
        base_logits = model(batch.input_ids, attention_mask=batch.attention_mask).clone()

    # Inject LoRA (proportional mock disables full-dim integer check; live meta test checks exact integer!)
    inj_aud = inject_scale_ladder_lora(
        model, arm_cfg, init_seed=init_seed, model_spec=spec, enforce_exact_full_dim_count=False
    )
    frozen_before = frozen_weights_sha256(model)

    # Check clean bypass == 0.0 byte-exact right after injection
    bypass_state, _ = build_causal_gate_mask(
        "frozen", batch_size=micro_batch_size, seq_len=batch.input_ids.shape[1],
        signal_token_mask=batch.signal_token_mask, device=torch.device("cpu"),
    )
    with torch.no_grad(), modality_gate_context(bypass_state):
        bp_logits_0 = model(batch.input_ids, attention_mask=batch.attention_mask)
    bypass_diff_init = float((bp_logits_0 - base_logits).abs().max().item())
    if bypass_diff_init != 0.0:
        raise RuntimeError(f"Initial clean bypass failed on {arm_cfg.arm_id}: max_abs={bypass_diff_init}")

    opt, group_params, fused_ok = create_scale_ladder_optimizer(model, arm_cfg, device_type="cpu")
    all_params = [p for plist in group_params.values() for p in plist]
    # Map Ruling H6 `compact_q_only` semantics onto S22AV2TrainConfig (`p0_act_active_q_only=True` => `isolate_q_gate=True`)
    v2_cfg = S22AV2TrainConfig(
        stage_name="a_s2",
        tau_flow=arm_cfg.tau_flow,
        max_grad_norm=arm_cfg.max_grad_norm,
        lr_peak=arm_cfg.lr_peak,
        lr_end=arm_cfg.lr_end,
        warmup_steps=1,
        wsd_s_end=max(1, steps),
        wsd_decay_frac=0.20,
        wsd_total_steps=max(2, steps),
        betas=arm_cfg.betas,
        eps=arm_cfg.eps,
        weight_decay=arm_cfg.weight_decay,
        p0_act_active_q_only=bool(arm_cfg.compact_q_only),
        isolate_q_gate=bool(arm_cfg.compact_q_only or arm_cfg.isolate_q_gate),
        micro_batch_size=micro_batch_size,
    )
    wsd = WSDController(v2_cfg, total_steps=max(2, steps), s_end=max(1, steps))
    weighter = DynamicEMAFieldWeighter()
    _w2_s2 = get_w2_for_stage("a_s2")
    assert _w2_s2 == (0.5, 0.5)

    g_state, _ = build_causal_gate_mask(
        "prefix_latched", batch_size=micro_batch_size, seq_len=batch.input_ids.shape[1],
        signal_token_mask=batch.signal_token_mask, device=torch.device("cpu"),
    )
    # Run `steps` Pure-TF optimization steps with per-task tau_flow=0.50 cap
    step_logs: list[dict[str, Any]] = []
    for step_idx in range(1, max(1, steps) + 1):
        lr_val = wsd.lr_at(step_idx, weighter)
        for pg in opt.param_groups:
            if pg.get("name") == "gdn_ab":
                pg["lr"] = min(float(arm_cfg.gdn_lr), lr_val)
            else:
                pg["lr"] = lr_val

        flow_grads: dict[str, list[torch.Tensor | None]] = {}
        flow_losses: dict[str, float] = {}
        for f_idx, flow_name in enumerate(S22A_V2_S2_FLOWS):
            targets = torch.full((micro_batch_size,), (f_idx * 17 + step_idx) % 90 + 1, dtype=torch.long)
            with modality_gate_context(g_state):
                logits_full = model(batch.input_ids, attention_mask=batch.attention_mask)
            last_logits = logits_full[torch.arange(micro_batch_size), batch.last_valid_indices, :]
            loss = F.cross_entropy(last_logits.float(), targets)
            grads = torch.autograd.grad(loss, all_params, retain_graph=False, allow_unused=True)
            flow_grads[flow_name] = list(grads)
            flow_losses[flow_name] = float(loss.detach().item())

        accum, cap_stats = cap_and_sum_flow_grads(
            flow_grads, num_params=len(all_params),
            tau_flow=arm_cfg.tau_flow, global_max_norm=arm_cfg.max_grad_norm,
        )
        for p, g in zip(all_params, accum):
            p.grad = g
        step_stats = clip_gdn_group_and_step(group_params, opt, arm_cfg)
        weighter.update({"a": flow_losses["B2-comp"], "b": flow_losses["B2-comp"], "pipes": 0.01, "L": 0.02}, step_1based=step_idx)
        step_logs.append({
            "step": step_idx,
            "lr": lr_val,
            "mean_flow_loss": sum(flow_losses.values()) / float(len(flow_losses)),
            "grad_norm_preclip": float(cap_stats["grad_norm_preclip"]),
            "grad_norm_postclip": float(cap_stats["grad_norm_postclip"]),
            "step_applied": bool(step_stats["step_applied"]),
            "nonfinite_grad": bool(step_stats["nonfinite_grad"]),
        })

    # Verify byte-exact clean bypass AND prefix non-mutation AFTER non-zero weight updates
    with torch.no_grad(), modality_gate_context(bypass_state):
        bp_logits_after = model(batch.input_ids, attention_mask=batch.attention_mask)
    bypass_diff_after = float((bp_logits_after - base_logits).abs().max().item())
    if bypass_diff_after != 0.0:
        raise RuntimeError(f"Post-step clean bypass failed on {arm_cfg.arm_id}: max_abs={bypass_diff_after}")

    with torch.no_grad(), modality_gate_context(g_state):
        latched_logits_after = model(batch.input_ids, attention_mask=batch.attention_mask)
    prefix_diff_after = float((latched_logits_after[:, :prefix_len, :] - base_logits[:, :prefix_len, :]).abs().max().item())
    if prefix_diff_after != 0.0:
        raise RuntimeError(
            f"Prefix tokens [0:{prefix_len}] mutated under prefix_latched on {arm_cfg.arm_id}: {prefix_diff_after}"
        )

    # Collect GDN gate diagnostics on touched layers (if any)
    gdn_stats: dict[str, dict[str, float]] = {}
    for layer_idx in arm_cfg.gdn_gate_layers:
        lin_blk = getattr(model.layers[layer_idx], "linear_attn", None)
        if lin_blk is not None and getattr(lin_blk, "last_gate_stats", None) is not None:
            gdn_stats[str(layer_idx)] = dict(lin_blk.last_gate_stats)

    frozen_after = frozen_weights_sha256(model)
    if frozen_before != frozen_after:
        raise RuntimeError(f"Frozen base weights mutated during mock run on {arm_cfg.arm_id}!")

    bd = compute_arm_param_breakdown(arm_cfg, spec)
    return {
        "arm_id": arm_cfg.arm_id,
        "rung_id": arm_cfg.rung_id,
        "model_id": arm_cfg.model_id,
        "family_baseline_alias": arm_cfg.family_baseline_alias,
        "status": "PASS",
        "backend_tuple": bt.to_dict(),
        "wall_seconds": round(time.monotonic() - t0, 4),
        "fused_adamw": fused_ok,
        "injection_audit": {
            k: v for k, v in inj_aud.items() if k != "wrapped_entries"
        },
        "expected_full_dim_params": bd,
        "clean_bypass_max_abs_init": bypass_diff_init,
        "clean_bypass_max_abs_after": bypass_diff_after,
        "prefix_non_mutation_max_abs": prefix_diff_after,
        "frozen_weights_sha256": frozen_after,
        "frozen_weights_unchanged": True,
        "gdn_gate_stats": gdn_stats,
        "steps": step_logs,
    }


def run_scale_ladder(
    *,
    out_dir: Path,
    p0_receipt: Mapping[str, Any],
    rungs: Sequence[str] = ("rung1", "rung2", "rung3", "rung4"),
    codec_name: str = "arrow_colon_209",
    device: str = "cpu",
    mock: bool = True,
    max_cu_budget: float = 3.8,
) -> dict[str, Any]:
    """Orchestrate conditional P2-1 ladder (Rungs 1-4) with strict fail-closed guards."""
    if mock and str(device).lower().startswith("cuda"):
        raise RuntimeError("--mock is strictly CPU-only and forbidden with CUDA")
    if not mock:
        raise NotImplementedError(
            "Real GPU training dispatches through stage22_host_1a_v2 + live Qwen3.5 weights "
            "on an authorized L4 host; run with --mock for CPU verification."
        )

    valid_codec = validate_scale_ladder_codec(codec_name)
    bt = lock_backend_tuple("cpu")
    param_audit = assert_all_scale_ladder_param_counts()
    trigger = evaluate_p2_1_trigger(p0_receipt)

    guard_path = Path(out_dir) / "gpu_stop_safety_receipt.json"
    with GpuStopSafetyGuard(receipt_path=guard_path, max_cu_budget=float(max_cu_budget)):
        arm_receipts: dict[str, Any] = OrderedDict()
        if trigger["run_ladder"]:
            for rid in rungs:
                if rid not in PRIMARY_RUNG_GROUPS:
                    raise KeyError(f"Unknown rung_id={rid!r}")
                for aid in PRIMARY_RUNG_GROUPS[rid]:
                    cfg = get_arm_config(aid)
                    rec = run_mock_arm_verification(cfg, init_seed=22100, steps=2, micro_batch_size=4, backend_tuple=bt)
                    # Assert every arm ran on the identical locked backend_tuple
                    assert_backend_tuple_match(bt, lock_backend_tuple("cpu"))
                    arm_receipts[aid] = rec
            overall_status = "PASS_MOCK_LADDER_EXECUTED"
        else:
            overall_status = str(trigger["status"])

    receipt: dict[str, Any] = {
        "spec_id": SCALE_08B_SPEC_ID,
        "domain_prefix": SCALE_08B_DOMAIN_PREFIX,
        "reused_stack_v2_spec_id": S22A_V2_SPEC_ID,
        "status": overall_status,
        "is_mock": bool(mock),
        "primary_codec": valid_codec,
        "backend_tuple": bt.to_dict(),
        "requested_rungs": list(rungs),
        "trigger": trigger,
        "param_audit": {
            "passed": param_audit["passed"],
            "arms_verified": param_audit["arms_verified"],
            "e3a_vs_e3b_match": param_audit["e3a_vs_e3b_match"],
            "b1a_vs_fa108_exact_tie": param_audit["b1a_vs_fa108_exact_tie"],
            "p2_act_vs_fa8_r30": param_audit["p2_act_vs_fa8_r30"],
        },
        "arm_receipts": dict(arm_receipts),
        "b1c_dora_l4_allowed": False,
        "est_max_conditional_cu": float(max_cu_budget),
        "actual_cu_spent": 0.0,
    }
    write_json_lf_v2(Path(out_dir) / "scale_ladder_receipt.json", receipt)
    gc.collect()
    return receipt


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Stage 22 P2-1 Scale & Depth-vs-Scale Ablation Harness")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_desc = sub.add_parser("describe", help="Print or write JSON catalog of P2-1 rungs and exact param counts")
    p_desc.add_argument("--out", type=Path, default=None)

    p_trig = sub.add_parser("check-trigger", help="Evaluate conditional P2-1 trigger on a P0_act A-S2 receipt")
    p_trig.add_argument("--p0-receipt", type=Path, required=True)
    p_trig.add_argument("--out", type=Path, default=None)

    p_run = sub.add_parser("run", help="Execute P2-1 scale ladder (--mock CPU verification)")
    p_run.add_argument("--out-dir", type=Path, required=True)
    p_run.add_argument("--p0-receipt", type=Path, default=None)
    p_run.add_argument("--p0-b2-comp-strict", type=int, default=54)
    p_run.add_argument("--codec", type=str, default="arrow_colon_209")
    p_run.add_argument("--rungs", type=str, default="rung1,rung2,rung3,rung4")
    p_run.add_argument("--device", type=str, default="cpu")
    p_run.add_argument("--mock", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd == "describe":
        cat = build_scale_ladder_catalog()
        if args.out is not None:
            write_json_lf_v2(args.out, cat)
        else:
            print(json.dumps(cat, indent=2, sort_keys=True, allow_nan=False))
        return 0

    if args.cmd == "check-trigger":
        with args.p0_receipt.open("r", encoding="utf-8") as fh:
            p0_data = json.load(fh)
        res = evaluate_p2_1_trigger(p0_data)
        if args.out is not None:
            write_json_lf_v2(args.out, res)
        else:
            print(json.dumps(res, indent=2, sort_keys=True, allow_nan=False))
        return 0

    if args.cmd == "run":
        if args.p0_receipt is not None:
            with args.p0_receipt.open("r", encoding="utf-8") as fh:
                p0_data = json.load(fh)
        else:
            p0_data = {
                "codec_name": args.codec,
                "b2_comp_strict_roots": int(args.p0_b2_comp_strict),
                "b2_n": P0_ACT_TRIGGER_DENOM,
                "cf64_strict": min(58, int(args.p0_b2_comp_strict)),
                "nondeg64_strict": min(58, int(args.p0_b2_comp_strict)),
                "t12_strict": 14 if int(args.p0_b2_comp_strict) >= 60 else 12,
                "power_68_count": 0,
                "null_68_count": 0,
            }
        rungs = tuple(r.strip() for r in str(args.rungs).split(",") if r.strip())
        receipt = run_scale_ladder(
            out_dir=args.out_dir,
            p0_receipt=p0_data,
            rungs=rungs,
            codec_name=args.codec,
            device=args.device,
            mock=args.mock,
        )
        print(json.dumps({"status": receipt["status"], "arms": list(receipt["arm_receipts"].keys())}, sort_keys=True))
        return 0

    raise ValueError(f"Unknown command {args.cmd!r}")


__all__ = [
    "GDNGateLoRALinear",
    "HybridQwen35MockModel",
    "PrefixLatchedFP32SwiGLUMLP",
    "build_meta_full_dim_model",
    "clip_gdn_group_and_step",
    "collect_scale_ladder_param_groups",
    "compute_gdn_gate_stats",
    "create_scale_ladder_optimizer",
    "evaluate_p2_1_trigger",
    "evaluate_rung1_promotion",
    "evaluate_rung2_gdn_causality",
    "evaluate_rung3_promotion",
    "evaluate_rung4_scale_verdict",
    "evaluate_stage23_pause_trigger",
    "inject_scale_ladder_lora",
    "main",
    "run_mock_arm_verification",
    "run_scale_ladder",
    "verify_live_meta_param_counts",
]

if __name__ == "__main__":
    raise SystemExit(main())
