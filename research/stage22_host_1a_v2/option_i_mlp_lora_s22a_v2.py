"""Opt-in Dot #77 `P3.3` Prefix-Latched 8-Layer MLP LoRA (`r=8`) Module for Stage-22 Option (i).

Additive, non-destructive extension alongside frozen Stage 22A V2 (`train_eval_s22a_v2.py`) and
`option_i_jump_jc_anchored_v2.py` on isolated candidate branch `research/stage22-option-i-p2-candidate`:
  - Default OFF (`MLP_LORA_P33_DEFAULT_ENABLED = False`).
  - NEVER touches or relaxes legacy `audit_s22a_v2_lora_whitelist`, `reset_s22a_v2_lora_weights`,
    `SHA256SUMS` frozen files, single-token `A-S1`, or `HOLD_*` locks.
  - Strictly implements Dot #77 Section 2 paired design:
      * Arm 0 (`qkvo_only`): existing 8 full-attention layers `{3,7,11,15,19,23,27,31}` QKVO
        `P0_act` `r=16` (`32` wrappers, `2,621,440` params, MLP 100% frozen).
      * Arm 1 (`qkvo_plus_8l_mlp_r8`): IDENTICAL 32 QKVO wrappers (loaded bit-exact from Arm 0
        shared init snapshot!) + 24 opt-in `S20PrefixLatchedLoRALinear` wrappers on
        `layer.mlp.{gate_proj, up_proj, down_proj}` at the SAME 8 full-attention layers
        (`r=8`, FP32 adapters, dropout `0.0`, rsLoRA scaling `4 / sqrt(8) = sqrt(2)`, equivalent
        `alpha = 8 * sqrt(2)`, `A ~ Uniform(-1/sqrt(in), +1/sqrt(in))` via independent RNG
        namespace `init_seed + 100_000 + mlp_idx`, `B = 0`; `+2,260,992` params -> `4,882,432`
        total across `56` wrappers / `112` trainable tensors on Qwen3.5-4B).
      * Preserves exact clean-session bypass (`S20PrefixLatchedLoRALinear` directly returns
        `base_out` when `state is None or state.mode == "frozen" or state.clean_bypass` — NEVER
        `base_out + 0`!).
"""
from __future__ import annotations

import math
from typing import Any, Mapping, Sequence

import torch
import torch.nn as nn

from research.stage20_rcg_rnd.lora_cache_s20 import (
    S20PrefixLatchedLoRALinear,
    _locate_text_layers,
)
from research.stage22_host_1a_v2 import (
    S22A_V2_ADAM_BETAS,
    S22A_V2_ADAM_EPS,
    S22A_V2_FULL_ATTN_LAYERS,
    S22A_V2_LORA_RANK,
    S22A_V2_P0_ACT_PARAM_COUNT_4B,
    S22A_V2_RSLORA_ALPHA_BASE,
)
from research.stage22_host_1a_v2.train_eval_s22a_v2 import (
    P0ActLoRALinear,
    S22AV2TrainConfig,
    collect_s22a_v2_lora_params,
    inject_s22a_v2_lora,
    rslora_scaling_v2,
    snapshot_s22a_v2_lora_weights,
)

MLP_LORA_P33_SPEC_ID: str = "EMFF-STAGE22-DOT77-8L-MLP-LORA-R8-V1"
MLP_LORA_P33_DEFAULT_ENABLED: bool = False

MLP_LORA_P33_RANK: int = 8
MLP_LORA_P33_ALPHA_BASE: float = S22A_V2_RSLORA_ALPHA_BASE  # 4.0 -> 4/sqrt(8) = sqrt(2)
MLP_LORA_P33_SCALING: float = rslora_scaling_v2(MLP_LORA_P33_RANK, alpha_base=MLP_LORA_P33_ALPHA_BASE)
MLP_LORA_P33_EQUIV_ALPHA: float = float(MLP_LORA_P33_RANK) * MLP_LORA_P33_SCALING  # 8 * sqrt(2)
MLP_LORA_P33_TARGETS_ORDERED: tuple[str, ...] = ("gate_proj", "up_proj", "down_proj")
MLP_LORA_P33_QKVO_TARGETS: tuple[str, ...] = ("q_proj", "k_proj", "v_proj", "o_proj")
MLP_LORA_P33_FULL_ATTN_LAYERS: tuple[int, ...] = tuple(sorted(S22A_V2_FULL_ATTN_LAYERS))
MLP_LORA_P33_SEED_OFFSET: int = 100_000

# Exact Qwen/Qwen3.5-4B dimensions verified against config.json
QWEN35_4B_NUM_LAYERS: int = 32
QWEN35_4B_HIDDEN_SIZE: int = 2560
QWEN35_4B_INTERMEDIATE_SIZE: int = 9216
MLP_LORA_P33_EXPECTED_ADDED_PARAMS_4B: int = (
    8 * 3 * MLP_LORA_P33_RANK * (QWEN35_4B_HIDDEN_SIZE + QWEN35_4B_INTERMEDIATE_SIZE)
)  # 2,260,992
MLP_LORA_P33_EXPECTED_TOTAL_PARAMS_4B: int = (
    S22A_V2_P0_ACT_PARAM_COUNT_4B + MLP_LORA_P33_EXPECTED_ADDED_PARAMS_4B
)  # 4,882,432
MLP_LORA_P33_EXPECTED_WRAPPERS_4B: int = 56  # 32 QKVO + 24 MLP
MLP_LORA_P33_EXPECTED_TENSORS_4B: int = 112  # 56 x (A, B)

assert MLP_LORA_P33_EXPECTED_ADDED_PARAMS_4B == 2_260_992
assert MLP_LORA_P33_EXPECTED_TOTAL_PARAMS_4B == 4_882_432
assert abs(MLP_LORA_P33_SCALING - math.sqrt(2.0)) < 1e-12
assert abs((MLP_LORA_P33_EQUIV_ALPHA / float(MLP_LORA_P33_RANK)) - MLP_LORA_P33_SCALING) < 1e-12

_ARM1_FORBIDDEN_SUBTREE_TOKENS: tuple[str, ...] = (
    "linear_attn",
    "gdn",
    "deltanet",
    "embed",
    "lm_head",
    "norm",
    "vision",
    "visual",
    "rotary",
)
_LORA_WRAPPER_TYPES = (S20PrefixLatchedLoRALinear, P0ActLoRALinear)


def _is_mlp_lora_module(name: str, mod: nn.Module) -> bool:
    return isinstance(mod, S20PrefixLatchedLoRALinear) and str(getattr(mod, "proj_name", "")) in MLP_LORA_P33_TARGETS_ORDERED


def _is_qkvo_lora_module(name: str, mod: nn.Module) -> bool:
    return isinstance(mod, _LORA_WRAPPER_TYPES) and str(getattr(mod, "proj_name", "")) in MLP_LORA_P33_QKVO_TARGETS


def _is_mlp_proj_name(proj: str) -> bool:
    return (proj in MLP_LORA_P33_TARGETS_ORDERED) or (proj.startswith("mlp_") and proj[4:].isdigit())


def collect_p33_split_lora_params(model: nn.Module) -> dict[str, list[tuple[str, nn.Parameter]]]:
    """Return ordered trainable LoRA parameter lists cleanly split into `qkvo`, `mlp`, and `all`."""
    all_params = collect_s22a_v2_lora_params(model)
    qkvo: list[tuple[str, nn.Parameter]] = []
    mlp: list[tuple[str, nn.Parameter]] = []
    for pname, p in all_params:
        parts = pname.split(".")
        proj = parts[-2] if len(parts) >= 2 else ""
        if proj in MLP_LORA_P33_QKVO_TARGETS:
            qkvo.append((pname, p))
        elif _is_mlp_proj_name(proj) or (len(parts) >= 3 and parts[-3] == "mlp" and proj.isdigit()):
            mlp.append((pname, p))
        else:
            raise RuntimeError(f"Unexpected LoRA parameter outside QKVO/MLP targets: {pname}")
    return {"qkvo": qkvo, "mlp": mlp, "all": all_params}


def audit_p33_arm1_whitelist(
    model: nn.Module,
    *,
    allowed_layer_indices: Sequence[int],
    qkvo_rank: int = S22A_V2_LORA_RANK,
    mlp_rank: int = MLP_LORA_P33_RANK,
    expected_qkvo_scaling: float = 1.0,
    expected_mlp_scaling: float = MLP_LORA_P33_SCALING,
    is_qwen35_4b: bool = False,
) -> dict[str, Any]:
    """Strict opt-in Arm 1 allowlist audit (NEVER relaxes legacy `audit_s22a_v2_lora_whitelist`)."""
    allowed_set = set(int(i) for i in allowed_layer_indices)
    qkvo_mods: list[tuple[str, nn.Module]] = []
    mlp_mods: list[tuple[str, nn.Module]] = []
    violations: list[str] = []

    for name, mod in model.named_modules():
        if not isinstance(mod, _LORA_WRAPPER_TYPES):
            continue
        low = name.lower()
        if any(tok in low for tok in _ARM1_FORBIDDEN_SUBTREE_TOKENS):
            violations.append(f"forbidden_subtree:{name}")
        l_idx = int(getattr(mod, "layer_idx", -1))
        if l_idx not in allowed_set:
            violations.append(f"disallowed_layer:{name}:L{l_idx}")
        proj = str(getattr(mod, "proj_name", ""))
        la = getattr(mod, "lora_A")
        lb = getattr(mod, "lora_B")
        if la.dtype != torch.float32 or lb.dtype != torch.float32:
            violations.append(f"non_fp32:{name}")
        if not (la.requires_grad and lb.requires_grad):
            violations.append(f"frozen_lora:{name}")
        for bp in mod.base_layer.parameters():
            if bp.requires_grad:
                violations.append(f"unfrozen_base:{name}")

        if proj in MLP_LORA_P33_QKVO_TARGETS:
            if int(getattr(mod, "rank", -1)) != int(qkvo_rank):
                violations.append(f"bad_qkvo_rank:{name}")
            if abs(float(getattr(mod, "scaling", 0.0)) - float(expected_qkvo_scaling)) > 1e-12:
                violations.append(f"bad_qkvo_scaling:{name}")
            if proj == "q_proj" and is_qwen35_4b and not isinstance(mod, P0ActLoRALinear):
                violations.append(f"q_proj_not_p0_act:{name}")
            qkvo_mods.append((name, mod))
        elif _is_mlp_proj_name(proj) and (not is_qwen35_4b or proj in MLP_LORA_P33_TARGETS_ORDERED):
            if isinstance(mod, P0ActLoRALinear):
                violations.append(f"mlp_used_p0_act:{name}")
            if getattr(mod, "q_gate_isolated", False) or getattr(mod, "output_channel_mask", None) is not None:
                violations.append(f"mlp_has_q_gate_mask:{name}")
            if ".mlp." not in name:
                violations.append(f"mlp_not_under_mlp_subtree:{name}")
            if int(getattr(mod, "rank", -1)) != int(mlp_rank):
                violations.append(f"bad_mlp_rank:{name}")
            if abs(float(getattr(mod, "scaling", 0.0)) - float(expected_mlp_scaling)) > 1e-12:
                violations.append(f"bad_mlp_scaling:{name}")
            if is_qwen35_4b:
                exp_shape = (
                    (QWEN35_4B_HIDDEN_SIZE, QWEN35_4B_INTERMEDIATE_SIZE)
                    if proj in ("gate_proj", "up_proj")
                    else (QWEN35_4B_INTERMEDIATE_SIZE, QWEN35_4B_HIDDEN_SIZE)
                )
                if (int(mod.in_features), int(mod.out_features)) != exp_shape:
                    violations.append(f"bad_4b_mlp_shape:{name}:{(mod.in_features, mod.out_features)}!={exp_shape}")
            mlp_mods.append((name, mod))
        else:
            violations.append(f"unknown_proj:{name}:{proj}")

    # Exhaustive sweep over ALL model parameters: zero non-LoRA trainable parameters permitted!
    trainable_params = 0
    qkvo_param_count = 0
    mlp_param_count = 0
    trainable_tensors = 0
    non_lora_trainable: list[str] = []
    for pname, p in model.named_parameters():
        if not p.requires_grad:
            continue
        trainable_params += int(p.numel())
        trainable_tensors += 1
        if not (pname.endswith(".lora_A") or pname.endswith(".lora_B")):
            non_lora_trainable.append(pname)
            continue
        parts = pname.split(".")
        proj = parts[-2] if len(parts) >= 2 else ""
        if proj in MLP_LORA_P33_QKVO_TARGETS:
            qkvo_param_count += int(p.numel())
        elif _is_mlp_proj_name(proj) or (len(parts) >= 3 and parts[-3] == "mlp" and proj.isdigit()):
            mlp_param_count += int(p.numel())
        else:
            non_lora_trainable.append(pname)

    if non_lora_trainable:
        violations.extend(f"non_lora_trainable:{n}" for n in non_lora_trainable)

    if is_qwen35_4b and len(mlp_mods) != 3 * len(allowed_set):
        violations.append(f"mlp_wrapper_count:{len(mlp_mods)}!={3 * len(allowed_set)}")
    elif (not is_qwen35_4b) and len(mlp_mods) == 0:
        violations.append("mlp_wrapper_count:0")
    if len(qkvo_mods) != 4 * len(allowed_set):
        violations.append(f"qkvo_wrapper_count:{len(qkvo_mods)}!={4 * len(allowed_set)}")

    if is_qwen35_4b:
        if len(qkvo_mods) != 32 or len(mlp_mods) != 24:
            violations.append(f"4b_wrapper_counts:{len(qkvo_mods)}+{len(mlp_mods)}!=32+24")
        if qkvo_param_count != S22A_V2_P0_ACT_PARAM_COUNT_4B:
            violations.append(f"4b_qkvo_params:{qkvo_param_count}!={S22A_V2_P0_ACT_PARAM_COUNT_4B}")
        if mlp_param_count != MLP_LORA_P33_EXPECTED_ADDED_PARAMS_4B:
            violations.append(f"4b_mlp_params:{mlp_param_count}!={MLP_LORA_P33_EXPECTED_ADDED_PARAMS_4B}")
        if trainable_params != MLP_LORA_P33_EXPECTED_TOTAL_PARAMS_4B:
            violations.append(f"4b_total_params:{trainable_params}!={MLP_LORA_P33_EXPECTED_TOTAL_PARAMS_4B}")
        if trainable_tensors != MLP_LORA_P33_EXPECTED_TENSORS_4B:
            violations.append(f"4b_tensors:{trainable_tensors}!={MLP_LORA_P33_EXPECTED_TENSORS_4B}")

    if violations:
        raise RuntimeError(f"P3.3 Arm 1 strict allowlist audit FAILED: {violations}")

    return {
        "spec_id": MLP_LORA_P33_SPEC_ID,
        "passed": True,
        "is_qwen35_4b": bool(is_qwen35_4b),
        "allowed_layer_indices": sorted(allowed_set),
        "n_qkvo_wrappers": len(qkvo_mods),
        "n_mlp_wrappers": len(mlp_mods),
        "n_total_wrappers": len(qkvo_mods) + len(mlp_mods),
        "n_trainable_tensors": trainable_tensors,
        "qkvo_trainable_params": qkvo_param_count,
        "mlp_trainable_params": mlp_param_count,
        "total_trainable_params": trainable_params,
        "qkvo_scaling": float(expected_qkvo_scaling),
        "mlp_scaling": float(expected_mlp_scaling),
        "mlp_module_names": [n for n, _ in mlp_mods],
    }


def verify_shared_qkvo_init_equality(
    model: nn.Module,
    reference_qkvo_snap: Mapping[str, torch.Tensor],
) -> dict[str, Any]:
    """Assert bit-exact tensor equality on ALL shared QKVO A/B tensors between Arm 0 and Arm 1."""
    split = collect_p33_split_lora_params(model)
    cur_qkvo = {name: p.detach().cpu() for name, p in split["qkvo"]}
    ref_keys = set(reference_qkvo_snap.keys())
    cur_keys = set(cur_qkvo.keys())
    if ref_keys != cur_keys:
        raise RuntimeError(f"Shared QKVO key mismatch: missing={sorted(ref_keys - cur_keys)} extra={sorted(cur_keys - ref_keys)}")
    max_diff = 0.0
    for k in sorted(ref_keys):
        t_cur = cur_qkvo[k]
        t_ref = reference_qkvo_snap[k].detach().cpu()
        if t_cur.shape != t_ref.shape or t_cur.dtype != t_ref.dtype:
            raise RuntimeError(f"Shared QKVO shape/dtype mismatch on {k}: {t_cur.shape}/{t_cur.dtype} vs {t_ref.shape}/{t_ref.dtype}")
        if not torch.equal(t_cur, t_ref):
            diff = float((t_cur - t_ref).abs().max().item())
            raise RuntimeError(f"Shared QKVO tensor NOT bitwise equal on {k}: max_abs_diff={diff}")
        max_diff = max(max_diff, float((t_cur - t_ref).abs().max().item()))
    # Verify all new MLP lora_B are strictly zero at init
    mlp_b_max = 0.0
    for name, p in split["mlp"]:
        if name.endswith(".lora_B"):
            b_max = float(p.detach().abs().max().item())
            if b_max != 0.0:
                raise RuntimeError(f"MLP lora_B not zero at init on {name}: max={b_max}")
            mlp_b_max = max(mlp_b_max, b_max)
    return {
        "shared_qkvo_tensors_checked": len(ref_keys),
        "shared_qkvo_bitwise_equal": True,
        "shared_qkvo_max_abs_diff": max_diff,
        "mlp_b_zero_at_init": bool(mlp_b_max == 0.0),
    }


def inject_p33_arm1_qkvo_plus_mlp_lora(
    model: nn.Module,
    *,
    init_seed: int,
    shared_qkvo_snap: Mapping[str, torch.Tensor] | None = None,
    mlp_rank: int = MLP_LORA_P33_RANK,
    mlp_alpha_base: float = MLP_LORA_P33_ALPHA_BASE,
    allowed_layer_indices: Sequence[int] | None = None,
) -> dict[str, Any]:
    """Inject Arm 1 (`8L QKVO P0_act r=16` + matched-layer `8L MLP r=8`) with bit-exact QKVO init matching.

    NEVER mutates legacy `inject_s22a_v2_lora` or calls `reset_s22a_v2_lora_weights` after MLP insertion.
    """
    prefix, layers = _locate_text_layers(model)
    n_layers = len(layers)
    is_4b = (n_layers == QWEN35_4B_NUM_LAYERS)
    if allowed_layer_indices is not None:
        layer_whitelist = sorted(set(int(i) for i in allowed_layer_indices))
    elif is_4b:
        layer_whitelist = list(MLP_LORA_P33_FULL_ATTN_LAYERS)
    else:
        layer_whitelist = list(range(n_layers))

    # 1. Inject exact Arm 0 QKVO adapters first (runs untouched legacy whitelist audit!)
    arm0_meta = inject_s22a_v2_lora(
        model,
        init_seed=int(init_seed),
        p0_act_active_q_only=True,
        isolate_q_gate=True,
        allowed_layer_indices=layer_whitelist,
    )
    has_meta = any(p.is_meta for _, p in collect_s22a_v2_lora_params(model))
    ref_qkvo: dict[str, torch.Tensor] | None
    if has_meta:
        ref_qkvo = None
    else:
        ref_qkvo = (
            {k: v.detach().cpu().clone() for k, v in shared_qkvo_snap.items()}
            if shared_qkvo_snap is not None
            else snapshot_s22a_v2_lora_weights(model)
        )
        if shared_qkvo_snap is not None:
            named_q = dict(collect_s22a_v2_lora_params(model))
            if set(named_q.keys()) != set(ref_qkvo.keys()):
                raise ValueError("Provided shared_qkvo_snap keys do not match Arm 0 QKVO wrappers")
            with torch.no_grad():
                for k, p in named_q.items():
                    p.copy_(ref_qkvo[k].to(device=p.device, dtype=p.dtype))

    # 2. Inject prefix-latched FP32 MLP LoRA wrappers on the EXACT same whitelisted layers
    mlp_scaling = rslora_scaling_v2(int(mlp_rank), alpha_base=float(mlp_alpha_base))
    mlp_equiv_alpha = float(mlp_rank) * mlp_scaling
    mlp_idx = 0
    mlp_records: list[dict[str, Any]] = []

    for layer_idx in layer_whitelist:
        layer = layers[layer_idx]
        mlp_block = getattr(layer, "mlp", None)
        if mlp_block is None:
            raise RuntimeError(f"CPU HOLD: Layer {layer_idx} missing `.mlp` submodule")

        # Strict Qwen3.5 SwiGLU path (`gate_proj`, `up_proj`, `down_proj`); allow mock nn.Sequential ONLY when not 4B!
        if (not is_4b) and isinstance(mlp_block, nn.Sequential):
            targets: list[tuple[str, str, nn.Linear]] = [
                (str(si), f"mlp_{si}", sub)
                for si, sub in enumerate(mlp_block)
                if isinstance(sub, nn.Linear)
            ]
            if not targets:
                raise RuntimeError(f"CPU HOLD: Mock Sequential MLP at L{layer_idx} contains no nn.Linear layers")
        else:
            targets = []
            for proj_name in MLP_LORA_P33_TARGETS_ORDERED:
                child = getattr(mlp_block, proj_name, None)
                if child is None or not isinstance(child, nn.Linear):
                    raise RuntimeError(
                        f"CPU HOLD: Layer {layer_idx}.mlp.{proj_name} missing or not nn.Linear (got {type(child).__name__})"
                    )
                if is_4b:
                    exp_shape = (
                        (QWEN35_4B_HIDDEN_SIZE, QWEN35_4B_INTERMEDIATE_SIZE)
                        if proj_name in ("gate_proj", "up_proj")
                        else (QWEN35_4B_INTERMEDIATE_SIZE, QWEN35_4B_HIDDEN_SIZE)
                    )
                    if (int(child.in_features), int(child.out_features)) != exp_shape:
                        raise RuntimeError(
                            f"CPU HOLD: Qwen3.5-4B shape mismatch on L{layer_idx}.mlp.{proj_name}: "
                            f"{(child.in_features, child.out_features)} != {exp_shape}"
                        )
                targets.append((proj_name, proj_name, child))

        for attr_key, proj_tag, child in targets:
            mlp_seed = int(init_seed) + MLP_LORA_P33_SEED_OFFSET + mlp_idx
            wrapped = S20PrefixLatchedLoRALinear(
                child,
                rank=int(mlp_rank),
                alpha=mlp_equiv_alpha,
                dropout=0.0,
                layer_idx=layer_idx,
                proj_name=proj_tag,
                order_index=32 + mlp_idx,
                output_channel_mask=None,  # NEVER apply attention q_gate mask to MLP!
                seed=mlp_seed,
            )
            wrapped.scaling = mlp_scaling
            if isinstance(mlp_block, nn.Sequential):
                mlp_block[int(attr_key)] = wrapped
            else:
                setattr(mlp_block, attr_key, wrapped)
            mlp_records.append({
                "mlp_idx": mlp_idx,
                "seed": mlp_seed,
                "name": f"{prefix}.{layer_idx}.mlp.{attr_key}",
                "layer_idx": layer_idx,
                "proj": proj_tag,
                "in_features": int(child.in_features),
                "out_features": int(child.out_features),
                "rank": int(mlp_rank),
                "scaling": float(mlp_scaling),
                "lora_params": int(wrapped.lora_A.numel() + wrapped.lora_B.numel()),
            })
            mlp_idx += 1

    # 3. Verify bit-exact shared QKVO init equality + strict Arm 1 allowlist audit
    eq_audit = (
        {"meta_only_shape_check": True, "shared_qkvo_bitwise_equal": None}
        if ref_qkvo is None
        else verify_shared_qkvo_init_equality(model, ref_qkvo)
    )
    wl_audit = audit_p33_arm1_whitelist(
        model,
        allowed_layer_indices=layer_whitelist,
        qkvo_rank=S22A_V2_LORA_RANK,
        mlp_rank=int(mlp_rank),
        expected_qkvo_scaling=1.0,
        expected_mlp_scaling=mlp_scaling,
        is_qwen35_4b=is_4b,
    )
    return {
        "spec_id": MLP_LORA_P33_SPEC_ID,
        "arm0_qkvo_meta": arm0_meta,
        "arm1_whitelist_audit": wl_audit,
        "matched_init_audit": eq_audit,
        "mlp_records": mlp_records,
    }


def create_p33_optimizer(
    model: nn.Module,
    cfg: S22AV2TrainConfig,
    *,
    arm: str,
    device_type: str = "cpu",
) -> tuple[torch.optim.Optimizer, dict[str, Any]]:
    """Create fresh AdamW optimizer with strict parameter-name allowlist verification for Arm 0 or Arm 1."""
    split = collect_p33_split_lora_params(model)
    if arm == "arm0_qkvo_only":
        if len(split["mlp"]) != 0:
            raise RuntimeError(f"Arm 0 must have 0 MLP LoRA params, found {len(split['mlp'])}")
    elif arm == "arm1_qkvo_plus_8l_mlp_r8":
        if len(split["mlp"]) == 0:
            raise RuntimeError("Arm 1 must have non-empty MLP LoRA params")
    else:
        raise ValueError(f"Unknown arm: {arm!r}")

    allow_names = {n for n, _ in split["all"]}
    actual_trainable = {n for n, p in model.named_parameters() if p.requires_grad}
    if allow_names != actual_trainable:
        raise RuntimeError(
            f"Optimizer allowlist mismatch on {arm}: extra={sorted(actual_trainable - allow_names)} "
            f"missing={sorted(allow_names - actual_trainable)}"
        )
    params = [p for _, p in split["all"]]
    kw: dict[str, Any] = {
        "lr": float(cfg.lr_peak),
        "betas": S22A_V2_ADAM_BETAS,
        "eps": S22A_V2_ADAM_EPS,
        "weight_decay": float(cfg.weight_decay),
    }
    if device_type == "cuda":
        kw["fused"] = True
    try:
        opt = torch.optim.AdamW(params, **kw)
    except (TypeError, RuntimeError):
        kw.pop("fused", None)
        opt = torch.optim.AdamW(params, **kw)
    return opt, {
        "arm": arm,
        "n_qkvo_tensors": len(split["qkvo"]),
        "n_mlp_tensors": len(split["mlp"]),
        "n_total_tensors": len(split["all"]),
        "qkvo_params": sum(int(p.numel()) for _, p in split["qkvo"]),
        "mlp_params": sum(int(p.numel()) for _, p in split["mlp"]),
        "total_params": sum(int(p.numel()) for _, p in split["all"]),
    }


def compute_qkvo_mlp_grad_and_delta_norms(
    model: nn.Module,
    init_snap: Mapping[str, torch.Tensor] | None = None,
) -> dict[str, float]:
    """Compute exact FP64 L2 gradient norms and optional parameter-delta norms separately for QKVO & MLP."""
    split = collect_p33_split_lora_params(model)

    def _gn(items: list[tuple[str, nn.Parameter]]) -> float:
        s = 0.0
        for _, p in items:
            if p.grad is not None:
                s += float(p.grad.detach().to(dtype=torch.float64).pow(2).sum().item())
        return math.sqrt(s)

    def _dn(items: list[tuple[str, nn.Parameter]]) -> float:
        if init_snap is None:
            return 0.0
        s = 0.0
        for name, p in items:
            diff = p.detach().cpu().to(dtype=torch.float64) - init_snap[name].detach().cpu().to(dtype=torch.float64)
            s += float(diff.pow(2).sum().item())
        return math.sqrt(s)

    return {
        "grad_norm_qkvo": round(_gn(split["qkvo"]), 6),
        "grad_norm_mlp": round(_gn(split["mlp"]), 6),
        "grad_norm_total": round(_gn(split["all"]), 6),
        "delta_norm_qkvo": round(_dn(split["qkvo"]), 6),
        "delta_norm_mlp": round(_dn(split["mlp"]), 6),
        "delta_norm_total": round(_dn(split["all"]), 6),
    }


def compare_paired_root_outcomes(
    arm0_records: Sequence[Mapping[str, Any]],
    arm1_records: Sequence[Mapping[str, Any]],
    *,
    metric_key: str = "strict_pair_full_grounded",
) -> dict[str, Any]:
    """Compute Dot #77 paired 4-cell breakdown (`both_pass / arm0_only / arm1_only / neither`) with root IDs."""
    if len(arm0_records) != len(arm1_records):
        raise ValueError(f"Paired length mismatch: {len(arm0_records)} != {len(arm1_records)}")
    both_pass: list[str] = []
    arm0_only: list[str] = []
    arm1_only: list[str] = []
    neither: list[str] = []
    for r0, r1 in zip(arm0_records, arm1_records):
        rid0, rid1 = str(r0["root_id"]), str(r1["root_id"])
        if rid0 != rid1:
            raise ValueError(f"Paired root_id mismatch: {rid0!r} != {rid1!r}")
        p0, p1 = bool(r0[metric_key]), bool(r1[metric_key])
        if p0 and p1:
            both_pass.append(rid0)
        elif p0 and not p1:
            arm0_only.append(rid0)
        elif (not p0) and p1:
            arm1_only.append(rid0)
        else:
            neither.append(rid0)
    n0 = len(both_pass) + len(arm0_only)
    n1 = len(both_pass) + len(arm1_only)
    return {
        "metric_key": metric_key,
        "n_roots": len(arm0_records),
        "arm0_passed": n0,
        "arm1_passed": n1,
        "net_arm1_minus_arm0": n1 - n0,
        "four_cell_counts": {
            "both_pass": len(both_pass),
            "arm0_only": len(arm0_only),
            "arm1_only": len(arm1_only),
            "neither": len(neither),
        },
        "four_cell_root_ids": {
            "both_pass": both_pass,
            "arm0_only": arm0_only,
            "arm1_only": arm1_only,
            "neither": neither,
        },
    }


def evaluate_p3_3_stage1_part2_gate(
    *,
    primary_summary_by_task: Mapping[str, Mapping[str, Any]],
    bypass_all_zero: bool,
    n_part2_pages_scored: int,
    expected_part2_pages: int = 140,
) -> dict[str, Any]:
    """Dot #77 pre-registered Stage-1 stop-loss gate (evaluated on Arm 1 Part 2 BEFORE purchasing Part 3)."""
    checks: dict[str, bool] = {
        "part2_pages_complete": (int(n_part2_pages_scored) == int(expected_part2_pages)),
        "bypass_all_zero": bool(bypass_all_zero),
    }
    for tk in ("SIGN", "AXIS", "JUMP", "PHASE", "SEL"):
        s = primary_summary_by_task[tk]
        checks[f"{tk}_primary_full_ge_7_of_8"] = int(s["full_grounded"]) >= 7
        checks[f"{tk}_primary_ans_ge_7_of_8"] = int(s["final_ans"]) >= 7
        checks[f"{tk}_ev_flips_le_1_of_8"] = int(s["ev_flips"]) <= 1
        checks[f"{tk}_power68_zero"] = int(s["power68_ans"]) == 0
        checks[f"{tk}_null68_zero"] = int(s["null68_ans"]) == 0
        checks[f"{tk}_wr_orig_full_zero"] = int(s["wr_orig_full"]) == 0

    js = primary_summary_by_task["JUMP"]
    checks["JUMP_anchors_ge_7_of_8"] = int(js["jump_anchors"]) >= 7
    checks["JUMP_axes_ge_7_of_8"] = int(js["jump_axes"]) >= 7
    checks["JUMP_both_signs_ge_7_of_8"] = int(js["jump_both_signs"]) >= 7
    checks["JUMP_edges_ge_7_of_8"] = int(js["jump_edges"]) >= 7
    checks["JUMP_e_vector_ge_7_of_8"] = int(js["jump_e_vector"]) >= 7
    checks["JUMP_degrees_ge_7_of_8"] = int(js["jump_degrees"]) >= 7
    checks["JUMP_clean_ans_ge_6_of_8"] = int(js["jump_clean_page_ans"]) >= 6
    checks["JUMP_star_ans_ge_6_of_8"] = int(js["jump_star_page_ans"]) >= 6

    failed = [k for k, v in checks.items() if not v]
    return {
        "spec_id": MLP_LORA_P33_SPEC_ID,
        "proceed_to_paired_part3": (len(failed) == 0),
        "n_checks": len(checks),
        "n_passed": len(checks) - len(failed),
        "failed_checks": failed,
        "checks": checks,
    }
