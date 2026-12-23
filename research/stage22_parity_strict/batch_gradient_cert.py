"""Strict Dot2API #58 Amendment #2 batch-vs-serial gradient & optimizer parity certifier.

Goes beyond direction-only `cos >= 0.9999` by certifying ALL 6 Dot #58 criteria
between serial `B=1` (uncached reference backend) and right-padded `B=4` / `B=8`
with optional immutable `S_sys` prefix cache and alternate backend tuples:

1. Global cosine similarity (`cos >= cos_min`) in FP64.
2. Global L2 norm ratio (`| ||g_cand|| / ||g_ref|| - 1 | <= norm_ratio_eps`)
   AND relative L2 error (`||g_cand - g_ref|| / ||g_ref|| <= rel_l2_max`).
3. Per-layer discrepancy table enforcing per-layer cosine, norm ratio, relative
   L2 error, and tiny-gradient absolute tolerance (preventing large early layers
   from masking drift in smaller late layers such as L31).
4. Exact zero-gradient rule: whole zero-grad tensors, designated
   `must_be_zero_params`, `S_sys` prefix buffers, and static elementwise
   `zero_masks` (e.g. masked `q_gate` rows) must remain identically zero.
5. Exact target/mask byte identity: canonical unpadded per-example raw bytes and
   SHA-256 digests of `input_ids`, `target_ids`, `loss_mask`/`weights`,
   `attention_mask` (strictly right-padded — left-padding fails closed!), and
   `signal_mask` (strictly False on right-pad and on `S_sys` prefix).
6. Single-step AdamW parameter delta tolerance: runs one identical FP32 AdamW
   step from cloned master weights & optimizer state, verifying delta cosine,
   norm ratio, relative L2 error, and max abs elementwise delta.

Includes factor-by-factor sequential isolation (`right_padding`, `s_sys_cache`,
`backend_tuple`, `combined`) and automatic fail-closed fallback to serial `B=1`
uncached execution on ANY single failure.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
from typing import Any, Callable, Literal, Mapping, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from . import (
    LOCKED_GLOBAL_CLIP_NORM,
    LOCKED_TRAIN_COS_MIN_BF16,
    LOCKED_TRAIN_COS_MIN_FP32,
    PARITY_STRICT_SPEC_ID,
    sha256_bytes,
    write_finite_json,
)

ExecutionMode = Literal["BATCHED_CACHED", "BATCHED_B4_UNCACHED", "SERIAL_B1_UNCACHED"]

LIVE_HOST_6CRITERION_PARITY_SCHEMA: str = "stage22_live_host_6criterion_parity_v1"
NONZERO_LORA_B_PROBE_SEED: int = 22141
NONZERO_LORA_B_PROBE_STD: float = 1e-3

_LORA_PROJ_ORDER_RANK: dict[str, int] = {
    "q_proj": 0,
    "k_proj": 1,
    "v_proj": 2,
    "o_proj": 3,
    "mlp": 4,
}


def _is_lora_b_param_name(name: str) -> bool:
    """Return True if parameter name is a B-side LoRA matrix (zero-initialized at fresh init)."""
    return name.endswith((".lora_B", ".lora_B_g", ".lora_B_u", ".gate_B", ".up_B", ".down_B"))


def _resolve_module_layer_idx(mod_name: str, mod: nn.Module) -> int:
    raw = getattr(mod, "layer_idx", None)
    if isinstance(raw, int) and not isinstance(raw, bool) and raw >= 0:
        return int(raw)
    lk = extract_layer_key(mod_name)
    if lk.isdigit():
        return int(lk)
    return int(raw) if isinstance(raw, int) and not isinstance(raw, bool) else -1


def collect_unified_lora_params(model: nn.Module) -> list[tuple[str, nn.Parameter]]:
    """Collect ALL active LoRA parameters across S20, P0_act, ActiveOnlyQProj, S22R2, and SwiGLU wrappers.

    Supports:
    - `S20PrefixLatchedLoRALinear` / `RSLaRAS20LoRALinear`
    - `ActiveOnlyQProjLoRA` / `ActiveOnlyQProjLoRALinear`
    - `P0ActLoRALinear`
    - `S22R2PrefixLatchedLoRALinear`
    - `FP32FusedSwiGLULoRAMLP` (`gate_A/B`, `up_A/B`, `down_A/B`)
    - `FP32FusedSwiGLULoRA` (`lora_A_g/B_g`, `lora_A_u/B_u`)

    Returns parameters in deterministic `(layer_idx asc, q/k/v/o/mlp, module_name)` order
    (exact `64` tensors on 8-layer `Qwen3.5-4B` attention adapters).
    """
    mod_entries: list[tuple[tuple[int, int, str], list[tuple[str, nn.Parameter]]]] = []
    for mod_name, mod in model.named_modules():
        direct_params = getattr(mod, "_parameters", None)
        if not isinstance(direct_params, dict):
            continue

        pairs: list[tuple[str, nn.Parameter]] = []
        p_a = direct_params.get("lora_A")
        p_b = direct_params.get("lora_B")
        if isinstance(p_a, nn.Parameter) and isinstance(p_b, nn.Parameter):
            pairs.append((f"{mod_name}.lora_A", p_a))
            pairs.append((f"{mod_name}.lora_B", p_b))
            proj_name = str(getattr(mod, "proj_name", "") or mod_name.rsplit(".", 1)[-1])
        elif all(
            isinstance(direct_params.get(k), nn.Parameter)
            for k in ("gate_A", "gate_B", "up_A", "up_B", "down_A", "down_B")
        ):
            for k in ("gate_A", "gate_B", "up_A", "up_B", "down_A", "down_B"):
                pairs.append((f"{mod_name}.{k}", direct_params[k]))
            proj_name = "mlp"
        elif all(
            isinstance(direct_params.get(k), nn.Parameter)
            for k in ("lora_A_g", "lora_B_g", "lora_A_u", "lora_B_u")
        ):
            for k in ("lora_A_g", "lora_B_g", "lora_A_u", "lora_B_u"):
                pairs.append((f"{mod_name}.{k}", direct_params[k]))
            proj_name = "mlp"
        else:
            continue

        layer_idx = _resolve_module_layer_idx(mod_name, mod)
        proj_rank = _LORA_PROJ_ORDER_RANK.get(proj_name, 99)
        mod_entries.append(((layer_idx, proj_rank, mod_name), pairs))

    mod_entries.sort(key=lambda item: item[0])
    out: list[tuple[str, nn.Parameter]] = []
    for _, pairs in mod_entries:
        out.extend(pairs)
    return out


def snapshot_unified_lora_weights(model: nn.Module) -> dict[str, torch.Tensor]:
    """Snapshot all unified LoRA parameter tensors onto detached CPU clones."""
    return {name: p.detach().cpu().clone() for name, p in collect_unified_lora_params(model)}


def load_unified_lora_weights(model: nn.Module, snap: Mapping[str, torch.Tensor]) -> None:
    """Restore all unified LoRA parameter tensors bit-for-bit from a snapshot."""
    params = collect_unified_lora_params(model)
    expected_keys = {name for name, _ in params}
    if set(snap.keys()) != expected_keys:
        raise ValueError(
            f"Unified LoRA snapshot key mismatch: got {len(snap)} keys, expected {len(expected_keys)}"
        )
    with torch.no_grad():
        for name, p in params:
            src = snap[name]
            if tuple(src.shape) != tuple(p.shape):
                raise ValueError(f"Unified LoRA shape mismatch on {name}: {tuple(src.shape)} vs {tuple(p.shape)}")
            p.copy_(src.to(device=p.device, dtype=p.dtype))


def build_unified_lora_zero_masks(
    model: nn.Module,
    param_names: set[str] | Mapping[str, Any],
) -> dict[str, torch.Tensor]:
    """Build exact elementwise zero masks for any full-dim gate-isolated LoRA adapters."""
    valid_names = set(param_names.keys()) if isinstance(param_names, Mapping) else set(param_names)
    zero_masks: dict[str, torch.Tensor] = {}
    for mod_name, mod in model.named_modules():
        direct_params = getattr(mod, "_parameters", None)
        if not isinstance(direct_params, dict):
            continue
        lora_b = direct_params.get("lora_B")
        ocm = getattr(mod, "output_channel_mask", None)
        if isinstance(lora_b, nn.Parameter) and ocm is not None and torch.is_tensor(ocm):
            b_key = f"{mod_name}.lora_B"
            if b_key in valid_names and ocm.numel() == lora_b.shape[0]:
                row_mask = (ocm.detach().cpu().reshape(-1) == 0.0).unsqueeze(1).expand_as(lora_b).clone()
                zero_masks[b_key] = row_mask
    return zero_masks


@dataclass(frozen=True)
class BatchParityConfig:
    """Immutable tolerances covering all 6 Dot #58 Amendment #2 parity criteria."""

    label: str = "fp32_strict"
    # Criterion 1: Global cosine similarity
    cos_min: float = LOCKED_TRAIN_COS_MIN_FP32
    # Criterion 2: Global L2 norm ratio (1 +- eps) & relative L2 error
    norm_ratio_eps: float = 1e-4
    rel_l2_max: float = 1e-4
    norm_floor: float = 1e-12
    # Criterion 3: Per-layer discrepancy bounds
    layer_cos_min: float = 0.99995
    layer_norm_ratio_eps: float = 5e-4
    layer_rel_l2_max: float = 5e-4
    layer_tiny_norm_floor: float = 1e-12
    layer_tiny_abs_tol: float = 0.0
    # Criterion 4: Exact zero-gradient rule
    zero_grad_abs_tol: float = 0.0
    require_none_matches_none: bool = False
    strict_elementwise_zero_support: bool = False
    s_sys_grad_abs_tol: float = 0.0
    # Criterion 5: Exact target/mask byte identity & right-padding enforcement
    require_right_padding_only: bool = True
    require_pad_label_ignore_index: int | None = -100
    s_sys_len: int = 0
    # Criterion 6: Single-step AdamW parameter delta tolerance
    adamw_lr: float = 2e-4
    adamw_betas: tuple[float, float] = (0.9, 0.98)
    adamw_eps: float = 1e-8
    adamw_weight_decay: float = 0.01
    adamw_clip_norm: float | None = LOCKED_GLOBAL_CLIP_NORM
    adamw_delta_cos_min: float = 0.9999
    adamw_delta_norm_ratio_eps: float = 1e-3
    adamw_delta_rel_l2_max: float = 1e-3
    # At step 1 of AdamW (m/sqrt(v) ~= sign(g)), 1e-8 FP32 rounding on ~1e-6 coords shifts delta by ~3e-6;
    # 5e-6 (2.5% of lr=2e-4) absorbs normal FP32 associativity while catching 2*lr (4e-4) sign flips by 80x.
    adamw_delta_max_abs: float = 5e-6

    def __post_init__(self) -> None:
        if not (-1.0 < self.cos_min <= 1.0):
            raise ValueError(f"cos_min must be in (-1, 1], got {self.cos_min}")
        if self.norm_ratio_eps < 0.0 or self.rel_l2_max < 0.0:
            raise ValueError("norm_ratio_eps and rel_l2_max must be >= 0")
        if self.layer_norm_ratio_eps < 0.0 or self.layer_rel_l2_max < 0.0:
            raise ValueError("layer tolerances must be >= 0")
        if self.zero_grad_abs_tol < 0.0 or self.s_sys_grad_abs_tol < 0.0:
            raise ValueError("zero-grad tolerances must be >= 0")
        if self.s_sys_len < 0:
            raise ValueError("s_sys_len must be >= 0")
        if self.adamw_lr <= 0.0 or self.adamw_eps <= 0.0:
            raise ValueError("adamw_lr and adamw_eps must be > 0")
        if self.adamw_delta_rel_l2_max < 0.0 or self.adamw_delta_max_abs < 0.0:
            raise ValueError("adamw delta tolerances must be >= 0")


def strict_fp32_config(*, s_sys_len: int = 0) -> BatchParityConfig:
    """Strict preset for FP32 CPU/GPU parity certification."""
    return BatchParityConfig(label="fp32_strict", s_sys_len=s_sys_len)


def strict_bf16_config(*, s_sys_len: int = 0) -> BatchParityConfig:
    """Strict preset for BF16 Tensor Core vs FP32/BF16 serial parity certification."""
    return BatchParityConfig(
        label="bf16_strict",
        cos_min=LOCKED_TRAIN_COS_MIN_BF16,
        norm_ratio_eps=5e-3,
        rel_l2_max=1e-2,
        layer_cos_min=0.999,
        layer_norm_ratio_eps=1e-2,
        layer_rel_l2_max=2e-2,
        layer_tiny_abs_tol=1e-6,
        zero_grad_abs_tol=0.0,
        s_sys_grad_abs_tol=0.0,
        s_sys_len=s_sys_len,
        adamw_delta_cos_min=0.999,
        adamw_delta_norm_ratio_eps=1e-2,
        adamw_delta_rel_l2_max=2e-2,
        adamw_delta_max_abs=5e-5,
    )


@dataclass(frozen=True)
class ExampleSequenceMeta:
    """Canonical unpadded tensors for one serial `B=1` example."""

    example_id: str
    input_ids: torch.Tensor       # [L_i] integer
    target_ids: torch.Tensor      # [K_i] or [L_i] integer
    loss_mask: torch.Tensor       # [K_i] or [L_i] float/bool weight mask
    attention_mask: torch.Tensor  # [L_i] int/bool (all 1s / True)
    signal_mask: torch.Tensor     # [L_i] bool (True only on signal tokens)


@dataclass(frozen=True)
class BatchedSequenceMeta:
    """Right-padded batched tensors matching an ordered list of serial examples."""

    example_ids: tuple[str, ...]
    input_ids: torch.Tensor       # [B, L_max]
    target_ids: torch.Tensor      # [B, K_max] or [B, L_max]
    loss_mask: torch.Tensor       # [B, K_max] or [B, L_max]
    attention_mask: torch.Tensor  # [B, L_max]
    signal_mask: torch.Tensor     # [B, L_max]
    target_aligned_to_seq: bool = False  # True if target_ids/loss_mask align to [B, L_max]


def _tensor_raw_bytes(t: torch.Tensor) -> bytes:
    """Return raw little-endian bytes of a tensor including exact dtype representation."""
    cpu = t.detach().cpu().contiguous()
    if cpu.dtype == torch.bool:
        return cpu.to(torch.uint8).numpy().tobytes()
    return cpu.view(torch.uint8).numpy().tobytes()


def _tensor_signature(t: torch.Tensor) -> tuple[str, tuple[int, ...], str]:
    """Return `(dtype, shape, sha256_of_raw_bytes)` for exact byte identity checks."""
    return (str(t.dtype), tuple(int(d) for d in t.shape), sha256_bytes(_tensor_raw_bytes(t)))


def extract_layer_key(param_name: str) -> str:
    """Extract canonical transformer layer index string, or `'unlayered'`."""
    parts = param_name.split(".")
    for idx, part in enumerate(parts):
        if part in ("layers", "layer", "blocks", "h") and idx + 1 < len(parts) and parts[idx + 1].isdigit():
            return parts[idx + 1]
    return "unlayered"


def _layer_sort_key(key: str) -> tuple[int, int, str]:
    if key.isdigit():
        return (0, int(key), key)
    return (1, 0, key)


def _safe_float(val: float) -> float | None:
    return float(val) if math.isfinite(val) else None


def _vector_pair_metrics(
    ref: torch.Tensor,
    cand: torch.Tensor,
    *,
    norm_floor: float,
    zero_tol: float,
) -> dict[str, Any]:
    """Compute exact FP64 cosine, L2 norm ratio, rel L2 error, and max abs diff."""
    r = ref.detach().cpu().to(torch.float64).reshape(-1)
    c = cand.detach().cpu().to(torch.float64).reshape(-1)
    nonfinite_ref = int((~torch.isfinite(r)).sum().item())
    nonfinite_cand = int((~torch.isfinite(c)).sum().item())
    if nonfinite_ref > 0 or nonfinite_cand > 0:
        return {
            "finite": False,
            "nonfinite_ref": nonfinite_ref,
            "nonfinite_cand": nonfinite_cand,
            "ref_norm": None,
            "cand_norm": None,
            "norm_ratio": None,
            "cos_sim": None,
            "rel_l2_err": None,
            "max_abs_diff": None,
            "zero_state": "NONFINITE",
        }

    ref_max = float(r.abs().max().item()) if r.numel() > 0 else 0.0
    cand_max = float(c.abs().max().item()) if c.numel() > 0 else 0.0
    ref_zero = ref_max <= zero_tol
    cand_zero = cand_max <= zero_tol

    ref_norm = float(torch.linalg.vector_norm(r).item()) if r.numel() > 0 else 0.0
    cand_norm = float(torch.linalg.vector_norm(c).item()) if c.numel() > 0 else 0.0
    diff_norm = float(torch.linalg.vector_norm(c - r).item()) if r.numel() > 0 else 0.0
    max_abs = float((c - r).abs().max().item()) if r.numel() > 0 else 0.0

    if ref_zero and cand_zero:
        return {
            "finite": True,
            "nonfinite_ref": 0,
            "nonfinite_cand": 0,
            "ref_norm": ref_norm,
            "cand_norm": cand_norm,
            "norm_ratio": 1.0,
            "cos_sim": None,
            "rel_l2_err": 0.0,
            "max_abs_diff": max_abs,
            "zero_state": "BOTH_ZERO",
        }
    if ref_zero and not cand_zero:
        return {
            "finite": True,
            "nonfinite_ref": 0,
            "nonfinite_cand": 0,
            "ref_norm": ref_norm,
            "cand_norm": cand_norm,
            "norm_ratio": None,
            "cos_sim": None,
            "rel_l2_err": None,
            "max_abs_diff": max_abs,
            "zero_state": "MISMATCH_REF_ZERO",
        }
    if not ref_zero and cand_zero:
        return {
            "finite": True,
            "nonfinite_ref": 0,
            "nonfinite_cand": 0,
            "ref_norm": ref_norm,
            "cand_norm": cand_norm,
            "norm_ratio": 0.0,
            "cos_sim": None,
            "rel_l2_err": 1.0,
            "max_abs_diff": max_abs,
            "zero_state": "MISMATCH_CAND_ZERO",
        }

    denom = max(ref_norm, norm_floor)
    dot = float(torch.dot(r, c).item())
    cos = dot / max(ref_norm * cand_norm, norm_floor * norm_floor)
    cos = max(-1.0, min(1.0, cos))
    return {
        "finite": True,
        "nonfinite_ref": 0,
        "nonfinite_cand": 0,
        "ref_norm": _safe_float(ref_norm),
        "cand_norm": _safe_float(cand_norm),
        "norm_ratio": _safe_float(cand_norm / denom),
        "cos_sim": _safe_float(cos),
        "rel_l2_err": _safe_float(diff_norm / denom),
        "max_abs_diff": _safe_float(max_abs),
        "zero_state": "NONZERO",
    }


def verify_target_and_mask_byte_identity(
    serial_examples: Sequence[ExampleSequenceMeta],
    batched: BatchedSequenceMeta,
    *,
    cfg: BatchParityConfig,
) -> dict[str, Any]:
    """Criterion 5: exact byte-for-byte identity of unpadded ids/targets/masks + right-padding."""
    reasons: list[str] = []
    bsz = len(serial_examples)
    if bsz == 0:
        return {"passed": False, "reasons": ["empty serial_examples"], "examples_checked": 0}
    if tuple(ex.example_id for ex in serial_examples) != tuple(batched.example_ids):
        reasons.append("example_id ordering mismatch")
    if batched.input_ids.ndim != 2 or batched.input_ids.shape[0] != bsz:
        reasons.append(f"invalid batched.input_ids shape: {tuple(batched.input_ids.shape)}")
        return {"passed": False, "reasons": reasons, "examples_checked": 0}

    l_max = int(batched.input_ids.shape[1])
    if tuple(batched.attention_mask.shape) != (bsz, l_max):
        reasons.append(
            f"attention_mask shape mismatch: {tuple(batched.attention_mask.shape)} != {(bsz, l_max)}"
        )
    if tuple(batched.signal_mask.shape) != (bsz, l_max):
        reasons.append(
            f"signal_mask shape mismatch: {tuple(batched.signal_mask.shape)} != {(bsz, l_max)}"
        )
    if reasons:
        return {"passed": False, "reasons": reasons, "examples_checked": 0}

    per_example_digests: list[dict[str, Any]] = []
    for i, ex in enumerate(serial_examples):
        l_i = int(ex.input_ids.shape[0])
        if l_i <= 0 or l_i > l_max:
            reasons.append(f"ex[{i}] invalid length {l_i} vs l_max={l_max}")
            continue
        attn_row = batched.attention_mask[i].detach().cpu()
        attn_bool = attn_row.to(torch.bool)

        # Enforce strictly right-padded layout: [1,...,1,0,...,0]
        if cfg.require_right_padding_only:
            seen_zero = False
            for pos in range(l_max):
                v = bool(attn_bool[pos].item())
                if not v:
                    seen_zero = True
                elif seen_zero:
                    reasons.append(f"ex[{i}] ({ex.example_id}) violates right-padding-only at pos {pos}")
                    break

        if int(attn_bool.sum().item()) != l_i:
            reasons.append(
                f"ex[{i}] ({ex.example_id}) attention_mask sum {int(attn_bool.sum().item())} != {l_i}"
            )
        if not bool(attn_bool[:l_i].all().item()) or (l_i < l_max and bool(attn_bool[l_i:].any().item())):
            reasons.append(f"ex[{i}] ({ex.example_id}) padding positions do not strictly occupy [{l_i}:{l_max}]")

        # Verify S_sys prefix positions have signal_mask == False
        sig_row = batched.signal_mask[i].detach().cpu().to(torch.bool)
        if cfg.s_sys_len > 0:
            if cfg.s_sys_len > l_i:
                reasons.append(f"ex[{i}] ({ex.example_id}) s_sys_len={cfg.s_sys_len} > seq_len={l_i}")
            elif bool(sig_row[: cfg.s_sys_len].any().item()):
                reasons.append(f"ex[{i}] ({ex.example_id}) signal_mask leaks into S_sys prefix [0:{cfg.s_sys_len}]")

        # Verify padding positions carry strictly False signal_mask
        if l_i < l_max and bool(sig_row[l_i:].any().item()):
            reasons.append(f"ex[{i}] ({ex.example_id}) signal_mask is True on right-pad positions")

        # Exact byte identity on active slices
        in_ser_sig = _tensor_signature(ex.input_ids)
        in_bat_sig = _tensor_signature(batched.input_ids[i, :l_i])
        if in_ser_sig != in_bat_sig:
            reasons.append(f"ex[{i}] ({ex.example_id}) input_ids byte mismatch: {in_ser_sig} != {in_bat_sig}")

        am_ser_sig = _tensor_signature(ex.attention_mask)
        am_bat_sig = _tensor_signature(batched.attention_mask[i, :l_i])
        if am_ser_sig != am_bat_sig:
            reasons.append(f"ex[{i}] ({ex.example_id}) attention_mask byte mismatch")

        sm_ser_sig = _tensor_signature(ex.signal_mask)
        sm_bat_sig = _tensor_signature(batched.signal_mask[i, :l_i])
        if sm_ser_sig != sm_bat_sig:
            reasons.append(f"ex[{i}] ({ex.example_id}) signal_mask byte mismatch")

        # Target & loss_mask exact byte identity + zero/ignore on pad positions
        k_i = int(ex.target_ids.shape[0])
        if batched.target_aligned_to_seq:
            if k_i != l_i or int(batched.target_ids.shape[1]) != l_max:
                reasons.append(f"ex[{i}] ({ex.example_id}) aligned target shape mismatch")
                continue
            tgt_slice = batched.target_ids[i, :l_i]
            msk_slice = batched.loss_mask[i, :l_i]
            tgt_pad = batched.target_ids[i, l_i:]
            msk_pad = batched.loss_mask[i, l_i:]
        else:
            k_max = int(batched.target_ids.shape[1])
            if k_i > k_max:
                reasons.append(f"ex[{i}] ({ex.example_id}) target length {k_i} > k_max={k_max}")
                continue
            tgt_slice = batched.target_ids[i, :k_i]
            msk_slice = batched.loss_mask[i, :k_i]
            tgt_pad = batched.target_ids[i, k_i:]
            msk_pad = batched.loss_mask[i, k_i:]

        t_ser_sig = _tensor_signature(ex.target_ids)
        t_bat_sig = _tensor_signature(tgt_slice)
        if t_ser_sig != t_bat_sig:
            reasons.append(f"ex[{i}] ({ex.example_id}) target_ids byte mismatch: {t_ser_sig} != {t_bat_sig}")

        m_ser_sig = _tensor_signature(ex.loss_mask)
        m_bat_sig = _tensor_signature(msk_slice)
        if m_ser_sig != m_bat_sig:
            reasons.append(f"ex[{i}] ({ex.example_id}) loss_mask byte mismatch: {m_ser_sig} != {m_bat_sig}")

        if msk_pad.numel() > 0:
            if bool((msk_pad.detach().cpu().to(torch.float64) != 0.0).any().item()):
                reasons.append(f"ex[{i}] ({ex.example_id}) non-zero loss_mask on padded target positions")
        if tgt_pad.numel() > 0 and cfg.require_pad_label_ignore_index is not None:
            ign = int(cfg.require_pad_label_ignore_index)
            if bool((tgt_pad.detach().cpu() != ign).any().item()):
                reasons.append(
                    f"ex[{i}] ({ex.example_id}) padded target_ids not equal to ignore_index={ign}"
                )

        per_example_digests.append(
            {
                "example_id": ex.example_id,
                "seq_len": l_i,
                "target_len": k_i,
                "input_ids_sha256": in_ser_sig[2],
                "target_ids_sha256": t_ser_sig[2],
                "loss_mask_sha256": m_ser_sig[2],
                "attention_mask_sha256": am_ser_sig[2],
                "signal_mask_sha256": sm_ser_sig[2],
            }
        )

    return {
        "passed": len(reasons) == 0,
        "reasons": reasons,
        "examples_checked": bsz,
        "l_max": l_max,
        "s_sys_len": int(cfg.s_sys_len),
        "right_padding_only_enforced": bool(cfg.require_right_padding_only),
        "per_example_digests": per_example_digests,
    }


def _check_s_sys_cache_integrity(
    s_sys_before: Mapping[str, torch.Tensor] | None,
    s_sys_after: Mapping[str, torch.Tensor] | None,
    s_sys_grads: Mapping[str, torch.Tensor | None] | None,
    *,
    grad_abs_tol: float,
) -> dict[str, Any]:
    """Verify immutable `S_sys` prefix KV/recurrent buffers are byte-identical & zero-grad."""
    if s_sys_before is None and s_sys_after is None and s_sys_grads is None:
        return {"checked": False, "passed": True, "reasons": [], "keys": []}
    reasons: list[str] = []
    if (s_sys_before is None) != (s_sys_after is None):
        return {
            "checked": True,
            "passed": False,
            "reasons": ["s_sys_before and s_sys_after must both be provided"],
            "keys": [],
        }
    keys = sorted(set((s_sys_before or {}).keys()) | set((s_sys_after or {}).keys()))
    digests: dict[str, str] = {}
    if s_sys_before is not None and s_sys_after is not None:
        for k in keys:
            if k not in s_sys_before or k not in s_sys_after:
                reasons.append(f"s_sys key missing: {k}")
                continue
            sig_b = _tensor_signature(s_sys_before[k])
            sig_a = _tensor_signature(s_sys_after[k])
            if sig_b != sig_a:
                reasons.append(f"s_sys buffer mutated on key={k}: {sig_b[2][:12]} != {sig_a[2][:12]}")
            digests[k] = sig_b[2]
    if s_sys_grads is not None:
        for k in sorted(s_sys_grads.keys()):
            g = s_sys_grads[k]
            if g is None:
                continue
            gf = g.detach().cpu().to(torch.float64)
            if not bool(torch.isfinite(gf).all().item()):
                reasons.append(f"non-finite gradient on S_sys buffer {k}")
                continue
            mx = float(gf.abs().max().item()) if gf.numel() > 0 else 0.0
            if mx > grad_abs_tol:
                reasons.append(f"non-zero gradient leaked into S_sys buffer {k}: max_abs={mx:.3e}")
    return {
        "checked": True,
        "passed": len(reasons) == 0,
        "reasons": reasons,
        "keys": keys,
        "sha256_by_key": digests,
    }


def _single_step_adamw_deltas(
    params: Mapping[str, torch.Tensor],
    grads: Mapping[str, torch.Tensor | None],
    *,
    cfg: BatchParityConfig,
    init_exp_avg: Mapping[str, torch.Tensor] | None = None,
    init_exp_avg_sq: Mapping[str, torch.Tensor] | None = None,
    init_step: int = 0,
) -> dict[str, torch.Tensor]:
    """Run one exact FP32 AdamW step on cloned tensors and return `w_after - w_before`."""
    names = sorted(params.keys())
    cloned_list: list[nn.Parameter] = []
    for n in names:
        p0 = params[n].detach().cpu().to(torch.float32).clone()
        param = nn.Parameter(p0)
        g = grads.get(n)
        if g is not None:
            param.grad = g.detach().cpu().to(torch.float32).clone()
        else:
            param.grad = None
        cloned_list.append(param)

    if cfg.adamw_clip_norm is not None:
        live = [p for p in cloned_list if p.grad is not None]
        if live:
            torch.nn.utils.clip_grad_norm_(live, max_norm=float(cfg.adamw_clip_norm))

    opt = torch.optim.AdamW(
        cloned_list,
        lr=float(cfg.adamw_lr),
        betas=(float(cfg.adamw_betas[0]), float(cfg.adamw_betas[1])),
        eps=float(cfg.adamw_eps),
        weight_decay=float(cfg.adamw_weight_decay),
        fused=False,
    )
    if init_step > 0:
        for n, param in zip(names, cloned_list):
            if param.grad is None:
                continue
            ea = (
                init_exp_avg[n].detach().cpu().to(torch.float32).clone()
                if init_exp_avg is not None and n in init_exp_avg
                else torch.zeros_like(param.data)
            )
            eas = (
                init_exp_avg_sq[n].detach().cpu().to(torch.float32).clone()
                if init_exp_avg_sq is not None and n in init_exp_avg_sq
                else torch.zeros_like(param.data)
            )
            opt.state[param] = {
                "step": torch.tensor(float(init_step), dtype=torch.float32),
                "exp_avg": ea,
                "exp_avg_sq": eas,
            }

    before = [p.data.clone() for p in cloned_list]
    opt.step()
    return {n: (p.data - b) for n, p, b in zip(names, cloned_list, before)}


def certify_batch_vs_serial(
    *,
    factor_name: str,
    serial_grads: Mapping[str, torch.Tensor | None],
    cand_grads: Mapping[str, torch.Tensor | None],
    params: Mapping[str, torch.Tensor],
    serial_examples: Sequence[ExampleSequenceMeta],
    batched_meta: BatchedSequenceMeta,
    cfg: BatchParityConfig,
    must_be_zero_params: Sequence[str] = (),
    zero_masks: Mapping[str, torch.Tensor] | None = None,
    s_sys_before: Mapping[str, torch.Tensor] | None = None,
    s_sys_after: Mapping[str, torch.Tensor] | None = None,
    s_sys_grads: Mapping[str, torch.Tensor | None] | None = None,
    init_exp_avg: Mapping[str, torch.Tensor] | None = None,
    init_exp_avg_sq: Mapping[str, torch.Tensor] | None = None,
    init_adamw_step: int = 0,
    ref_backend_tuple: tuple[Any, ...] = ("cpu", "fp32", "serial_b1"),
    cand_backend_tuple: tuple[Any, ...] = ("cpu", "fp32", "right_pad"),
) -> dict[str, Any]:
    """Certify ALL 6 Dot2API #58 criteria between serial B=1 and a candidate execution."""
    reasons: list[str] = []
    param_names = sorted(params.keys())
    if not param_names:
        raise ValueError("params must be non-empty")

    ref_keys = set(serial_grads.keys())
    cand_keys = set(cand_grads.keys())
    extra_ref = sorted(ref_keys - set(param_names))
    extra_cand = sorted(cand_keys - set(param_names))
    if extra_ref or extra_cand:
        reasons.append(f"grad/param key mismatch: extra_ref={extra_ref}, extra_cand={extra_cand}")

    must_zero_set = set(must_be_zero_params)
    ref_flat_parts: list[torch.Tensor] = []
    cand_flat_parts: list[torch.Tensor] = []
    layer_ref_parts: dict[str, list[torch.Tensor]] = defaultdict(list)
    layer_cand_parts: dict[str, list[torch.Tensor]] = defaultdict(list)
    zero_violations: list[str] = []
    zero_support_mismatches = 0
    zero_rule_checked_params = 0

    for name in param_names:
        shape = tuple(int(d) for d in params[name].shape)
        g_ref = serial_grads.get(name)
        g_cand = cand_grads.get(name)
        if g_ref is not None and tuple(int(d) for d in g_ref.shape) != shape:
            reasons.append(f"serial grad shape mismatch on {name}")
            continue
        if g_cand is not None and tuple(int(d) for d in g_cand.shape) != shape:
            reasons.append(f"cand grad shape mismatch on {name}")
            continue

        if cfg.require_none_matches_none and ((g_ref is None) != (g_cand is None)):
            zero_violations.append(f"None-ness mismatch on {name}: ref_none={g_ref is None}, cand_none={g_cand is None}")

        r_t = torch.zeros(shape, dtype=torch.float64) if g_ref is None else g_ref.detach().cpu().to(torch.float64)
        c_t = torch.zeros(shape, dtype=torch.float64) if g_cand is None else g_cand.detach().cpu().to(torch.float64)

        if not bool(torch.isfinite(r_t).all().item()) or not bool(torch.isfinite(c_t).all().item()):
            reasons.append(f"non-finite gradient on {name}")
        else:
            r_max = float(r_t.abs().max().item()) if r_t.numel() > 0 else 0.0
            c_max = float(c_t.abs().max().item()) if c_t.numel() > 0 else 0.0
            r_is_zero = r_max <= cfg.zero_grad_abs_tol
            c_is_zero = c_max <= cfg.zero_grad_abs_tol

            if name in must_zero_set:
                zero_rule_checked_params += 1
                if not r_is_zero:
                    zero_violations.append(f"must_be_zero param {name} non-zero in serial ref: max={r_max:.3e}")
                if not c_is_zero:
                    zero_violations.append(f"must_be_zero param {name} non-zero in cand: max={c_max:.3e}")

            if r_is_zero != c_is_zero:
                zero_rule_checked_params += 1
                zero_violations.append(
                    f"zero-grad rule mismatch on {name}: ref_zero={r_is_zero}(max={r_max:.3e}), "
                    f"cand_zero={c_is_zero}(max={c_max:.3e})"
                )
            elif r_is_zero and c_is_zero:
                zero_rule_checked_params += 1

            # Elementwise zero-mask checks (e.g., masked q_gate rows)
            if zero_masks is not None and name in zero_masks:
                zmask = zero_masks[name].detach().cpu().to(torch.bool)
                if tuple(int(d) for d in zmask.shape) != shape:
                    zero_violations.append(f"zero_mask shape mismatch on {name}")
                else:
                    rm_max = float(r_t[zmask].abs().max().item()) if bool(zmask.any().item()) else 0.0
                    cm_max = float(c_t[zmask].abs().max().item()) if bool(zmask.any().item()) else 0.0
                    if rm_max > cfg.zero_grad_abs_tol:
                        zero_violations.append(f"zero_mask violated in serial ref on {name}: max={rm_max:.3e}")
                    if cm_max > cfg.zero_grad_abs_tol:
                        zero_violations.append(f"zero_mask violated in cand on {name}: max={cm_max:.3e}")

            r_supp = r_t.abs() <= cfg.zero_grad_abs_tol
            c_supp = c_t.abs() <= cfg.zero_grad_abs_tol
            mm = int((r_supp != c_supp).sum().item())
            zero_support_mismatches += mm
            if cfg.strict_elementwise_zero_support and mm > 0:
                zero_violations.append(f"elementwise zero-support mismatch on {name}: count={mm}")

        ref_flat_parts.append(r_t.reshape(-1))
        cand_flat_parts.append(c_t.reshape(-1))
        lk = extract_layer_key(name)
        layer_ref_parts[lk].append(r_t.reshape(-1))
        layer_cand_parts[lk].append(c_t.reshape(-1))

    # Criterion 1 & 2: Global metrics
    ref_flat = torch.cat(ref_flat_parts)
    cand_flat = torch.cat(cand_flat_parts)
    gm = _vector_pair_metrics(ref_flat, cand_flat, norm_floor=cfg.norm_floor, zero_tol=cfg.zero_grad_abs_tol)

    crit_cos_ok = False
    crit_norm_ok = False
    if not gm["finite"]:
        reasons.append("global non-finite gradient detected")
    elif gm["zero_state"] == "BOTH_ZERO":
        crit_cos_ok = True
        crit_norm_ok = True
    elif gm["zero_state"] in ("MISMATCH_REF_ZERO", "MISMATCH_CAND_ZERO"):
        reasons.append(f"global zero-grad mismatch: {gm['zero_state']}")
    else:
        assert gm["cos_sim"] is not None and gm["norm_ratio"] is not None and gm["rel_l2_err"] is not None
        crit_cos_ok = gm["cos_sim"] >= cfg.cos_min
        if not crit_cos_ok:
            reasons.append(f"global cos_sim {gm['cos_sim']:.8f} < {cfg.cos_min:.8f}")
        nr_ok = abs(gm["norm_ratio"] - 1.0) <= cfg.norm_ratio_eps
        rl_ok = gm["rel_l2_err"] <= cfg.rel_l2_max
        crit_norm_ok = nr_ok and rl_ok
        if not nr_ok:
            reasons.append(f"global norm_ratio {gm['norm_ratio']:.8f} outside 1+-{cfg.norm_ratio_eps:.2e}")
        if not rl_ok:
            reasons.append(f"global rel_l2_err {gm['rel_l2_err']:.3e} > {cfg.rel_l2_max:.3e}")

    # Criterion 3: Per-layer discrepancy table
    per_layer_table: list[dict[str, Any]] = []
    crit_layer_ok = True
    for lk in sorted(layer_ref_parts.keys(), key=_layer_sort_key):
        lr_vec = torch.cat(layer_ref_parts[lk])
        lc_vec = torch.cat(layer_cand_parts[lk])
        lm = _vector_pair_metrics(
            lr_vec, lc_vec, norm_floor=cfg.layer_tiny_norm_floor, zero_tol=cfg.zero_grad_abs_tol
        )
        l_reasons: list[str] = []
        if not lm["finite"]:
            l_reasons.append("non-finite")
        elif lm["zero_state"] == "BOTH_ZERO":
            pass
        elif lm["zero_state"] in ("MISMATCH_REF_ZERO", "MISMATCH_CAND_ZERO"):
            l_reasons.append(lm["zero_state"])
        else:
            ref_n = lm["ref_norm"]
            max_abs = lm["max_abs_diff"]
            is_tiny = (ref_n is not None and ref_n <= cfg.layer_tiny_abs_tol) and (
                max_abs is not None and max_abs <= cfg.layer_tiny_abs_tol
            )
            if not is_tiny:
                if lm["cos_sim"] is None or lm["cos_sim"] < cfg.layer_cos_min:
                    l_reasons.append(f"cos={lm['cos_sim']} < {cfg.layer_cos_min}")
                if lm["norm_ratio"] is None or abs(lm["norm_ratio"] - 1.0) > cfg.layer_norm_ratio_eps:
                    l_reasons.append(f"norm_ratio={lm['norm_ratio']} outside 1+-{cfg.layer_norm_ratio_eps}")
                if lm["rel_l2_err"] is None or lm["rel_l2_err"] > cfg.layer_rel_l2_max:
                    l_reasons.append(f"rel_l2_err={lm['rel_l2_err']} > {cfg.layer_rel_l2_max}")
        l_ok = len(l_reasons) == 0
        if not l_ok:
            crit_layer_ok = False
            reasons.append(f"layer {lk} failed: {'; '.join(l_reasons)}")
        per_layer_table.append(
            {
                "layer": lk,
                "n_params": int(lr_vec.numel()),
                "ref_norm": lm["ref_norm"],
                "cand_norm": lm["cand_norm"],
                "norm_ratio": lm["norm_ratio"],
                "cos_sim": lm["cos_sim"],
                "rel_l2_err": lm["rel_l2_err"],
                "max_abs_diff": lm["max_abs_diff"],
                "zero_state": lm["zero_state"],
                "passed": l_ok,
                "failure_reasons": l_reasons,
            }
        )

    # Criterion 4: Exact zero-gradient rule (+ S_sys cache immutability)
    s_sys_report = _check_s_sys_cache_integrity(
        s_sys_before, s_sys_after, s_sys_grads, grad_abs_tol=cfg.s_sys_grad_abs_tol
    )
    if not s_sys_report["passed"]:
        zero_violations.extend(s_sys_report["reasons"])
    crit_zero_ok = len(zero_violations) == 0
    if not crit_zero_ok:
        reasons.extend(zero_violations)

    # Criterion 5: Exact target / mask byte identity + right-padding only
    target_mask_report = verify_target_and_mask_byte_identity(serial_examples, batched_meta, cfg=cfg)
    crit_bytes_ok = bool(target_mask_report["passed"])
    if not crit_bytes_ok:
        reasons.extend(target_mask_report["reasons"])

    # Criterion 6: Single-step AdamW parameter delta tolerance
    adamw_reasons: list[str] = []
    if gm["finite"]:
        ref_deltas = _single_step_adamw_deltas(
            params,
            serial_grads,
            cfg=cfg,
            init_exp_avg=init_exp_avg,
            init_exp_avg_sq=init_exp_avg_sq,
            init_step=init_adamw_step,
        )
        cand_deltas = _single_step_adamw_deltas(
            params,
            cand_grads,
            cfg=cfg,
            init_exp_avg=init_exp_avg,
            init_exp_avg_sq=init_exp_avg_sq,
            init_step=init_adamw_step,
        )
        d_ref_flat = torch.cat([ref_deltas[n].reshape(-1) for n in param_names])
        d_cand_flat = torch.cat([cand_deltas[n].reshape(-1) for n in param_names])
        am = _vector_pair_metrics(d_ref_flat, d_cand_flat, norm_floor=cfg.norm_floor, zero_tol=0.0)
        if not am["finite"]:
            adamw_reasons.append("non-finite AdamW delta")
        elif am["zero_state"] == "BOTH_ZERO":
            pass
        elif am["zero_state"] in ("MISMATCH_REF_ZERO", "MISMATCH_CAND_ZERO"):
            adamw_reasons.append(f"AdamW delta zero mismatch: {am['zero_state']}")
        else:
            if am["cos_sim"] is None or am["cos_sim"] < cfg.adamw_delta_cos_min:
                adamw_reasons.append(f"AdamW delta cos {am['cos_sim']} < {cfg.adamw_delta_cos_min}")
            if am["norm_ratio"] is None or abs(am["norm_ratio"] - 1.0) > cfg.adamw_delta_norm_ratio_eps:
                adamw_reasons.append(
                    f"AdamW delta norm_ratio {am['norm_ratio']} outside 1+-{cfg.adamw_delta_norm_ratio_eps}"
                )
            if am["rel_l2_err"] is None or am["rel_l2_err"] > cfg.adamw_delta_rel_l2_max:
                adamw_reasons.append(f"AdamW delta rel_l2_err {am['rel_l2_err']} > {cfg.adamw_delta_rel_l2_max}")
            if am["max_abs_diff"] is None or am["max_abs_diff"] > cfg.adamw_delta_max_abs:
                adamw_reasons.append(f"AdamW delta max_abs_diff {am['max_abs_diff']} > {cfg.adamw_delta_max_abs}")
    else:
        am = {
            "finite": False,
            "ref_norm": None,
            "cand_norm": None,
            "norm_ratio": None,
            "cos_sim": None,
            "rel_l2_err": None,
            "max_abs_diff": None,
            "zero_state": "NONFINITE",
        }
        adamw_reasons.append("skipped due to non-finite gradients")
    crit_adamw_ok = len(adamw_reasons) == 0
    if not crit_adamw_ok:
        reasons.extend(adamw_reasons)

    all_passed = (
        crit_cos_ok
        and crit_norm_ok
        and crit_layer_ok
        and crit_zero_ok
        and crit_bytes_ok
        and crit_adamw_ok
        and len(reasons) == 0
    )
    return {
        "spec_id": PARITY_STRICT_SPEC_ID,
        "factor_name": str(factor_name),
        "config_label": cfg.label,
        "ref_backend_tuple": [str(x) for x in ref_backend_tuple],
        "cand_backend_tuple": [str(x) for x in cand_backend_tuple],
        "passed": all_passed,
        "fallback_mode": "BATCHED_CACHED" if all_passed else "SERIAL_B1_UNCACHED",
        "criteria": {
            "1_global_cosine": {"passed": crit_cos_ok, "cos_sim": gm["cos_sim"], "min_required": cfg.cos_min},
            "2_global_norm_and_rel_l2": {
                "passed": crit_norm_ok,
                "ref_norm": gm["ref_norm"],
                "cand_norm": gm["cand_norm"],
                "norm_ratio": gm["norm_ratio"],
                "norm_ratio_eps": cfg.norm_ratio_eps,
                "rel_l2_err": gm["rel_l2_err"],
                "rel_l2_max": cfg.rel_l2_max,
                "max_abs_diff": gm["max_abs_diff"],
            },
            "3_per_layer_discrepancy": {
                "passed": crit_layer_ok,
                "n_layers": len(per_layer_table),
                "table": per_layer_table,
            },
            "4_exact_zero_gradient_rule": {
                "passed": crit_zero_ok,
                "checked_params": zero_rule_checked_params,
                "zero_support_mismatches_diag": zero_support_mismatches,
                "violations": zero_violations,
                "s_sys_cache_integrity": s_sys_report,
            },
            "5_target_and_mask_byte_identity": target_mask_report,
            "6_single_step_adamw_delta": {
                "passed": crit_adamw_ok,
                "ref_delta_norm": am["ref_norm"],
                "cand_delta_norm": am["cand_norm"],
                "norm_ratio": am["norm_ratio"],
                "cos_sim": am["cos_sim"],
                "rel_l2_err": am["rel_l2_err"],
                "max_abs_diff": am["max_abs_diff"],
                "reasons": adamw_reasons,
            },
        },
        "failure_reasons": reasons,
        "thresholds": asdict(cfg),
    }


def certify_factor_ladder_with_fallback(
    factors: Sequence[tuple[str, Callable[[], dict[str, Any]]]],
    *,
    serial_fallback_fn: Callable[[], Any] | None = None,
) -> dict[str, Any]:
    """Run each parity factor individually; fail closed to serial `B=1` on ANY failure.

    Each entry in `factors` is `(factor_name, runner)` where `runner()` returns a
    report dictionary produced by `certify_batch_vs_serial`. Any exception or failed
    criterion immediately triggers fail-closed fallback to `SERIAL_B1_UNCACHED`.
    """
    reports: list[dict[str, Any]] = []
    failed_factors: list[str] = []
    for name, fn in factors:
        try:
            rep = fn()
            if not isinstance(rep, dict) or "passed" not in rep:
                raise RuntimeError(f"factor {name} returned malformed report")
        except Exception as exc:
            rep = {
                "spec_id": PARITY_STRICT_SPEC_ID,
                "factor_name": str(name),
                "passed": False,
                "fallback_mode": "SERIAL_B1_UNCACHED",
                "failure_reasons": [f"exception: {type(exc).__name__}: {exc}"],
            }
        reports.append(rep)
        if not bool(rep.get("passed", False)):
            failed_factors.append(str(name))

    all_passed = len(reports) > 0 and len(failed_factors) == 0
    selected_mode: ExecutionMode = "BATCHED_CACHED" if all_passed else "SERIAL_B1_UNCACHED"
    fallback_triggered = not all_passed
    fallback_executed = False
    if fallback_triggered and serial_fallback_fn is not None:
        serial_fallback_fn()
        fallback_executed = True

    return {
        "spec_id": PARITY_STRICT_SPEC_ID,
        "all_passed": all_passed,
        "selected_mode": selected_mode,
        "fallback_triggered": fallback_triggered,
        "fallback_executed": fallback_executed,
        "failed_factors": failed_factors,
        "factor_reports": reports,
    }


def certify_or_fallback(
    *,
    cert_fn: Callable[[], dict[str, Any]],
    candidate_fn: Callable[[], Any],
    serial_fn: Callable[[], Any],
    uncached_batched_fn: Callable[[], Any] | None = None,
) -> tuple[ExecutionMode, Any, dict[str, Any]]:
    """Run parity cert; route to `BATCHED_CACHED`, `BATCHED_B4_UNCACHED` (when handler given), or `SERIAL_B1_UNCACHED`."""
    try:
        report = cert_fn()
        ok = bool(report.get("passed", False))
    except Exception as exc:
        report = {
            "spec_id": PARITY_STRICT_SPEC_ID,
            "passed": False,
            "fallback_mode": "SERIAL_B1_UNCACHED",
            "recommended_execution_mode": "SERIAL_B1_UNCACHED",
            "failure_reasons": [f"cert_exception: {type(exc).__name__}: {exc}"],
        }
        ok = False
    if ok:
        return "BATCHED_CACHED", candidate_fn(), report
    rec_mode = report.get("recommended_execution_mode", report.get("recommended_mode"))
    if (
        uncached_batched_fn is not None
        and rec_mode == "BATCHED_B4_UNCACHED"
        and bool(report.get("c1_to_c5_passed", False))
    ):
        return "BATCHED_B4_UNCACHED", uncached_batched_fn(), report
    return "SERIAL_B1_UNCACHED", serial_fn(), report


# ---------------------------------------------------------------------------
# Minimal Self-Contained Hybrid Right-Pad + S_sys Cache Harness for Verification
# ---------------------------------------------------------------------------

class _TinyBlock(nn.Module):
    """Minimal causal attention block mirroring frozen base + prefix-latched LoRA delta."""

    def __init__(self, d_model: int) -> None:
        super().__init__()
        self.base_q = nn.Linear(d_model, d_model, bias=False)
        self.base_k = nn.Linear(d_model, d_model, bias=False)
        self.base_v = nn.Linear(d_model, d_model, bias=False)
        self.base_o = nn.Linear(d_model, d_model, bias=False)
        for mod in (self.base_q, self.base_k, self.base_v, self.base_o):
            mod.weight.requires_grad_(False)
        # Trainable adapter deltas gated identically to EMFFBypassLatch (False on S_sys prefix)
        self.proj_q = nn.Linear(d_model, d_model, bias=False)
        self.proj_k = nn.Linear(d_model, d_model, bias=False)
        self.proj_v = nn.Linear(d_model, d_model, bias=False)
        self.proj_o = nn.Linear(d_model, d_model, bias=False)
        self.register_buffer("q_gate_mask", torch.ones(d_model, dtype=torch.bool))
        # Simulate static masked dead rows (like `q_gate` rows on layers 0..N-1)
        self.q_gate_mask[-d_model // 4 :] = False

    def forward(
        self,
        x: torch.Tensor,
        *,
        active_gate_mask: torch.Tensor | None = None,
        k_prefix: torch.Tensor | None = None,
        v_prefix: torch.Tensor | None = None,
        return_kv: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor | None, torch.Tensor | None]:
        bsz, seq_len, d = x.shape
        if active_gate_mask is None:
            gate = torch.ones((bsz, seq_len, 1), dtype=torch.bool, device=x.device)
        else:
            gate = active_gate_mask.to(dtype=torch.bool, device=x.device).unsqueeze(-1)

        dq = self.proj_q(x)
        # Apply static gate mask so masked output rows receive exact zero grad
        dq = torch.where(self.q_gate_mask.view(1, 1, d) & gate, dq, torch.zeros_like(dq))
        q = self.base_q(x) + dq
        k_cur = self.base_k(x) + torch.where(gate, self.proj_k(x), torch.zeros_like(x))
        v_cur = self.base_v(x) + torch.where(gate, self.proj_v(x), torch.zeros_like(x))

        if k_prefix is not None and v_prefix is not None:
            k_all = torch.cat([k_prefix.detach(), k_cur], dim=1)
            v_all = torch.cat([v_prefix.detach(), v_cur], dim=1)
            p_len = int(k_prefix.shape[1])
        else:
            k_all = k_cur
            v_all = v_cur
            p_len = 0

        scores = torch.matmul(q, k_all.transpose(-1, -2)) / math.sqrt(float(d))
        total_len = p_len + seq_len
        q_pos = torch.arange(p_len, total_len, device=x.device).unsqueeze(1)
        k_pos = torch.arange(total_len, device=x.device).unsqueeze(0)
        causal_mask = k_pos > q_pos
        scores = scores.masked_fill(causal_mask.unsqueeze(0), -1e9)
        attn = F.softmax(scores, dim=-1)
        ctx = torch.matmul(attn, v_all)
        o_out = self.base_o(ctx) + torch.where(gate, self.proj_o(ctx), torch.zeros_like(ctx))
        out = x + o_out
        if return_kv:
            return out, k_all, v_all
        return out, None, None


class TinyHybridParityModel(nn.Module):
    """Lightweight CPU causal attention model with immutable `S_sys` KV prefix & masked rows."""

    def __init__(self, vocab_size: int = 32, d_model: int = 16, n_layers: int = 4) -> None:
        super().__init__()
        self.embed = nn.Embedding(vocab_size, d_model)
        self.layers = nn.ModuleList([_TinyBlock(d_model) for _ in range(n_layers)])
        self.lm_head = nn.Linear(d_model, vocab_size, bias=False)
        # Freeze embedding & lm_head to mirror LoRA-only trainable subset with zero-grad params
        self.embed.weight.requires_grad_(False)
        self.lm_head.weight.requires_grad_(False)

    def prefill_s_sys(self, prefix_ids: torch.Tensor) -> dict[str, torch.Tensor]:
        """Compute detached immutable `S_sys` KV cache for `[1, S_sys_len]` with adapter latched OFF."""
        with torch.no_grad():
            h = self.embed(prefix_ids)
            off = torch.zeros(prefix_ids.shape, dtype=torch.bool, device=prefix_ids.device)
            cache: dict[str, torch.Tensor] = {}
            for i, blk in enumerate(self.layers):
                h, k, v = blk(h, active_gate_mask=off, return_kv=True)
                assert k is not None and v is not None
                cache[f"layers.{i}.k"] = k.detach().clone()
                cache[f"layers.{i}.v"] = v.detach().clone()
            return cache

    def forward_logits(
        self,
        input_ids: torch.Tensor,
        *,
        active_gate_mask: torch.Tensor | None = None,
        s_sys_cache: Mapping[str, torch.Tensor] | None = None,
    ) -> torch.Tensor:
        h = self.embed(input_ids)
        bsz = int(input_ids.shape[0])
        for i, blk in enumerate(self.layers):
            if s_sys_cache is not None:
                kp = s_sys_cache[f"layers.{i}.k"].repeat_interleave(bsz, dim=0).contiguous()
                vp = s_sys_cache[f"layers.{i}.v"].repeat_interleave(bsz, dim=0).contiguous()
            else:
                kp, vp = None, None
            h, _, _ = blk(
                h,
                active_gate_mask=active_gate_mask,
                k_prefix=kp,
                v_prefix=vp,
                return_kv=False,
            )
        return self.lm_head(h)


def _compute_masked_seq_ce(
    logits: torch.Tensor,
    target_ids: torch.Tensor,
    loss_mask: torch.Tensor,
) -> torch.Tensor:
    """Compute weighted FP32 token CE ignoring masked padding positions."""
    bsz, seq_len, vocab = logits.shape
    ce = F.cross_entropy(
        logits.reshape(bsz * seq_len, vocab),
        target_ids.reshape(bsz * seq_len),
        ignore_index=-100,
        reduction="none",
    ).reshape(bsz, seq_len)
    return (ce * loss_mask.to(ce.dtype)).sum()


def build_live_host_parity_config(
    dtype: torch.dtype,
    *,
    s_sys_len: int = 0,
) -> tuple[BatchParityConfig, float, float]:
    """Return `(BatchParityConfig, logit_max_abs_tol, loss_max_abs_tol)` calibrated to `dtype`.

    Matches Dot #58 / #59 live-host thresholds:
    - BF16: grad cos >= 0.999, FP32 answer-logit max abs <= 0.25, loss abs <= 0.05.
    - FP32/FP64: grad cos >= 0.9999, FP32 answer-logit max abs <= 1e-4, loss abs <= 1e-5.
    """
    if dtype == torch.bfloat16:
        cfg = BatchParityConfig(
            label="live_bf16_strict",
            cos_min=0.999,
            norm_ratio_eps=2e-2,
            rel_l2_max=5e-2,
            layer_cos_min=0.995,
            layer_norm_ratio_eps=5e-2,
            layer_rel_l2_max=1e-1,
            layer_tiny_abs_tol=1e-5,
            zero_grad_abs_tol=0.0,
            s_sys_grad_abs_tol=0.0,
            s_sys_len=s_sys_len,
            adamw_delta_cos_min=0.999,
            adamw_delta_norm_ratio_eps=2e-2,
            adamw_delta_rel_l2_max=5e-2,
            adamw_delta_max_abs=5e-5,
        )
        return cfg, 0.25, 0.05
    cfg = BatchParityConfig(
        label="live_fp32_strict",
        cos_min=0.9999,
        norm_ratio_eps=1e-3,
        rel_l2_max=1e-3,
        layer_cos_min=0.999,
        layer_norm_ratio_eps=5e-3,
        layer_rel_l2_max=5e-3,
        layer_tiny_abs_tol=1e-7,
        zero_grad_abs_tol=0.0,
        s_sys_grad_abs_tol=0.0,
        s_sys_len=s_sys_len,
        adamw_delta_cos_min=0.9999,
        adamw_delta_norm_ratio_eps=1e-3,
        adamw_delta_rel_l2_max=1e-3,
        adamw_delta_max_abs=5e-6,
    )
    return cfg, 1e-4, 1e-5


def _greedy_fork_vs_uncached_serial_check(
    bundle: Any,
    view: Any,
    *,
    gate_mode: Literal["frozen", "prefix_latched"],
    max_logit_tol: float,
) -> dict[str, Any]:
    """Check prefix-cache immutability & greedy decode argmax parity vs uncached serial B=1."""
    from research.stage20_rcg_rnd.lora_cache_s20 import (
        ModalityGateState,
        _extract_cache,
        _forward_accepts_cache_kw,
        _forward_accepts_logits_to_keep_kw,
        _get_text_config,
        _resolve_full_attn_layers,
        build_causal_gate_mask,
        clone_s20_session_cache,
        modality_gate_context,
        prefill_parent_page_s20,
        verify_parent_intact,
    )

    model = bundle.model
    dev = bundle.device
    dt = bundle.dtype
    p_ids = [int(x) for x in view.p_ids]
    sig_ids = [int(x) for x in view.sig_ids]
    s_ids = [int(x) for x in view.s_ids]
    max_new_tokens = max(1, len(view.target_ids))

    with torch.no_grad():
        parent = prefill_parent_page_s20(
            model,
            prefix_ids=p_ids,
            signal_embeds=None,
            signal_text_ids=sig_ids,
            page_sha256="live_host_parity_page",
            state_sha256=str(getattr(view, "state_sha256", "live_host_parity_state")),
            device=dev,
            dtype=dt,
            gate_mode=gate_mode,
        )
        parent_intact_pre = bool(verify_parent_intact(parent))

        text_cfg = _get_text_config(model)
        full_attn_layers = _resolve_full_attn_layers(model)
        fork_cache = clone_s20_session_cache(
            parent.cache,
            text_config=text_cfg,
            full_attn_layers=full_attn_layers,
        )
        use_cache_kw = _forward_accepts_cache_kw(model)
        ltk_kw = {"logits_to_keep": 1} if _forward_accepts_logits_to_keep_kw(model) else {}
        embed_layer = model.get_input_embeddings()

        s_emb = embed_layer(torch.tensor([s_ids], dtype=torch.long, device=dev)).to(dtype=dt)
        suf_len = int(s_emb.shape[1])
        total_len = int(parent.parent_seq_len) + suf_len
        attn_mask = torch.ones((1, total_len), dtype=torch.long, device=dev)
        pos_ids = torch.arange(int(parent.parent_seq_len), total_len, dtype=torch.long, device=dev).unsqueeze(0)

        if gate_mode == "frozen":
            gate_suf = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
            gate_step = gate_suf
        else:
            prev_l = torch.tensor([bool(parent.gate_latched)], dtype=torch.bool, device=dev)
            gate_suf, new_l = build_causal_gate_mask(
                gate_mode,
                batch_size=1,
                seq_len=suf_len,
                signal_token_mask=torch.zeros((1, suf_len), dtype=torch.bool, device=dev),
                prev_latched=prev_l,
                device=dev,
            )
            gate_step, _ = build_causal_gate_mask(
                gate_mode,
                batch_size=1,
                seq_len=1,
                signal_token_mask=torch.zeros((1, 1), dtype=torch.bool, device=dev),
                prev_latched=new_l,
                device=dev,
            )

        c_kw = {"cache": fork_cache} if use_cache_kw else {"past_key_values": fork_cache}
        with modality_gate_context(gate_suf):
            out = model(
                inputs_embeds=s_emb,
                attention_mask=attn_mask,
                position_ids=pos_ids,
                **c_kw,
                use_cache=True,
                return_dict=True,
                **ltk_kw,
            )

        cached_gen_ids: list[int] = []
        cached_step_logits: list[torch.Tensor] = []
        cur_logits = out.logits[0, -1, :].to(dtype=torch.float32)
        past = _extract_cache(out)
        cur_len = total_len
        for step_i in range(max_new_tokens):
            cached_step_logits.append(cur_logits.detach().cpu())
            next_id = int(torch.argmax(cur_logits).item())
            cached_gen_ids.append(next_id)
            if step_i + 1 >= max_new_tokens:
                break
            nxt_t = torch.tensor([[next_id]], dtype=torch.long, device=dev)
            step_mask = torch.ones((1, cur_len + 1), dtype=torch.long, device=dev)
            step_pos = torch.tensor([[cur_len]], dtype=torch.long, device=dev)
            sc_kw = {"cache": past} if use_cache_kw else {"past_key_values": past}
            with modality_gate_context(gate_step):
                step_out = model(
                    input_ids=nxt_t,
                    attention_mask=step_mask,
                    position_ids=step_pos,
                    **sc_kw,
                    use_cache=True,
                    return_dict=True,
                    **ltk_kw,
                )
            past = _extract_cache(step_out)
            cur_len += 1
            cur_logits = step_out.logits[0, -1, :].to(dtype=torch.float32)

        parent_intact_post = bool(verify_parent_intact(parent))
        parent_intact = bool(parent_intact_pre and parent_intact_post)

        # Uncached serial B=1 teacher-forced continuation along cached_gen_ids
        p_emb = embed_layer(torch.tensor([p_ids], dtype=torch.long, device=dev)).to(dtype=dt)
        sig_emb = embed_layer(torch.tensor([sig_ids], dtype=torch.long, device=dev)).to(dtype=dt)
        cur_emb = torch.cat([p_emb, sig_emb, s_emb], dim=1)
        uncached_argmax_ids: list[int] = []
        max_step_logit_diff = 0.0
        min_top1_top2_margin = float("inf")
        nonfinite_detected = False
        margin_tie_flips: list[dict[str, Any]] = []
        argmax_margin_aware_ok = True
        bf16_tie_tol = 2.0 * float(max_logit_tol)

        for step_i, cid in enumerate(cached_gen_ids):
            seq_len = int(cur_emb.shape[1])
            u_attn = torch.ones((1, seq_len), dtype=torch.long, device=dev)
            u_pos = torch.arange(seq_len, dtype=torch.long, device=dev).unsqueeze(0)
            if gate_mode == "frozen":
                g_u = ModalityGateState(mode="frozen", gate_mask=None, clean_bypass=True)
            else:
                sm = torch.zeros((1, seq_len), dtype=torch.bool, device=dev)
                sm[0, len(p_ids) : len(p_ids) + len(sig_ids)] = True
                g_u, _ = build_causal_gate_mask(
                    gate_mode,
                    batch_size=1,
                    seq_len=seq_len,
                    signal_token_mask=sm,
                    device=dev,
                )
            with modality_gate_context(g_u):
                u_out = model(
                    inputs_embeds=cur_emb,
                    attention_mask=u_attn,
                    position_ids=u_pos,
                    use_cache=False,
                    return_dict=True,
                    **ltk_kw,
                )
            u_logits = u_out.logits[0, -1, :].to(dtype=torch.float32).detach().cpu()
            c_logits = cached_step_logits[step_i]
            if not (bool(torch.isfinite(u_logits).all().item()) and bool(torch.isfinite(c_logits).all().item())):
                nonfinite_detected = True
                break
            diff = float((c_logits - u_logits).abs().max().item())
            max_step_logit_diff = max(max_step_logit_diff, diff)
            top2 = torch.topk(u_logits, k=min(2, int(u_logits.numel())))
            unc_top1_id = int(top2.indices[0].item())
            uncached_argmax_ids.append(unc_top1_id)
            unc_top1_val = float(top2.values[0].item())
            if int(top2.values.numel()) >= 2:
                margin = float((top2.values[0] - top2.values[1]).item())
                min_top1_top2_margin = min(min_top1_top2_margin, margin)
            else:
                margin = float("inf")
            top1_gap = max(0.0, unc_top1_val - float(u_logits[cid].item()))

            if cid != unc_top1_id:
                if (
                    dt == torch.bfloat16
                    and diff <= float(max_logit_tol)
                    and margin <= bf16_tie_tol
                    and top1_gap <= bf16_tie_tol
                ):
                    margin_tie_flips.append(
                        {
                            "step": int(step_i),
                            "cached_id": int(cid),
                            "uncached_id": int(unc_top1_id),
                            "top1_top2_margin": _safe_float(margin),
                            "top1_gap": _safe_float(top1_gap),
                            "step_max_logit_diff": _safe_float(diff),
                            "tie_tol_threshold": _safe_float(bf16_tie_tol),
                        }
                    )
                else:
                    argmax_margin_aware_ok = False

            if step_i + 1 < len(cached_gen_ids):
                nxt_emb = embed_layer(torch.tensor([[cid]], dtype=torch.long, device=dev)).to(dtype=dt)
                cur_emb = torch.cat([cur_emb, nxt_emb], dim=1)

    argmax_exact = (not nonfinite_detected) and (cached_gen_ids == uncached_argmax_ids)
    argmax_gate_ok = (not nonfinite_detected) and bool(argmax_margin_aware_ok)
    logit_ok = (not nonfinite_detected) and (max_step_logit_diff <= float(max_logit_tol))
    reasons: list[str] = []
    if not parent_intact:
        reasons.append("prefix_cache_mutated_during_fork_decode")
    if nonfinite_detected:
        reasons.append("nonfinite_logits_in_prefix_cache_check")
    if not argmax_gate_ok:
        reasons.append(f"decode_argmax_mismatch: cached={cached_gen_ids} vs uncached={uncached_argmax_ids}")
    if not logit_ok:
        reasons.append(f"prefix_cache_max_logit_diff {max_step_logit_diff:.6e} > tol {float(max_logit_tol):.6e}")

    return {
        "checked": True,
        "skipped": False,
        "passed": len(reasons) == 0,
        "query_id": str(getattr(view, "query_id", "view_0")),
        "parent_cache_sha256": str(parent.cache_sha256),
        "parent_cache_intact": parent_intact,
        "cached_gen_ids": cached_gen_ids,
        "uncached_argmax_ids": uncached_argmax_ids,
        "argmax_exact_match": bool(argmax_exact),
        "argmax_margin_aware_passed": bool(argmax_gate_ok),
        "margin_tie_flips": margin_tie_flips,
        "n_margin_tie_flips": int(len(margin_tie_flips)),
        "bf16_margin_tie_tol": float(bf16_tie_tol),
        "max_step_logit_abs_diff": _safe_float(max_step_logit_diff),
        "min_top1_top2_margin": (
            _safe_float(min_top1_top2_margin) if math.isfinite(min_top1_top2_margin) else None
        ),
        "tol": float(max_logit_tol),
        "reasons": reasons,
    }


def certify_live_host_batch_vs_serial_6criterion(
    bundle: Any,
    views: Sequence[Any],
    *,
    batch_size: int = 4,
    gate_mode: Literal["frozen", "prefix_latched"] = "prefix_latched",
    verify_prefix_cache: bool = True,
    cfg: BatchParityConfig | None = None,
    logit_max_abs_tol: float | None = None,
    loss_max_abs_tol: float | None = None,
    backend_tuple: Mapping[str, Any] | Any | None = None,
) -> dict[str, Any]:
    """Certify ALL 6 Dot #58/#59 criteria on a REAL loaded `S20HostBundle` (live CUDA BF16 or CPU mock).

    Compares the exact uncached serial `B=1` reference (`micro_batch_size=1, use_cache=False`,
    zero padding) against the exact right-padded batched `B=batch_size` candidate on identical
    cloned LoRA weights (including `P0ActLoRALinear`, `ActiveOnlyQProjLoRA`, `S20PrefixLatchedLoRALinear`,
    `S22R2PrefixLatchedLoRALinear`, and FP32-fused SwiGLU adapters), injects an ephemeral deterministic
    nonzero `lora_B` probe (`seed=22141, std=1e-3`) if all B tensors are identically zero at entry so
    `lora_A` receives genuine non-zero gradients across every adapter, optionally verifies immutable
    prefix-cache fork decode parity, and restores the exact original LoRA weights, gradients, and
    training mode on exit (verified by `lora_sha_after == lora_sha_before`).
    """
    from research.stage20_rcg_rnd.lora_cache_s20 import (
        _forward_accepts_logits_to_keep_kw,
        build_causal_gate_mask,
        hash_lora_snapshot,
        modality_gate_context,
    )

    if gate_mode not in ("frozen", "prefix_latched"):
        raise ValueError(f"Unsupported gate_mode={gate_mode!r}; expected 'frozen' or 'prefix_latched'")
    bsz = int(batch_size)
    if bsz < 1:
        raise ValueError(f"batch_size must be >= 1, got {bsz}")
    if len(views) < bsz:
        raise ValueError(f"len(views)={len(views)} must be >= batch_size={bsz}")

    sel_views = list(views[:bsz])
    model = bundle.model
    tokenizer = bundle.tokenizer
    dev = bundle.device
    dt = bundle.dtype

    # Resolve backend_tuple provenance for Q1->Q6 bridge
    bt_obj: Any = None
    if backend_tuple is not None:
        if hasattr(backend_tuple, "to_dict"):
            bt_obj = backend_tuple
            bt_dict = dict(backend_tuple.to_dict())
        elif isinstance(backend_tuple, Mapping):
            bt_dict = dict(backend_tuple)
        else:
            raise TypeError(f"Unsupported backend_tuple type: {type(backend_tuple).__name__}")
    else:
        from research.stage22_l4_engine.l4_accel_primitives import lock_backend_tuple

        bt_obj = lock_backend_tuple(dev)
        bt_dict = bt_obj.to_dict()
    bt_sha256 = (
        str(bt_obj.digest_sha256())
        if bt_obj is not None and hasattr(bt_obj, "digest_sha256")
        else sha256_bytes(json.dumps(bt_dict, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8"))
    )
    abi_sha256 = (
        str(bt_obj.compute_abi_sha256(dtype=str(dt)))
        if bt_obj is not None and hasattr(bt_obj, "compute_abi_sha256")
        else None
    )

    named_lora = collect_unified_lora_params(model)
    if not named_lora:
        raise ValueError(
            "bundle.model has no Stage 20/22 LoRA parameters injected; call inject_*_lora before certification"
        )

    orig_lora_snap = snapshot_unified_lora_weights(model)
    lora_sha_before = hash_lora_snapshot(orig_lora_snap)
    orig_training = bool(model.training)
    orig_grads = {name: (p.grad.detach().clone() if p.grad is not None else None) for name, p in named_lora}

    # Build exact elementwise zero masks for any full-dim gate-isolated LoRA adapters
    zero_masks = build_unified_lora_zero_masks(model, orig_lora_snap)

    # F1 Nonzero lora_B Probe: if all B-side tensors are identically zero at fresh init,
    # deterministically perturb them (seed=22141, std=1e-3) for certification only, and
    # strictly restore orig_lora_snap in finally (verified by lora_sha_after == lora_sha_before).
    b_params = [(name, p) for name, p in named_lora if _is_lora_b_param_name(name)]
    all_lora_b_zero = bool(b_params) and all(
        float(orig_lora_snap[name].abs().max().item()) == 0.0
        for name, _ in b_params
        if orig_lora_snap[name].numel() > 0
    )
    cert_lora_snap = {name: t.clone() for name, t in orig_lora_snap.items()}
    perturbation_applied = False
    if all_lora_b_zero:
        probe_gen = torch.Generator(device="cpu").manual_seed(NONZERO_LORA_B_PROBE_SEED)
        for name, p in b_params:
            pert = torch.empty(p.shape, dtype=torch.float32).normal_(
                mean=0.0,
                std=NONZERO_LORA_B_PROBE_STD,
                generator=probe_gen,
            )
            if name in zero_masks:
                pert[zero_masks[name]] = 0.0
            cert_lora_snap[name] = pert.to(dtype=p.dtype)
        perturbation_applied = True
    nonzero_lora_b_probe = bool(b_params) and any(
        float(cert_lora_snap[name].abs().max().item()) > 0.0
        for name, _ in b_params
        if cert_lora_snap[name].numel() > 0
    )
    param_dict = {name: cert_lora_snap[name].detach().cpu().to(torch.float32).clone() for name, _ in named_lora}

    # Prepare canonical per-example unpadded sequences (strictly matching forward_s22a_tf_logits)
    serial_examples: list[ExampleSequenceMeta] = []
    full_ids_list: list[list[int]] = []
    k_lens: list[int] = []
    min_p_len: int | None = None
    for i, v in enumerate(sel_views):
        k_i = len(v.target_ids)
        if len(v.gold_prefix_ids) != k_i - 1 or len(v.weights) != k_i:
            raise ValueError(
                f"View[{i}] ({getattr(v, 'query_id', i)}) malformed lengths: "
                f"k={k_i}, gold_prefix={len(v.gold_prefix_ids)}, weights={len(v.weights)}"
            )
        p_l = [int(x) for x in v.p_ids]
        sig_l = [int(x) for x in v.sig_ids]
        s_l = [int(x) for x in v.s_ids]
        gp_l = [int(x) for x in v.gold_prefix_ids]
        full_i = p_l + sig_l + s_l + gp_l
        l_i = len(full_i)
        if l_i < k_i:
            raise ValueError(f"View[{i}] sequence length {l_i} < target length {k_i}")
        min_p_len = len(p_l) if min_p_len is None else min(min_p_len, len(p_l))
        tgt_i = [-100] * (l_i - k_i) + [int(x) for x in v.target_ids]
        msk_i = [0.0] * (l_i - k_i) + [float(w) / float(bsz) for w in v.weights]
        sig_i = [False] * len(p_l) + [True] * len(sig_l) + [False] * (len(s_l) + len(gp_l))
        serial_examples.append(
            ExampleSequenceMeta(
                example_id=str(getattr(v, "query_id", f"view_{i:02d}")),
                input_ids=torch.tensor(full_i, dtype=torch.long),
                target_ids=torch.tensor(tgt_i, dtype=torch.long),
                loss_mask=torch.tensor(msk_i, dtype=torch.float32),
                attention_mask=torch.ones(l_i, dtype=torch.long),
                signal_mask=torch.tensor(sig_i, dtype=torch.bool),
            )
        )
        full_ids_list.append(full_i)
        k_lens.append(k_i)

    s_sys_len = int(min_p_len or 0)
    default_cfg, default_logit_tol, default_loss_tol = build_live_host_parity_config(dt, s_sys_len=s_sys_len)
    eff_cfg = cfg if cfg is not None else default_cfg
    eff_logit_tol = float(logit_max_abs_tol) if logit_max_abs_tol is not None else default_logit_tol
    eff_loss_tol = float(loss_max_abs_tol) if loss_max_abs_tol is not None else default_loss_tol

    # Build right-padded batch tensors [B, L_max]
    l_max = max(len(seq) for seq in full_ids_list)
    raw_pad = getattr(tokenizer, "pad_token_id", None)
    if raw_pad is None:
        raw_pad = getattr(tokenizer, "eos_token_id", None)
    pad_id = int(raw_pad) if raw_pad is not None else 0

    b_in = torch.full((bsz, l_max), pad_id, dtype=torch.long)
    b_tgt = torch.full((bsz, l_max), -100, dtype=torch.long)
    b_msk = torch.zeros((bsz, l_max), dtype=torch.float32)
    b_attn = torch.zeros((bsz, l_max), dtype=torch.long)
    b_sig = torch.zeros((bsz, l_max), dtype=torch.bool)
    for i, ex in enumerate(serial_examples):
        l_i = int(ex.input_ids.shape[0])
        b_in[i, :l_i] = ex.input_ids
        b_tgt[i, :l_i] = ex.target_ids
        b_msk[i, :l_i] = ex.loss_mask
        b_attn[i, :l_i] = ex.attention_mask
        b_sig[i, :l_i] = ex.signal_mask

    batched_meta = BatchedSequenceMeta(
        example_ids=tuple(ex.example_id for ex in serial_examples),
        input_ids=b_in,
        target_ids=b_tgt,
        loss_mask=b_msk,
        attention_mask=b_attn,
        signal_mask=b_sig,
        target_aligned_to_seq=True,
    )

    accepts_ltk = _forward_accepts_logits_to_keep_kw(model)
    gc_enabled_by_cert = False
    was_gc = (
        bool(getattr(model, "is_activation_checkpointing", False))
        if hasattr(model, "is_activation_checkpointing")
        else bool(getattr(model, "is_gradient_checkpointing", False))
    )

    try:
        model.eval()
        embed_layer = model.get_input_embeddings()

        if dev.type == "cuda" and not was_gc:
            if hasattr(model, "activation_checkpointing_enable"):
                model.activation_checkpointing_enable(activation_checkpointing_kwargs={"use_reentrant": False})
                gc_enabled_by_cert = True
                model.train(True)
            elif hasattr(model, "gradient_checkpointing_enable"):
                model.gradient_checkpointing_enable(gradient_checkpointing_kwargs={"use_reentrant": False})
                gc_enabled_by_cert = True
                model.train(True)

        # ------------------------------------------------------------------
        # A. Exact Uncached Serial B=1 Reference (zero padding, use_cache=False)
        # ------------------------------------------------------------------
        load_unified_lora_weights(model, cert_lora_snap)
        for _, p in named_lora:
            p.grad = None

        serial_logits_cpu: list[torch.Tensor] = []
        serial_loss_val = 0.0
        for i, ex in enumerate(serial_examples):
            k_i = k_lens[i]
            l_i = int(ex.input_ids.shape[0])
            with torch.no_grad():
                seq_emb = embed_layer(ex.input_ids.unsqueeze(0).to(device=dev)).to(dtype=dt)
            attn_1 = torch.ones((1, l_i), dtype=torch.long, device=dev)
            pos_1 = torch.arange(l_i, dtype=torch.long, device=dev).unsqueeze(0)
            sig_1 = ex.signal_mask.unsqueeze(0).to(device=dev)
            g_1, _ = build_causal_gate_mask(
                gate_mode,
                batch_size=1,
                seq_len=l_i,
                signal_token_mask=sig_1,
                device=dev,
            )
            ltk_kw = {"logits_to_keep": k_i} if accepts_ltk else {}
            with modality_gate_context(g_1):
                out_1 = model(
                    inputs_embeds=seq_emb,
                    attention_mask=attn_1,
                    position_ids=pos_1,
                    use_cache=False,
                    return_dict=True,
                    **ltk_kw,
                )
                logits_kv = out_1.logits[0, -k_i:, :].to(dtype=torch.float32)
                serial_logits_cpu.append(logits_kv.detach().cpu())
                tgt_k = ex.target_ids[-k_i:].to(device=dev)
                w_k = ex.loss_mask[-k_i:].to(device=dev, dtype=torch.float32)
                loss_i = torch.sum(w_k * F.cross_entropy(logits_kv, tgt_k, reduction="none"))
                serial_loss_val += float(loss_i.detach().item())
                if loss_i.requires_grad:
                    loss_i.backward()
            del out_1, logits_kv, loss_i, seq_emb

        serial_grads = {name: (p.grad.detach().cpu().clone() if p.grad is not None else None) for name, p in named_lora}

        # ------------------------------------------------------------------
        # B. Exact Right-Padded Batched B=batch_size Candidate (identical LoRA)
        # ------------------------------------------------------------------
        load_unified_lora_weights(model, cert_lora_snap)
        for _, p in named_lora:
            p.grad = None

        starts = [int(ex.input_ids.shape[0]) - k_lens[i] for i, ex in enumerate(serial_examples)]
        min_start = min(starts)
        keep_b = l_max - min_start
        with torch.no_grad():
            b_emb = embed_layer(b_in.to(device=dev)).to(dtype=dt)
        b_attn_dev = b_attn.to(device=dev)
        b_pos_dev = torch.arange(l_max, dtype=torch.long, device=dev).unsqueeze(0).expand(bsz, -1).contiguous()
        b_sig_dev = b_sig.to(device=dev)
        g_b, _ = build_causal_gate_mask(
            gate_mode,
            batch_size=bsz,
            seq_len=l_max,
            signal_token_mask=b_sig_dev,
            device=dev,
        )
        ltk_b_kw = {"logits_to_keep": keep_b} if accepts_ltk else {}
        eff_min_start = min_start if accepts_ltk else 0
        with modality_gate_context(g_b):
            out_b = model(
                inputs_embeds=b_emb,
                attention_mask=b_attn_dev,
                position_ids=b_pos_dev,
                use_cache=False,
                return_dict=True,
                **ltk_b_kw,
            )

            batched_logits_cpu: list[torch.Tensor] = []
            batch_loss_t = torch.zeros((), dtype=torch.float32, device=dev)
            for i, ex in enumerate(serial_examples):
                l_i = int(ex.input_ids.shape[0])
                k_i = k_lens[i]
                rel_s = (l_i - k_i) - eff_min_start
                rel_e = l_i - eff_min_start
                logits_i = out_b.logits[i, rel_s:rel_e, :].to(dtype=torch.float32)
                batched_logits_cpu.append(logits_i.detach().cpu())
                tgt_k = ex.target_ids[-k_i:].to(device=dev)
                w_k = ex.loss_mask[-k_i:].to(device=dev, dtype=torch.float32)
                batch_loss_t = batch_loss_t + torch.sum(w_k * F.cross_entropy(logits_i, tgt_k, reduction="none"))

            batched_loss_val = float(batch_loss_t.detach().item())
            if batch_loss_t.requires_grad:
                batch_loss_t.backward()
        del out_b, batch_loss_t, b_emb

        if gc_enabled_by_cert:
            model.eval()
            if hasattr(model, "activation_checkpointing_disable"):
                model.activation_checkpointing_disable()
            elif hasattr(model, "gradient_checkpointing_disable"):
                model.gradient_checkpointing_disable()
            gc_enabled_by_cert = False

        cand_grads = {name: (p.grad.detach().cpu().clone() if p.grad is not None else None) for name, p in named_lora}

        # ------------------------------------------------------------------
        # C. Evaluate Core Criteria (bytes, grads, per-layer, zero-grad, AdamW)
        # ------------------------------------------------------------------
        core_cert = certify_batch_vs_serial(
            factor_name=f"live_host_right_pad_b{bsz}_{str(dt).replace('torch.', '')}",
            serial_grads=serial_grads,
            cand_grads=cand_grads,
            params=param_dict,
            serial_examples=serial_examples,
            batched_meta=batched_meta,
            cfg=eff_cfg,
            zero_masks=zero_masks,
            ref_backend_tuple=(str(dev), str(dt), "serial_b1_uncached"),
            cand_backend_tuple=(str(dev), str(dt), f"right_pad_b{bsz}_uncached"),
        )

        # Criterion 2: Exact answer-logit max abs diff (FP32)
        per_view_logit_diff: list[dict[str, Any]] = []
        max_logit_diff = 0.0
        logits_finite = True
        for i, (sl, bl) in enumerate(zip(serial_logits_cpu, batched_logits_cpu)):
            fin_ok = bool(torch.isfinite(sl).all().item()) and bool(torch.isfinite(bl).all().item())
            if not fin_ok:
                logits_finite = False
                per_view_logit_diff.append(
                    {"example_id": serial_examples[i].example_id, "finite": False, "max_abs_diff": None}
                )
            else:
                d_i = float((bl - sl).abs().max().item()) if sl.numel() > 0 else 0.0
                max_logit_diff = max(max_logit_diff, d_i)
                per_view_logit_diff.append(
                    {"example_id": serial_examples[i].example_id, "finite": True, "max_abs_diff": d_i}
                )
        crit2_ok = logits_finite and (max_logit_diff <= eff_logit_tol)

        # Criterion 3: Exact loss scalar abs diff
        loss_finite = math.isfinite(serial_loss_val) and math.isfinite(batched_loss_val)
        loss_abs_diff = abs(batched_loss_val - serial_loss_val) if loss_finite else None
        crit3_ok = loss_finite and (loss_abs_diff is not None and loss_abs_diff <= eff_loss_tol)

        # Criterion 6: Prefix-cache immutability & decode argmax parity vs uncached serial
        load_unified_lora_weights(model, cert_lora_snap)
        if verify_prefix_cache:
            crit6_report = _greedy_fork_vs_uncached_serial_check(
                bundle,
                sel_views[0],
                gate_mode=gate_mode,
                max_logit_tol=eff_logit_tol,
            )
        else:
            crit6_report = {
                "checked": False,
                "skipped": True,
                "passed": True,
                "parent_cache_intact": None,
                "argmax_exact_match": None,
                "argmax_margin_aware_passed": None,
                "margin_tie_flips": [],
                "n_margin_tie_flips": 0,
                "max_step_logit_abs_diff": None,
                "reasons": [],
            }
        crit6_ok = bool(crit6_report["passed"])
    finally:
        if gc_enabled_by_cert:
            if hasattr(model, "activation_checkpointing_disable"):
                model.activation_checkpointing_disable()
            elif hasattr(model, "gradient_checkpointing_disable"):
                model.gradient_checkpointing_disable()
        load_unified_lora_weights(model, orig_lora_snap)
        for name, p in named_lora:
            p.grad = orig_grads[name]
        model.train(orig_training)

    lora_sha_after = hash_lora_snapshot(snapshot_unified_lora_weights(model))
    weights_restored = lora_sha_after == lora_sha_before

    n_nonzero_grad_params = sum(
        1
        for name, _ in named_lora
        if (
            serial_grads.get(name) is not None
            and cand_grads.get(name) is not None
            and float(serial_grads[name].detach().abs().max().item()) > 0.0  # type: ignore[union-attr]
            and float(cand_grads[name].detach().abs().max().item()) > 0.0  # type: ignore[union-attr]
        )
    )

    crit1_report = core_cert["criteria"]["5_target_and_mask_byte_identity"]
    crit1_ok = bool(crit1_report["passed"])
    crit4_ok = bool(
        core_cert["criteria"]["1_global_cosine"]["passed"]
        and core_cert["criteria"]["2_global_norm_and_rel_l2"]["passed"]
        and core_cert["criteria"]["3_per_layer_discrepancy"]["passed"]
        and core_cert["criteria"]["4_exact_zero_gradient_rule"]["passed"]
    )
    crit4_report = {
        "passed": crit4_ok,
        "cos_sim": core_cert["criteria"]["1_global_cosine"]["cos_sim"],
        "cos_min_required": core_cert["criteria"]["1_global_cosine"]["min_required"],
        "norm_ratio": core_cert["criteria"]["2_global_norm_and_rel_l2"]["norm_ratio"],
        "rel_l2_err": core_cert["criteria"]["2_global_norm_and_rel_l2"]["rel_l2_err"],
        "rel_l2_max": core_cert["criteria"]["2_global_norm_and_rel_l2"]["rel_l2_max"],
        "max_abs_diff": core_cert["criteria"]["2_global_norm_and_rel_l2"]["max_abs_diff"],
        "per_layer_passed": core_cert["criteria"]["3_per_layer_discrepancy"]["passed"],
        "n_layers": core_cert["criteria"]["3_per_layer_discrepancy"]["n_layers"],
        "zero_grad_rule_passed": core_cert["criteria"]["4_exact_zero_gradient_rule"]["passed"],
        "zero_grad_violations": core_cert["criteria"]["4_exact_zero_gradient_rule"]["violations"],
        "n_lora_params_certified": int(len(named_lora)),
        "n_nonzero_grad_params": int(n_nonzero_grad_params),
        "zero_mask_keys": sorted(zero_masks.keys()),
    }
    crit5_report = core_cert["criteria"]["6_single_step_adamw_delta"]
    crit5_ok = bool(crit5_report["passed"])

    failure_reasons: list[str] = []
    if not weights_restored:
        failure_reasons.append("lora_weights_not_restored_exact_after_cert")
    if not crit1_ok:
        failure_reasons.extend([f"c1_bytes: {r}" for r in crit1_report.get("reasons", [])])
    if not crit2_ok:
        failure_reasons.append(
            f"c2_logits: finite={logits_finite}, max_abs_diff={max_logit_diff} > tol={eff_logit_tol}"
        )
    if not crit3_ok:
        failure_reasons.append(
            f"c3_loss: finite={loss_finite}, abs_diff={loss_abs_diff} > tol={eff_loss_tol}"
        )
    if not crit4_ok:
        failure_reasons.extend(
            [
                f"c4_grad: {r}"
                for r in core_cert.get("failure_reasons", [])
                if not r.startswith("AdamW delta") and "right-padding-only" not in r and "byte mismatch" not in r
            ]
        )
        if not any(r.startswith("c4_grad:") for r in failure_reasons):
            failure_reasons.append("c4_grad: gradient parity criterion failed")
    if not crit5_ok:
        failure_reasons.extend([f"c5_adamw: {r}" for r in crit5_report.get("reasons", [])])
    if not crit6_ok:
        failure_reasons.extend([f"c6_prefix_cache: {r}" for r in crit6_report.get("reasons", [])])

    c1_to_c5_passed = bool(
        weights_restored
        and crit1_ok
        and crit2_ok
        and crit3_ok
        and crit4_ok
        and crit5_ok
    )
    c6_passed = bool(crit6_ok)
    all_passed = bool(c1_to_c5_passed and c6_passed and len(failure_reasons) == 0)
    if all_passed:
        recommended_mode: ExecutionMode = "BATCHED_CACHED"
    elif c1_to_c5_passed and not c6_passed:
        recommended_mode = "BATCHED_B4_UNCACHED"
    else:
        recommended_mode = "SERIAL_B1_UNCACHED"

    is_mock_flag = bool(getattr(bundle, "is_mock", False))
    return {
        "schema": LIVE_HOST_6CRITERION_PARITY_SCHEMA,
        "spec_id": PARITY_STRICT_SPEC_ID,
        "is_synthetic_toy": False,
        "synthetic_cpu_only": False,
        "host_model_verified": True,
        "is_mock_host": is_mock_flag,
        "is_mock": is_mock_flag,
        "backend_tuple": bt_dict,
        "backend_tuple_sha256": bt_sha256,
        "compute_abi_sha256": abi_sha256,
        "host_repo_id": str(getattr(bundle, "repo_id", "")),
        "host_revision": str(getattr(bundle, "revision", "")),
        "host_arch_name": str(getattr(bundle, "arch_name", "")),
        "device": str(dev),
        "compute_dtype": str(dt),
        "gate_mode": str(gate_mode),
        "batch_size": bsz,
        "serial_reference_mode": {
            "micro_batch_size": 1,
            "use_prefix_cache": False,
            "use_batched_kernel": False,
        },
        "prefix_cache_verified": bool(verify_prefix_cache),
        "n_lora_params": int(len(named_lora)),
        "n_lora_params_certified": int(len(named_lora)),
        "nonzero_lora_b_probe": bool(nonzero_lora_b_probe),
        "nonzero_lora_b_perturbation_applied": bool(perturbation_applied),
        "nonzero_lora_b_probe_seed": (NONZERO_LORA_B_PROBE_SEED if perturbation_applied else None),
        "nonzero_lora_b_probe_std": (NONZERO_LORA_B_PROBE_STD if perturbation_applied else None),
        "lora_weights_sha256_before": lora_sha_before,
        "lora_weights_sha256_after": lora_sha_after,
        "lora_weights_restored_exact": bool(weights_restored),
        "c1_to_c5_passed": c1_to_c5_passed,
        "c6_passed": c6_passed,
        "all_passed": all_passed,
        "passed": all_passed,
        "recommended_mode": recommended_mode,
        "recommended_execution_mode": recommended_mode,
        "selected_mode": recommended_mode,
        "criteria": {
            "1_target_and_mask_byte_identity": crit1_report,
            "2_answer_logit_max_abs_diff": {
                "passed": crit2_ok,
                "finite": logits_finite,
                "max_abs_diff": (_safe_float(max_logit_diff) if logits_finite else None),
                "tol": eff_logit_tol,
                "per_view": per_view_logit_diff,
            },
            "3_loss_scalar_abs_diff": {
                "passed": crit3_ok,
                "finite": loss_finite,
                "serial_loss": _safe_float(serial_loss_val),
                "batched_loss": _safe_float(batched_loss_val),
                "abs_diff": _safe_float(loss_abs_diff) if loss_abs_diff is not None else None,
                "tol": eff_loss_tol,
            },
            "4_lora_gradient_parity": crit4_report,
            "5_single_step_adamw_delta": crit5_report,
            "6_prefix_cache_immutability_and_decode_parity": crit6_report,
        },
        "failure_reasons": failure_reasons,
        "cert_backend_report": core_cert,
    }


def build_synthetic_parity_problem(
    *,
    batch_size: int = 4,
    s_sys_len: int = 6,
    seed: int = 20261219,
    dtype: torch.dtype = torch.float32,
) -> tuple[
    TinyHybridParityModel,
    list[ExampleSequenceMeta],
    BatchedSequenceMeta,
    dict[str, torch.Tensor],
    dict[str, torch.Tensor],
]:
    """Construct a deterministic right-padded `B=4` or `B=8` + `S_sys` CPU test problem."""
    gen = torch.Generator(device="cpu").manual_seed(seed)
    model = TinyHybridParityModel(vocab_size=32, d_model=16, n_layers=4).to(dtype=dtype)
    with torch.no_grad():
        for name, p in model.named_parameters():
            if p.requires_grad:
                p.copy_(torch.randn(p.shape, generator=gen, dtype=torch.float32).to(dtype) * 0.15)
            elif name.startswith("layers.") and ".base_" in name:
                p.copy_(torch.randn(p.shape, generator=gen, dtype=torch.float32).to(dtype) * 0.15)

    prefix_ids = torch.randint(1, 31, (1, s_sys_len), generator=gen, dtype=torch.long)
    s_sys_cache = model.prefill_s_sys(prefix_ids)

    examples: list[ExampleSequenceMeta] = []
    suffix_lens = [5 + ((i * 3) % 7) for i in range(batch_size)]
    l_max = s_sys_len + max(suffix_lens)
    pad_id = 0

    b_in = torch.full((batch_size, l_max), pad_id, dtype=torch.long)
    b_tgt = torch.full((batch_size, l_max), -100, dtype=torch.long)
    b_msk = torch.zeros((batch_size, l_max), dtype=torch.float32)
    b_attn = torch.zeros((batch_size, l_max), dtype=torch.long)
    b_sig = torch.zeros((batch_size, l_max), dtype=torch.bool)

    total_weight = 0.0
    raw_items: list[tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]] = []
    for i, slen in enumerate(suffix_lens):
        suf = torch.randint(1, 31, (1, slen), generator=gen, dtype=torch.long)
        full_in = torch.cat([prefix_ids, suf], dim=1)[0]
        full_tgt = torch.full((s_sys_len + slen,), -100, dtype=torch.long)
        full_tgt[-3:] = torch.randint(1, 31, (3,), generator=gen, dtype=torch.long)
        full_msk = torch.zeros((s_sys_len + slen,), dtype=torch.float32)
        full_msk[-3:] = 1.0
        total_weight += 3.0
        full_attn = torch.ones((s_sys_len + slen,), dtype=torch.long)
        full_sig = torch.zeros((s_sys_len + slen,), dtype=torch.bool)
        full_sig[s_sys_len : s_sys_len + 2] = True
        raw_items.append((full_in, full_tgt, full_msk, full_attn, full_sig))

    for i, (full_in, full_tgt, full_msk, full_attn, full_sig) in enumerate(raw_items):
        full_msk = full_msk / total_weight
        l_i = int(full_in.shape[0])
        b_in[i, :l_i] = full_in
        b_tgt[i, :l_i] = full_tgt
        b_msk[i, :l_i] = full_msk
        b_attn[i, :l_i] = full_attn
        b_sig[i, :l_i] = full_sig
        examples.append(
            ExampleSequenceMeta(
                example_id=f"ex_{i:02d}",
                input_ids=full_in,
                target_ids=full_tgt,
                loss_mask=full_msk,
                attention_mask=full_attn,
                signal_mask=full_sig,
            )
        )

    batched = BatchedSequenceMeta(
        example_ids=tuple(ex.example_id for ex in examples),
        input_ids=b_in,
        target_ids=b_tgt,
        loss_mask=b_msk,
        attention_mask=b_attn,
        signal_mask=b_sig,
        target_aligned_to_seq=True,
    )
    zero_masks: dict[str, torch.Tensor] = {}
    for i, blk in enumerate(model.layers):
        row_mask = (~blk.q_gate_mask).unsqueeze(1).expand_as(blk.proj_q.weight).clone()
        zero_masks[f"layers.{i}.proj_q.weight"] = row_mask
    return model, examples, batched, s_sys_cache, zero_masks


def _collect_trainable_grads(model: nn.Module) -> dict[str, torch.Tensor | None]:
    return {
        n: (p.grad.detach().clone() if p.grad is not None else None)
        for n, p in model.named_parameters()
        if p.requires_grad
    }


def _collect_trainable_params(model: nn.Module) -> dict[str, torch.Tensor]:
    return {n: p.detach().clone() for n, p in model.named_parameters() if p.requires_grad}


def run_tiny_self_check(*, batch_size: int = 4) -> dict[str, Any]:
    """Run deterministic CPU factor-ladder certification (PASS + fail-closed checks)."""
    torch.set_num_threads(1)
    s_sys_len = 6
    model, examples, batched, s_sys_cache, zero_masks = build_synthetic_parity_problem(
        batch_size=batch_size, s_sys_len=s_sys_len, dtype=torch.float32
    )
    params = _collect_trainable_params(model)
    cfg = strict_fp32_config(s_sys_len=s_sys_len)

    # Build prefix-latched gate masks (False on S_sys prefix & right-pad, True on active suffix)
    def _prefix_latched_mask(attn_mask: torch.Tensor, skip_prefix: int) -> torch.Tensor:
        m = attn_mask.to(dtype=torch.bool).clone()
        if skip_prefix > 0:
            m[:, :skip_prefix] = False
        return m

    # Serial B=1 uncached reference (adapter latched OFF on S_sys prefix [0:s_sys_len])
    model.zero_grad(set_to_none=True)
    for ex in examples:
        g_ser = _prefix_latched_mask(ex.attention_mask.unsqueeze(0), s_sys_len)
        logits = model.forward_logits(ex.input_ids.unsqueeze(0), active_gate_mask=g_ser, s_sys_cache=None)
        loss = _compute_masked_seq_ce(logits, ex.target_ids.unsqueeze(0), ex.loss_mask.unsqueeze(0))
        loss.backward()
    serial_grads = _collect_trainable_grads(model)

    # Factor 1: right_padding only (no S_sys cache)
    def run_right_pad() -> dict[str, Any]:
        model.zero_grad(set_to_none=True)
        g_bat = _prefix_latched_mask(batched.attention_mask, s_sys_len)
        logits = model.forward_logits(batched.input_ids, active_gate_mask=g_bat, s_sys_cache=None)
        loss = _compute_masked_seq_ce(logits, batched.target_ids, batched.loss_mask)
        loss.backward()
        cand_grads = _collect_trainable_grads(model)
        return certify_batch_vs_serial(
            factor_name=f"right_padding_b{batch_size}",
            serial_grads=serial_grads,
            cand_grads=cand_grads,
            params=params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            zero_masks=zero_masks,
            cand_backend_tuple=("cpu", "fp32", f"right_pad_b{batch_size}"),
        )

    # Factor 2: S_sys prefix cache (with right-padded batch)
    def run_s_sys() -> dict[str, Any]:
        before = {k: v.detach().clone() for k, v in s_sys_cache.items()}
        model.zero_grad(set_to_none=True)
        g_suf = batched.attention_mask[:, s_sys_len:].to(dtype=torch.bool)
        logits = model.forward_logits(
            batched.input_ids[:, s_sys_len:], active_gate_mask=g_suf, s_sys_cache=s_sys_cache
        )
        loss = _compute_masked_seq_ce(
            logits, batched.target_ids[:, s_sys_len:], batched.loss_mask[:, s_sys_len:]
        )
        loss.backward()
        cand_grads = _collect_trainable_grads(model)
        s_grads = {k: v.grad for k, v in s_sys_cache.items()}
        return certify_batch_vs_serial(
            factor_name=f"right_padding_b{batch_size}_plus_s_sys",
            serial_grads=serial_grads,
            cand_grads=cand_grads,
            params=params,
            serial_examples=examples,
            batched_meta=batched,
            cfg=cfg,
            zero_masks=zero_masks,
            s_sys_before=before,
            s_sys_after=s_sys_cache,
            s_sys_grads=s_grads,
            cand_backend_tuple=("cpu", "fp32", f"right_pad_b{batch_size}_s_sys"),
        )

    return certify_factor_ladder_with_fallback(
        [
            (f"right_padding_b{batch_size}", run_right_pad),
            (f"right_padding_b{batch_size}_plus_s_sys", run_s_sys),
        ]
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Dot #58 strict batch-vs-serial gradient parity certifier.")
    parser.add_argument("--self-check", action="store_true", help="Run deterministic CPU B=4/B=8 self-check.")
    parser.add_argument("--out", type=Path, default=None, help="Optional finite JSON report output path.")
    args = parser.parse_args(argv)
    if not args.self_check:
        parser.error("Specify --self-check")
    payload = {
        "b4": run_tiny_self_check(batch_size=4),
        "b8": run_tiny_self_check(batch_size=8),
    }
    if args.out is not None:
        write_finite_json(args.out, payload)
    else:
        print(json.dumps(payload, indent=2, sort_keys=True, allow_nan=False))
    return 0 if (payload["b4"]["all_passed"] and payload["b8"]["all_passed"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
