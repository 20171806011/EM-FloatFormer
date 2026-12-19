"""Exact Dot2API #58 Amendment #2 per-flow clip order & lagged training-only EMA `W_10^addr`.

Implements and audits:
1. Exact gradient merge ordering:
     `per-task mean -> per-task L2 clip (0.50) -> pre-registered weighted sum -> optional logged second global clip`
   with strict anti-smuggling audit proving that amplifying `B2-jump` weight
   outside the per-task clip stage CANNOT silently crush `B2-comp` without
   triggering an explicit second-global-clip compression flag (`is_strictly_decoupled = False`).
2. Lagged, training-only EMA `W_10^addr` scheduler with all 7 Dot #58 locked fields:
   - training-only split guard (rejects val/dev/confirm/blind/eval)
   - lagged 1-step update (weights at step `t` depend strictly on `EMA_{t-1}`)
   - locked initial value (`init_ema_loss`, Phase-0 weights)
   - locked half-life (`t_1/2 <-> decay = 2^(-1 / t_1/2)`)
   - locked min/max clamp bounds (both EMA loss clamp & box-simplex weight clamp)
   - locked exact normalization (`sum(w) == 1.0` via water-filling box-simplex projection)
   - locked restart policy (`resume_exact` w/ config SHA-256 lock vs explicit `reset_to_init`)
   - locked zero-target handling (`skip_freeze`: freeze EMA on `target_count == 0`, zero NaN/drift)
3. Supporting Dot #58 #2 diagnostic measurements:
   - `adamw_beta2_half_life(beta2)` (tagged diagnostic-only, not causal evidence)
   - `wsd_lr_segment_integrals(...)` (exact warmup/plateau/cooldown LR mass)
   - `rslora_scaling(rank, alpha=16.0)` (`4.0 / sqrt(r)`, catching the `16.0 / sqrt(r)` bug)
   - `active_lora_q_rows_summary(...)` (`2,621,440` active vs `524,288` dead rows)
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
from typing import Any, Literal, Mapping, Sequence

import torch

from . import (
    LOCKED_BETA2,
    LOCKED_GLOBAL_CLIP_NORM,
    LOCKED_PER_FLOW_CLIP_NORM,
    LOCKED_RSLORA_ALPHA,
    LOCKED_WSD_DECAY_FRAC,
    LOCKED_WSD_END_LR,
    LOCKED_WSD_PEAK_LR,
    LOCKED_WSD_WARMUP_STEPS,
    PARITY_STRICT_SPEC_ID,
    W10_ADDR_PHASE0_RAW,
    W10_ADDR_PHASE1_RAW,
    W10_FIELD_NAMES,
    canonical_json_bytes,
    sha256_bytes,
    write_finite_json,
)

ALLOWED_TRAIN_SPLITS: frozenset[str] = frozenset(
    {"train", "a_s1_fit", "a_d0r_fit", "a_s2_fit"}
)
FORBIDDEN_SPLIT_TOKENS: tuple[str, ...] = (
    "val",
    "dev",
    "test",
    "eval",
    "confirm",
    "blind",
    "pub128",
    "gate64",
    "eng_8",
)


# ---------------------------------------------------------------------------
# 1. Exact Per-Flow Gradient Clip Order & Anti-Smuggling Audit
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PerFlowClipConfig:
    """Locked Dot2API #58 Amendment #2 per-flow clipping and merge specification."""

    per_task_clip_norm: float = LOCKED_PER_FLOW_CLIP_NORM
    pre_registered_weights: tuple[tuple[str, float], ...] = (
        ("B1", 1.0),
        ("B2-comp", 1.0),
        ("B2-jump", 1.0),
        ("B_ABST", 1.0),
    )
    apply_global_clip: bool = True
    global_clip_norm: float | None = LOCKED_GLOBAL_CLIP_NORM
    norm_floor: float = 1e-12
    denominator_mode: Literal["per_task_view_count", "per_task_weight_sum"] = "per_task_view_count"
    allow_missing_tasks: bool = True

    def __post_init__(self) -> None:
        if not math.isfinite(self.per_task_clip_norm) or self.per_task_clip_norm <= 0.0:
            raise ValueError(f"per_task_clip_norm must be finite > 0, got {self.per_task_clip_norm}")
        if self.apply_global_clip:
            if (
                self.global_clip_norm is None
                or not math.isfinite(self.global_clip_norm)
                or self.global_clip_norm <= 0.0
            ):
                raise ValueError("global_clip_norm must be finite > 0 when apply_global_clip=True")
        if not self.pre_registered_weights:
            raise ValueError("pre_registered_weights must be non-empty")
        seen: set[str] = set()
        for name, w in self.pre_registered_weights:
            if not name or name in seen:
                raise ValueError(f"Duplicate or empty task name: {name!r}")
            seen.add(name)
            if not math.isfinite(w) or w < 0.0:
                raise ValueError(f"Invalid weight for task {name!r}: {w!r}")

    def weights_dict(self) -> dict[str, float]:
        return {k: float(v) for k, v in self.pre_registered_weights}


def _flat_l2_norm_fp64(grads: Sequence[torch.Tensor]) -> float:
    sq = 0.0
    for g in grads:
        gf = g.detach().to(dtype=torch.float64)
        if not bool(torch.isfinite(gf).all().item()):
            raise ValueError("Non-finite gradient element encountered")
        sq += float((gf * gf).sum().item())
    return math.sqrt(sq)


def _mean_task_grads(
    sample_grads_for_task: Sequence[Sequence[torch.Tensor]],
    *,
    sample_weights: Sequence[float] | None,
    denominator_mode: str,
    n_params: int,
) -> tuple[list[torch.Tensor], float]:
    """Compute exact FP64-accumulated per-task mean gradient and explicit denominator."""
    n = len(sample_grads_for_task)
    if n == 0:
        raise ValueError("sample_grads_for_task must be non-empty")
    if sample_weights is not None and len(sample_weights) != n:
        raise ValueError("sample_weights length mismatch")

    if denominator_mode == "per_task_view_count":
        ws = [1.0] * n
        denom = float(n)
    elif denominator_mode == "per_task_weight_sum":
        if sample_weights is None:
            ws = [1.0] * n
            denom = float(n)
        else:
            ws = [float(x) for x in sample_weights]
            for x in ws:
                if not math.isfinite(x) or x < 0.0:
                    raise ValueError(f"Invalid sample weight: {x!r}")
            denom = sum(ws)
            if denom <= 0.0:
                raise ValueError("per_task_weight_sum denominator must be > 0")
    else:
        raise ValueError(f"Unknown denominator_mode: {denominator_mode!r}")

    ref0 = sample_grads_for_task[0]
    if len(ref0) != n_params:
        raise ValueError("Parameter count mismatch in task sample gradients")
    acc = [torch.zeros_like(t, dtype=torch.float64) for t in ref0]
    for s_idx, g_list in enumerate(sample_grads_for_task):
        if len(g_list) != n_params:
            raise ValueError("Parameter count mismatch across samples")
        w_s = ws[s_idx]
        for p_idx, g in enumerate(g_list):
            gf = g.detach().to(dtype=torch.float64)
            if not bool(torch.isfinite(gf).all().item()):
                raise ValueError(f"Non-finite sample gradient at sample={s_idx}, param={p_idx}")
            acc[p_idx].add_(gf, alpha=w_s)
    means = [a / denom for a in acc]
    return means, denom


def apply_per_flow_clip_order(
    task_sample_grads: Mapping[str, Sequence[Sequence[torch.Tensor]]],
    *,
    cfg: PerFlowClipConfig,
    override_weights: Mapping[str, float] | None = None,
    task_sample_weights: Mapping[str, Sequence[float]] | None = None,
    reference_dtypes: Sequence[torch.dtype] | None = None,
) -> tuple[list[torch.Tensor], dict[str, Any]]:
    """Execute Dot2API #58 canonical order:

      1. per-task mean (`sum_i w_i g_i / denom_t`)
      2. per-task L2 clip (`min(1, tau_flow / ||g_mean_t||)`, downward-only)
      3. pre-registered weighted sum (`sum_t W_t * g_clipped_t`)
      4. optional logged second global clip (`min(1, tau_global / ||g_merged||)`)

    If `override_weights` differs from `cfg.pre_registered_weights`, the audit
    explicitly sets `weights_match_preregistered = False` and
    `is_strictly_decoupled = False`.
    """
    prereg = cfg.weights_dict()
    if override_weights is None:
        eff_weights = dict(prereg)
        weights_match_prereg = True
    else:
        eff_weights = {k: float(v) for k, v in override_weights.items()}
        for k, v in eff_weights.items():
            if not math.isfinite(v) or v < 0.0:
                raise ValueError(f"Invalid override weight for {k!r}: {v!r}")
        weights_match_prereg = set(eff_weights.keys()) == set(prereg.keys()) and all(
            abs(eff_weights[k] - prereg[k]) <= 1e-12 for k in prereg
        )

    present_tasks = sorted(k for k, v in task_sample_grads.items() if len(v) > 0)
    if not present_tasks:
        raise ValueError("task_sample_grads contains zero samples across all tasks")

    unknown = sorted(set(present_tasks) - set(eff_weights.keys()))
    if unknown:
        raise ValueError(f"Unknown task(s) not in weights table: {unknown}")

    missing = sorted(set(prereg.keys()) - set(present_tasks))
    if missing and not cfg.allow_missing_tasks:
        raise ValueError(f"Missing required pre-registered task(s): {missing}")

    sample0 = task_sample_grads[present_tasks[0]][0]
    n_params = len(sample0)
    out_dtypes = (
        list(reference_dtypes)
        if reference_dtypes is not None
        else [t.dtype for t in sample0]
    )

    denom_by_task: dict[str, float] = {}
    mean_norm_by_task: dict[str, float] = {}
    task_clip_scale: dict[str, float] = {}
    post_task_clip_norm: dict[str, float] = {}
    weighted_contrib_norm: dict[str, float] = {}
    clipped_by_task: dict[str, list[torch.Tensor]] = {}
    weighted_by_task: dict[str, list[torch.Tensor]] = {}

    merged = [torch.zeros_like(t, dtype=torch.float64) for t in sample0]
    orth_budget_sq = 0.0
    worst_budget = 0.0

    for tname in present_tasks:
        sw = task_sample_weights.get(tname) if task_sample_weights is not None else None
        g_mean, denom = _mean_task_grads(
            task_sample_grads[tname],
            sample_weights=sw,
            denominator_mode=cfg.denominator_mode,
            n_params=n_params,
        )
        m_norm = _flat_l2_norm_fp64(g_mean)
        if m_norm > cfg.per_task_clip_norm:
            s_t = float(cfg.per_task_clip_norm) / max(m_norm, cfg.norm_floor)
        else:
            # Downward-only clip: NEVER boost converged small-norm tasks upward!
            s_t = 1.0
        g_clip = [g * s_t for g in g_mean]
        c_norm = m_norm * s_t
        w_t = eff_weights[tname]
        g_w = [g * w_t for g in g_clip]

        denom_by_task[tname] = denom
        mean_norm_by_task[tname] = m_norm
        task_clip_scale[tname] = s_t
        post_task_clip_norm[tname] = c_norm
        weighted_contrib_norm[tname] = w_t * c_norm
        clipped_by_task[tname] = g_clip
        weighted_by_task[tname] = g_w

        orth_budget_sq += (w_t * cfg.per_task_clip_norm) ** 2
        worst_budget += w_t * cfg.per_task_clip_norm

        for p_idx in range(n_params):
            merged[p_idx].add_(g_w[p_idx])

    merged_norm_pre_global = _flat_l2_norm_fp64(merged)

    if cfg.apply_global_clip and cfg.global_clip_norm is not None:
        g_cap = float(cfg.global_clip_norm)
        if merged_norm_pre_global > g_cap:
            s_global = g_cap / max(merged_norm_pre_global, cfg.norm_floor)
            global_clip_fired = True
        else:
            s_global = 1.0
            global_clip_fired = False
    else:
        g_cap = None
        s_global = 1.0
        global_clip_fired = False

    final_fp64 = [g * s_global for g in merged]
    final_norm = _flat_l2_norm_fp64(final_fp64)
    final_grads = [g.to(dtype=dt) for g, dt in zip(final_fp64, out_dtypes)]

    effective_scale_on_mean: dict[str, float] = {}
    effective_post_all_norm: dict[str, float] = {}
    for tname in present_tasks:
        w_t = eff_weights[tname]
        effective_scale_on_mean[tname] = s_global * w_t * task_clip_scale[tname]
        effective_post_all_norm[tname] = s_global * weighted_contrib_norm[tname]

    # Audit whether B2-jump contribution drives second-stage global clip compression on B2-comp
    jump_name = "B2-jump"
    comp_name = "B2-comp"
    jump_crushed_comp_via_global = False
    s_global_without_jump: float | None = None
    if global_clip_fired and g_cap is not None and jump_name in weighted_by_task and comp_name in weighted_by_task:
        without_jump = [
            m - j for m, j in zip(merged, weighted_by_task[jump_name])
        ]
        norm_no_jump = _flat_l2_norm_fp64(without_jump)
        s_no_jump = min(1.0, g_cap / max(norm_no_jump, cfg.norm_floor)) if norm_no_jump > 0.0 else 1.0
        s_global_without_jump = s_no_jump
        if s_no_jump > s_global + 1e-12:
            jump_crushed_comp_via_global = True

    orth_budget = math.sqrt(orth_budget_sq)
    orth_ratio = (orth_budget / g_cap) if (g_cap is not None and g_cap > 0.0) else None
    worst_ratio = (worst_budget / g_cap) if (g_cap is not None and g_cap > 0.0) else None
    is_strictly_decoupled = (
        weights_match_prereg
        and (not global_clip_fired)
        and (not jump_crushed_comp_via_global)
    )

    report: dict[str, Any] = {
        "spec_id": PARITY_STRICT_SPEC_ID,
        "execution_order": (
            "per_task_mean -> per_task_l2_clip -> pre_registered_weighted_sum"
            + (" -> logged_second_global_clip" if cfg.apply_global_clip else "")
        ),
        "denominator_mode": cfg.denominator_mode,
        "per_task_clip_norm": float(cfg.per_task_clip_norm),
        "apply_global_clip": bool(cfg.apply_global_clip),
        "global_clip_norm": g_cap,
        "present_tasks": present_tasks,
        "missing_tasks": missing,
        "denominator_by_task": denom_by_task,
        "preregistered_weights": prereg,
        "effective_weights": eff_weights,
        "weights_match_preregistered": weights_match_prereg,
        "mean_norm_by_task": mean_norm_by_task,
        "first_stage_scale_by_task": task_clip_scale,
        "post_task_clip_norm_by_task": post_task_clip_norm,
        "weighted_contrib_norm_by_task": weighted_contrib_norm,
        "merged_norm_pre_global_clip": merged_norm_pre_global,
        "second_global_clip_fired": global_clip_fired,
        "second_global_clip_scale": s_global,
        "second_global_clip_scale_without_jump": s_global_without_jump,
        "final_merged_norm": final_norm,
        "effective_scale_on_mean_by_task": effective_scale_on_mean,
        "effective_post_all_norm_by_task": effective_post_all_norm,
        "orthogonal_budget_norm": orth_budget,
        "orthogonal_budget_ratio_to_global": orth_ratio,
        "worst_case_collinear_budget_norm": worst_budget,
        "worst_case_budget_ratio_to_global": worst_ratio,
        "jump_crushed_comp_via_global_clip": jump_crushed_comp_via_global,
        "is_strictly_decoupled": is_strictly_decoupled,
        "decoupling_warning": (
            None
            if is_strictly_decoupled
            else (
                "GLOBAL_CLIP_CROSS_TASK_COUPLING_OR_WEIGHT_OVERRIDE: "
                f"s_global={s_global:.6f}, weights_match={weights_match_prereg}, "
                f"jump_crushed_comp={jump_crushed_comp_via_global}"
            )
        ),
    }
    return final_grads, report


def apply_legacy_global_clip_only(
    task_sample_grads: Mapping[str, Sequence[Sequence[torch.Tensor]]],
    *,
    global_clip_norm: float = LOCKED_GLOBAL_CLIP_NORM,
    norm_floor: float = 1e-12,
) -> tuple[list[torch.Tensor], dict[str, Any]]:
    """Legacy baseline (`global mean -> global clip 1.0`) for quantitative comparison."""
    all_samples: list[Sequence[torch.Tensor]] = []
    by_task: dict[str, list[torch.Tensor]] = {}
    for tname in sorted(task_sample_grads.keys()):
        samples = task_sample_grads[tname]
        if not samples:
            continue
        all_samples.extend(samples)
        g_mean, _ = _mean_task_grads(
            samples, sample_weights=None, denominator_mode="per_task_view_count", n_params=len(samples[0])
        )
        by_task[tname] = g_mean
    total_mean, denom = _mean_task_grads(
        all_samples, sample_weights=None, denominator_mode="per_task_view_count", n_params=len(all_samples[0])
    )
    pre_norm = _flat_l2_norm_fp64(total_mean)
    s_global = min(1.0, float(global_clip_norm) / max(pre_norm, norm_floor)) if pre_norm > global_clip_norm else 1.0
    n_tasks = max(1, len(by_task))
    post_comp_norm = None
    if "B2-comp" in by_task:
        # Each task contributes `(1 / n_tasks) * g_mean_t` to the overall mean when balanced
        post_comp_norm = s_global * (len(task_sample_grads["B2-comp"]) / denom) * _flat_l2_norm_fp64(by_task["B2-comp"])
    return [g * s_global for g in total_mean], {
        "order": "legacy_global_mean -> global_clip",
        "pre_clip_norm": pre_norm,
        "global_clip_scale": s_global,
        "post_clip_norm": pre_norm * s_global,
        "post_clip_b2_comp_norm": post_comp_norm,
    }


def audit_jump_spike_decoupling(
    *,
    jump_mean_norm: float = 26.15,
    comp_mean_norm: float = 0.50,
    b1_mean_norm: float = 0.10,
    abst_mean_norm: float = 0.18,
    smuggled_jump_weight: float = 4.0,
) -> dict[str, Any]:
    """Prove exact decoupling on orthogonal tasks mirroring Stage 22A step 201 (`B2-jump = 26.15`)."""
    # Orthogonal unit axes e_0..e_3 across 4 parameters
    def mk(norms: dict[str, float]) -> dict[str, list[list[torch.Tensor]]]:
        order = ["B1", "B2-comp", "B2-jump", "B_ABST"]
        out: dict[str, list[list[torch.Tensor]]] = {}
        for idx, name in enumerate(order):
            vec = torch.zeros(4, dtype=torch.float64)
            vec[idx] = norms[name]
            out[name] = [[vec]]
        return out

    cfg = PerFlowClipConfig()
    g_base = mk({"B1": b1_mean_norm, "B2-comp": comp_mean_norm, "B2-jump": 0.40, "B_ABST": abst_mean_norm})
    g_spike = mk({"B1": b1_mean_norm, "B2-comp": comp_mean_norm, "B2-jump": jump_mean_norm, "B_ABST": abst_mean_norm})

    _, legacy_base = apply_legacy_global_clip_only(g_base)
    _, legacy_spike = apply_legacy_global_clip_only(g_spike)
    _, dec_base = apply_per_flow_clip_order(g_base, cfg=cfg)
    _, dec_spike = apply_per_flow_clip_order(g_spike, cfg=cfg)
    _, smug_spike = apply_per_flow_clip_order(
        g_spike,
        cfg=cfg,
        override_weights={"B1": 1.0, "B2-comp": 1.0, "B2-jump": smuggled_jump_weight, "B_ABST": 1.0},
    )

    return {
        "spec_id": PARITY_STRICT_SPEC_ID,
        "scenario": {
            "jump_mean_norm_spike": jump_mean_norm,
            "comp_mean_norm": comp_mean_norm,
            "b1_mean_norm": b1_mean_norm,
            "abst_mean_norm": abst_mean_norm,
            "smuggled_jump_weight": smuggled_jump_weight,
        },
        "legacy_global_clip": {"base": legacy_base, "spike": legacy_spike},
        "dot58_decoupled_equal_weights": {"base": dec_base, "spike": dec_spike},
        "smuggled_jump_weight_amplification": {"spike": smug_spike},
        "assertions": {
            "legacy_crushed_comp": (
                legacy_spike["post_clip_b2_comp_norm"] < 0.25 * legacy_base["post_clip_b2_comp_norm"]
            ),
            "decoupled_preserved_comp_exactly": (
                abs(
                    dec_spike["effective_post_all_norm_by_task"]["B2-comp"]
                    - dec_base["effective_post_all_norm_by_task"]["B2-comp"]
                )
                == 0.0
            ),
            "decoupled_global_clip_never_fired": (
                not dec_spike["second_global_clip_fired"] and dec_spike["is_strictly_decoupled"]
            ),
            "smuggled_amplification_caught": (
                smug_spike["second_global_clip_fired"]
                and smug_spike["jump_crushed_comp_via_global_clip"]
                and (not smug_spike["weights_match_preregistered"])
                and (not smug_spike["is_strictly_decoupled"])
            ),
        },
    }


# ---------------------------------------------------------------------------
# 2. Lagged Training-Only EMA `W_10^addr` Scheduler (7 Locked Dot #58 Fields)
# ---------------------------------------------------------------------------

def _project_box_simplex(
    raw: Sequence[float],
    *,
    low: float,
    high: float,
    target_sum: float = 1.0,
) -> list[float]:
    """Exact water-filling projection onto `{w : low <= w_i <= high, sum(w) == target_sum}`."""
    n = len(raw)
    if n == 0:
        raise ValueError("raw vector must be non-empty")
    if low * n > target_sum + 1e-12 or high * n < target_sum - 1e-12:
        raise ValueError(f"Infeasible box-simplex: n={n}, low={low}, high={high}, sum={target_sum}")

    vals = [float(x) for x in raw]
    if any((not math.isfinite(x) or x < 0.0) for x in vals):
        raise ValueError(f"raw weights must be finite and >= 0, got {vals}")
    s = sum(vals)
    if s <= 0.0:
        raise ValueError("raw weights sum must be > 0 for normalization")
    w = [x * (target_sum / s) for x in vals]

    # Exact bisection on Lagrange multiplier tau: sum_i clip(w_i - tau, low, high) == target_sum
    lo_tau = min(w) - high - 1.0
    hi_tau = max(w) - low + 1.0
    for _ in range(120):
        mid = 0.5 * (lo_tau + hi_tau)
        cur = sum(min(high, max(low, x - mid)) for x in w)
        if cur > target_sum:
            lo_tau = mid
        else:
            hi_tau = mid
    tau = 0.5 * (lo_tau + hi_tau)
    proj = [min(high, max(low, x - tau)) for x in w]

    # Final tiny floating-point correction strictly within slack
    residual = target_sum - sum(proj)
    if abs(residual) > 0.0:
        slack_idxs = [
            i for i, x in enumerate(proj) if (x < high - 1e-15 if residual > 0 else x > low + 1e-15)
        ]
        if slack_idxs:
            best = max(slack_idxs, key=lambda i: (high - proj[i]) if residual > 0 else (proj[i] - low))
            proj[best] = min(high, max(low, proj[best] + residual))
    return proj


@dataclass(frozen=True)
class W10AddrEMAConfig:
    """Locked configuration containing all 7 Dot2API #58 EMA fields."""

    # 1. Locked initial value
    init_ema_loss: float = 1.0
    phase0_raw: tuple[float, ...] = W10_ADDR_PHASE0_RAW
    phase1_raw: tuple[float, ...] = W10_ADDR_PHASE1_RAW
    # 2. Locked half-life (single source of truth; decay = 2^(-1 / half_life_steps))
    # Default equals exact half-life of decay=0.9: -ln(2)/ln(0.9) = 6.578813478960459
    half_life_steps: float = -math.log(2.0) / math.log(0.9)
    # 3. Locked phase switch & auto-rebound thresholds
    pipes_exit_thresh: float = 0.05
    len_exit_thresh: float = 0.10
    non_addr_rebound_thresh: float = 0.05
    # 4. Locked clamp bounds (both loss EMA and normalized weights)
    ema_loss_min: float = 0.0
    ema_loss_max: float = 50.0
    weight_min: float = 0.005
    weight_max: float = 0.50
    # 5. Locked normalization sum
    target_sum: float = 1.0
    # 6. Locked restart policy
    restart_policy: Literal["resume_exact", "reset_to_init"] = "resume_exact"
    # 7. Locked zero-target handling
    zero_target_policy: Literal["skip_freeze"] = "skip_freeze"
    # Strict training-only split enforcement
    allowed_train_splits: tuple[str, ...] = tuple(sorted(ALLOWED_TRAIN_SPLITS))

    def __post_init__(self) -> None:
        if len(self.phase0_raw) != 10 or len(self.phase1_raw) != 10:
            raise ValueError("phase0_raw and phase1_raw must have length 10")
        if not math.isfinite(self.init_ema_loss) or self.init_ema_loss < self.ema_loss_min or self.init_ema_loss > self.ema_loss_max:
            raise ValueError("init_ema_loss out of [ema_loss_min, ema_loss_max]")
        if not math.isfinite(self.half_life_steps) or self.half_life_steps <= 0.0:
            raise ValueError(f"half_life_steps must be finite > 0, got {self.half_life_steps}")
        if self.ema_loss_min < 0.0 or self.ema_loss_max <= self.ema_loss_min:
            raise ValueError("Invalid EMA loss clamp bounds")
        if self.weight_min < 0.0 or self.weight_max <= self.weight_min:
            raise ValueError("Invalid weight clamp bounds")
        if self.weight_min * 10 > self.target_sum + 1e-12 or self.weight_max * 10 < self.target_sum - 1e-12:
            raise ValueError("Infeasible weight bounds for 10-element simplex")
        if self.restart_policy not in ("resume_exact", "reset_to_init"):
            raise ValueError(f"Unsupported restart_policy: {self.restart_policy!r}")
        if self.zero_target_policy != "skip_freeze":
            raise ValueError(f"Unsupported zero_target_policy: {self.zero_target_policy!r}")

    @property
    def decay(self) -> float:
        return math.pow(2.0, -1.0 / self.half_life_steps)

    def config_sha256(self) -> str:
        return sha256_bytes(canonical_json_bytes(asdict(self)))


class LaggedTrainingOnlyW10EMA:
    """Strict lagged training-only `W_10^addr` scheduler.

    Call protocol for step `t`:
      1. `w_t = sched.current_weights()`  (depends strictly on `EMA_{t-1}`, lag = 1 step!)
      2. Compute training forward/loss using `w_t`.
      3. `event = sched.update_after_train_step(train_losses, target_counts, split="train", is_eval=False)`
         (advances to `EMA_t`, affecting ONLY step `t+1`!).
    """

    def __init__(self, cfg: W10AddrEMAConfig | None = None) -> None:
        self.cfg = cfg if cfg is not None else W10AddrEMAConfig()
        self._cfg_sha = self.cfg.config_sha256()
        self._phase0_weights = tuple(
            _project_box_simplex(
                self.cfg.phase0_raw,
                low=self.cfg.weight_min,
                high=self.cfg.weight_max,
                target_sum=self.cfg.target_sum,
            )
        )
        self._phase1_weights = tuple(
            _project_box_simplex(
                self.cfg.phase1_raw,
                low=self.cfg.weight_min,
                high=self.cfg.weight_max,
                target_sum=self.cfg.target_sum,
            )
        )
        self._ema_losses: dict[str, float] = {f: float(self.cfg.init_ema_loss) for f in W10_FIELD_NAMES}
        self._phase: int = 0
        self._step_count: int = 0
        self._rebound_count: int = 0
        self._restart_count: int = 0
        self._zero_target_skips: dict[str, int] = {f: 0 for f in W10_FIELD_NAMES}
        self._loss_clamp_events: dict[str, int] = {f: 0 for f in W10_FIELD_NAMES}
        self._active_weights: tuple[float, ...] = self._phase0_weights

    def _validate_train_only(self, *, split: str, is_eval: bool) -> None:
        if is_eval:
            raise PermissionError("LaggedTrainingOnlyW10EMA forbids updates during evaluation (`is_eval=True`)")
        s_low = str(split).strip().lower()
        if s_low not in {x.lower() for x in self.cfg.allowed_train_splits}:
            raise PermissionError(f"Split {split!r} is NOT in allowed_train_splits={self.cfg.allowed_train_splits}")
        for tok in FORBIDDEN_SPLIT_TOKENS:
            if tok in s_low:
                raise PermissionError(f"Split {split!r} contains forbidden non-train token {tok!r}")

    def current_weights(self) -> tuple[float, ...]:
        """Return lagged normalized `W_10` (strictly derived from `EMA_{t-1}`)."""
        return self._active_weights

    def current_weights_dict(self) -> dict[str, float]:
        return {f: float(w) for f, w in zip(W10_FIELD_NAMES, self._active_weights)}

    @property
    def phase(self) -> int:
        return self._phase

    @property
    def step_count(self) -> int:
        return self._step_count

    @property
    def ema_losses(self) -> dict[str, float]:
        return dict(self._ema_losses)

    def _compute_phase_and_weights(self) -> tuple[int, tuple[float, ...], bool]:
        pipes_max = max(self._ema_losses[f] for f in ("pipe_0", "pipe_1", "pipe_2", "pipe_3"))
        len_val = self._ema_losses["L"]
        non_addr_max = max(
            self._ema_losses[f] for f in ("s", "r", "L", "pipe_0", "pipe_1", "pipe_2", "pipe_3", "eos")
        )
        rebounded = False
        if self._phase == 0:
            if pipes_max < self.cfg.pipes_exit_thresh and len_val < self.cfg.len_exit_thresh:
                new_phase = 1
            else:
                new_phase = 0
        else:
            if non_addr_max > self.cfg.non_addr_rebound_thresh:
                new_phase = 0
                rebounded = True
            else:
                new_phase = 1
        weights = self._phase1_weights if new_phase == 1 else self._phase0_weights
        return new_phase, weights, rebounded

    def update_after_train_step(
        self,
        field_losses: Mapping[str, float | None],
        field_target_counts: Mapping[str, int],
        *,
        split: str = "train",
        is_eval: bool = False,
    ) -> dict[str, Any]:
        """Update EMA state strictly AFTER step `t` loss computation (takes effect at `t+1`)."""
        self._validate_train_only(split=split, is_eval=is_eval)
        weights_used_this_step = self._active_weights
        decay = self.cfg.decay
        skipped_fields: list[str] = []
        clamped_fields: list[str] = []

        for f in W10_FIELD_NAMES:
            if f not in field_target_counts:
                raise KeyError(f"Missing target count for field {f!r}")
            cnt = int(field_target_counts[f])
            if cnt < 0:
                raise ValueError(f"Negative target count for field {f!r}: {cnt}")
            if cnt == 0:
                # Locked zero-target policy: skip_freeze (EMA unchanged, zero NaN/drift)
                self._zero_target_skips[f] += 1
                skipped_fields.append(f)
                continue
            raw_loss = field_losses.get(f)
            if raw_loss is None or not math.isfinite(float(raw_loss)):
                raise ValueError(f"Non-finite or missing loss for active field {f!r} (count={cnt}): {raw_loss!r}")
            val = float(raw_loss)
            if val < 0.0:
                raise ValueError(f"Negative CE loss for field {f!r}: {val}")
            if val < self.cfg.ema_loss_min:
                val = self.cfg.ema_loss_min
                clamped_fields.append(f)
                self._loss_clamp_events[f] += 1
            elif val > self.cfg.ema_loss_max:
                val = self.cfg.ema_loss_max
                clamped_fields.append(f)
                self._loss_clamp_events[f] += 1

            self._ema_losses[f] = decay * self._ema_losses[f] + (1.0 - decay) * val

        self._step_count += 1
        prev_phase = self._phase
        all_zero = len(skipped_fields) == len(W10_FIELD_NAMES)
        if not all_zero:
            new_phase, new_weights, rebounded = self._compute_phase_and_weights()
            self._phase = new_phase
            self._active_weights = new_weights
            if rebounded:
                self._rebound_count += 1
        else:
            rebounded = False

        return {
            "step_completed": self._step_count,
            "lagged_weights_used_this_step": list(weights_used_this_step),
            "next_step_weights": list(self._active_weights),
            "next_step_weights_sum": sum(self._active_weights),
            "prev_phase": prev_phase,
            "next_phase": self._phase,
            "rebounded": rebounded,
            "rebound_count": self._rebound_count,
            "all_zero_target_step": all_zero,
            "skipped_zero_target_fields": skipped_fields,
            "clamped_fields": clamped_fields,
            "ema_losses_after": dict(self._ema_losses),
            "half_life_steps": self.cfg.half_life_steps,
            "decay": decay,
        }

    def state_dict(self) -> dict[str, Any]:
        """Export deterministic JSON-serializable state for exact restart."""
        return {
            "spec_id": PARITY_STRICT_SPEC_ID,
            "config_sha256": self._cfg_sha,
            "phase": self._phase,
            "step_count": self._step_count,
            "rebound_count": self._rebound_count,
            "restart_count": self._restart_count,
            "ema_losses": dict(self._ema_losses),
            "active_weights": list(self._active_weights),
            "zero_target_skips": dict(self._zero_target_skips),
            "loss_clamp_events": dict(self._loss_clamp_events),
            "restart_policy": self.cfg.restart_policy,
            "zero_target_policy": self.cfg.zero_target_policy,
        }

    def handle_restart(self, saved_state: Mapping[str, Any] | None = None) -> dict[str, Any]:
        """Execute locked restart behavior (`resume_exact` or explicit `reset_to_init`)."""
        if self.cfg.restart_policy == "resume_exact":
            if saved_state is None:
                raise ValueError("restart_policy='resume_exact' requires saved_state")
            if saved_state.get("config_sha256") != self._cfg_sha:
                raise ValueError(
                    f"EMA restart config SHA-256 mismatch: {saved_state.get('config_sha256')} != {self._cfg_sha}"
                )
            self._phase = int(saved_state["phase"])
            if self._phase not in (0, 1):
                raise ValueError(f"Invalid saved phase: {self._phase}")
            self._step_count = int(saved_state["step_count"])
            self._rebound_count = int(saved_state["rebound_count"])
            self._restart_count = int(saved_state["restart_count"]) + 1
            raw_ema = saved_state["ema_losses"]
            self._ema_losses = {
                f: min(self.cfg.ema_loss_max, max(self.cfg.ema_loss_min, float(raw_ema[f])))
                for f in W10_FIELD_NAMES
            }
            raw_w = [float(x) for x in saved_state["active_weights"]]
            if len(raw_w) != 10:
                raise ValueError("saved active_weights must have length 10")
            if any((not math.isfinite(x)) or x < self.cfg.weight_min - 1e-12 or x > self.cfg.weight_max + 1e-12 for x in raw_w):
                raise ValueError("saved active_weights violate locked weight bounds")
            if abs(sum(raw_w) - self.cfg.target_sum) > 1e-12:
                raise ValueError(f"saved active_weights sum {sum(raw_w)} != {self.cfg.target_sum}")
            # Preserve bit-exact saved normalized weights on resume_exact
            self._active_weights = tuple(raw_w)
            self._zero_target_skips = {f: int(saved_state["zero_target_skips"][f]) for f in W10_FIELD_NAMES}
            self._loss_clamp_events = {f: int(saved_state["loss_clamp_events"][f]) for f in W10_FIELD_NAMES}
            return {"action": "resume_exact", "step_count": self._step_count, "restart_count": self._restart_count}

        # Explicit reset_to_init
        self._ema_losses = {f: float(self.cfg.init_ema_loss) for f in W10_FIELD_NAMES}
        self._phase = 0
        self._active_weights = self._phase0_weights
        self._restart_count += 1
        return {"action": "reset_to_init", "step_count": self._step_count, "restart_count": self._restart_count}


# ---------------------------------------------------------------------------
# 3. Dot2API #58 Supporting Optimization Telemetry Helpers
# ---------------------------------------------------------------------------

def adamw_beta2_half_life(beta2: float = LOCKED_BETA2) -> dict[str, Any]:
    """Exact second-moment half-life in steps (explicitly tagged diagnostic-only)."""
    if not (0.0 < beta2 < 1.0):
        raise ValueError(f"beta2 must be in (0, 1), got {beta2}")
    t_half = -math.log(2.0) / math.log(beta2)
    return {
        "beta2": float(beta2),
        "half_life_steps": float(t_half),
        "retention_after_16_steps": float(beta2 ** 16),
        "retention_after_256_steps": float(beta2 ** 256),
        "retention_after_512_steps": float(beta2 ** 512),
        "diagnostic_only_not_causal_evidence": True,
    }


def wsd_lr_schedule(
    step_1based: int,
    total_steps: int,
    *,
    warmup_steps: int = LOCKED_WSD_WARMUP_STEPS,
    decay_frac: float = LOCKED_WSD_DECAY_FRAC,
    lr_peak: float = LOCKED_WSD_PEAK_LR,
    lr_end: float = LOCKED_WSD_END_LR,
) -> float:
    """Linear warmup -> constant plateau -> linear/cosine cooldown WSD schedule (linear cooldown)."""
    t = int(step_1based)
    cap_t = int(total_steps)
    w = int(warmup_steps)
    if t < 1 or t > cap_t:
        raise ValueError(f"step_1based={t} out of [1, {cap_t}]")
    s_end = max(w, int(round(cap_t * (1.0 - decay_frac))))
    if t <= w:
        return lr_peak * (float(t) / float(max(1, w)))
    if t <= s_end:
        return float(lr_peak)
    prog = min(1.0, float(t - s_end) / float(max(1, cap_t - s_end)))
    return float(lr_peak) + (float(lr_end) - float(lr_peak)) * prog


def wsd_lr_segment_integrals(
    total_steps: int = 512,
    *,
    warmup_steps: int = LOCKED_WSD_WARMUP_STEPS,
    decay_frac: float = LOCKED_WSD_DECAY_FRAC,
    lr_peak: float = LOCKED_WSD_PEAK_LR,
    lr_end: float = LOCKED_WSD_END_LR,
) -> dict[str, Any]:
    """Measure exact discrete LR-sum integrals for every segment of WSD."""
    s_end = max(warmup_steps, int(round(total_steps * (1.0 - decay_frac))))
    lrs = [
        wsd_lr_schedule(
            t, total_steps, warmup_steps=warmup_steps, decay_frac=decay_frac, lr_peak=lr_peak, lr_end=lr_end
        )
        for t in range(1, total_steps + 1)
    ]
    return {
        "total_steps": int(total_steps),
        "warmup_end_step": int(warmup_steps),
        "plateau_end_step": int(s_end),
        "warmup_lr_integral": sum(lrs[:warmup_steps]),
        "plateau_lr_integral": sum(lrs[warmup_steps:s_end]),
        "cooldown_lr_integral": sum(lrs[s_end:]),
        "total_lr_integral": sum(lrs),
        "post_s150_to_s256_integral": sum(lrs[149:256]) if total_steps >= 256 else None,
        "post_s150_to_end_integral": sum(lrs[149:]) if total_steps >= 150 else None,
    }


def rslora_scaling(rank: int, *, alpha: float = LOCKED_RSLORA_ALPHA) -> float:
    """Locked rsLoRA scaling `sqrt(alpha / rank) = 4.0 / sqrt(rank)` for `alpha = 16`."""
    if rank <= 0:
        raise ValueError(f"rank must be > 0, got {rank}")
    if alpha <= 0.0:
        raise ValueError(f"alpha must be > 0, got {alpha}")
    return math.sqrt(float(alpha) / float(rank))


def active_lora_q_rows_summary(
    *,
    n_fa_layers: int = 8,
    rank: int = 16,
    q_hidden_total: int = 8192,
    q_gate_dead_rows: int = 4096,
    k_dim: int = 1024,
    v_dim: int = 1024,
    o_dim: int = 4096,
    d_model: int = 2560,
    gate_isolated: bool = True,
) -> dict[str, Any]:
    """Compute exact nominal vs active trainable LoRA parameter counts (Q/K/V/O)."""
    # Per layer: lora_A (in * r) + lora_B (out * r)
    q_nom = (d_model + q_hidden_total) * rank
    k_nom = (d_model + k_dim) * rank
    v_nom = (d_model + v_dim) * rank
    o_nom = (o_dim + d_model) * rank
    nominal_total = n_fa_layers * (q_nom + k_nom + v_nom + o_nom)
    dead_rows_params = (n_fa_layers * q_gate_dead_rows * rank) if gate_isolated else 0
    active_total = nominal_total - dead_rows_params
    return {
        "n_fa_layers": n_fa_layers,
        "rank": rank,
        "gate_isolated": gate_isolated,
        "nominal_params": nominal_total,
        "dead_q_gate_b_params": dead_rows_params,
        "active_params": active_total,
        "dead_fraction": float(dead_rows_params) / float(nominal_total),
        "rslora_scaling": rslora_scaling(rank),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Dot #58 per-flow clip order & lagged W_10^addr EMA audit.")
    parser.add_argument("--self-check", action="store_true")
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args(argv)
    if not args.self_check:
        parser.error("Specify --self-check")
    payload = {
        "jump_spike_audit": audit_jump_spike_decoupling(),
        "beta2_0p98": adamw_beta2_half_life(0.98),
        "beta2_0p999": adamw_beta2_half_life(0.999),
        "wsd_512_integrals": wsd_lr_segment_integrals(512),
        "rslora_and_rows": active_lora_q_rows_summary(rank=16, gate_isolated=True),
    }
    if args.out is not None:
        write_finite_json(args.out, payload)
    else:
        print(json.dumps(payload, indent=2, sort_keys=True, allow_nan=False))
    return 0 if all(payload["jump_spike_audit"]["assertions"].values()) else 1


if __name__ == "__main__":
    raise SystemExit(main())
