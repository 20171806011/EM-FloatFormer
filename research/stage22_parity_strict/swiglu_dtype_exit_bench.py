"""Matched-exit-dtype SwiGLU quadratic cross-term benchmark (Dot2API #58 Amendment #5).

Compares across realistic activation and LoRA-delta magnitude regimes:
  1. `pure_bf16`             : BF16 inputs -> BF16 SiLU/mul/sub -> BF16 exit
  2. `fp32_fused_bf16_exit`  : FP32 inputs -> FP32 fused delta -> BF16 exit
                               (matches M2-act path entering BF16 `down_proj`)
  3. `fp32_fused_bf16_exit_bf16in`
                             : BF16-quantized inputs -> FP32 fused delta -> BF16 exit
                               (isolates intermediate fusion from input precision)
  4. `fp32_exit`             : FP32 inputs -> FP32 fused delta -> FP32 exit

Measured against BOTH:
  - Continuous FP64 reference (`ref_fp64`)
  - Matched BF16-exit oracle (`ref_fp64.to(bfloat16)`) for BF16-exit arms

Separately measures:
  - Exact BF16 ULP and half-ULP at each regime's base magnitude `|g0|`
    (demonstrating half-ULP scales linearly with magnitude)
  - Standalone re-centered delta `dy = SiLU(g0+dg)*(u0+du) - SiLU(g0)*u0`
  - Isolated quadratic/bilinear cross-term via exact 4-point mixed difference
    `Q = F(g0+dg,u0+du) - F(g0+dg,u0) - F(g0,u0+du) + F(g0,u0)`
  - Additive residual exit `base_bf16 + dy_exit` (contrasting re-centered
    `down_proj(dy)` exit against additive large-magnitude exit)
  - Downstream BF16 `down_proj` exit (`dy_exit_bf16 @ W_down_bf16.T`)
  - Autograd backward gradients (`dL/ddg`, `dL/ddu`) exact-zero and relative error
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path
from typing import Any, Sequence

import torch
import torch.nn.functional as F

from . import PARITY_STRICT_SPEC_ID, write_finite_json


@dataclass(frozen=True)
class MagnitudeRegime:
    """One realistic `(base_mag, delta_mag)` operating point for SwiGLU benchmarking."""

    name: str
    g0_scale: float
    u0_scale: float
    dg_scale: float
    du_scale: float
    description: str


DEFAULT_REGIMES: tuple[MagnitudeRegime, ...] = (
    MagnitudeRegime(
        name="sub_ulp_low_base",
        g0_scale=0.125,
        u0_scale=0.125,
        dg_scale=2e-4,
        du_scale=2e-4,
        description="Low activation magnitude |g0|~0.125 (half-ULP ~4.88e-4), delta inside deadzone",
    ),
    MagnitudeRegime(
        name="tiny_delta_unit_base",
        g0_scale=1.0,
        u0_scale=1.0,
        dg_scale=1e-5,
        du_scale=1e-5,
        description="Unit base with tiny early-step delta 1e-5 (cross-term ~1e-10, still normal BF16)",
    ),
    MagnitudeRegime(
        name="early_lora_unit_base",
        g0_scale=1.0,
        u0_scale=1.0,
        dg_scale=1e-4,
        du_scale=1e-4,
        description="Canonical early LoRA step |g0|~1.0 (half-ULP ~3.91e-3), |dg|=|du|~1e-4",
    ),
    MagnitudeRegime(
        name="mid_deadzone_unit_base",
        g0_scale=1.0,
        u0_scale=1.0,
        dg_scale=5e-4,
        du_scale=5e-4,
        description="Unit base with |dg|=|du|~5e-4 squarely inside BF16 half-ULP",
    ),
    MagnitudeRegime(
        name="near_ulp_unit_base",
        g0_scale=1.0,
        u0_scale=1.0,
        dg_scale=3e-3,
        du_scale=3e-3,
        description="Borderline BF16 half-ULP regime at |g0|~1.0",
    ),
    MagnitudeRegime(
        name="super_ulp_unit_base",
        g0_scale=1.0,
        u0_scale=1.0,
        dg_scale=5e-2,
        du_scale=5e-2,
        description="Trained LoRA regime well above BF16 half-ULP where pure BF16 survives",
    ),
    MagnitudeRegime(
        name="large_base_moderate_delta",
        g0_scale=4.0,
        u0_scale=4.0,
        dg_scale=1e-2,
        du_scale=1e-2,
        description="High activation |g0|~4.0 (half-ULP ~1.56e-2), moderate delta 1e-2",
    ),
    MagnitudeRegime(
        name="extreme_outlier_channel",
        g0_scale=16.0,
        u0_scale=16.0,
        dg_scale=3e-2,
        du_scale=3e-2,
        description="Outlier MLP channel |g0|~16.0 (half-ULP ~6.25e-2), delta 3e-2",
    ),
)


def bf16_ulp_and_half_ulp(abs_mag: float) -> dict[str, float]:
    """Return exact BF16 ULP and half-ULP at positive finite magnitude `abs_mag`."""
    x = abs(float(abs_mag))
    if not math.isfinite(x) or x <= 0.0:
        raise ValueError(f"abs_mag must be finite and > 0, got {abs_mag}")
    # BF16 has 7 explicit mantissa bits (8 bits of significand precision), min normal 2^-126
    exp = math.floor(math.log2(x))
    ulp = math.ldexp(1.0, max(-133, exp - 7))
    # Cross-check with PyTorch bfloat16 rounding boundary for normal values
    val_bf16 = torch.tensor(x, dtype=torch.bfloat16)
    hi_bf16 = torch.nextafter(val_bf16, torch.tensor(float("inf"), dtype=torch.bfloat16))
    torch_ulp = float(hi_bf16.to(torch.float64).item() - val_bf16.to(torch.float64).item())
    return {
        "abs_mag": x,
        "bf16_ulp_analytic": float(ulp),
        "bf16_half_ulp_analytic": float(0.5 * ulp),
        "bf16_ulp_torch_nextafter": float(torch_ulp),
        "bf16_half_ulp_torch_nextafter": float(0.5 * torch_ulp),
    }


def _swiglu(g: torch.Tensor, u: torch.Tensor) -> torch.Tensor:
    return F.silu(g) * u


def _swiglu_delta(g0: torch.Tensor, u0: torch.Tensor, dg: torch.Tensor, du: torch.Tensor) -> torch.Tensor:
    return _swiglu(g0 + dg, u0 + du) - _swiglu(g0, u0)


def _swiglu_cross_term_4pt(g0: torch.Tensor, u0: torch.Tensor, dg: torch.Tensor, du: torch.Tensor) -> torch.Tensor:
    """Naive 4-point mixed second difference (exposes catastrophic cancellation even in FP32)."""
    return (
        _swiglu(g0 + dg, u0 + du)
        - _swiglu(g0 + dg, u0)
        - _swiglu(g0, u0 + du)
        + _swiglu(g0, u0)
    )


def _swiglu_cross_term_factored(g0: torch.Tensor, dg: torch.Tensor, du: torch.Tensor) -> torch.Tensor:
    """Numerically stable factored bilinear cross-term `(SiLU(g0 + dg) - SiLU(g0)) * du`."""
    return (F.silu(g0 + dg) - F.silu(g0)) * du


def _compare_tensors(cand: torch.Tensor, ref: torch.Tensor, *, norm_floor: float = 1e-30) -> dict[str, Any]:
    c = cand.detach().to(torch.float64).reshape(-1)
    r = ref.detach().to(torch.float64).reshape(-1)
    c_finite = bool(torch.isfinite(c).all().item())
    r_finite = bool(torch.isfinite(r).all().item())
    if not (c_finite and r_finite):
        return {
            "finite": False,
            "exact_zero_rate": None,
            "sign_match_rate": None,
            "rel_l2_err": None,
            "cos_sim": None,
            "norm_ratio": None,
            "max_abs_err": None,
        }
    ref_nz = r != 0.0
    n_nz = int(ref_nz.sum().item())
    exact_zero_rate = float((c == 0.0).sum().item()) / float(max(1, c.numel()))
    if n_nz > 0:
        sign_match = float((torch.sign(c[ref_nz]) == torch.sign(r[ref_nz])).sum().item()) / float(n_nz)
    else:
        sign_match = 1.0

    r_norm = float(torch.linalg.vector_norm(r).item())
    c_norm = float(torch.linalg.vector_norm(c).item())
    diff_norm = float(torch.linalg.vector_norm(c - r).item())
    max_abs = float((c - r).abs().max().item()) if r.numel() > 0 else 0.0
    denom = max(r_norm, norm_floor)
    rel_l2 = diff_norm / denom if r_norm > 0.0 else (0.0 if c_norm == 0.0 else None)
    norm_ratio = (c_norm / denom) if r_norm > 0.0 else (1.0 if c_norm == 0.0 else None)
    if r_norm > 0.0 and c_norm > 0.0:
        cos = float(torch.dot(c, r).item()) / max(r_norm * c_norm, norm_floor * norm_floor)
        cos = max(-1.0, min(1.0, cos))
    elif r_norm == 0.0 and c_norm == 0.0:
        cos = 1.0
    else:
        cos = 0.0

    return {
        "finite": True,
        "exact_zero_rate": exact_zero_rate,
        "sign_match_rate": sign_match,
        "rel_l2_err": float(rel_l2) if rel_l2 is not None and math.isfinite(rel_l2) else None,
        "cos_sim": float(cos) if math.isfinite(cos) else None,
        "norm_ratio": float(norm_ratio) if norm_ratio is not None and math.isfinite(norm_ratio) else None,
        "max_abs_err": float(max_abs),
    }


def _eval_arm(
    arm_name: str,
    g0_64: torch.Tensor,
    u0_64: torch.Tensor,
    dg_64: torch.Tensor,
    du_64: torch.Tensor,
    upstream_64: torch.Tensor,
    w_down_bf16: torch.Tensor,
    *,
    ref_delta_64: torch.Tensor,
    ref_cross_64: torch.Tensor,
    ref_add_64: torch.Tensor,
    ref_down_64: torch.Tensor,
    ref_down_factored_64: torch.Tensor,
    ref_grad_dg_64: torch.Tensor,
    ref_grad_du_64: torch.Tensor,
    ref_cross_grad_dg_64: torch.Tensor,
    ref_cross_grad_du_64: torch.Tensor,
) -> dict[str, Any]:
    """Evaluate one precision/exit-dtype arm with matched exit oracle comparisons."""
    if arm_name == "pure_bf16":
        compute_dt, input_dt, exit_dt = torch.bfloat16, torch.bfloat16, torch.bfloat16
    elif arm_name == "fp32_fused_bf16_exit":
        compute_dt, input_dt, exit_dt = torch.float32, torch.float32, torch.bfloat16
    elif arm_name == "fp32_fused_bf16_exit_bf16in":
        compute_dt, input_dt, exit_dt = torch.float32, torch.bfloat16, torch.bfloat16
    elif arm_name == "fp32_exit":
        compute_dt, input_dt, exit_dt = torch.float32, torch.float32, torch.float32
    else:
        raise ValueError(f"Unknown arm: {arm_name!r}")

    # Forward delta + autograd gradients
    g0 = g0_64.to(dtype=input_dt).to(dtype=compute_dt)
    u0 = u0_64.to(dtype=input_dt).to(dtype=compute_dt)
    dg = dg_64.to(dtype=input_dt).to(dtype=compute_dt).detach().requires_grad_(True)
    du = du_64.to(dtype=input_dt).to(dtype=compute_dt).detach().requires_grad_(True)
    up = upstream_64.to(dtype=exit_dt)

    dy_raw = _swiglu_delta(g0, u0, dg, du)
    dy_exit = dy_raw.to(dtype=exit_dt)
    loss = (dy_exit * up).sum()
    loss.backward()
    grad_dg = dg.grad.detach() if dg.grad is not None else torch.zeros_like(dg)
    grad_du = du.grad.detach() if du.grad is not None else torch.zeros_like(du)

    # Naive 4-point mixed second difference (shows FP32 cancellation when dg*du < ~6e-8 * |g0*u0|)
    dg_c = dg_64.to(dtype=input_dt).to(dtype=compute_dt).detach().requires_grad_(True)
    du_c = du_64.to(dtype=input_dt).to(dtype=compute_dt).detach().requires_grad_(True)
    q_raw = _swiglu_cross_term_4pt(g0, u0, dg_c, du_c)
    q_exit = q_raw.to(dtype=exit_dt)
    loss_c = (q_exit * up).sum()
    loss_c.backward()
    c_grad_dg = dg_c.grad.detach() if dg_c.grad is not None else torch.zeros_like(dg_c)
    c_grad_du = du_c.grad.detach() if du_c.grad is not None else torch.zeros_like(du_c)

    # Factored fused cross-term `(SiLU(g0+dg) - SiLU(g0)) * du`
    dg_f = dg_64.to(dtype=input_dt).to(dtype=compute_dt).detach().requires_grad_(True)
    du_f = du_64.to(dtype=input_dt).to(dtype=compute_dt).detach().requires_grad_(True)
    qf_raw = _swiglu_cross_term_factored(g0, dg_f, du_f)
    qf_exit = qf_raw.to(dtype=exit_dt)
    loss_f = (qf_exit * up).sum()
    loss_f.backward()
    f_grad_dg = dg_f.grad.detach() if dg_f.grad is not None else torch.zeros_like(dg_f)
    f_grad_du = du_f.grad.detach() if du_f.grad is not None else torch.zeros_like(du_f)

    # Additive exit contrast (adding dy back onto base_y at exit_dt)
    base_y = _swiglu(g0, u0).to(dtype=exit_dt)
    add_exit = base_y + dy_exit

    # Downstream BF16 down_proj exit (`M2-act` enters BF16 `down_proj` directly)
    q_down_bf16 = torch.matmul(q_exit.to(dtype=torch.bfloat16), w_down_bf16.T)
    qf_down_bf16 = torch.matmul(qf_exit.to(dtype=torch.bfloat16), w_down_bf16.T)

    # Matched exit-dtype oracle: FP64 truth cast directly to `exit_dt`
    ref_delta_exit = ref_delta_64.to(dtype=exit_dt)
    ref_cross_exit = ref_cross_64.to(dtype=exit_dt)
    ref_add_exit = ref_add_64.to(dtype=exit_dt)
    ref_down_exit = ref_down_64.to(dtype=torch.bfloat16)
    ref_down_factored_exit = ref_down_factored_64.to(dtype=torch.bfloat16)

    return {
        "arm": arm_name,
        "input_dtype": str(input_dt),
        "compute_dtype": str(compute_dt),
        "exit_dtype": str(exit_dt),
        "delta_vs_fp64": _compare_tensors(dy_exit, ref_delta_64),
        "delta_vs_matched_exit_oracle": _compare_tensors(dy_exit, ref_delta_exit),
        "cross_term_4pt_vs_fp64": _compare_tensors(q_exit, ref_cross_64),
        "cross_term_4pt_vs_matched_exit_oracle": _compare_tensors(q_exit, ref_cross_exit),
        "cross_term_factored_vs_fp64": _compare_tensors(qf_exit, ref_cross_64),
        "cross_term_factored_vs_matched_exit_oracle": _compare_tensors(qf_exit, ref_cross_exit),
        "additive_exit_diff_vs_base": _compare_tensors(add_exit - base_y, ref_delta_64),
        "additive_exit_vs_matched_exit_oracle": _compare_tensors(add_exit, ref_add_exit),
        "down_proj_cross_4pt_vs_fp64": _compare_tensors(q_down_bf16, ref_down_64),
        "down_proj_cross_4pt_vs_bf16_oracle": _compare_tensors(q_down_bf16, ref_down_exit),
        "down_proj_cross_factored_vs_fp64": _compare_tensors(qf_down_bf16, ref_down_factored_64),
        "down_proj_cross_factored_vs_bf16_oracle": _compare_tensors(qf_down_bf16, ref_down_factored_exit),
        "grad_delta_dg_vs_fp64": _compare_tensors(grad_dg, ref_grad_dg_64),
        "grad_delta_du_vs_fp64": _compare_tensors(grad_du, ref_grad_du_64),
        "grad_cross_4pt_dg_vs_fp64": _compare_tensors(c_grad_dg, ref_cross_grad_dg_64),
        "grad_cross_4pt_du_vs_fp64": _compare_tensors(c_grad_du, ref_cross_grad_du_64),
        "grad_cross_factored_dg_vs_fp64": _compare_tensors(f_grad_dg, ref_cross_grad_dg_64),
        "grad_cross_factored_du_vs_fp64": _compare_tensors(f_grad_du, ref_cross_grad_du_64),
    }


def benchmark_regime(
    regime: MagnitudeRegime,
    *,
    n_rows: int = 128,
    d_ff: int = 64,
    d_out: int = 16,
    seed: int = 20261219,
) -> dict[str, Any]:
    """Run all 4 precision/exit arms on one deterministic magnitude regime."""
    gen = torch.Generator(device="cpu").manual_seed(seed)
    # Fixed-magnitude random-sign base vectors so half-ULP at `g0_scale` is cleanly probed
    g0_mag = 0.5 + torch.rand((n_rows, d_ff), generator=gen, dtype=torch.float64)
    g0_sgn = torch.where(torch.rand((n_rows, d_ff), generator=gen, dtype=torch.float64) >= 0.5, 1.0, -1.0)
    u0_mag = 0.5 + torch.rand((n_rows, d_ff), generator=gen, dtype=torch.float64)
    u0_sgn = torch.where(torch.rand((n_rows, d_ff), generator=gen, dtype=torch.float64) >= 0.5, 1.0, -1.0)
    g0_64 = g0_sgn * g0_mag * float(regime.g0_scale)
    u0_64 = u0_sgn * u0_mag * float(regime.u0_scale)

    dg_64 = torch.randn((n_rows, d_ff), generator=gen, dtype=torch.float64) * float(regime.dg_scale)
    du_64 = torch.randn((n_rows, d_ff), generator=gen, dtype=torch.float64) * float(regime.du_scale)
    upstream_64 = torch.randn((n_rows, d_ff), generator=gen, dtype=torch.float64)
    w_down_64 = torch.randn((d_out, d_ff), generator=gen, dtype=torch.float64) / math.sqrt(float(d_ff))
    w_down_bf16 = w_down_64.to(dtype=torch.bfloat16)

    # Exact FP64 references
    dg_r = dg_64.detach().clone().requires_grad_(True)
    du_r = du_64.detach().clone().requires_grad_(True)
    ref_delta_64 = _swiglu_delta(g0_64, u0_64, dg_r, du_r)
    (ref_delta_64 * upstream_64).sum().backward()
    ref_grad_dg_64 = dg_r.grad.detach().clone()
    ref_grad_du_64 = du_r.grad.detach().clone()

    dg_rc = dg_64.detach().clone().requires_grad_(True)
    du_rc = du_64.detach().clone().requires_grad_(True)
    ref_cross_64 = _swiglu_cross_term_factored(g0_64, dg_rc, du_rc)
    (ref_cross_64 * upstream_64).sum().backward()
    ref_cross_grad_dg_64 = dg_rc.grad.detach().clone()
    ref_cross_grad_du_64 = du_rc.grad.detach().clone()

    ref_add_64 = _swiglu(g0_64, u0_64) + ref_delta_64
    ref_down_64 = torch.matmul(ref_cross_64, w_down_64.T)
    ref_down_factored_64 = ref_down_64

    arms = (
        "pure_bf16",
        "fp32_fused_bf16_exit",
        "fp32_fused_bf16_exit_bf16in",
        "fp32_exit",
    )
    results = {
        arm: _eval_arm(
            arm,
            g0_64,
            u0_64,
            dg_64,
            du_64,
            upstream_64,
            w_down_bf16,
            ref_delta_64=ref_delta_64,
            ref_cross_64=ref_cross_64,
            ref_add_64=ref_add_64,
            ref_down_64=ref_down_64,
            ref_down_factored_64=ref_down_factored_64,
            ref_grad_dg_64=ref_grad_dg_64,
            ref_grad_du_64=ref_grad_du_64,
            ref_cross_grad_dg_64=ref_cross_grad_dg_64,
            ref_cross_grad_du_64=ref_cross_grad_du_64,
        )
        for arm in arms
    }
    return {
        "regime": asdict(regime),
        "bf16_ulp_at_g0_scale": bf16_ulp_and_half_ulp(regime.g0_scale),
        "ref_cross_l2_norm": float(torch.linalg.vector_norm(ref_cross_64.reshape(-1)).item()),
        "ref_delta_l2_norm": float(torch.linalg.vector_norm(ref_delta_64.reshape(-1)).item()),
        "arms": results,
    }


def run_benchmark(
    regimes: Sequence[MagnitudeRegime] = DEFAULT_REGIMES,
    *,
    n_rows: int = 128,
    d_ff: int = 64,
    d_out: int = 16,
    seed: int = 20261219,
) -> dict[str, Any]:
    """Run the full matched-exit-dtype SwiGLU benchmark across magnitude regimes."""
    torch.set_num_threads(1)
    entries = [
        benchmark_regime(r, n_rows=n_rows, d_ff=d_ff, d_out=d_out, seed=seed + idx)
        for idx, r in enumerate(regimes)
    ]
    summary_rows: list[dict[str, Any]] = []
    for e in entries:
        rn = e["regime"]["name"]
        pure = e["arms"]["pure_bf16"]
        f_bf16 = e["arms"]["fp32_fused_bf16_exit"]
        f_bf16in = e["arms"]["fp32_fused_bf16_exit_bf16in"]
        f_fp32 = e["arms"]["fp32_exit"]
        summary_rows.append(
            {
                "regime": rn,
                "half_ulp_at_g0": e["bf16_ulp_at_g0_scale"]["bf16_half_ulp_analytic"],
                "dg_scale": e["regime"]["dg_scale"],
                "pure_bf16_cross_factored_zero_rate": pure["cross_term_factored_vs_fp64"]["exact_zero_rate"],
                "fp32_fused_bf16_exit_cross_factored_zero_rate": f_bf16["cross_term_factored_vs_fp64"]["exact_zero_rate"],
                "fp32_fused_bf16_exit_bf16in_cross_factored_zero_rate": f_bf16in["cross_term_factored_vs_fp64"]["exact_zero_rate"],
                "fp32_exit_cross_factored_zero_rate": f_fp32["cross_term_factored_vs_fp64"]["exact_zero_rate"],
                "pure_bf16_cross_factored_rel_l2": pure["cross_term_factored_vs_fp64"]["rel_l2_err"],
                "fp32_fused_bf16_exit_cross_factored_rel_l2": f_bf16["cross_term_factored_vs_fp64"]["rel_l2_err"],
                "fp32_exit_cross_factored_rel_l2": f_fp32["cross_term_factored_vs_fp64"]["rel_l2_err"],
                "fp32_fused_bf16_exit_cross_4pt_zero_rate": f_bf16["cross_term_4pt_vs_fp64"]["exact_zero_rate"],
                "fp32_exit_cross_4pt_rel_l2": f_fp32["cross_term_4pt_vs_fp64"]["rel_l2_err"],
                "pure_bf16_down_proj_factored_rel_l2": pure["down_proj_cross_factored_vs_fp64"]["rel_l2_err"],
                "fp32_fused_bf16_exit_down_proj_factored_rel_l2": f_bf16["down_proj_cross_factored_vs_fp64"]["rel_l2_err"],
                "pure_bf16_additive_diff_zero_rate": pure["additive_exit_diff_vs_base"]["exact_zero_rate"],
                "fp32_fused_bf16_exit_additive_diff_zero_rate": f_bf16["additive_exit_diff_vs_base"]["exact_zero_rate"],
                "pure_bf16_grad_cross_factored_dg_zero_rate": pure["grad_cross_factored_dg_vs_fp64"]["exact_zero_rate"],
                "fp32_fused_bf16_exit_grad_cross_factored_dg_zero_rate": f_bf16["grad_cross_factored_dg_vs_fp64"]["exact_zero_rate"],
            }
        )
    return {
        "spec_id": PARITY_STRICT_SPEC_ID,
        "torch_version": torch.__version__,
        "device": "cpu",
        "num_threads": int(torch.get_num_threads()),
        "n_rows": int(n_rows),
        "d_ff": int(d_ff),
        "d_out": int(d_out),
        "seed": int(seed),
        "note": (
            "Matches exit dtype when comparing `pure_bf16` vs `fp32_fused_bf16_exit` "
            "(both BF16 exit) against `ref_fp64.to(bfloat16)` and continuous FP64, "
            "and contrasts re-centered `down_proj` exit vs additive residual exit."
        ),
        "summary_table": summary_rows,
        "regimes": entries,
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Matched-exit-dtype SwiGLU cross-term benchmark.")
    parser.add_argument("--run", action="store_true", help="Execute benchmark and print or write JSON.")
    parser.add_argument("--out", type=Path, default=None, help="Optional finite JSON report output path.")
    args = parser.parse_args(argv)
    if not args.run:
        parser.error("Specify --run")
    payload = run_benchmark()
    if args.out is not None:
        write_finite_json(args.out, payload)
    else:
        print(json.dumps(payload["summary_table"], indent=2, sort_keys=True, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
