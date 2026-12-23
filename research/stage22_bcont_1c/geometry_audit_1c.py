"""Stage 22C Symmetric BF16 Geometry & `3a-residual-orthogonal` Audit (`H=2560`, CPU).

Implements Astra 6.3 Section 8.3 symmetric geometry verification comparing `rnd_raw` (`B-Cont-Fixed`)
vs `rnd_bal_strong` (`B-Cont-Fixed`) plus `rnd_bal_3a_orth` (`B-Cont-Adapt`, 960 params):

1. **`SameAddress_DifferentPhase`**:
   Counterfactual phase flips across `B1`, `B_ABST`, `B2-jump`, and `B2-comp`, reporting BF16 input
   L2 distance, cosine similarity, exact verification of `cos(z_+, z_-) = 1 - 2 f_h`, min separable
   margin, post-RMSNorm (`eps=1e-6`) vector statistics, blind-anchor recovery max error (`<= 0.05`),
   and `POWER_68`/`NULL_68`/`TEXT_STRUCT` bit-identity (`0.0`).
2. **`DifferentAddress_SamePhase`**:
   Distinct pair rows (`p_a != p_b`) carrying identical quantized phase vectors `(r0, m0, r1, m1)`,
   split by `shared_endpoint` (Hamming 4 in cols `2:17`) vs `disjoint_endpoints` (Hamming 6),
   explicitly quantifying the structural separation shrinkage induced by `struct=0.65x` / `phase=2.0x`.
3. **`3a-residual-orthogonal` (`rnd_bal_3a_orth`)**:
   Verifies `Q_24^T Q_24 = I_24`, `U^T U = I_40`, `Q_24^T U = 0` (`<= 1e-5`), exact `960` FP32 params,
   exact `0.0` init diff vs `rnd_bal_strong`, post-perturbation `Q_24` readback preservation in FP32
   & BF16, blind-anchor recovery `<= 0.05`, exact `0.0` residual on `POWER_68`/`NULL_68`/`TEXT_STRUCT`,
   and exact `0.0` residual on pure text (`m_i == 0`).

Usage:
  python -B -m research.stage22_bcont_1c.geometry_audit_1c
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import time
from typing import Any, Sequence

import torch
import torch.nn.functional as F

from research.stage20_rcg_rnd.data_s20 import (
    MAX_SLOTS,
    PAIR_INDICES,
    QuantizedOperatorState,
    canon_zero_f32,
    encode_s20_state_to_307d_rows,
    extract_24d_from_307d,
    extract_s20_operator_state,
    verify_lossless_24_to_307,
)

from . import (
    S22C_3A_ORTH_PARAM_COUNT,
    S22C_BAL_STRONG_DIAG,
    S22C_BF16_RECOVERY_TOL,
    S22C_DOMAIN_PREFIX,
    S22C_HOST_HIDDEN_SIZE,
    S22C_LOCKED_EMBED_C,
    S22C_ORTHO_TOL,
    S22C_Q_SEED,
    S22C_RAW_24_DIM,
    S22C_SPEC_ID,
)
from .data_s22c import (
    build_s22c_ab_panel,
    build_s22c_b1_panel,
    build_s22c_b2_panel,
)
from .frontend_s22c import (
    S22CBContFrontend,
    audit_s22c_frontend_invariants,
    build_s22c_q64_verified,
)

RMSNORM_EPS: float = 1e-6


def _tensor_raw_bytes(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


def _unit_rmsnorm_bf16(x_bf16: torch.Tensor, eps: float = RMSNORM_EPS) -> torch.Tensor:
    """Apply Qwen3.5-style RMSNorm (`y = x / sqrt(mean(x^2) + eps)`) with nominal unit weight in BF16."""
    xf = x_bf16.to(dtype=torch.float32)
    rms = torch.sqrt(xf.pow(2).mean(dim=-1, keepdim=True) + float(eps))
    return (xf / rms).to(dtype=torch.bfloat16)


def _pair_vector_metrics(
    v_a_f32: torch.Tensor,
    v_b_f32: torch.Tensor,
    z_a_f32: torch.Tensor,
    z_b_f32: torch.Tensor,
    x_a_bf16: torch.Tensor,
    x_b_bf16: torch.Tensor,
) -> dict[str, float]:
    """Compute exact FP32 `f_h` & `cos(z_a, z_b) = 1 - 2 f_h` plus BF16 input & post-RMSNorm geometry."""
    # Exact equal-norm / general orthogonal-decomposition flipped energy fraction:
    # m = (v_a + v_b)/2, h = (v_a - v_b)/2; when ||v_a|| == ||v_b||, m _|_ h and
    # f_h = ||h||^2 / (||m||^2 + ||h||^2) = ||v_a - v_b||^2 / (2*(||v_a||^2 + ||v_b||^2))
    va_sq = float(v_a_f32.pow(2).sum().item())
    vb_sq = float(v_b_f32.pow(2).sum().item())
    diff_v_sq = float((v_a_f32 - v_b_f32).pow(2).sum().item())
    f_h_raw = diff_v_sq / (2.0 * (va_sq + vb_sq))

    # Unit-sphere identity: f_h_unit = ||z_a - z_b||^2 / 4 => cos(z_a, z_b) = 1 - 2 * f_h_unit identically
    diff_z_sq = float((z_a_f32 - z_b_f32).pow(2).sum().item())
    f_h_unit = 0.25 * diff_z_sq
    cos_z_f32 = float(F.cosine_similarity(z_a_f32.unsqueeze(0), z_b_f32.unsqueeze(0)).item())
    cos_identity_err_raw = abs(cos_z_f32 - (1.0 - 2.0 * f_h_raw))
    cos_identity_err_unit = abs(cos_z_f32 - (1.0 - 2.0 * f_h_unit))

    # BF16 input geometry
    xa = x_a_bf16.to(dtype=torch.float32)
    xb = x_b_bf16.to(dtype=torch.float32)
    bf16_l2 = float(torch.linalg.norm(xa - xb).item())
    bf16_cos = float(F.cosine_similarity(xa.unsqueeze(0), xb.unsqueeze(0)).item())
    bf16_norm_a = float(torch.linalg.norm(xa).item())
    bf16_norm_b = float(torch.linalg.norm(xb).item())
    bf16_one_minus_cos = 1.0 - bf16_cos

    # Post-RMSNorm (unit weight, eps=1e-6, BF16) geometry
    ra = _unit_rmsnorm_bf16(x_a_bf16).to(dtype=torch.float32)
    rb = _unit_rmsnorm_bf16(x_b_bf16).to(dtype=torch.float32)
    rms_l2 = float(torch.linalg.norm(ra - rb).item())
    rms_cos = float(F.cosine_similarity(ra.unsqueeze(0), rb.unsqueeze(0)).item())
    rms_norm_a = float(torch.linalg.norm(ra).item())
    rms_rms_a = float(torch.sqrt(ra.pow(2).mean()).item())

    return {
        "f_h_raw": f_h_raw,
        "f_h_unit": f_h_unit,
        "cos_z_f32": cos_z_f32,
        "one_minus_2fh_raw": 1.0 - 2.0 * f_h_raw,
        "cos_identity_abs_err_raw": cos_identity_err_raw,
        "cos_identity_abs_err_unit": cos_identity_err_unit,
        "bf16_l2_dist": bf16_l2,
        "bf16_cos": bf16_cos,
        "bf16_one_minus_cos": bf16_one_minus_cos,
        "bf16_norm_mean": 0.5 * (bf16_norm_a + bf16_norm_b),
        "post_rmsnorm_l2_dist": rms_l2,
        "post_rmsnorm_cos": rms_cos,
        "post_rmsnorm_one_minus_cos": 1.0 - rms_cos,
        "post_rmsnorm_norm": rms_norm_a,
        "post_rmsnorm_rms": rms_rms_a,
    }


def _aggregate_metrics(records: Sequence[dict[str, float]]) -> dict[str, Any]:
    if not records:
        return {"count": 0}
    n = float(len(records))

    def _mean(key: str) -> float:
        return sum(r[key] for r in records) / n

    def _min(key: str) -> float:
        return min(r[key] for r in records)

    def _max(key: str) -> float:
        return max(r[key] for r in records)

    return {
        "count": len(records),
        "f_h_raw_mean": _mean("f_h_raw"),
        "f_h_raw_min": _min("f_h_raw"),
        "f_h_raw_max": _max("f_h_raw"),
        "f_h_unit_mean": _mean("f_h_unit"),
        "cos_z_f32_mean": _mean("cos_z_f32"),
        "cos_identity_max_abs_err_raw": _max("cos_identity_abs_err_raw"),
        "cos_identity_max_abs_err_unit": _max("cos_identity_abs_err_unit"),
        "bf16_l2_dist_mean": _mean("bf16_l2_dist"),
        "bf16_l2_dist_min": _min("bf16_l2_dist"),
        "bf16_l2_dist_max": _max("bf16_l2_dist"),
        "bf16_cos_mean": _mean("bf16_cos"),
        "bf16_cos_min": _min("bf16_cos"),
        "bf16_cos_max": _max("bf16_cos"),
        "min_separable_margin_bf16_l2": _min("bf16_l2_dist"),
        "min_separable_margin_bf16_one_minus_cos": _min("bf16_one_minus_cos"),
        "bf16_input_norm_mean": _mean("bf16_norm_mean"),
        "post_rmsnorm_l2_dist_mean": _mean("post_rmsnorm_l2_dist"),
        "post_rmsnorm_l2_dist_min": _min("post_rmsnorm_l2_dist"),
        "post_rmsnorm_l2_dist_max": _max("post_rmsnorm_l2_dist"),
        "post_rmsnorm_cos_mean": _mean("post_rmsnorm_cos"),
        "post_rmsnorm_cos_min": _min("post_rmsnorm_cos"),
        "post_rmsnorm_cos_max": _max("post_rmsnorm_cos"),
        "post_rmsnorm_norm_mean": _mean("post_rmsnorm_norm"),
        "post_rmsnorm_rms_mean": _mean("post_rmsnorm_rms"),
        "min_separable_margin_post_rmsnorm_l2": _min("post_rmsnorm_l2_dist"),
    }


def _make_synthetic_uniform_phase_state(r0: int, m0: int, r1: int, m1: int) -> QuantizedOperatorState:
    """Create a valid 4-slot canonical operator state where ALL 6 pair rows carry the exact same
    quantized phase vector `(r0, m0, r1, m1)`, enabling exact `DifferentAddress_SamePhase` comparisons
    across all `C(6, 2) = 15` distinct pair addresses (`12` shared-endpoint + `3` disjoint-endpoint).
    """
    slots = (
        (1, 0, 100, 100),
        (1, 14, 100, 100),
        (1, 28, 100, 100),
        (1, 42, 100, 100),
    )
    pairs = tuple((1, int(r0), int(m0), int(r1), int(m1)) for _ in PAIR_INDICES)
    h = hashlib.sha256(repr((slots, pairs)).encode("ascii")).hexdigest()
    return QuantizedOperatorState(
        mode="full",
        detection_status="OK",
        num_detected=4,
        slot_rows=slots,
        pair_rows=pairs,
        state_sha256=h,
    )


@torch.no_grad()
def _audit_variant_symmetric_geometry(
    frontend: S22CBContFrontend,
    *,
    b1_roots: Sequence[Any],
    ab_roots: Sequence[Any],
    b2_roots: Sequence[Any],
) -> dict[str, Any]:
    """Run both `SameAddress_DifferentPhase` and `DifferentAddress_SamePhase` audits on CPU BF16."""
    d_vec = frontend.diag_scale.to(dtype=torch.float32)

    same_addr_by_family: dict[str, list[dict[str, float]]] = {
        "B1": [],
        "B_ABST": [],
        "B2_jump": [],
        "B2_comp": [],
    }
    same_addr_all: list[dict[str, float]] = []
    full_page_fro_by_family: dict[str, list[float]] = {k: [] for k in same_addr_by_family}

    def _collect_cf_pair(
        family: str,
        pg_a: Any,
        pg_b: Any,
        *,
        allowed_pair_indices: set[int] | None = None,
    ) -> None:
        st_a = extract_s20_operator_state(pg_a, mode="full")
        st_b = extract_s20_operator_state(pg_b, mode="full")
        r_a = encode_s20_state_to_307d_rows(st_a)
        r_b = encode_s20_state_to_307d_rows(st_b)
        verify_lossless_24_to_307(r_a)
        verify_lossless_24_to_307(r_b)

        z_a, _, u_a = frontend.encode_rows_24_to_64_unit(r_a)
        z_b, _, u_b = frontend.encode_rows_24_to_64_unit(r_b)
        v_a = canon_zero_f32(u_a * d_vec)
        v_b = canon_zero_f32(u_b * d_vec)

        x_a = frontend.lift_rows(r_a, out_dtype=torch.bfloat16)
        x_b = frontend.lift_rows(r_b, out_dtype=torch.bfloat16)
        full_page_fro_by_family[family].append(float(torch.linalg.norm((x_a.float() - x_b.float())).item()))

        # Inspect every target coherent pair row (rows 4..9) whose phase coordinates actually changed
        for p_idx in range(len(PAIR_INDICES)):
            if allowed_pair_indices is not None and p_idx not in allowed_pair_indices:
                continue
            row_i = MAX_SLOTS + p_idx
            if float((u_a[row_i, 20:24] - u_b[row_i, 20:24]).abs().max().item()) == 0.0:
                continue
            rec = _pair_vector_metrics(
                v_a[row_i],
                v_b[row_i],
                z_a[row_i, :S22C_RAW_24_DIM],
                z_b[row_i, :S22C_RAW_24_DIM],
                x_a[row_i],
                x_b[row_i],
            )
            same_addr_by_family[family].append(rec)
            same_addr_all.append(rec)

    # 1. SameAddress_DifferentPhase across B1, B_ABST, B2-jump, B2-comp
    for r in b1_roots:
        _collect_cf_pair("B1", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf1"])
        _collect_cf_pair("B1", r.pages_by_tag["base"], r.pages_by_tag["flip_leaf2"])
    for r in ab_roots:
        # Restrict B_ABST to the coherent shared-pilot target edge (u_slot, v_slot), excluding decoy noise edge
        lo, hi = (min(r.u_slot, r.v_slot), max(r.u_slot, r.v_slot))
        target_pidx = {PAIR_INDICES.index((lo, hi))}
        _collect_cf_pair("B_ABST", r.pages_by_tag["k0"], r.pages_by_tag["k1_pos"], allowed_pair_indices=target_pidx)
        _collect_cf_pair("B_ABST", r.pages_by_tag["k1_pos"], r.pages_by_tag["k3_neg"], allowed_pair_indices=target_pidx)
        _collect_cf_pair("B_ABST", r.pages_by_tag["k0"], r.pages_by_tag["k2_pi"], allowed_pair_indices=target_pidx)
    for r in b2_roots:
        for s_tag in ("S0", "S1", "S2", "S3"):
            _collect_cf_pair("B2_jump", r.pages_by_tag["CLEAN"], r.pages_by_tag[s_tag])
        for cf_tag in ("c1_T1_p1", "c1_T2_p1", "c2_T1_p1", "c2_T2_p1", "c2_shared_pi2_p1"):
            _collect_cf_pair("B2_comp", r.pages_by_tag["CLEAN"], r.cf_pages_by_tag[cf_tag])

    # 2. DifferentAddress_SamePhase:
    # Draw real quantized pair phase vectors from B2 CLEAN pages + canonical Z4 unit-phase prototypes,
    # place identical phase vector on all 6 pair addresses, and evaluate all C(6,2)=15 distinct address pairs!
    sample_phase_tuples: list[tuple[int, int, int, int]] = []
    for r in b2_roots:
        st_c = extract_s20_operator_state(r.pages_by_tag["CLEAN"], mode="full")
        for valid, r0, m0, r1, m1 in st_c.pair_rows:
            if valid:
                sample_phase_tuples.append((r0, m0, r1, m1))
    # Also include noiseless canonical Z4 prototypes at exact SNR=inf (127) and ~10dB amplitude (115)
    for amp in (115, 127):
        for r0, m0, r1, m1 in ((amp, 0, amp, 0), (0, amp, 0, amp), (amp, 0, -amp, 0), (0, -amp, 0, -amp)):
            sample_phase_tuples.append((r0, m0, r1, m1))

    diff_addr_shared: list[dict[str, float]] = []
    diff_addr_disjoint: list[dict[str, float]] = []
    diff_addr_all: list[dict[str, float]] = []

    for r0, m0, r1, m1 in sample_phase_tuples:
        st_u = _make_synthetic_uniform_phase_state(r0, m0, r1, m1)
        rows_u = encode_s20_state_to_307d_rows(st_u)
        verify_lossless_24_to_307(rows_u)
        z_u, _, u_u = frontend.encode_rows_24_to_64_unit(rows_u)
        v_u = canon_zero_f32(u_u * d_vec)
        x_u = frontend.lift_rows(rows_u, out_dtype=torch.bfloat16)

        for p_a in range(len(PAIR_INDICES)):
            for p_b in range(p_a + 1, len(PAIR_INDICES)):
                ra = MAX_SLOTS + p_a
                rb = MAX_SLOTS + p_b
                # Confirm identical phase coordinates on both rows
                assert torch.equal(u_u[ra, 20:24], u_u[rb, 20:24])
                rec = _pair_vector_metrics(
                    v_u[ra],
                    v_u[rb],
                    z_u[ra, :S22C_RAW_24_DIM],
                    z_u[rb, :S22C_RAW_24_DIM],
                    x_u[ra],
                    x_u[rb],
                )
                diff_addr_all.append(rec)
                shared_eps = set(PAIR_INDICES[p_a]).intersection(PAIR_INDICES[p_b])
                if shared_eps:
                    diff_addr_shared.append(rec)
                else:
                    diff_addr_disjoint.append(rec)

    # 3. Invariants: blind-anchor recovery <= 0.05 in BF16, O2 re-decode 100%, POWER_68/NULL_68 == 0.0
    inv = audit_s22c_frontend_invariants(
        frontend,
        b1_roots=b1_roots,
        ab_roots=ab_roots,
        b2_roots=b2_roots,
        out_dtype=torch.bfloat16,
        max_roots_per_panel=len(b1_roots),
    )

    same_summary_by_family = {
        fam: {
            **_aggregate_metrics(recs),
            "full_10row_bf16_frobenius_mean": sum(full_page_fro_by_family[fam]) / max(1, len(full_page_fro_by_family[fam])),
            "full_10row_bf16_frobenius_min": min(full_page_fro_by_family[fam]) if full_page_fro_by_family[fam] else 0.0,
        }
        for fam, recs in same_addr_by_family.items()
    }

    return {
        "variant": frontend.variant,
        "regime": frontend.regime,
        "trainable_params": frontend.trainable_param_count(),
        "diag_scale": [float(x) for x in frontend.diag_scale.tolist()],
        "SameAddress_DifferentPhase": {
            "overall": _aggregate_metrics(same_addr_all),
            "by_family": same_summary_by_family,
        },
        "DifferentAddress_SamePhase": {
            "overall": _aggregate_metrics(diff_addr_all),
            "shared_endpoint": _aggregate_metrics(diff_addr_shared),
            "disjoint_endpoints": _aggregate_metrics(diff_addr_disjoint),
        },
        "invariants_bf16": inv,
    }


@torch.no_grad()
def audit_3a_residual_orthogonal(
    q_64: torch.Tensor,
    *,
    b1_roots: Sequence[Any],
    ab_roots: Sequence[Any],
    b2_roots: Sequence[Any],
) -> dict[str, Any]:
    """Audit `rnd_bal_3a_orth` (`B-Cont-Adapt`, 960 FP32 params):
    - `Q_24^T Q_24 = I_24`, `U^T U = I_40`, `Q_24^T U = 0` (`<= 1e-5`)
    - Exact `0.0` diff vs `rnd_bal_strong` at `W = 0`
    - After deterministic non-zero `W` perturbations (`sigma=0.05` and `sigma=0.25`):
      - `Q_24` readback error in FP32 (`<= 1e-5`) and BF16
      - Blind-anchor recovery max error in BF16 (`<= 0.05`) & 100% O2 re-decode
      - Non-zero `U` projection on `FULL` pair rows and exact `0.0` on slot rows
      - Exact `0.0` residual and BF16 byte-identity on `POWER_68`, `NULL_68`, and `TEXT_STRUCT`
      - Exact `0.0` residual on pure text (`m_i == 0`)
    """
    fe_bal = S22CBContFrontend(q_64, variant="rnd_bal_strong", embed_c=S22C_LOCKED_EMBED_C)
    fe_3a = S22CBContFrontend(q_64, variant="rnd_bal_3a_orth", embed_c=S22C_LOCKED_EMBED_C)
    assert fe_3a.W is not None

    sample_pages = [
        b1_roots[0].pages_by_tag["base"],
        b1_roots[0].pages_by_tag["flip_leaf1"],
        ab_roots[0].pages_by_tag["k0"],
        ab_roots[0].pages_by_tag["k1_pos"],
        b2_roots[0].pages_by_tag["CLEAN"],
        b2_roots[0].pages_by_tag["S0"],
    ]

    # 1. Check init W=0 exact equality
    init_max_diff_f32 = 0.0
    init_max_diff_bf16 = 0.0
    init_bf16_bytes_equal = True
    for pg in sample_pages:
        rows = encode_s20_state_to_307d_rows(extract_s20_operator_state(pg, mode="full"))
        x_bal_32 = fe_bal.lift_rows(rows, out_dtype=torch.float32)
        x_3a_32 = fe_3a.lift_rows(rows, out_dtype=torch.float32)
        x_bal_bf = fe_bal.lift_rows(rows, out_dtype=torch.bfloat16)
        x_3a_bf = fe_3a.lift_rows(rows, out_dtype=torch.bfloat16)
        init_max_diff_f32 = max(init_max_diff_f32, float((x_3a_32 - x_bal_32).abs().max().item()))
        init_max_diff_bf16 = max(init_max_diff_bf16, float((x_3a_bf.float() - x_bal_bf.float()).abs().max().item()))
        init_bf16_bytes_equal = init_bf16_bytes_equal and (_tensor_raw_bytes(x_3a_bf) == _tensor_raw_bytes(x_bal_bf))

    # 2. Post-perturbation checks at two realistic scales (sigma=0.05 and sigma=0.25)
    perturbation_reports: dict[str, Any] = {}
    for sigma in (0.05, 0.25):
        gen = torch.Generator(device="cpu").manual_seed(22960 + int(round(sigma * 1000)))
        w_pert = torch.randn((40, 24), generator=gen, dtype=torch.float32) * float(sigma)
        fe_3a.W.copy_(w_pert)

        q24_readback_err_f32 = 0.0
        q24_readback_err_bf16 = 0.0
        max_slot_u40_abs = 0.0
        min_pair_u40_l2 = float("inf")
        max_pow_residual = 0.0
        pow_bytes_equal = True
        max_null_residual = 0.0
        null_bytes_equal = True
        max_ts_residual = 0.0
        ts_bytes_equal = True

        for pg in sample_pages:
            st_full = extract_s20_operator_state(pg, mode="full")
            rows_full = encode_s20_state_to_307d_rows(st_full)
            x_bal_32 = fe_bal.lift_rows(rows_full, out_dtype=torch.float32)
            x_3a_32 = fe_3a.lift_rows(rows_full, out_dtype=torch.float32)
            x_bal_bf = fe_bal.lift_rows(rows_full, out_dtype=torch.bfloat16)
            x_3a_bf = fe_3a.lift_rows(rows_full, out_dtype=torch.bfloat16)

            q24_bal_32 = fe_bal.project_q24_readback(x_bal_32)
            q24_3a_32 = fe_3a.project_q24_readback(x_3a_32)
            q24_bal_bf = fe_bal.project_q24_readback(x_bal_bf)
            q24_3a_bf = fe_3a.project_q24_readback(x_3a_bf)
            q24_readback_err_f32 = max(q24_readback_err_f32, float((q24_3a_32 - q24_bal_32).abs().max().item()))
            q24_readback_err_bf16 = max(q24_readback_err_bf16, float((q24_3a_bf - q24_bal_bf).abs().max().item()))

            u40_3a_32 = fe_3a.project_u40_readback(x_3a_32)
            # Slot rows 0..3 have cols 20:24 == 0 => U^T x' == 0 (up to FP32 QR orthogonal noise ~1e-6)
            max_slot_u40_abs = max(max_slot_u40_abs, float(u40_3a_32[:MAX_SLOTS].abs().max().item()))
            # Valid pair rows with non-zero phase MUST activate U^T x' > 0
            for p_idx, p_row in enumerate(st_full.pair_rows):
                if p_row[0] == 1 and any(c != 0 for c in p_row[1:]):
                    row_l2 = float(torch.linalg.norm(u40_3a_32[MAX_SLOTS + p_idx]).item())
                    min_pair_u40_l2 = min(min_pair_u40_l2, row_l2)

            for ctrl_mode in ("power_68", "null_68", "text_struct"):
                rows_c = encode_s20_state_to_307d_rows(extract_s20_operator_state(pg, mode=ctrl_mode))
                c_bal_bf = fe_bal.lift_rows(rows_c, out_dtype=torch.bfloat16)
                c_3a_bf = fe_3a.lift_rows(rows_c, out_dtype=torch.bfloat16)
                cdiff = float((c_3a_bf.float() - c_bal_bf.float()).abs().max().item())
                beq = _tensor_raw_bytes(c_3a_bf) == _tensor_raw_bytes(c_bal_bf)
                if ctrl_mode == "power_68":
                    max_pow_residual = max(max_pow_residual, cdiff)
                    pow_bytes_equal = pow_bytes_equal and beq
                elif ctrl_mode == "null_68":
                    max_null_residual = max(max_null_residual, cdiff)
                    null_bytes_equal = null_bytes_equal and beq
                else:
                    max_ts_residual = max(max_ts_residual, cdiff)
                    ts_bytes_equal = ts_bytes_equal and beq

        # Pure text (m_i == 0) check via inject_into_sequence(rows_307=None)
        p_txt = torch.randn((1, 5, fe_3a.hidden_size), generator=gen, dtype=torch.bfloat16)
        s_txt = torch.randn((1, 7, fe_3a.hidden_size), generator=gen, dtype=torch.bfloat16)
        seq_txt, mask_txt = fe_3a.inject_into_sequence(p_txt, None, s_txt, out_dtype=torch.bfloat16)
        ref_txt = torch.cat([p_txt, s_txt], dim=1)
        pure_text_max_diff = float((seq_txt.float() - ref_txt.float()).abs().max().item())
        pure_text_bytes_equal = _tensor_raw_bytes(seq_txt) == _tensor_raw_bytes(ref_txt)
        pure_text_mask_all_zero = not bool(mask_txt.any().item())

        # Full BF16 blind-anchor + dual-oracle re-decode + control audit under perturbed W
        inv_pert = audit_s22c_frontend_invariants(
            fe_3a,
            b1_roots=b1_roots,
            ab_roots=ab_roots,
            b2_roots=b2_roots,
            out_dtype=torch.bfloat16,
            max_roots_per_panel=2,
        )

        pert_passed = (
            q24_readback_err_f32 <= S22C_ORTHO_TOL
            and max_slot_u40_abs <= S22C_ORTHO_TOL
            and min_pair_u40_l2 > 0.0
            and max_pow_residual == 0.0
            and pow_bytes_equal
            and max_null_residual == 0.0
            and null_bytes_equal
            and max_ts_residual == 0.0
            and ts_bytes_equal
            and pure_text_max_diff == 0.0
            and pure_text_bytes_equal
            and pure_text_mask_all_zero
            and inv_pert["passed"]
        )
        perturbation_reports[f"sigma_{sigma:.2f}"] = {
            "w_sigma": sigma,
            "w_frobenius_norm": float(torch.linalg.norm(fe_3a.W).item()),
            "q24_readback_max_abs_err_f32": q24_readback_err_f32,
            "q24_readback_max_abs_err_bf16": q24_readback_err_bf16,
            "slot_rows_u40_max_abs": max_slot_u40_abs,
            "valid_pair_rows_u40_min_l2": min_pair_u40_l2,
            "power_68_residual_max_abs_bf16": max_pow_residual,
            "power_68_bytes_equal_to_bal": pow_bytes_equal,
            "null_68_residual_max_abs_bf16": max_null_residual,
            "null_68_bytes_equal_to_bal": null_bytes_equal,
            "text_struct_residual_max_abs_bf16": max_ts_residual,
            "text_struct_bytes_equal_to_bal": ts_bytes_equal,
            "pure_text_bypass_max_abs_diff": pure_text_max_diff,
            "pure_text_bytes_equal": pure_text_bytes_equal,
            "pure_text_mask_all_zero": pure_text_mask_all_zero,
            "blind_anchor_u24_recovery_max_err_bf16": inv_pert["blind_anchor_u24_recovery_max_err"],
            "redecode_oracle_matches": inv_pert["redecode_oracle_matches"],
            "redecode_oracle_total": inv_pert["redecode_oracle_total"],
            "passed": bool(pert_passed),
        }

    fe_3a.reset_trainable_weights()
    passed = (
        fe_3a.trainable_param_count() == S22C_3A_ORTH_PARAM_COUNT
        and init_max_diff_f32 == 0.0
        and init_max_diff_bf16 == 0.0
        and init_bf16_bytes_equal
        and all(rep["passed"] for rep in perturbation_reports.values())
    )
    return {
        "variant": "rnd_bal_3a_orth",
        "regime": "B-Cont-Adapt",
        "trainable_params": fe_3a.trainable_param_count(),
        "w_shape": [40, 24],
        "has_bias": False,
        "phase_mask_active_cols": [20, 21, 22, 23],
        "subspace_orthogonality": fe_3a.telemetry["subspace_audit"],
        "init_w_zero_diff_f32": init_max_diff_f32,
        "init_w_zero_diff_bf16": init_max_diff_bf16,
        "init_w_zero_bf16_bytes_equal_to_bal": init_bf16_bytes_equal,
        "post_perturbation": perturbation_reports,
        "passed": bool(passed),
    }


def run_stage22c_geometry_audit(
    *,
    hidden_size: int = S22C_HOST_HIDDEN_SIZE,
    n_roots_per_panel: int = 8,
    out_path: Path | None = None,
) -> dict[str, Any]:
    """Execute full CPU BF16 symmetric geometry audit & `3a-residual-orthogonal` verification."""
    t0 = time.monotonic()
    q_64, q_tele = build_s22c_q64_verified(hidden_size, seed=S22C_Q_SEED, ortho_tol=S22C_ORTHO_TOL)

    b1_roots = build_s22c_b1_panel("geom_audit", n_roots_per_panel, verify_oracles=True)
    ab_roots = build_s22c_ab_panel("geom_audit", n_roots_per_panel, verify_oracles=True)
    b2_roots = build_s22c_b2_panel("geom_audit", n_roots_per_panel, verify_oracles=True)

    fe_raw = S22CBContFrontend(q_64, variant="rnd_raw", embed_c=S22C_LOCKED_EMBED_C)
    fe_bal = S22CBContFrontend(q_64, variant="rnd_bal_strong", embed_c=S22C_LOCKED_EMBED_C)

    rep_raw = _audit_variant_symmetric_geometry(fe_raw, b1_roots=b1_roots, ab_roots=ab_roots, b2_roots=b2_roots)
    rep_bal = _audit_variant_symmetric_geometry(fe_bal, b1_roots=b1_roots, ab_roots=ab_roots, b2_roots=b2_roots)
    rep_3a = audit_3a_residual_orthogonal(q_64, b1_roots=b1_roots, ab_roots=ab_roots, b2_roots=b2_roots)

    # Explicit symmetric trade-off comparison: phase gain vs structural shrinkage
    def _ratio(num: float, den: float) -> float:
        return float(num) / float(den) if abs(den) > 1e-12 else 0.0

    same_raw = rep_raw["SameAddress_DifferentPhase"]["overall"]
    same_bal = rep_bal["SameAddress_DifferentPhase"]["overall"]
    diff_raw = rep_raw["DifferentAddress_SamePhase"]
    diff_bal = rep_bal["DifferentAddress_SamePhase"]

    comparison = {
        "SameAddress_DifferentPhase_bf16_l2_gain_ratio": _ratio(
            same_bal["bf16_l2_dist_mean"], same_raw["bf16_l2_dist_mean"]
        ),
        "SameAddress_DifferentPhase_f_h_gain_ratio": _ratio(same_bal["f_h_raw_mean"], same_raw["f_h_raw_mean"]),
        "SameAddress_DifferentPhase_by_family_l2_gain": {
            fam: _ratio(
                rep_bal["SameAddress_DifferentPhase"]["by_family"][fam]["bf16_l2_dist_mean"],
                rep_raw["SameAddress_DifferentPhase"]["by_family"][fam]["bf16_l2_dist_mean"],
            )
            for fam in ("B1", "B_ABST", "B2_jump", "B2_comp")
        },
        "DifferentAddress_SamePhase_bf16_l2_shrinkage_ratio": _ratio(
            diff_bal["overall"]["bf16_l2_dist_mean"], diff_raw["overall"]["bf16_l2_dist_mean"]
        ),
        "DifferentAddress_SamePhase_shared_endpoint_l2_shrinkage_ratio": _ratio(
            diff_bal["shared_endpoint"]["bf16_l2_dist_mean"], diff_raw["shared_endpoint"]["bf16_l2_dist_mean"]
        ),
        "DifferentAddress_SamePhase_disjoint_endpoints_l2_shrinkage_ratio": _ratio(
            diff_bal["disjoint_endpoints"]["bf16_l2_dist_mean"], diff_raw["disjoint_endpoints"]["bf16_l2_dist_mean"]
        ),
        "phase_to_address_l2_ratio_raw": _ratio(
            same_raw["bf16_l2_dist_mean"], diff_raw["overall"]["bf16_l2_dist_mean"]
        ),
        "phase_to_address_l2_ratio_bal_strong": _ratio(
            same_bal["bf16_l2_dist_mean"], diff_bal["overall"]["bf16_l2_dist_mean"]
        ),
    }

    cos_id_tol = 1e-5
    passed = (
        q_tele["subspace_audit"]["passed"]
        and rep_raw["invariants_bf16"]["passed"]
        and rep_bal["invariants_bf16"]["passed"]
        and rep_3a["passed"]
        and same_raw["cos_identity_max_abs_err_raw"] <= cos_id_tol
        and same_bal["cos_identity_max_abs_err_raw"] <= cos_id_tol
        and diff_raw["overall"]["cos_identity_max_abs_err_raw"] <= cos_id_tol
        and diff_bal["overall"]["cos_identity_max_abs_err_raw"] <= cos_id_tol
        and comparison["SameAddress_DifferentPhase_bf16_l2_gain_ratio"] > 1.3
        and comparison["DifferentAddress_SamePhase_bf16_l2_shrinkage_ratio"] < 1.0
        and diff_bal["overall"]["min_separable_margin_bf16_l2"] > 0.0
    )

    report = {
        "spec_id": S22C_SPEC_ID,
        "domain_prefix": S22C_DOMAIN_PREFIX,
        "device": "cpu",
        "dtype": "torch.bfloat16",
        "hidden_size": int(hidden_size),
        "embed_c": S22C_LOCKED_EMBED_C,
        "q_seed": S22C_Q_SEED,
        "n_roots_per_panel": int(n_roots_per_panel),
        "bal_strong_diag": list(S22C_BAL_STRONG_DIAG),
        "bf16_recovery_tol": S22C_BF16_RECOVERY_TOL,
        "ortho_tol": S22C_ORTHO_TOL,
        "q64_subspace_orthogonality": q_tele["subspace_audit"],
        "rnd_raw": rep_raw,
        "rnd_bal_strong": rep_bal,
        "rnd_bal_3a_orth": rep_3a,
        "symmetric_comparison": comparison,
        "wall_seconds": round(time.monotonic() - t0, 3),
        "passed": bool(passed),
    }

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        _assert_finite(report)
        raw = (json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")
        tmp = out_path.with_name(f".{out_path.name}.tmp")
        tmp.write_bytes(raw)
        os.replace(tmp, out_path)

    return report


def _assert_finite(obj: Any, ctx: str = "root") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_finite(v, f"{ctx}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            _assert_finite(v, f"{ctx}[{i}]")
    elif isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float at {ctx}: {obj}")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run Stage 22C CPU BF16 symmetric geometry audit.")
    parser.add_argument("--hidden-size", type=int, default=S22C_HOST_HIDDEN_SIZE)
    parser.add_argument("--n-roots", type=int, default=8)
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parent / "results" / "stage22c_geometry_audit.json",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)
    rep = run_stage22c_geometry_audit(
        hidden_size=args.hidden_size,
        n_roots_per_panel=args.n_roots,
        out_path=args.out,
    )
    print(
        f"[stage22c_geometry_audit] passed={rep['passed']} "
        f"same_addr_l2_gain={rep['symmetric_comparison']['SameAddress_DifferentPhase_bf16_l2_gain_ratio']:.3f}x "
        f"diff_addr_l2_shrink={rep['symmetric_comparison']['DifferentAddress_SamePhase_bf16_l2_shrinkage_ratio']:.3f}x "
        f"bal_recovery_max_err={rep['rnd_bal_strong']['invariants_bf16']['blind_anchor_u24_recovery_max_err']:.6f} "
        f"wall={rep['wall_seconds']}s",
        flush=True,
    )
    return 0 if rep["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
