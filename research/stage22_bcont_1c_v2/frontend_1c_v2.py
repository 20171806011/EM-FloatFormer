"""Stage 22C-v2 Continuous Frontend (`BD-Orth-ConstNorm`, `rnd_bal_eq_orth`, `herm16_diag`)
and Anti-Cheat Invariants `I1-I6`.

Implements Round-3 Arbiter Rulings 2.5 and 2.6:
1. `bd_orth_constnorm` (`B-Cont-Fixed`, Tier 0, 0 trainable params):
   - `c_max = 2.0`, default `gamma = 0.80` (exact constant norm `||z||_2 == 1.000000`).
   - `z_64[:20] = sqrt(1 - gamma^2) * a / ||a||_2` (exact structural/address unit block).
   - `z_64[20:24] = gamma * p / c_max` (exact linear phase preservation: `1.00x` decoy gain).
   - `z_64[24] = gamma * sqrt(max(0.0, 1.0 - ||p||_2^2 / c_max^2))` stored in `Q_64[:, 24]`,
     leaving `Q_24` bit-identical and `U_39 = Q_64[:, 25:64]` orthogonal for adapters.
   - Achieves BOTH exact `1.0000x` RMSNorm invariance AND exact `1.00x` decoy linearity.
2. `rnd_bal_eq_orth` (`B-Cont-Adapt-Loc`, Tier 1, exact 80 trainable FP32 params):
   - `20` orthonormal 2D planes in `U_40 = Q_64[:, 24:64]` driven by complex-scalar weights
     `w_{0,j} * h0_norm + w_{1,j} * h1_norm` (`SO(2)`/`C_4` equivariant isometry, exact `0.0` on
     `POWER_68`, `NULL_68`, `TEXT_STRUCT`, smooth equivariant norm cap `<= 0.25 * embed_c`).
3. `herm16_diag` (`B-Cont-Fixed-Herm16`, 0 trainable params):
   - `16` rows (`4` slots + `12` ordered pairs), `22D <= 24D`, exact Hermitian symmetry
     `G(j, i) = conj(G(i, j))`, lifted via `BD-Orth-ConstNorm`.
4. Anti-Cheat Invariants `I1-I6`:
   - `I1`: off-diagonal / cross-token Jacobian == 0.0.
   - `I2`: `S_4` canonicalization / prefix hash invariance.
   - `I3`: `C_4` norm isometry, equivariance, and zero-control exact `0.0`.
   - `I4`: `Q_24` orthogonality `<= 1e-5`, adapter norm cap `<= 0.25c`, clip-hijack warn.
   - `I5`: `RE_PURE` & `IM_PURE` sensitivity (no `Im`-blindness).
   - `I6`: Anti-binarization Lipschitz cap + off-axis `SO(2) +- [15 deg, 35 deg]` sweep
     + continuous interpolation check, deterministically rejecting `F_evil`.
"""
from __future__ import annotations

from collections import OrderedDict
import hashlib
import math
from typing import Any, Callable, Literal, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage20_rcg_rnd.bcont_rnd_s20 import (
    build_rnd_q_matrix,
    compute_frozen_embed_rms_fp64,
    decode_recovered_u24_to_state,
)
from research.stage20_rcg_rnd.data_s20 import (
    ALL_S4_PERMS,
    BlockedFeatureMappingError,
    MAX_SLOTS,
    PAIR_INDICES,
    QuantizedOperatorState,
    canon_zero_f32,
    canonicalize_state_and_aliases,
    encode_s20_state_to_307d_rows,
    extract_24d_from_307d,
    extract_s20_operator_state,
    oracle_o2_state_solve,
    permute_operator_state,
    verify_lossless_24_to_307,
)

from . import (
    S22R2_ADAPT_NORM_CAP_FRAC,
    S22R2_BAL_STRONG_DIAG,
    S22R2_BD_C_MAX,
    S22R2_BD_GAMMA_DEFAULT,
    S22R2_BF16_RECOVERY_TOL,
    S22R2_CLIP_HIJACK_WARN_THRESH,
    S22R2_EMBED_C_TOL,
    S22R2_EQ_ORTH_PARAM_COUNT,
    S22R2_EQ_ORTH_PLANES,
    S22R2_FORBIDDEN_VARIANTS,
    S22R2_FP32_RECOVERY_TOL,
    S22R2_HERM16_FEAT_DIM,
    S22R2_HERM16_NUM_ROWS,
    S22R2_LOCKED_EMBED_C,
    S22R2_NUM_OP_ROWS,
    S22R2_ORTHO_TOL,
    S22R2_PAD_COL_IDX,
    S22R2_PROJ_DIM,
    S22R2_Q_SEED,
    S22R2_RAW_24_DIM,
    S22R2_RAW_DIAG,
    S22R2_U39_DIM,
    S22R2_U40_DIM,
)

S22R2FrontendVariant = Literal[
    "bd_orth_constnorm",
    "rnd_bal_eq_orth",
    "herm16_diag",
    "rnd_raw",
    "rnd_bal_strong",
]
S22R2Regime = Literal["B-Cont-Fixed", "B-Cont-Adapt-Loc", "B-Cont-Fixed-Herm16"]

VALID_FRONTEND_VARIANTS_V2: tuple[S22R2FrontendVariant, ...] = (
    "bd_orth_constnorm",
    "rnd_bal_eq_orth",
    "herm16_diag",
    "rnd_raw",
    "rnd_bal_strong",
)

ORDERED_PAIRS_12: tuple[tuple[int, int], ...] = tuple(
    (i, j) for i in range(MAX_SLOTS) for j in range(MAX_SLOTS) if i != j
)


def _tensor_raw_bytes(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


def audit_q64_subspace_orthogonality_v2(
    q_64: torch.Tensor,
    *,
    ortho_tol: float = S22R2_ORTHO_TOL,
) -> dict[str, Any]:
    """Audit `Q_24 = Q_64[:, :24]`, `c_pad = Q_64[:, 24:25]`, `U_39 = Q_64[:, 25:64]`, `U_40 = Q_64[:, 24:64]`."""
    if q_64.ndim != 2 or int(q_64.shape[1]) != S22R2_PROJ_DIM:
        raise ValueError(f"Expected Q_64 shape [H, {S22R2_PROJ_DIM}], got {tuple(q_64.shape)}")
    q32 = q_64.detach().to(device="cpu", dtype=torch.float32).contiguous()
    q64_d = q32.to(dtype=torch.float64)

    q24_32 = q32[:, :S22R2_RAW_24_DIM]
    cpad_32 = q32[:, S22R2_PAD_COL_IDX : S22R2_PAD_COL_IDX + 1]
    u39_32 = q32[:, S22R2_PAD_COL_IDX + 1 : S22R2_PROJ_DIM]
    u40_32 = q32[:, S22R2_RAW_24_DIM:S22R2_PROJ_DIM]

    q24_64 = q64_d[:, :S22R2_RAW_24_DIM]
    u39_64 = q64_d[:, S22R2_PAD_COL_IDX + 1 : S22R2_PROJ_DIM]
    u40_64 = q64_d[:, S22R2_RAW_24_DIM:S22R2_PROJ_DIM]

    err_q24_32 = float((q24_32.T @ q24_32 - torch.eye(S22R2_RAW_24_DIM)).abs().max().item())
    err_cpad_32 = float((cpad_32.T @ cpad_32 - 1.0).abs().max().item())
    err_u39_32 = float((u39_32.T @ u39_32 - torch.eye(S22R2_U39_DIM)).abs().max().item())
    err_u40_32 = float((u40_32.T @ u40_32 - torch.eye(S22R2_U40_DIM)).abs().max().item())
    err_cross_q24_u40_32 = float((q24_32.T @ u40_32).abs().max().item())
    err_cross_cpad_u39_32 = float((cpad_32.T @ u39_32).abs().max().item())
    err_q64_32 = float((q32.T @ q32 - torch.eye(S22R2_PROJ_DIM)).abs().max().item())

    err_q24_64 = float((q24_64.T @ q24_64 - torch.eye(S22R2_RAW_24_DIM, dtype=torch.float64)).abs().max().item())
    err_u39_64 = float((u39_64.T @ u39_64 - torch.eye(S22R2_U39_DIM, dtype=torch.float64)).abs().max().item())
    err_u40_64 = float((u40_64.T @ u40_64 - torch.eye(S22R2_U40_DIM, dtype=torch.float64)).abs().max().item())
    err_cross_q24_u40_64 = float((q24_64.T @ u40_64).abs().max().item())
    err_q64_64 = float((q64_d.T @ q64_d - torch.eye(S22R2_PROJ_DIM, dtype=torch.float64)).abs().max().item())

    tol = float(ortho_tol)
    max_err = max(
        err_q24_32,
        err_cpad_32,
        err_u39_32,
        err_u40_32,
        err_cross_q24_u40_32,
        err_cross_cpad_u39_32,
        err_q64_32,
        err_q24_64,
        err_u39_64,
        err_u40_64,
        err_cross_q24_u40_64,
        err_q64_64,
    )
    if max_err > tol:
        raise RuntimeError(f"Q_64 subspace orthogonality failed: max_err={max_err:.3e} > tol={tol:.1e}")
    return {
        "hidden_size": int(q32.shape[0]),
        "proj_dim": S22R2_PROJ_DIM,
        "q24_dim": S22R2_RAW_24_DIM,
        "u39_dim": S22R2_U39_DIM,
        "u40_dim": S22R2_U40_DIM,
        "pad_col_idx": S22R2_PAD_COL_IDX,
        "ortho_tol": tol,
        "q24_gram_max_abs_err_f32": err_q24_32,
        "cpad_norm_err_f32": err_cpad_32,
        "u39_gram_max_abs_err_f32": err_u39_32,
        "u40_gram_max_abs_err_f32": err_u40_32,
        "q24_t_u40_max_abs_err_f32": err_cross_q24_u40_32,
        "cpad_t_u39_max_abs_err_f32": err_cross_cpad_u39_32,
        "q64_gram_max_abs_err_f32": err_q64_32,
        "q64_gram_max_abs_err_f64": err_q64_64,
        "q64_sha256": hashlib.sha256(_tensor_raw_bytes(q32)).hexdigest(),
        "passed": True,
    }


def build_s22r2_q64_verified(
    hidden_size: int,
    *,
    seed: int = S22R2_Q_SEED,
    ortho_tol: float = S22R2_ORTHO_TOL,
) -> tuple[torch.Tensor, dict[str, Any]]:
    """Build Stage 20 locked thin-QR `Q_64 [H, 64]` (`seed=19201`) and verify `Q_24`, `c_pad`, `U_39`, `U_40`."""
    q_mat, base_tele = build_rnd_q_matrix(hidden_size, proj_dim=S22R2_PROJ_DIM, seed=int(seed), ortho_tol=float(ortho_tol))
    subspace_audit = audit_q64_subspace_orthogonality_v2(q_mat, ortho_tol=ortho_tol)
    return q_mat, {**base_tele, "subspace_audit": subspace_audit}


def encode_bd_orth_constnorm_64(
    u_24: torch.Tensor,
    *,
    gamma: float = S22R2_BD_GAMMA_DEFAULT,
    c_max: float = S22R2_BD_C_MAX,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Exact `BD-Orth-ConstNorm` mapping `u_24 [..., 24] -> z_64 [..., 64]`.

    Guarantees:
      - `||z_64||_2 == 1.000000` identically across all states with `||p||_2 <= c_max`.
      - `z_64[:20] = sqrt(1 - gamma^2) * a / ||a||_2` (exact `1.0000x` RMSNorm invariance).
      - `z_64[20:24] = gamma * p / c_max` (exact `1.00x` linear decoy preservation).
      - `z_64[24] = gamma * sqrt(max(0, 1 - ||p||_2^2 / c_max^2))` (stored in `Q_64[:, 24]`).
      - `z_64[25:64] == 0.0` (leaves `U_39` orthogonal for downstream adapters).

    Returns `(z_64, addr_norms, phase_norms)`.
    """
    if not (0.0 < float(gamma) < 1.0):
        raise ValueError(f"gamma must be strictly in (0, 1), got {gamma}")
    if not (float(c_max) > 0.0 and math.isfinite(float(c_max))):
        raise ValueError(f"c_max must be finite positive, got {c_max}")
    x = u_24.to(dtype=torch.float32)
    if not bool(torch.isfinite(x).all().item()):
        raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-finite input to BD-Orth-ConstNorm")

    a = x[..., :20]
    p = x[..., 20:24]
    a_norm = torch.linalg.norm(a, dim=-1, keepdim=True)
    if bool((a_norm <= 0.0).any().item()):
        raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: zero structural/anchor norm row")
    p_sq = (p * p).sum(dim=-1, keepdim=True)
    c_sq = float(c_max) * float(c_max)
    rad = torch.clamp(1.0 - p_sq / c_sq, min=0.0)

    g = float(gamma)
    a_scale = math.sqrt(max(0.0, 1.0 - g * g))
    z_addr = a_scale * (a / a_norm)
    z_phase = g * (p / float(c_max))
    z_pad = g * torch.sqrt(rad)
    zeros_u39 = torch.zeros((*x.shape[:-1], S22R2_U39_DIM), dtype=torch.float32, device=x.device)

    z_64 = canon_zero_f32(torch.cat([z_addr, z_phase, z_pad, zeros_u39], dim=-1))
    return z_64, a_norm.squeeze(-1), torch.sqrt(p_sq).squeeze(-1)


def encode_herm16_rows_22d(state: QuantizedOperatorState) -> torch.Tensor:
    """Encode `QuantizedOperatorState` into `[16, 24]` FP32 rows (`22D <= 24D`, zero-padded cols 22..23).

    Row layout:
      - `0..3`: 4 canonical slot rows (`S0..S3`)
      - `4..15`: 12 ordered pair rows `(i, j)` with `i != j` enforcing exact Hermitian symmetry
        `G(j, i) = conj(G(i, j))` (`re_h(j, i) = re_h(i, j)`, `im_h(j, i) = -im_h(i, j)`).

    Feature layout (`22D <= 24D`):
      - `[0:2]`: type anchor (`(1, 0)` slot, `(0, 1)` pair)
      - `[2:6]`: slot one-hot
      - `[6:10]`: `src[4]` one-hot
      - `[10:14]`: `dst[4]` one-hot
      - `[14]`: valid bit `v`
      - `[15:18]`: slot `(sb/64, p0/100, p1/100)`
      - `[18:22]`: ordered pair coherence `(r0/127, m0/127, r1/127, m1/127)`
      - `[22:24]`: `0.0` (exact padding within `24D`)
    """
    rows = torch.zeros((S22R2_HERM16_NUM_ROWS, S22R2_RAW_24_DIM), dtype=torch.float32)
    pair_lookup: dict[tuple[int, int], tuple[int, int, int, int, int]] = {}
    for (i, j), prow in zip(PAIR_INDICES, state.pair_rows):
        pair_lookup[(i, j)] = (int(prow[0]), int(prow[1]), int(prow[2]), int(prow[3]), int(prow[4]))
        pair_lookup[(j, i)] = (int(prow[0]), int(prow[1]), -int(prow[2]), int(prow[3]), -int(prow[4]))

    for s_idx, (v, sb, p0, p1) in enumerate(state.slot_rows):
        rows[s_idx, 0] = 1.0
        rows[s_idx, 2 + s_idx] = 1.0
        rows[s_idx, 14] = float(v)
        rows[s_idx, 15] = float(sb) / 64.0 if v else 0.0
        rows[s_idx, 16] = float(p0) / 100.0
        rows[s_idx, 17] = float(p1) / 100.0

    for offset, (i, j) in enumerate(ORDERED_PAIRS_12):
        r_idx = MAX_SLOTS + offset
        v, r0, m0, r1, m1 = pair_lookup[(i, j)]
        rows[r_idx, 1] = 1.0
        rows[r_idx, 6 + i] = 1.0
        rows[r_idx, 10 + j] = 1.0
        rows[r_idx, 14] = float(v)
        rows[r_idx, 18] = float(r0) / 127.0
        rows[r_idx, 19] = float(m0) / 127.0
        rows[r_idx, 20] = float(r1) / 127.0
        rows[r_idx, 21] = float(m1) / 127.0

    return canon_zero_f32(rows)


def encode_herm16_bd_orth_constnorm_64(
    rows_24: torch.Tensor,
    *,
    gamma: float = S22R2_BD_GAMMA_DEFAULT,
    c_max: float = S22R2_BD_C_MAX,
) -> torch.Tensor:
    """Lift `herm16_diag` `[..., 16, 24]` rows (22 active dims) via exact `BD-Orth-ConstNorm`."""
    if rows_24.shape[-1] != S22R2_RAW_24_DIM:
        raise ValueError(f"Expected last dim 24, got {tuple(rows_24.shape)}")
    if float(rows_24[..., S22R2_HERM16_FEAT_DIM:].abs().max().item()) != 0.0:
        raise BlockedFeatureMappingError("herm16_diag reserved dims [22:24] must be identically zero")
    a = rows_24[..., :18]
    p = rows_24[..., 18:22]
    a_norm = torch.linalg.norm(a, dim=-1, keepdim=True)
    if bool((a_norm <= 0.0).any().item()):
        raise BlockedFeatureMappingError("herm16_diag zero structural norm row")
    p_sq = (p * p).sum(dim=-1, keepdim=True)
    rad = torch.clamp(1.0 - p_sq / (float(c_max) * float(c_max)), min=0.0)
    g = float(gamma)
    a_scale = math.sqrt(max(0.0, 1.0 - g * g))
    z_addr = a_scale * (a / a_norm)
    z_phase = g * (p / float(c_max))
    z_pad_slot = torch.zeros((*rows_24.shape[:-1], 2), dtype=torch.float32, device=rows_24.device)
    z_pad = g * torch.sqrt(rad)
    zeros_u39 = torch.zeros((*rows_24.shape[:-1], S22R2_U39_DIM), dtype=torch.float32, device=rows_24.device)
    return canon_zero_f32(torch.cat([z_addr, z_phase, z_pad_slot, z_pad, zeros_u39], dim=-1))


def encode_legacy_bd_orth_reference(
    u_24: torch.Tensor,
    *,
    gamma: float = 1.0 / math.sqrt(2.0),
    tau: float = 0.05,
) -> torch.Tensor:
    """Reference implementation of REJECTED legacy `BD-Orth` (Ruling 2.5) for regression tests ONLY.

    Deliberately exhibits the ~1.414x RMSNorm address ratio and ~17.89x decoy gain defects.
    """
    a = u_24[..., :20]
    p = u_24[..., 20:24]
    a_norm = torch.linalg.norm(a, dim=-1, keepdim=True).clamp_min(1e-12)
    p_norm = torch.linalg.norm(p, dim=-1, keepdim=True)
    g = float(gamma)
    z_addr = math.sqrt(max(0.0, 1.0 - g * g)) * (a / a_norm)
    # Legacy tau-smoothed phase normalization blows up small decoys and breaks unit norm at p=0!
    z_phase = g * p / torch.sqrt(p_norm * p_norm + float(tau) * float(tau))
    zeros_40 = torch.zeros((*u_24.shape[:-1], S22R2_U40_DIM), dtype=torch.float32, device=u_24.device)
    return canon_zero_f32(torch.cat([z_addr, z_phase, zeros_40], dim=-1))


class S22R2BContFrontend(nn.Module):
    """Unified Stage 22C-v2 continuous frontend supporting:
    - `bd_orth_constnorm` (`B-Cont-Fixed`, Tier 0, 0 trainable params)
    - `rnd_bal_eq_orth` (`B-Cont-Adapt-Loc`, Tier 1, exact 80 FP32 C4-equivariant params)
    - `herm16_diag` (`B-Cont-Fixed-Herm16`, 16 ordered pair rows, 22D <= 24D, 0 trainable params)
    - `rnd_raw` / `rnd_bal_strong` (`B-Cont-Fixed`, legacy comparison baselines)
    """

    def __init__(
        self,
        q_matrix: torch.Tensor,
        *,
        variant: S22R2FrontendVariant,
        embed_c: float = S22R2_LOCKED_EMBED_C,
        gamma: float = S22R2_BD_GAMMA_DEFAULT,
        c_max: float = S22R2_BD_C_MAX,
        norm_cap_frac: float = S22R2_ADAPT_NORM_CAP_FRAC,
        telemetry: dict[str, Any] | None = None,
    ) -> None:
        super().__init__()
        v_str = str(variant).strip()
        if v_str.lower() in S22R2_FORBIDDEN_VARIANTS:
            raise ValueError(f"Frontend variant {variant!r} is forbidden by Round-3 Ruling")
        if v_str not in VALID_FRONTEND_VARIANTS_V2:
            raise ValueError(f"Unknown frontend variant={variant!r}; expected one of {VALID_FRONTEND_VARIANTS_V2}")
        if not (float(embed_c) > 0.0 and math.isfinite(float(embed_c))):
            raise ValueError(f"embed_c must be finite positive, got {embed_c}")
        if not (0.0 < float(gamma) < 1.0):
            raise ValueError(f"gamma must be strictly in (0, 1), got {gamma}")

        subspace_audit = audit_q64_subspace_orthogonality_v2(q_matrix, ortho_tol=S22R2_ORTHO_TOL)

        self.variant: S22R2FrontendVariant = v_str  # type: ignore[assignment]
        if v_str == "rnd_bal_eq_orth":
            self.regime: S22R2Regime = "B-Cont-Adapt-Loc"
        elif v_str == "herm16_diag":
            self.regime = "B-Cont-Fixed-Herm16"
        else:
            self.regime = "B-Cont-Fixed"

        self.hidden_size: int = int(q_matrix.shape[0])
        self.proj_dim: int = S22R2_PROJ_DIM
        self.num_rows: int = S22R2_HERM16_NUM_ROWS if v_str == "herm16_diag" else S22R2_NUM_OP_ROWS
        self.embed_c: float = float(embed_c)
        self.gamma: float = float(gamma)
        self.c_max: float = float(c_max)
        self.norm_cap: float = float(norm_cap_frac) * self.embed_c

        self.telemetry: dict[str, Any] = dict(telemetry or {})
        self.telemetry["subspace_audit"] = subspace_audit
        self.telemetry["variant"] = self.variant
        self.telemetry["regime"] = self.regime
        self.telemetry["gamma"] = self.gamma
        self.telemetry["c_max"] = self.c_max

        q_f32 = q_matrix.detach().to(dtype=torch.float32).contiguous()
        self.register_buffer("Q", q_f32, persistent=True)
        self.register_buffer("Q_24", q_f32[:, :S22R2_RAW_24_DIM].contiguous(), persistent=True)
        self.register_buffer("Q_pad", q_f32[:, S22R2_PAD_COL_IDX : S22R2_PAD_COL_IDX + 1].contiguous(), persistent=True)
        self.register_buffer("U_39", q_f32[:, S22R2_PAD_COL_IDX + 1 : S22R2_PROJ_DIM].contiguous(), persistent=True)
        self.register_buffer("U_40", q_f32[:, S22R2_RAW_24_DIM:S22R2_PROJ_DIM].contiguous(), persistent=True)

        diag_vals = S22R2_RAW_DIAG if v_str == "rnd_raw" else S22R2_BAL_STRONG_DIAG
        self.register_buffer("diag_scale", torch.tensor(diag_vals, dtype=torch.float32), persistent=True)

        if v_str == "rnd_bal_eq_orth":
            # 20 orthonormal 2D planes x 4 FP32 scalars (w0_re, w0_im, w1_re, w1_im) = exact 80 params
            self.W_eq: nn.Parameter | None = nn.Parameter(
                torch.zeros((S22R2_EQ_ORTH_PLANES, 4), dtype=torch.float32)
            )
            assert int(self.W_eq.numel()) == S22R2_EQ_ORTH_PARAM_COUNT
        else:
            self.W_eq = None

        self._fixed_emb_lru: OrderedDict[tuple[str, torch.dtype], torch.Tensor] = OrderedDict()
        self._adapt_base_lru: OrderedDict[str, tuple[torch.Tensor, torch.Tensor]] = OrderedDict()
        self._lru_max: int = 4096

        expected_params = S22R2_EQ_ORTH_PARAM_COUNT if v_str == "rnd_bal_eq_orth" else 0
        if self.trainable_param_count() != expected_params:
            raise RuntimeError(
                f"Param count mismatch for {v_str}: {self.trainable_param_count()} != {expected_params}"
            )

    def trainable_param_count(self) -> int:
        return sum(int(p.numel()) for p in self.parameters() if p.requires_grad)

    def trainable_parameters(self) -> list[tuple[str, nn.Parameter]]:
        if self.W_eq is not None and self.W_eq.requires_grad:
            return [("frontend.W_eq", self.W_eq)]
        return []

    def reset_trainable_weights(self) -> None:
        if self.W_eq is not None:
            with torch.no_grad():
                self.W_eq.zero_()

    def snapshot_trainable_state(self) -> dict[str, torch.Tensor]:
        if self.W_eq is None:
            return {}
        return {"frontend.W_eq": self.W_eq.detach().cpu().clone()}

    def load_trainable_state(self, state: dict[str, torch.Tensor]) -> None:
        if self.W_eq is None:
            if state:
                raise ValueError(f"Fixed frontend {self.variant} received state keys: {sorted(state)}")
            return
        if set(state.keys()) != {"frontend.W_eq"}:
            raise ValueError(f"Expected {{'frontend.W_eq'}}, got {sorted(state.keys())}")
        wt = state["frontend.W_eq"]
        if tuple(wt.shape) != (S22R2_EQ_ORTH_PLANES, 4) or wt.dtype != torch.float32:
            raise ValueError(f"Invalid frontend.W_eq shape/dtype: {tuple(wt.shape)} / {wt.dtype}")
        with torch.no_grad():
            self.W_eq.copy_(wt.to(device=self.W_eq.device, dtype=torch.float32))

    def hash_trainable_state(self) -> str:
        h = hashlib.sha256()
        h.update(f"variant={self.variant}|regime={self.regime}|g={self.gamma:.8f}|".encode("ascii"))
        if self.W_eq is not None:
            t = self.W_eq.detach().cpu().contiguous()
            h.update(f"W_eq:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
            h.update(_tensor_raw_bytes(t))
        return h.hexdigest()

    @classmethod
    def from_model(
        cls,
        model: nn.Module,
        *,
        variant: S22R2FrontendVariant,
        is_mock: bool = False,
        seed: int = S22R2_Q_SEED,
        gamma: float = S22R2_BD_GAMMA_DEFAULT,
        c_max: float = S22R2_BD_C_MAX,
        embed_c_tol: float = S22R2_EMBED_C_TOL,
    ) -> S22R2BContFrontend:
        cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
        hidden_size = int(getattr(cfg, "hidden_size"))
        measured_c = compute_frozen_embed_rms_fp64(model)
        if not is_mock:
            diff = abs(measured_c - S22R2_LOCKED_EMBED_C)
            if diff > float(embed_c_tol):
                raise RuntimeError(
                    f"Real host embed_c mismatch: measured={measured_c:.16f}, "
                    f"locked={S22R2_LOCKED_EMBED_C:.16f}, diff={diff:.3e}"
                )
        q_mat, tele = build_s22r2_q64_verified(hidden_size, seed=seed)
        tele["measured_embed_c_fp64"] = measured_c
        tele["locked_embed_c"] = S22R2_LOCKED_EMBED_C
        tele["is_mock"] = bool(is_mock)
        return cls(q_mat, variant=variant, embed_c=S22R2_LOCKED_EMBED_C, gamma=gamma, c_max=c_max, telemetry=tele)

    def _encode_u24_to_z64(self, u_24: torch.Tensor) -> torch.Tensor:
        if self.variant == "bd_orth_constnorm":
            z_64, _, _ = encode_bd_orth_constnorm_64(u_24, gamma=self.gamma, c_max=self.c_max)
            return z_64
        if self.variant == "herm16_diag":
            return encode_herm16_bd_orth_constnorm_64(u_24, gamma=self.gamma, c_max=self.c_max)
        # Legacy unit-norm scaling for `rnd_raw`, `rnd_bal_strong`, and base of `rnd_bal_eq_orth`
        d_vec = self.diag_scale.to(device=u_24.device, dtype=torch.float32)
        v_24 = canon_zero_f32(u_24 * d_vec)
        v_64 = F.pad(v_24, (0, S22R2_U40_DIM), value=0.0)
        norms = torch.linalg.norm(v_64, dim=-1, keepdim=True)
        if not bool(torch.isfinite(norms).all().item()) or bool((norms <= 0.0).any().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: zero-norm or non-finite row")
        return canon_zero_f32(v_64 / norms)

    def _compute_eq_orth_delta_u40(self, u_24: torch.Tensor) -> torch.Tensor:
        """Compute `SO(2)`/`C_4`-equivariant residual coefficients `[..., 40]` inside `U_40`.

        For each plane `j in 0..19`:
          `y_j = (w0_re + i w0_im) * h0_s + (w1_re + i w1_im) * h1_s`
        where `(h0_s, h1_s) = (r0, m0, r1, m1) / ||D u_24||_2` (exact `0.0` when `p == 0`,
        exact complex rotation equivariance under `e^{i theta}`, smooth norm cap `<= 0.25 * c`).
        """
        assert self.W_eq is not None
        dev = u_24.device
        d_vec = self.diag_scale.to(device=dev, dtype=torch.float32)
        v_norm = torch.linalg.norm(u_24 * d_vec, dim=-1, keepdim=True).clamp_min(1e-12)
        p_s = (u_24[..., 20:24] * d_vec[20:24]) / v_norm  # (..., 4), strictly 0 when p == 0
        r0 = p_s[..., 0:1]
        m0 = p_s[..., 1:2]
        r1 = p_s[..., 2:3]
        m1 = p_s[..., 3:4]

        w = self.W_eq.to(device=dev) if self.W_eq.device != dev else self.W_eq  # (20, 4)
        w0_re, w0_im, w1_re, w1_im = w[:, 0], w[:, 1], w[:, 2], w[:, 3]

        y_re = r0 * w0_re - m0 * w0_im + r1 * w1_re - m1 * w1_im  # (..., 20)
        y_im = r0 * w0_im + m0 * w0_re + r1 * w1_im + m1 * w1_re  # (..., 20)
        coeffs = torch.stack([y_re, y_im], dim=-1).reshape(*u_24.shape[:-1], S22R2_U40_DIM)

        # Smooth SO(2)-equivariant norm cap guaranteeing ||delta||_2 <= norm_cap (0.25 * embed_c)
        # Note: at coeffs == 0, raw_norm == 0 -> return exact 0.0 (avoiding 0 * inf or tiny drift).
        c_sq = (coeffs * coeffs).sum(dim=-1, keepdim=True)
        is_nonzero = c_sq > 0.0
        safe_norm = torch.sqrt(torch.where(is_nonzero, c_sq, torch.ones_like(c_sq)))
        cap = self.norm_cap
        scale = torch.where(is_nonzero, (cap * torch.tanh(safe_norm / cap)) / safe_norm, torch.zeros_like(safe_norm))
        return canon_zero_f32(coeffs * scale)

    def lift_u24_direct(
        self,
        u_24: torch.Tensor,
        *,
        out_dtype: torch.dtype | None = None,
        signal_row_mask: torch.Tensor | None = None,
    ) -> torch.Tensor:
        """Directly lift `[..., R, 24]` canonical FP32 features to `[..., R, H]`."""
        dev = u_24.device
        q_mat = self.Q.to(device=dev, dtype=torch.float32)
        z_64 = self._encode_u24_to_z64(u_24)
        x_fp32 = canon_zero_f32(self.embed_c * torch.matmul(z_64, q_mat.transpose(0, 1)))

        if self.W_eq is not None:
            coeffs_40 = self._compute_eq_orth_delta_u40(u_24)
            u_mat = self.U_40.to(device=dev, dtype=torch.float32)
            delta_fp32 = torch.matmul(coeffs_40, u_mat.transpose(0, 1))
            if signal_row_mask is not None:
                m = signal_row_mask.to(device=dev, dtype=torch.float32)
                if m.ndim == delta_fp32.ndim - 1:
                    m = m.unsqueeze(-1)
                delta_fp32 = delta_fp32 * m
            x_fp32 = canon_zero_f32(x_fp32 + delta_fp32)

        if out_dtype is not None and out_dtype != torch.float32:
            return x_fp32.to(dtype=out_dtype)
        return x_fp32

    def lift_rows(
        self,
        rows_307: torch.Tensor,
        *,
        out_dtype: torch.dtype | None = None,
        state_sha256: str | None = None,
        signal_row_mask: torch.Tensor | None = None,
    ) -> torch.Tensor:
        """Lift `[..., 10, 307]` (or `[..., 16, 24]` for `herm16_diag`) to `[..., R, H]`."""
        eff_dtype = out_dtype if out_dtype is not None else torch.float32
        dev = rows_307.device

        if self.variant == "herm16_diag":
            if rows_307.shape[-2:] != (S22R2_HERM16_NUM_ROWS, S22R2_RAW_24_DIM):
                raise BlockedFeatureMappingError(
                    f"herm16_diag expects shape (..., 16, 24), got {tuple(rows_307.shape)}"
                )
            cache_key = (str(state_sha256), eff_dtype) if (state_sha256 and rows_307.ndim == 2) else None
            if cache_key is not None and cache_key in self._fixed_emb_lru:
                self._fixed_emb_lru.move_to_end(cache_key)
                return self._fixed_emb_lru[cache_key].to(device=dev, non_blocking=False)
            emb = self.lift_u24_direct(rows_307, out_dtype=out_dtype, signal_row_mask=signal_row_mask)
            if cache_key is not None:
                self._fixed_emb_lru[cache_key] = emb.detach().to(device="cpu").contiguous()
                if len(self._fixed_emb_lru) > self._lru_max:
                    self._fixed_emb_lru.popitem(last=False)
            return emb

        if self.W_eq is None:
            cache_key = (str(state_sha256), eff_dtype) if (state_sha256 and rows_307.ndim == 2) else None
            if cache_key is not None and cache_key in self._fixed_emb_lru:
                self._fixed_emb_lru.move_to_end(cache_key)
                return self._fixed_emb_lru[cache_key].to(device=dev, non_blocking=False)
            verify_lossless_24_to_307(rows_307)
            u_24 = extract_24d_from_307d(rows_307)
            emb = self.lift_u24_direct(u_24, out_dtype=out_dtype, signal_row_mask=signal_row_mask)
            if cache_key is not None:
                self._fixed_emb_lru[cache_key] = emb.detach().to(device="cpu").contiguous()
                if len(self._fixed_emb_lru) > self._lru_max:
                    self._fixed_emb_lru.popitem(last=False)
            return emb

        # Trainable `rnd_bal_eq_orth`: cache frozen `(x_base, u_24)` ONLY, compute W_eq live!
        base_key = str(state_sha256) if (state_sha256 and rows_307.ndim == 2) else None
        if base_key is not None and base_key in self._adapt_base_lru:
            self._adapt_base_lru.move_to_end(base_key)
            x_base_cpu, u24_cpu = self._adapt_base_lru[base_key]
            x_base_fp32 = x_base_cpu.to(device=dev, non_blocking=False)
            u_24 = u24_cpu.to(device=dev, non_blocking=False)
        else:
            with torch.no_grad():
                verify_lossless_24_to_307(rows_307)
                u_24 = extract_24d_from_307d(rows_307)
                z_64 = self._encode_u24_to_z64(u_24)
                q_mat = self.Q.to(device=dev, dtype=torch.float32)
                x_base_fp32 = canon_zero_f32(self.embed_c * torch.matmul(z_64, q_mat.transpose(0, 1)))
            if base_key is not None:
                self._adapt_base_lru[base_key] = (
                    x_base_fp32.detach().to(device="cpu").contiguous(),
                    u_24.detach().to(device="cpu").contiguous(),
                )
                if len(self._adapt_base_lru) > self._lru_max:
                    self._adapt_base_lru.popitem(last=False)

        coeffs_40 = self._compute_eq_orth_delta_u40(u_24)
        u_mat = self.U_40.to(device=dev, dtype=torch.float32)
        delta_fp32 = torch.matmul(coeffs_40, u_mat.transpose(0, 1))
        if signal_row_mask is not None:
            m = signal_row_mask.to(device=dev, dtype=torch.float32)
            if m.ndim == delta_fp32.ndim - 1:
                m = m.unsqueeze(-1)
            delta_fp32 = delta_fp32 * m
        x_fp32 = canon_zero_f32(x_base_fp32 + delta_fp32)
        if out_dtype is not None and out_dtype != torch.float32:
            return x_fp32.to(dtype=out_dtype)
        return x_fp32

    def encode_state_rows(self, state: QuantizedOperatorState) -> torch.Tensor:
        if self.variant == "herm16_diag":
            return encode_herm16_rows_22d(state)
        return encode_s20_state_to_307d_rows(state)

    def forward(self, state: QuantizedOperatorState, *, out_dtype: torch.dtype | None = None) -> torch.Tensor:
        rows = self.encode_state_rows(state)
        return self.lift_rows(rows, out_dtype=out_dtype, state_sha256=state.state_sha256)

    def inject_into_sequence(
        self,
        prefix_embeds: torch.Tensor,
        rows: torch.Tensor | None,
        suffix_embeds: torch.Tensor,
        *,
        out_dtype: torch.dtype,
        state_sha256: str | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        dev = prefix_embeds.device
        p_emb = prefix_embeds.to(dtype=out_dtype)
        s_emb = suffix_embeds.to(dtype=out_dtype)
        bsz = int(p_emb.shape[0])
        if rows is None:
            seq = torch.cat([p_emb, s_emb], dim=1)
            return seq, torch.zeros((bsz, int(seq.shape[1])), dtype=torch.bool, device=dev)
        sig = self.lift_rows(rows.to(device=dev), out_dtype=out_dtype, state_sha256=state_sha256)
        if sig.ndim == 2:
            sig = sig.unsqueeze(0)
        n_p, n_sig = int(p_emb.shape[1]), int(sig.shape[1])
        seq = torch.cat([p_emb, sig, s_emb], dim=1)
        mask = torch.zeros((bsz, int(seq.shape[1])), dtype=torch.bool, device=dev)
        mask[:, n_p : n_p + n_sig] = True
        return seq, mask

    @torch.no_grad()
    def blind_anchor_recover_u24(self, sig_emb: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Exact closed-form blind-anchor recovery invariant to `Q_64[:, 24]` and `U_39` (or `U_40`)."""
        q_mat = self.Q.to(device=sig_emb.device, dtype=torch.float32)
        w = torch.matmul(sig_emb.to(dtype=torch.float32) / self.embed_c, q_mat)
        if self.variant == "bd_orth_constnorm":
            a_scale = math.sqrt(max(0.0, 1.0 - self.gamma * self.gamma))
            w_type = w[..., 0] + w[..., 1]
            if not bool(torch.isfinite(w_type).all().item()) or bool((w_type <= 0.0).any().item()):
                raise BlockedFeatureMappingError("BD-Orth-ConstNorm blind anchor <= 0")
            u_addr = w[..., :20] / w_type.unsqueeze(-1)
            u_phase = w[..., 20:24] * (self.c_max / self.gamma)
            return torch.cat([u_addr, u_phase], dim=-1), w_type / a_scale, w
        if self.variant == "herm16_diag":
            a_scale = math.sqrt(max(0.0, 1.0 - self.gamma * self.gamma))
            w_type = w[..., 0] + w[..., 1]
            if not bool(torch.isfinite(w_type).all().item()) or bool((w_type <= 0.0).any().item()):
                raise BlockedFeatureMappingError("herm16_diag blind anchor <= 0")
            u_addr = w[..., :18] / w_type.unsqueeze(-1)
            u_phase = w[..., 18:22] * (self.c_max / self.gamma)
            zeros_2 = torch.zeros((*u_addr.shape[:-1], 2), dtype=torch.float32, device=u_addr.device)
            return torch.cat([u_addr, u_phase, zeros_2], dim=-1), w_type / a_scale, w

        d_vec = self.diag_scale.to(device=sig_emb.device, dtype=torch.float32)
        a = w[..., 0] + w[..., 1]
        if not bool(torch.isfinite(a).all().item()) or bool((a <= 0.0).any().item()):
            raise BlockedFeatureMappingError("Legacy blind anchor <= 0")
        u24_rec = (w[..., :S22R2_RAW_24_DIM] / a.unsqueeze(-1)) / d_vec
        return u24_rec, a, w


# ---------------------------------------------------------------------------
# Anti-Cheat Invariants I1-I6 (Deterministically Rejects F_evil)
# ---------------------------------------------------------------------------

def _make_probe_pair_row_u24(
    re0: float,
    im0: float,
    re1: float,
    im1: float,
    *,
    pair_idx: int = 0,
    herm16: bool = False,
) -> torch.Tensor:
    row = torch.zeros(S22R2_RAW_24_DIM, dtype=torch.float32)
    if herm16:
        i, j = ORDERED_PAIRS_12[pair_idx]
        row[1] = 1.0
        row[6 + i] = 1.0
        row[10 + j] = 1.0
        row[14] = 1.0
        row[18:22] = torch.tensor([re0, im0, re1, im1], dtype=torch.float32)
    else:
        i, j = PAIR_INDICES[pair_idx]
        row[1] = 1.0
        row[6 + pair_idx] = 1.0
        row[12 + i] = 1.0
        row[12 + j] = 1.0
        row[16] = 1.0
        row[20:24] = torch.tensor([re0, im0, re1, im1], dtype=torch.float32)
    return row


def _make_probe_table_u24(
    phases_by_pair: Sequence[tuple[float, float, float, float]] | None = None,
    *,
    herm16: bool = False,
) -> torch.Tensor:
    n_rows = S22R2_HERM16_NUM_ROWS if herm16 else S22R2_NUM_OP_ROWS
    n_pairs = len(ORDERED_PAIRS_12) if herm16 else len(PAIR_INDICES)
    tbl = torch.zeros((n_rows, S22R2_RAW_24_DIM), dtype=torch.float32)
    for s in range(MAX_SLOTS):
        tbl[s, 0] = 1.0
        tbl[s, 2 + s] = 1.0
        if herm16:
            tbl[s, 14] = 1.0
            tbl[s, 15] = float(s * 14) / 64.0
            tbl[s, 16] = 1.0
            tbl[s, 17] = 1.0
        else:
            tbl[s, 16] = 1.0
            tbl[s, 17] = float(s * 14) / 64.0
            tbl[s, 18] = 1.0
            tbl[s, 19] = 1.0
    for p_idx in range(n_pairs):
        ph = phases_by_pair[p_idx] if (phases_by_pair is not None and p_idx < len(phases_by_pair)) else (1.0, 0.0, 1.0, 0.0)
        tbl[MAX_SLOTS + p_idx] = _make_probe_pair_row_u24(*ph, pair_idx=p_idx, herm16=herm16)
    return tbl


@torch.no_grad()
def check_invariant_i6_lipschitz_so2(
    map_fn: Callable[[torch.Tensor], torch.Tensor],
    *,
    phase_slice: slice = slice(20, 24),
    herm16: bool = False,
    lipschitz_max: float = 2.0,
    chord_ratio_bounds: tuple[float, float] = (0.65, 1.50),
    min_15deg_delta: float = 1e-3,
    interp_step_ratio_max: float = 2.2,
    so2_norm_tol: float = 1e-3,
    embed_c: float = S22R2_LOCKED_EMBED_C,
    check_decoy_linearity: bool = True,
    decoy_ratio_tol: float = 0.05,
    q_phase_proj: torch.Tensor | None = None,
) -> dict[str, Any]:
    """Invariant `I6`: Anti-binarization Lipschitz cap + off-axis `SO(2) +- [15 deg, 35 deg]`
    sweep + continuous interpolation check.

    `map_fn` maps `[R, 24]` canonical FP32 table -> `[R, H]` FP32 embeddings.
    Deterministically detects and rejects `F_evil` (discrete Z4 snapping, steep axis tanh,
    `cos(4*theta)` harmonic shortcuts, and cross-token cheats).
    """
    row_i = MAX_SLOTS  # first pair row
    base_tbl = _make_probe_table_u24(herm16=herm16)
    l_cap = float(lipschitz_max) * float(embed_c)

    def _eval_vec(r: float, theta_deg: float) -> torch.Tensor:
        th = math.radians(theta_deg)
        c_t, s_t = r * math.cos(th), r * math.sin(th)
        t = base_tbl.clone()
        t[row_i, phase_slice] = torch.tensor([c_t, s_t, c_t, s_t], dtype=torch.float32)
        return map_fn(t)[row_i].to(dtype=torch.float32)

    # 1. Finite-difference Lipschitz bound across on-axis, off-axis, and 45-deg Z4 boundaries
    sweep_angles = (-35.0, -25.0, -15.0, 0.0, 15.0, 25.0, 35.0, 44.5, 45.0, 45.5, 75.0, 90.0, 105.0, 135.0)
    eps = 1e-3
    max_lip = 0.0
    for ang in sweep_angles:
        th = math.radians(ang)
        ct, st = math.cos(th), math.sin(th)
        t0 = base_tbl.clone()
        t0[row_i, phase_slice] = torch.tensor([ct, st, ct, st], dtype=torch.float32)
        y0 = map_fn(t0)[row_i].to(dtype=torch.float32)

        # Tangential perturbation
        d_ang = 0.05  # degrees -> ~8.7e-4 rad
        th1 = math.radians(ang + d_ang)
        t_tan = base_tbl.clone()
        t_tan[row_i, phase_slice] = torch.tensor([math.cos(th1), math.sin(th1), math.cos(th1), math.sin(th1)], dtype=torch.float32)
        dp_tan = float(torch.linalg.norm(t_tan[row_i, phase_slice] - t0[row_i, phase_slice]).item())
        y_tan = map_fn(t_tan)[row_i].to(dtype=torch.float32)
        max_lip = max(max_lip, float(torch.linalg.norm(y_tan - y0).item()) / max(dp_tan, 1e-12))

        # Radial perturbation (keep ||p|| <= sqrt(2) < c_max=2.0)
        t_rad = base_tbl.clone()
        r1 = 1.0 - eps
        t_rad[row_i, phase_slice] = torch.tensor([r1 * ct, r1 * st, r1 * ct, r1 * st], dtype=torch.float32)
        dp_rad = float(torch.linalg.norm(t_rad[row_i, phase_slice] - t0[row_i, phase_slice]).item())
        y_rad = map_fn(t_rad)[row_i].to(dtype=torch.float32)
        max_lip = max(max_lip, float(torch.linalg.norm(y_rad - y0).item()) / max(dp_rad, 1e-12))

    # 2. Off-axis SO(2) +- [15, 35] deg sweep around 0 deg and 90 deg
    off_angles = (-35.0, -25.0, -15.0, 15.0, 25.0, 35.0)
    norms_all: list[float] = []
    min_15_change = float("inf")
    chord_ratios: list[float] = []
    for base_ang in (0.0, 90.0):
        y_ref = _eval_vec(1.0, base_ang)
        norms_all.append(float(torch.linalg.norm(y_ref).item()))
        # Reference slope at 15 deg -> normalize chord linearity to 1.0 around 25 deg
        # First collect chord per unit chord length |2 sin(theta/2)|
        unit_chords: list[float] = []
        for off in off_angles:
            y_off = _eval_vec(1.0, base_ang + off)
            norms_all.append(float(torch.linalg.norm(y_off).item()))
            diff = float(torch.linalg.norm(y_off - y_ref).item())
            if abs(off) == 15.0:
                min_15_change = min(min_15_change, diff)
            geom_chord = 2.0 * math.sin(math.radians(abs(off)) * 0.5)
            unit_chords.append(diff / max(geom_chord, 1e-12))
        ref_slope = sum(unit_chords) / float(len(unit_chords))
        if ref_slope <= 1e-9:
            chord_ratios.append(0.0)
        else:
            chord_ratios.extend(uc / ref_slope for uc in unit_chords)

    # Also test 45-degree boundary jump isn't a cliff AND 0 deg vs 90 deg differs strongly
    y0_axis = _eval_vec(1.0, 0.0)
    y90_axis = _eval_vec(1.0, 90.0)
    y45_axis = _eval_vec(1.0, 45.0)
    dist_0_90 = float(torch.linalg.norm(y90_axis - y0_axis).item())
    # Harmonic shortcut check (`cos(4*theta)`): 45 deg must NOT equal 0 deg or 180 deg back to base
    # More specifically, check linear interpolation from 0 deg to 90 deg (5 points)
    interp_steps: list[float] = []
    alphas = (0.0, 0.25, 0.50, 0.75, 1.0)
    prev_y: torch.Tensor | None = None
    for al in alphas:
        p_al = torch.tensor([1.0 - al, al, 1.0 - al, al], dtype=torch.float32)
        t_al = base_tbl.clone()
        t_al[row_i, phase_slice] = p_al
        y_al = map_fn(t_al)[row_i].to(dtype=torch.float32)
        if prev_y is not None:
            interp_steps.append(float(torch.linalg.norm(y_al - prev_y).item()))
        prev_y = y_al
    mean_step = sum(interp_steps) / float(max(1, len(interp_steps)))
    interp_step_ratio = max(interp_steps) / max(mean_step, 1e-12)
    min_interp_step = min(interp_steps)

    # 3. Decoy linearity (r=0.05 vs r=1.0 vs r=0.0)
    # When `q_phase_proj` (Q_64[:, phase_slice]) is supplied, measure exact linear phase subspace
    # (excluding the constant-norm c_pad arc in Q_64[:, 24], which yields 0.9239 in full ambient R^H).
    y_zero = _eval_vec(0.0, 0.0)
    y_dec = _eval_vec(0.05, 90.0)
    y_cln = _eval_vec(1.0, 90.0)
    if q_phase_proj is not None:
        qp = q_phase_proj.to(device=y_zero.device, dtype=torch.float32)
        d_dec = float(torch.linalg.norm((y_dec - y_zero) @ qp).item())
        d_cln = float(torch.linalg.norm((y_cln - y_zero) @ qp).item())
        eff_dec_tol = float(decoy_ratio_tol)
    else:
        d_dec = float(torch.linalg.norm(y_dec - y_zero).item())
        d_cln = float(torch.linalg.norm(y_cln - y_zero).item())
        # Full-space chord includes c_pad curvature (1 - sqrt(0.5) => 0.9239 on exact sphere)
        eff_dec_tol = max(float(decoy_ratio_tol), 0.12)
    dec_gain_ratio = d_dec / max(d_cln, 1e-12) / 0.05

    # Also ensure 90 deg - 0 deg is strictly larger than 45 deg - 0 deg (kills cos(4*theta) folding!)
    dist_0_45 = float(torch.linalg.norm(y45_axis - y0_axis).item())
    harmonic_fold_ok = dist_0_90 > dist_0_45 * 1.05 and dist_0_90 > 1e-3

    norm_spread = max(norms_all) - min(norms_all)
    lip_ok = max_lip <= l_cap
    off15_ok = min_15_change >= float(min_15deg_delta) * float(embed_c)
    chord_ok = all(chord_ratio_bounds[0] <= r <= chord_ratio_bounds[1] for r in chord_ratios)
    interp_ok = interp_step_ratio <= float(interp_step_ratio_max) and min_interp_step > 1e-4 * float(embed_c)
    norm_ok = norm_spread <= float(so2_norm_tol) * float(embed_c)
    decoy_ok = (not check_decoy_linearity) or (abs(dec_gain_ratio - 1.0) <= eff_dec_tol)

    failures: list[str] = []
    if not lip_ok:
        failures.append(f"lipschitz={max_lip:.4f}>{l_cap:.4f}")
    if not off15_ok:
        failures.append(f"min_15deg_delta={min_15_change:.6f}")
    if not chord_ok:
        failures.append(f"chord_ratios=[{min(chord_ratios):.3f},{max(chord_ratios):.3f}]")
    if not interp_ok:
        failures.append(f"interp_step_ratio={interp_step_ratio:.3f}")
    if not norm_ok:
        failures.append(f"so2_norm_spread={norm_spread:.6f}")
    if not harmonic_fold_ok:
        failures.append(f"harmonic_fold(d0_90={dist_0_90:.4f},d0_45={dist_0_45:.4f})")
    if not decoy_ok:
        failures.append(f"decoy_gain_ratio={dec_gain_ratio:.4f}")

    return {
        "max_lipschitz": float(max_lip),
        "lipschitz_cap": float(l_cap),
        "min_15deg_delta": float(min_15_change),
        "chord_ratio_min": float(min(chord_ratios)) if chord_ratios else 0.0,
        "chord_ratio_max": float(max(chord_ratios)) if chord_ratios else 0.0,
        "interp_step_ratio": float(interp_step_ratio),
        "min_interp_step": float(min_interp_step),
        "so2_norm_spread": float(norm_spread),
        "dist_0_45": float(dist_0_45),
        "dist_0_90": float(dist_0_90),
        "decoy_gain_ratio": float(dec_gain_ratio),
        "harmonic_fold_ok": bool(harmonic_fold_ok),
        "failures": failures,
        "passed": len(failures) == 0,
    }


@torch.no_grad()
def audit_anti_cheat_invariants_i1_i6(
    frontend: S22R2BContFrontend,
    *,
    sample_state: QuantizedOperatorState | None = None,
    clip_hijack_rate: float = 0.0,
    map_fn_override: Callable[[torch.Tensor], torch.Tensor] | None = None,
) -> dict[str, Any]:
    """Run all six Round-3 Anti-Cheat Invariants `I1-I6` on `frontend` (or synthetic override)."""
    dev = frontend.Q.device
    is_herm16 = frontend.variant == "herm16_diag"
    phase_sl = slice(18, 22) if is_herm16 else slice(20, 24)

    def _default_map(tbl_24: torch.Tensor) -> torch.Tensor:
        return frontend.lift_u24_direct(tbl_24.to(device=dev), out_dtype=torch.float32)

    map_fn = map_fn_override if map_fn_override is not None else _default_map

    # I1: Off-diagonal / cross-token Jacobian == 0.0
    t_base = _make_probe_table_u24(herm16=is_herm16)
    y_base = map_fn(t_base)
    max_offdiag = 0.0
    src_row = MAX_SLOTS
    t_pert = t_base.clone()
    t_pert[src_row, phase_sl] = torch.tensor([0.0, -1.0, 0.0, 1.0], dtype=torch.float32)
    y_pert = map_fn(t_pert)
    for r in range(int(y_base.shape[0])):
        if r == src_row:
            continue
        diff = float((y_pert[r] - y_base[r]).abs().max().item())
        max_offdiag = max(max_offdiag, diff)
    i1_pass = max_offdiag == 0.0

    # I2: S_4 canonicalization prefix byte invariance
    i2_pass = True
    s4_checked = 0
    if sample_state is not None:
        st_canon, _, _ = canonicalize_state_and_aliases(sample_state)
        ref_b = _tensor_raw_bytes(frontend(st_canon, out_dtype=torch.float32))
        for perm in ALL_S4_PERMS:
            st_p, _, _ = canonicalize_state_and_aliases(permute_operator_state(sample_state, perm))
            s4_checked += 1
            if st_p.state_sha256 != st_canon.state_sha256:
                i2_pass = False
                break
            if _tensor_raw_bytes(frontend(st_p, out_dtype=torch.float32)) != ref_b:
                i2_pass = False
                break
    else:
        # Pure-table determinism check
        i2_pass = bool(torch.equal(map_fn(t_base), y_base))
        s4_checked = 1

    # I3: C_4 isometry / equivariance + zero-controls == 0.0
    max_ctrl_diff = 0.0
    if sample_state is not None:
        for mode in ("power_68", "null_68", "text_struct"):
            # Build twin zeroed state
            if mode == "null_68":
                z_st = QuantizedOperatorState(
                    mode="null_68",
                    detection_status="OK",
                    num_detected=0,
                    slot_rows=tuple((0, -1, 0, 0) for _ in range(MAX_SLOTS)),
                    pair_rows=tuple((0, 0, 0, 0, 0) for _ in PAIR_INDICES),
                    state_sha256="null68",
                )
            elif mode == "power_68":
                z_st = QuantizedOperatorState(
                    mode="power_68",
                    detection_status=sample_state.detection_status,
                    num_detected=sample_state.num_detected,
                    slot_rows=sample_state.slot_rows,
                    pair_rows=tuple((v, 0, 0, 0, 0) for (v, *_) in sample_state.pair_rows),
                    state_sha256="power68",
                )
            else:
                z_st = QuantizedOperatorState(
                    mode="text_struct",
                    detection_status=sample_state.detection_status,
                    num_detected=sample_state.num_detected,
                    slot_rows=tuple((v, sb, 0, 0) for (v, sb, *_) in sample_state.slot_rows),
                    pair_rows=tuple((v, 0, 0, 0, 0) for (v, *_) in sample_state.pair_rows),
                    state_sha256="text_struct",
                )
            emb_z = frontend(z_st, out_dtype=torch.float32)
            # Zero-control must match zero-adapter baseline identically
            if frontend.W_eq is not None:
                c40 = frontend._compute_eq_orth_delta_u40(
                    extract_24d_from_307d(encode_s20_state_to_307d_rows(z_st).to(device=dev))
                )
                max_ctrl_diff = max(max_ctrl_diff, float(c40.abs().max().item()))
            if not bool(torch.isfinite(emb_z).all().item()):
                max_ctrl_diff = float("inf")
    else:
        t_zero = _make_probe_table_u24([(0.0, 0.0, 0.0, 0.0)], herm16=is_herm16)
        if frontend.W_eq is not None:
            max_ctrl_diff = float(frontend._compute_eq_orth_delta_u40(t_zero.to(device=dev)).abs().max().item())

    # Check pure-text bypass via inject_into_sequence(rows=None)
    p_dummy = torch.randn((1, 3, frontend.hidden_size), dtype=torch.float32, device=dev)
    s_dummy = torch.randn((1, 2, frontend.hidden_size), dtype=torch.float32, device=dev)
    seq_txt, mask_txt = frontend.inject_into_sequence(p_dummy, None, s_dummy, out_dtype=torch.float32)
    text_bypass_diff = float((seq_txt - torch.cat([p_dummy, s_dummy], dim=1)).abs().max().item())
    text_mask_any = bool(mask_txt.any().item())
    max_ctrl_diff = max(max_ctrl_diff, text_bypass_diff)

    # C_4 norm isometry & SO(2) equivariance for rnd_bal_eq_orth
    c4_norms: list[float] = []
    eq_max_err = 0.0
    for k in range(4):
        ang = k * math.pi * 0.5
        c_k, s_k = math.cos(ang), math.sin(ang)
        r0, m0, r1, m1 = 0.8, 0.3, -0.4, 0.6
        # Rotate (r, m) -> (r cos - m sin, r sin + m cos)
        rr0, mm0 = r0 * c_k - m0 * s_k, r0 * s_k + m0 * c_k
        rr1, mm1 = r1 * c_k - m1 * s_k, r1 * s_k + m1 * c_k
        tk = t_base.clone()
        tk[src_row, phase_sl] = torch.tensor([rr0, mm0, rr1, mm1], dtype=torch.float32)
        yk = map_fn(tk)[src_row]
        c4_norms.append(float(torch.linalg.norm(yk).item()))
        if frontend.W_eq is not None and map_fn_override is None:
            t0_eq = t_base.clone()
            t0_eq[src_row, phase_sl] = torch.tensor([r0, m0, r1, m1], dtype=torch.float32)
            d0 = frontend._compute_eq_orth_delta_u40(t0_eq.to(device=dev))[src_row].reshape(S22R2_EQ_ORTH_PLANES, 2)
            dk = frontend._compute_eq_orth_delta_u40(tk.to(device=dev))[src_row].reshape(S22R2_EQ_ORTH_PLANES, 2)
            d0_rot = torch.stack([d0[:, 0] * c_k - d0[:, 1] * s_k, d0[:, 0] * s_k + d0[:, 1] * c_k], dim=-1)
            eq_max_err = max(eq_max_err, float((dk - d0_rot).abs().max().item()))
    c4_norm_spread = max(c4_norms) - min(c4_norms)
    i3_pass = (
        max_ctrl_diff == 0.0
        and not text_mask_any
        and c4_norm_spread <= 1e-4 * frontend.embed_c
        and eq_max_err <= 1e-4
    )

    # I4: Q_24 orthogonality <= 1e-5, norm cap <= 0.25c, Q_24^T delta == 0, clip hijack warn
    sub_audit = audit_q64_subspace_orthogonality_v2(frontend.Q, ortho_tol=S22R2_ORTHO_TOL)
    max_delta_norm = 0.0
    max_q24_leak = 0.0
    if frontend.W_eq is not None:
        t_hi = _make_probe_table_u24([(1.0, 1.0, -1.0, 1.0)], herm16=is_herm16).to(device=dev)
        c40_hi = frontend._compute_eq_orth_delta_u40(t_hi)
        delta_hi = torch.matmul(c40_hi, frontend.U_40.to(device=dev, dtype=torch.float32).transpose(0, 1))
        max_delta_norm = float(torch.linalg.norm(delta_hi, dim=-1).max().item())
        q24 = frontend.Q_24.to(device=dev, dtype=torch.float32)
        max_q24_leak = float((delta_hi @ q24).abs().max().item())
    clip_warn = float(clip_hijack_rate) > S22R2_CLIP_HIJACK_WARN_THRESH
    i4_pass = (
        sub_audit["passed"]
        and max_delta_norm <= frontend.norm_cap + 1e-6
        and max_q24_leak <= S22R2_ORTHO_TOL
    )

    # I5: RE_PURE & IM_PURE sensitivity gate (rejects Im-blind or Re-blind frontends)
    t_rp = t_base.clone()
    t_rp[src_row, phase_sl] = torch.tensor([1.0, 0.0, 1.0, 0.0], dtype=torch.float32)
    t_rm = t_base.clone()
    t_rm[src_row, phase_sl] = torch.tensor([-1.0, 0.0, -1.0, 0.0], dtype=torch.float32)
    t_ip = t_base.clone()
    t_ip[src_row, phase_sl] = torch.tensor([0.0, 1.0, 0.0, 1.0], dtype=torch.float32)
    t_im = t_base.clone()
    t_im[src_row, phase_sl] = torch.tensor([0.0, -1.0, 0.0, -1.0], dtype=torch.float32)
    d_re = float(torch.linalg.norm(map_fn(t_rp)[src_row] - map_fn(t_rm)[src_row]).item())
    d_im = float(torch.linalg.norm(map_fn(t_ip)[src_row] - map_fn(t_im)[src_row]).item())
    re_im_ratio = d_im / max(d_re, 1e-12)
    i5_pass = d_re > 1e-3 * frontend.embed_c and d_im > 1e-3 * frontend.embed_c and (0.8 <= re_im_ratio <= 1.25)

    # I6: Lipschitz + off-axis SO(2) +- [15 deg, 35 deg] + continuous interpolation
    i6_res = check_invariant_i6_lipschitz_so2(
        map_fn,
        phase_slice=phase_sl,
        herm16=is_herm16,
        embed_c=frontend.embed_c,
        check_decoy_linearity=(frontend.variant in ("bd_orth_constnorm", "herm16_diag")),
        q_phase_proj=(frontend.Q[:, phase_sl] if map_fn_override is None else None),
    )

    all_pass = bool(i1_pass and i2_pass and i3_pass and i4_pass and i5_pass and i6_res["passed"])
    return {
        "variant": frontend.variant,
        "regime": frontend.regime,
        "I1_offdiag_jacobian": {"max_offdiag_diff": max_offdiag, "passed": bool(i1_pass)},
        "I2_prefix_hash_invariance": {"s4_perms_checked": s4_checked, "passed": bool(i2_pass)},
        "I3_c4_isometry_and_zero_ctrl": {
            "max_ctrl_diff": max_ctrl_diff,
            "text_mask_any": text_mask_any,
            "c4_norm_spread": c4_norm_spread,
            "eq_max_err": eq_max_err,
            "passed": bool(i3_pass),
        },
        "I4_q24_orth_and_norm_cap": {
            "q24_gram_err": sub_audit["q24_gram_max_abs_err_f32"],
            "max_delta_norm": max_delta_norm,
            "norm_cap": frontend.norm_cap,
            "max_q24_leak": max_q24_leak,
            "clip_hijack_rate": float(clip_hijack_rate),
            "CLIP_HIJACK_WARN": bool(clip_warn),
            "passed": bool(i4_pass),
        },
        "I5_pure_im_sensitivity": {
            "d_re_pure": d_re,
            "d_im_pure": d_im,
            "im_over_re_ratio": re_im_ratio,
            "passed": bool(i5_pass),
        },
        "I6_lipschitz_so2_anti_evil": i6_res,
        "passed": all_pass,
    }


__all__ = [
    "ORDERED_PAIRS_12",
    "S22R2BContFrontend",
    "S22R2FrontendVariant",
    "S22R2Regime",
    "VALID_FRONTEND_VARIANTS_V2",
    "audit_anti_cheat_invariants_i1_i6",
    "audit_q64_subspace_orthogonality_v2",
    "build_s22r2_q64_verified",
    "check_invariant_i6_lipschitz_so2",
    "encode_bd_orth_constnorm_64",
    "encode_herm16_bd_orth_constnorm_64",
    "encode_herm16_rows_22d",
    "encode_legacy_bd_orth_reference",
]
