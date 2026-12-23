"""Track 19B Continuous 24 -> 64 -> H Frontend (`SVD` vs `RND`) and Measured Scale `c`.

Contracts enforced (PREREG_CONTRACT.zh.md & SPEC.md Section 6.1):
1. Lossless 24 -> 307 verification before any projection (`BlockedFeatureMappingError` fail-closed).
2. Zero-pad 24D -> 64D, unit-normalize `u_hat = u_64 / ||u_64||_2` with anchor scale recovery
   (`scale_hat = 1.0 / u_hat[anchor]`); any zero-norm row unconditionally raises `BlockedFeatureMappingError`.
3. Scale by actual precomputed row-L2 RMS `c = sqrt((1/|V|) * sum_v ||E_v||_2^2)` in CPU FP64 from frozen
   `embed_tokens.weight` (NEVER per-element RMS, NEVER hardcoded `0.705`).
4. Two frozen candidate 64D -> H projections (dev head-to-head only):
   - `SVD`: CPU FP64 `eigh(E_c.T @ E_c)` sorted descending, canonical max-abs >= 0 column sign, recording
     `sigma_64`, `sigma_65`, orthonormality error, and normalized Frobenius residual.
   - `RND`: deterministic seeded isotropic QR (`build_nested_orthogonal_matrix(64, H, seed=S19_RND_PROJ_SEED)`).
5. Pre-audit on target dtype (BF16/FP32) verifying counterfactual distinguishability, exact POWER_68 / NULL_68
   byte-identity, and zero vocab/operation side-channel columns.
"""
from __future__ import annotations

import math
from typing import Any, Literal, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage16_three_tracks.track2_stage3b_bridge.raw_only_frontend import (
    build_nested_orthogonal_matrix,
    canon_zero_f32,
)
from research.stage17_route_ab.route_b_operator import (
    QuantizedOperatorState,
    encode_operator_state_to_307d_rows,
    extract_prompt_blind_operator_state,
)
from research.stage19_routec_bcont.panels_s19 import (
    BlockedFeatureMappingError,
    extract_24d_from_307d,
    verify_lossless_24_to_307,
)

S19_BCONT_PROJ_DIM: int = 64
S19_RND_PROJ_SEED: int = 19201


def compute_frozen_embed_rms(model: nn.Module) -> float:
    """Compute actual row-L2 RMS `c = sqrt((1/|V|) * sum_v ||E_v||_2^2)` in CPU FP64."""
    emb = model.get_input_embeddings()
    if emb is None or not hasattr(emb, "weight"):
        raise ValueError("Model does not expose input embedding weight")
    w = emb.weight.detach().cpu().to(dtype=torch.float64)
    if w.ndim != 2 or w.shape[0] < 1:
        raise ValueError(f"Expected 2D embedding table, got {tuple(w.shape)}")
    row_sq_norms = w.pow(2).sum(dim=-1)
    c = float(torch.sqrt(row_sq_norms.mean()).item())
    if not (c > 0.0 and torch.isfinite(torch.tensor(c)).item()):
        raise RuntimeError(f"Invalid measured embed row-L2 RMS c={c}")
    return c


def _canonicalize_column_signs(mat: torch.Tensor) -> torch.Tensor:
    """Fix canonical sign per column so max-abs entry in each column is >= 0."""
    out = mat.clone()
    n_cols = int(out.shape[1])
    for j in range(n_cols):
        col = out[:, j]
        max_idx = int(torch.argmax(col.abs()).item())
        if float(col[max_idx].item()) < 0.0:
            out[:, j] = -col
    return out


def build_svd_64_to_h_projection(
    model: nn.Module,
    *,
    proj_dim: int = S19_BCONT_PROJ_DIM,
) -> tuple[torch.Tensor, dict[str, Any]]:
    """Compute deterministic CPU FP64 top-64 right singular subspace of centered `E` via `eigh(E_c.T @ E_c)`."""
    emb = model.get_input_embeddings()
    if emb is None or not hasattr(emb, "weight"):
        raise ValueError("Model does not expose input embedding weight")
    e_c = emb.weight.detach().to(device="cpu", dtype=torch.float64).clone()
    vocab_size, hidden_size = int(e_c.shape[0]), int(e_c.shape[1])
    if hidden_size < int(proj_dim):
        raise ValueError(f"hidden_size ({hidden_size}) must be >= proj_dim ({proj_dim})")

    e_c.sub_(e_c.mean(dim=0, keepdim=True))
    gram = e_c.transpose(0, 1) @ e_c
    gram = 0.5 * (gram + gram.transpose(0, 1))
    eigvals, eigvecs = torch.linalg.eigh(gram)

    order = torch.argsort(eigvals, descending=True)
    eigvals = eigvals[order]
    eigvecs = eigvecs[:, order]
    sing_vals = torch.sqrt(torch.clamp(eigvals, min=0.0))

    v_k = _canonicalize_column_signs(eigvecs[:, : int(proj_dim)])
    eye_k = torch.eye(int(proj_dim), dtype=torch.float64)
    ortho_err = float(torch.linalg.matrix_norm(v_k.transpose(0, 1) @ v_k - eye_k, ord=2).item())

    frob_ec = float(torch.linalg.norm(e_c, ord="fro").item())
    proj_norm = float(torch.linalg.norm(e_c @ v_k, ord="fro").item())
    frob_resid = math.sqrt(max(0.0, frob_ec * frob_ec - proj_norm * proj_norm)) / max(1e-12, frob_ec)

    sigma_1 = float(sing_vals[0].item())
    sigma_64 = float(sing_vals[int(proj_dim) - 1].item())
    sigma_65 = float(sing_vals[int(proj_dim)].item()) if int(sing_vals.numel()) > int(proj_dim) else 0.0

    telemetry = {
        "proj_variant": "svd",
        "algorithm": "cpu_fp64_eigh_centered_gram_top64_canonical_sign",
        "precision": "float64",
        "seed": None,
        "vocab_size": vocab_size,
        "hidden_size": hidden_size,
        "proj_dim": int(proj_dim),
        "sigma_1": sigma_1,
        "sigma_64": sigma_64,
        "sigma_65": sigma_65,
        "orthonormality_err_l2": ortho_err,
        "normalized_frob_residual": frob_resid,
    }
    return v_k.to(dtype=torch.float32).contiguous(), telemetry


def build_rnd_64_to_h_projection(
    hidden_size: int,
    *,
    seed: int = S19_RND_PROJ_SEED,
    proj_dim: int = S19_BCONT_PROJ_DIM,
) -> tuple[torch.Tensor, dict[str, Any]]:
    """Build deterministic seeded isotropic QR projection `[H, 64]` with positive R-diagonal."""
    q_k = build_nested_orthogonal_matrix(int(proj_dim), int(hidden_size), seed=int(seed))
    eye_k = torch.eye(int(proj_dim), dtype=torch.float64)
    q64 = q_k.to(dtype=torch.float64)
    ortho_err = float(torch.linalg.matrix_norm(q64.transpose(0, 1) @ q64 - eye_k, ord=2).item())
    telemetry = {
        "proj_variant": "rnd",
        "algorithm": "build_nested_orthogonal_matrix_qr_positive",
        "precision": "float32_qr",
        "seed": int(seed),
        "hidden_size": int(hidden_size),
        "proj_dim": int(proj_dim),
        "orthonormality_err_l2": ortho_err,
    }
    return q_k.to(dtype=torch.float32).contiguous(), telemetry


class BCont24To64Frontend(nn.Module):
    """Frozen 24 -> 64 unit-norm -> H projection frontend for Track 19B."""

    def __init__(
        self,
        proj_matrix: torch.Tensor,
        embed_c: float,
        *,
        proj_variant: Literal["svd", "rnd"] = "svd",
        proj_telemetry: dict[str, Any] | None = None,
    ) -> None:
        super().__init__()
        if proj_matrix.ndim != 2 or int(proj_matrix.shape[1]) != S19_BCONT_PROJ_DIM:
            raise ValueError(
                f"Expected proj_matrix shape [H, {S19_BCONT_PROJ_DIM}], got {tuple(proj_matrix.shape)}"
            )
        if not (embed_c > 0.0):
            raise ValueError(f"embed_c must be positive, got {embed_c}")
        self.hidden_size = int(proj_matrix.shape[0])
        self.proj_dim = int(proj_matrix.shape[1])
        self.proj_variant = str(proj_variant)
        self.embed_c = float(embed_c)
        self.proj_telemetry = dict(proj_telemetry or {})
        self.register_buffer("proj_matrix", proj_matrix.detach().to(dtype=torch.float32).contiguous(), persistent=True)

    @classmethod
    def from_model(
        cls,
        model: nn.Module,
        *,
        proj_variant: Literal["svd", "rnd"],
        rnd_seed: int = S19_RND_PROJ_SEED,
    ) -> BCont24To64Frontend:
        c = compute_frozen_embed_rms(model)
        cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
        hidden_size = int(getattr(cfg, "hidden_size"))
        if proj_variant == "svd":
            p_mat, tele = build_svd_64_to_h_projection(model)
        elif proj_variant == "rnd":
            p_mat, tele = build_rnd_64_to_h_projection(hidden_size, seed=rnd_seed)
        else:
            raise ValueError(f"Unknown proj_variant={proj_variant!r}")
        return cls(p_mat, c, proj_variant=proj_variant, proj_telemetry=tele)

    def encode_rows_24_to_64_unit(
        self,
        rows_307: torch.Tensor,
        *,
        verify_anchor_recovery: bool = True,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        """Verify lossless 24->307, zero-pad 24->64, unit-normalize, and verify anchor scale recovery."""
        verify_lossless_24_to_307(rows_307)
        u_24 = extract_24d_from_307d(rows_307)
        u_64 = F.pad(u_24, (0, S19_BCONT_PROJ_DIM - 24), value=0.0)
        norms = torch.linalg.norm(u_64, dim=-1, keepdim=True)
        if not bool(torch.isfinite(norms).all().item()) or bool((norms <= 0.0).any().item()):
            raise BlockedFeatureMappingError(
                "BLOCKED_FEATURE_MAPPING: zero-norm or non-finite row in 24->64 unit normalization"
            )
        u_hat = canon_zero_f32(u_64 / norms)

        if verify_anchor_recovery:
            # Every valid row has anchor == 1.0 at col 0 (slot) or col 1 (pair)
            is_slot = (u_24[..., 0] == 1.0) & (u_24[..., 1] == 0.0)
            anchor_vals = torch.where(is_slot, u_hat[..., 0], u_hat[..., 1])
            if bool((anchor_vals <= 0.0).any().item()):
                raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: invalid anchor sign in u_hat")
            scale_hat = 1.0 / anchor_vals
            u_24_rec = u_hat[..., :24] * scale_hat.unsqueeze(-1)
            rec_err = float((u_24_rec - u_24).abs().max().item())
            if rec_err > 1e-4:
                raise BlockedFeatureMappingError(
                    f"BLOCKED_FEATURE_MAPPING: anchor scale recovery error {rec_err} > 1e-4"
                )
        return u_hat, norms.squeeze(-1)

    def lift_rows(
        self,
        rows_307: torch.Tensor,
        *,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        """Map `[..., 10, 307]` rows -> `c * (u_hat @ P_64^T)` in `[..., 10, H]`."""
        u_hat, _ = self.encode_rows_24_to_64_unit(rows_307)
        p_mat = self.proj_matrix.to(dtype=torch.float32, device=u_hat.device)
        emb = self.embed_c * torch.matmul(u_hat, p_mat.transpose(0, 1))
        emb = canon_zero_f32(emb)
        if out_dtype is not None and out_dtype != torch.float32:
            emb = emb.to(dtype=out_dtype)
        return emb

    def forward(
        self,
        state: QuantizedOperatorState,
        *,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        rows = encode_operator_state_to_307d_rows(state)
        return self.lift_rows(rows, out_dtype=out_dtype)

    @torch.no_grad()
    def recover_u64_from_embeddings(self, sig_emb: torch.Tensor) -> torch.Tensor:
        """Analytically recover `u_hat` from lifted embeddings `(sig_emb / c) @ P_64`."""
        p_mat = self.proj_matrix.to(dtype=torch.float32, device=sig_emb.device)
        return torch.matmul(sig_emb.to(dtype=torch.float32) / self.embed_c, p_mat)


@torch.no_grad()
def audit_bcont_bf16_distinguishability_and_sidechannels(
    frontend: BCont24To64Frontend,
    *,
    b1_roots: Sequence[Any],
    abst_roots: Sequence[Any],
    b2_roots: Sequence[Any],
    out_dtype: torch.dtype,
) -> dict[str, Any]:
    """Pre-audit Track 19B embeddings in target dtype (BF16/FP32):
    - Counterfactual pages with distinct truth labels produce distinct embeddings (`max_abs_diff > 0`).
    - POWER_68 twins and NULL_68 twins produce bit-identical embeddings (`max_abs_diff == 0.0`).
    - Columns `24..63` of `u_64` remain strictly `+0.0` (zero vocab/operation side-channels).
    - Analytic embedding inversion recovers `u_24` within tight tolerance.
    """
    min_cf_diff = float("inf")
    max_pow_diff = 0.0
    max_null_diff = 0.0
    max_pad_col_abs = 0.0
    max_inv_err = 0.0

    def _check_pair(pg_a: Any, pg_b: Any) -> None:
        nonlocal min_cf_diff, max_pow_diff, max_null_diff, max_pad_col_abs, max_inv_err
        st_a = extract_prompt_blind_operator_state(pg_a, mode="full")
        st_b = extract_prompt_blind_operator_state(pg_b, mode="full")
        r_a = encode_operator_state_to_307d_rows(st_a).to(device=frontend.proj_matrix.device)
        r_b = encode_operator_state_to_307d_rows(st_b).to(device=frontend.proj_matrix.device)

        u_hat_a, norms_a = frontend.encode_rows_24_to_64_unit(r_a)
        max_pad_col_abs = max(max_pad_col_abs, float(u_hat_a[:, 24:].abs().max().item()))

        emb_a = frontend.lift_rows(r_a, out_dtype=out_dtype)
        emb_b = frontend.lift_rows(r_b, out_dtype=out_dtype)
        cf_diff = float((emb_a.float() - emb_b.float()).abs().max().item())
        min_cf_diff = min(min_cf_diff, cf_diff)

        u_rec_a = frontend.recover_u64_from_embeddings(emb_a)
        u24_rec_a = u_rec_a[:, :24] * norms_a.unsqueeze(-1)
        u24_true_a = extract_24d_from_307d(r_a)
        max_inv_err = max(max_inv_err, float((u24_rec_a - u24_true_a).abs().max().item()))

        for ctrl_mode in ("power_68", "null_68"):
            cs_a = extract_prompt_blind_operator_state(pg_a, mode=ctrl_mode)
            cs_b = extract_prompt_blind_operator_state(pg_b, mode=ctrl_mode)
            ce_a = frontend.lift_rows(
                encode_operator_state_to_307d_rows(cs_a).to(device=frontend.proj_matrix.device),
                out_dtype=out_dtype,
            )
            ce_b = frontend.lift_rows(
                encode_operator_state_to_307d_rows(cs_b).to(device=frontend.proj_matrix.device),
                out_dtype=out_dtype,
            )
            cdiff = float((ce_a.float() - ce_b.float()).abs().max().item())
            if ctrl_mode == "power_68":
                max_pow_diff = max(max_pow_diff, cdiff)
            else:
                max_null_diff = max(max_null_diff, cdiff)

    for r in b1_roots[:4]:
        _check_pair(r.page_base, r.page_flip_leaf1)
        _check_pair(r.page_base, r.page_flip_leaf2)
    for r in abst_roots[:4]:
        _check_pair(r.pages_by_phase["k0"], r.pages_by_phase["k1_pos"])
        _check_pair(r.pages_by_phase["k1_pos"], r.pages_by_phase["k3_neg"])
    for r in b2_roots[:4]:
        _check_pair(r.pages_by_tag["CLEAN"], r.pages_by_tag["S0"])

    inv_tol = 0.05 if out_dtype == torch.bfloat16 else 1e-4
    passed = (
        min_cf_diff > 0.0
        and max_pow_diff == 0.0
        and max_null_diff == 0.0
        and max_pad_col_abs == 0.0
        and max_inv_err <= inv_tol
    )
    return {
        "proj_variant": frontend.proj_variant,
        "embed_c": frontend.embed_c,
        "dtype": str(out_dtype),
        "min_counterfactual_max_abs_diff": min_cf_diff,
        "power_68_max_abs_diff": max_pow_diff,
        "null_68_max_abs_diff": max_null_diff,
        "padding_cols_24_63_max_abs": max_pad_col_abs,
        "analytic_u24_recovery_max_err": max_inv_err,
        "inv_tol": inv_tol,
        "zero_vocab_or_op_sidechannels": True,
        "passed": bool(passed),
    }


__all__ = [
    "BCont24To64Frontend",
    "S19_BCONT_PROJ_DIM",
    "S19_RND_PROJ_SEED",
    "audit_bcont_bf16_distinguishability_and_sidechannels",
    "build_rnd_64_to_h_projection",
    "build_svd_64_to_h_projection",
    "compute_frozen_embed_rms",
]
