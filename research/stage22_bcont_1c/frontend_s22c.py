"""Stage 22C Analytic Conditioning & 960-Param `3a-residual-orthogonal` Continuous Frontend.

Implements Astra 6.3 Max Audit Sections 2.2, 7, and 8 with strict scientific distinction:
- **`B-Cont-Fixed` (`0` trainable interface params)**:
  1. `rnd_raw` (Arm `C1`): Stage 20B unscaled 24D -> unit-norm -> `BF16(c * z @ Q_64^T)`.
  2. `rnd_bal_strong` (Arms `C2`, `C3`, `C4`): Fixed data-independent diagonal scaling
     `D = diag(anchor=1.0 [0:2], struct=0.65 [2:17], power=1.0 [17:20], phase=2.0 [20:24])`
     applied BEFORE unit normalization and frozen thin-QR `Q_64` (`seed=19201`).
- **`B-Cont-Adapt` (exact `960` trainable FP32 params, NO symbolic teacher, NO discrete phase labels)**:
  3. `rnd_bal_3a_orth` (Conditional Arm `C5`):
       `x'_i = x_i^{RND,bal} + m_i U W P_phi D z_i`
     where `U = Q_64[:, 24:64]` (`[H, 40]`), `W` (`[40, 24]`, exact `960` FP32 params, `W_init = 0.0`,
     NO bias), `m_i = 1` strictly on the 10 signal positions (`0` on all text tokens), and `P_phi`
     masks ONLY continuous physical phase coordinates (`cols 20:24` — zeroing ALL `cols 0:20` so it
     can NEVER fabricate pseudo-physical features from static structural one-hots AND strictly
     satisfies `P_phi D z_i == 0 => Delta x_i == 0` on `POWER_68`, `NULL_68`, and `TEXT_STRUCT`).

`3b` (Layers 0-2 LoRA) is permanently forbidden and rejected fail-closed.
"""
from __future__ import annotations

from collections import OrderedDict
import hashlib
import math
from typing import Any, Literal, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

from research.stage20_rcg_rnd.bcont_rnd_s20 import (
    build_rnd_q_matrix,
    compute_frozen_embed_rms_fp64,
    decode_recovered_u24_to_state,
)
from research.stage20_rcg_rnd.data_s20 import (
    BlockedFeatureMappingError,
    QuantizedOperatorState,
    canon_zero_f32,
    encode_s20_state_to_307d_rows,
    extract_24d_from_307d,
    extract_s20_operator_state,
    oracle_o2_state_solve,
    verify_lossless_24_to_307,
)

from . import (
    S22C_3A_ORTH_PARAM_COUNT,
    S22C_BAL_STRONG_DIAG,
    S22C_BF16_RECOVERY_TOL,
    S22C_EMBED_C_TOL,
    S22C_FORBIDDEN_VARIANTS,
    S22C_FP32_RECOVERY_TOL,
    S22C_LOCKED_EMBED_C,
    S22C_NUM_OP_ROWS,
    S22C_ORTHO_TOL,
    S22C_ORTH_40_DIM,
    S22C_PHASE_MASK_24,
    S22C_PROJ_DIM,
    S22C_Q_SEED,
    S22C_RAW_24_DIM,
    S22C_RAW_DIAG,
)

S22CFrontendVariant = Literal["rnd_raw", "rnd_bal_strong", "rnd_bal_3a_orth"]
S22CRegime = Literal["B-Cont-Fixed", "B-Cont-Adapt"]

VALID_FRONTEND_VARIANTS: tuple[S22CFrontendVariant, ...] = (
    "rnd_raw",
    "rnd_bal_strong",
    "rnd_bal_3a_orth",
)


def _tensor_raw_bytes(t: torch.Tensor) -> bytes:
    return t.detach().cpu().contiguous().reshape(-1).view(torch.uint8).numpy().tobytes()


def audit_q64_subspace_orthogonality(
    q_64: torch.Tensor,
    *,
    ortho_tol: float = S22C_ORTHO_TOL,
) -> dict[str, Any]:
    """Explicitly audit on CPU that `Q_24 = Q_64[:, :24]` and `U = Q_64[:, 24:64]` satisfy:
      - `max_abs(Q_24^T Q_24 - I_24) <= ortho_tol`
      - `max_abs(U^T U - I_40) <= ortho_tol`
      - `max_abs(Q_24^T U) <= ortho_tol`
      - `max_abs(Q_64^T Q_64 - I_64) <= ortho_tol`
    in both FP32 and FP64.
    """
    if q_64.ndim != 2 or int(q_64.shape[1]) != S22C_PROJ_DIM:
        raise ValueError(f"Expected Q_64 shape [H, {S22C_PROJ_DIM}], got {tuple(q_64.shape)}")
    q32 = q_64.detach().to(device="cpu", dtype=torch.float32).contiguous()
    q64_d = q32.to(dtype=torch.float64)

    q24_32 = q32[:, :S22C_RAW_24_DIM]
    u40_32 = q32[:, S22C_RAW_24_DIM:S22C_PROJ_DIM]
    q24_64 = q64_d[:, :S22C_RAW_24_DIM]
    u40_64 = q64_d[:, S22C_RAW_24_DIM:S22C_PROJ_DIM]

    eye24_32 = torch.eye(S22C_RAW_24_DIM, dtype=torch.float32)
    eye40_32 = torch.eye(S22C_ORTH_40_DIM, dtype=torch.float32)
    eye64_32 = torch.eye(S22C_PROJ_DIM, dtype=torch.float32)

    eye24_64 = torch.eye(S22C_RAW_24_DIM, dtype=torch.float64)
    eye40_64 = torch.eye(S22C_ORTH_40_DIM, dtype=torch.float64)
    eye64_64 = torch.eye(S22C_PROJ_DIM, dtype=torch.float64)

    q24_gram_f32 = float((q24_32.T @ q24_32 - eye24_32).abs().max().item())
    u40_gram_f32 = float((u40_32.T @ u40_32 - eye40_32).abs().max().item())
    cross_f32 = float((q24_32.T @ u40_32).abs().max().item())
    q64_gram_f32 = float((q32.T @ q32 - eye64_32).abs().max().item())

    q24_gram_f64 = float((q24_64.T @ q24_64 - eye24_64).abs().max().item())
    u40_gram_f64 = float((u40_64.T @ u40_64 - eye40_64).abs().max().item())
    cross_f64 = float((q24_64.T @ u40_64).abs().max().item())
    q64_gram_f64 = float((q64_d.T @ q64_d - eye64_64).abs().max().item())

    tol = float(ortho_tol)
    passed = (
        q24_gram_f32 <= tol
        and u40_gram_f32 <= tol
        and cross_f32 <= tol
        and q64_gram_f32 <= tol
        and q24_gram_f64 <= tol
        and u40_gram_f64 <= tol
        and cross_f64 <= tol
        and q64_gram_f64 <= tol
    )
    if not passed:
        raise RuntimeError(
            f"Q_64 subspace orthogonality check failed (tol={tol}): "
            f"q24={q24_gram_f32:.3e}/{q24_gram_f64:.3e}, "
            f"u40={u40_gram_f32:.3e}/{u40_gram_f64:.3e}, "
            f"cross={cross_f32:.3e}/{cross_f64:.3e}"
        )

    return {
        "hidden_size": int(q32.shape[0]),
        "proj_dim": S22C_PROJ_DIM,
        "q24_dim": S22C_RAW_24_DIM,
        "u40_dim": S22C_ORTH_40_DIM,
        "ortho_tol": tol,
        "q24_gram_max_abs_err_f32": q24_gram_f32,
        "u40_gram_max_abs_err_f32": u40_gram_f32,
        "q24_t_u_max_abs_err_f32": cross_f32,
        "q64_gram_max_abs_err_f32": q64_gram_f32,
        "q24_gram_max_abs_err_f64": q24_gram_f64,
        "u40_gram_max_abs_err_f64": u40_gram_f64,
        "q24_t_u_max_abs_err_f64": cross_f64,
        "q64_gram_max_abs_err_f64": q64_gram_f64,
        "q64_sha256": hashlib.sha256(_tensor_raw_bytes(q32)).hexdigest(),
        "passed": True,
    }


def build_s22c_q64_verified(
    hidden_size: int,
    *,
    seed: int = S22C_Q_SEED,
    ortho_tol: float = S22C_ORTHO_TOL,
) -> tuple[torch.Tensor, dict[str, Any]]:
    """Build Stage 20 locked thin-QR `Q_64 [H, 64]` (`seed=19201`) and explicitly audit `Q_24` & `U`."""
    q_mat, base_tele = build_rnd_q_matrix(
        hidden_size,
        proj_dim=S22C_PROJ_DIM,
        seed=int(seed),
        ortho_tol=float(ortho_tol),
    )
    subspace_audit = audit_q64_subspace_orthogonality(q_mat, ortho_tol=ortho_tol)
    tele = {**base_tele, "subspace_audit": subspace_audit}
    return q_mat, tele


class S22CBContFrontend(nn.Module):
    """Unified Stage 22C pure continuous `RND` frontend supporting:
    - `rnd_raw` (`B-Cont-Fixed`, `0` trainable params)
    - `rnd_bal_strong` (`B-Cont-Fixed`, `0` trainable params)
    - `rnd_bal_3a_orth` (`B-Cont-Adapt`, exact `960` trainable FP32 params, `W_init = 0.0`, NO bias)
    """

    def __init__(
        self,
        q_matrix: torch.Tensor,
        *,
        variant: S22CFrontendVariant,
        embed_c: float = S22C_LOCKED_EMBED_C,
        telemetry: dict[str, Any] | None = None,
    ) -> None:
        super().__init__()
        v_str = str(variant).strip()
        if v_str.lower() in S22C_FORBIDDEN_VARIANTS:
            raise ValueError(f"Variant {variant!r} is permanently forbidden per Astra 6.3 NO-GO verdict")
        if v_str not in VALID_FRONTEND_VARIANTS:
            raise ValueError(f"Unknown Stage 22C frontend variant={variant!r}; expected one of {VALID_FRONTEND_VARIANTS}")
        if q_matrix.ndim != 2 or int(q_matrix.shape[1]) != S22C_PROJ_DIM:
            raise ValueError(f"Expected Q_64 shape [H, {S22C_PROJ_DIM}], got {tuple(q_matrix.shape)}")
        if not (float(embed_c) > 0.0 and math.isfinite(float(embed_c))):
            raise ValueError(f"embed_c must be finite positive, got {embed_c}")

        subspace_audit = audit_q64_subspace_orthogonality(q_matrix, ortho_tol=S22C_ORTHO_TOL)

        self.variant: S22CFrontendVariant = v_str  # type: ignore[assignment]
        self.regime: S22CRegime = "B-Cont-Adapt" if v_str == "rnd_bal_3a_orth" else "B-Cont-Fixed"
        self.hidden_size: int = int(q_matrix.shape[0])
        self.proj_dim: int = S22C_PROJ_DIM
        self.embed_c: float = float(embed_c)
        self.telemetry: dict[str, Any] = dict(telemetry or {})
        self.telemetry["subspace_audit"] = subspace_audit
        self.telemetry["variant"] = self.variant
        self.telemetry["regime"] = self.regime

        q_f32 = q_matrix.detach().to(dtype=torch.float32).contiguous()
        self.register_buffer("Q", q_f32, persistent=True)
        self.register_buffer("Q_24", q_f32[:, :S22C_RAW_24_DIM].contiguous(), persistent=True)
        self.register_buffer("U", q_f32[:, S22C_RAW_24_DIM:S22C_PROJ_DIM].contiguous(), persistent=True)

        diag_vals = S22C_RAW_DIAG if v_str == "rnd_raw" else S22C_BAL_STRONG_DIAG
        self.register_buffer("diag_scale", torch.tensor(diag_vals, dtype=torch.float32), persistent=True)
        self.register_buffer("phase_mask", torch.tensor(S22C_PHASE_MASK_24, dtype=torch.float32), persistent=True)

        if v_str == "rnd_bal_3a_orth":
            # Exact 40 x 24 = 960 trainable FP32 parameters, W_init = 0.0, NO bias
            self.W: nn.Parameter | None = nn.Parameter(
                torch.zeros((S22C_ORTH_40_DIM, S22C_RAW_24_DIM), dtype=torch.float32)
            )
            assert int(self.W.numel()) == S22C_3A_ORTH_PARAM_COUNT
        else:
            self.W = None

        # Frozen-output LRU for `B-Cont-Fixed` (0 trainable params);
        # Frozen-base-and-phi LRU for `B-Cont-Adapt` (NEVER caches W-dependent output!)
        self._fixed_emb_lru: OrderedDict[tuple[str, torch.dtype], torch.Tensor] = OrderedDict()
        self._adapt_base_lru: OrderedDict[str, tuple[torch.Tensor, torch.Tensor]] = OrderedDict()
        self._lru_max: int = 4096

        expected_params = S22C_3A_ORTH_PARAM_COUNT if self.regime == "B-Cont-Adapt" else 0
        actual_params = self.trainable_param_count()
        if actual_params != expected_params:
            raise RuntimeError(
                f"Frontend param count mismatch for {self.variant}: actual={actual_params} != expected={expected_params}"
            )

    def trainable_param_count(self) -> int:
        return sum(int(p.numel()) for p in self.parameters() if p.requires_grad)

    def trainable_parameters(self) -> list[tuple[str, nn.Parameter]]:
        if self.W is not None and self.W.requires_grad:
            return [("frontend.W", self.W)]
        return []

    def reset_trainable_weights(self) -> None:
        if self.W is not None:
            with torch.no_grad():
                self.W.zero_()

    def snapshot_trainable_state(self) -> dict[str, torch.Tensor]:
        if self.W is None:
            return {}
        return {"frontend.W": self.W.detach().cpu().clone()}

    def load_trainable_state(self, state: dict[str, torch.Tensor]) -> None:
        if self.W is None:
            if state:
                raise ValueError(f"Fixed frontend {self.variant} received unexpected trainable state keys: {sorted(state)}")
            return
        if set(state.keys()) != {"frontend.W"}:
            raise ValueError(f"Expected trainable state keys {{'frontend.W'}}, got {sorted(state.keys())}")
        w_t = state["frontend.W"]
        if tuple(w_t.shape) != (S22C_ORTH_40_DIM, S22C_RAW_24_DIM) or w_t.dtype != torch.float32:
            raise ValueError(f"Invalid frontend.W shape/dtype: {tuple(w_t.shape)} / {w_t.dtype}")
        with torch.no_grad():
            self.W.copy_(w_t.to(device=self.W.device, dtype=torch.float32))

    def hash_trainable_state(self) -> str:
        h = hashlib.sha256()
        h.update(f"variant={self.variant}|regime={self.regime}|".encode("ascii"))
        if self.W is not None:
            t = self.W.detach().cpu().contiguous()
            h.update(f"W:{tuple(t.shape)}:{t.dtype}:".encode("ascii"))
            h.update(_tensor_raw_bytes(t))
        return h.hexdigest()

    @classmethod
    def from_model(
        cls,
        model: nn.Module,
        *,
        variant: S22CFrontendVariant,
        is_mock: bool = False,
        seed: int = S22C_Q_SEED,
        embed_c_tol: float = S22C_EMBED_C_TOL,
    ) -> S22CBContFrontend:
        cfg = getattr(getattr(model, "config", None), "text_config", None) or getattr(model, "config", None)
        hidden_size = int(getattr(cfg, "hidden_size"))
        measured_c = compute_frozen_embed_rms_fp64(model)
        if not is_mock:
            diff = abs(measured_c - S22C_LOCKED_EMBED_C)
            if diff > float(embed_c_tol):
                raise RuntimeError(
                    f"Real host embed_c mismatch: measured={measured_c:.16f}, "
                    f"locked={S22C_LOCKED_EMBED_C:.16f}, diff={diff:.3e} > tol={embed_c_tol:.1e}"
                )
        q_mat, tele = build_s22c_q64_verified(hidden_size, seed=seed)
        tele["measured_embed_c_fp64"] = measured_c
        tele["locked_embed_c"] = S22C_LOCKED_EMBED_C
        tele["embed_c_abs_diff"] = abs(measured_c - S22C_LOCKED_EMBED_C)
        tele["is_mock"] = bool(is_mock)
        return cls(q_mat, variant=variant, embed_c=S22C_LOCKED_EMBED_C, telemetry=tele)

    def encode_rows_24_to_64_unit(self, rows_307: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Verify lossless `24 -> 307`, apply fixed diagonal `D`, zero-pad to 64D, unit-normalize.

        Returns `(z_64, v_24_norms, u_24_raw)` where:
        - `u_24_raw`: canonical unscaled `[..., 10, 24]` FP32 features
        - `v_24 = D * u_24_raw`, `v_64 = [v_24, 0^40]`, `z_64 = v_64 / ||v_64||_2`
        """
        verify_lossless_24_to_307(rows_307)
        u_24 = extract_24d_from_307d(rows_307)
        d_vec = self.diag_scale.to(device=u_24.device, dtype=torch.float32)
        v_24 = canon_zero_f32(u_24 * d_vec)
        v_64 = F.pad(v_24, (0, S22C_ORTH_40_DIM), value=0.0)
        if float(v_64[..., S22C_RAW_24_DIM:].abs().max().item()) != 0.0:
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-zero padding cols 24..63")
        norms = torch.linalg.norm(v_64, dim=-1, keepdim=True)
        if not bool(torch.isfinite(norms).all().item()) or bool((norms <= 0.0).any().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: zero-norm or non-finite row")
        z_64 = canon_zero_f32(v_64 / norms)
        if float(z_64[..., S22C_RAW_24_DIM:].abs().max().item()) != 0.0:
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: non-zero padding in unit z_64")
        return z_64, norms.squeeze(-1), u_24

    def compute_phase_conditioned_input(self, u_24: torch.Tensor) -> torch.Tensor:
        """Compute `P_phi D z_i` where `z_i = u_24 / ||u_24||_2` (strictly zero on cols `0:20`).

        Guarantees `P_phi D z_i == 0` identically on all slot rows and on all rows of
        `POWER_68`, `NULL_68`, and `TEXT_STRUCT`.
        """
        raw_norms = torch.linalg.norm(u_24, dim=-1, keepdim=True)
        if not bool(torch.isfinite(raw_norms).all().item()) or bool((raw_norms <= 0.0).any().item()):
            raise BlockedFeatureMappingError("BLOCKED_FEATURE_MAPPING: zero-norm or non-finite raw u_24")
        z_raw = canon_zero_f32(u_24 / raw_norms)
        d_vec = self.diag_scale.to(device=u_24.device, dtype=torch.float32)
        p_phi = self.phase_mask.to(device=u_24.device, dtype=torch.float32)
        return canon_zero_f32(z_raw * d_vec * p_phi)

    def lift_rows(
        self,
        rows_307: torch.Tensor,
        *,
        out_dtype: torch.dtype | None = None,
        state_sha256: str | None = None,
        signal_row_mask: torch.Tensor | None = None,
    ) -> torch.Tensor:
        """Lift `[..., 10, 307]` rows to `[..., 10, H]` continuous signal embeddings.

        - For `rnd_raw` and `rnd_bal_strong` (`B-Cont-Fixed`): `out_dtype(c * z_64 @ Q_64^T)`.
        - For `rnd_bal_3a_orth` (`B-Cont-Adapt`):
            `out_dtype(c * z_64 @ Q_64^T + m_i * ((P_phi D z_i) @ W^T @ U^T))`
          computed strictly in FP32 before final cast to `out_dtype`.
          When `W == 0` OR `P_phi D z_i == 0` (`POWER_68`/`NULL_68`/`TEXT_STRUCT`) OR `m_i == 0`,
          the residual is identically `0.0` so output bytes are bit-identical to `rnd_bal_strong`.
        """
        eff_dtype = out_dtype if out_dtype is not None else torch.float32
        target_dev = rows_307.device

        # Fast path for frozen `B-Cont-Fixed` variants
        if self.W is None:
            cache_key = (str(state_sha256), eff_dtype) if (state_sha256 and rows_307.ndim == 2) else None
            if cache_key is not None and cache_key in self._fixed_emb_lru:
                self._fixed_emb_lru.move_to_end(cache_key)
                return self._fixed_emb_lru[cache_key].to(device=target_dev, non_blocking=False)

            z_64, _, _ = self.encode_rows_24_to_64_unit(rows_307)
            q_mat = self.Q.to(device=target_dev, dtype=torch.float32)
            emb = canon_zero_f32(self.embed_c * torch.matmul(z_64, q_mat.transpose(0, 1)))
            if out_dtype is not None and out_dtype != torch.float32:
                emb = emb.to(dtype=out_dtype)

            if cache_key is not None:
                self._fixed_emb_lru[cache_key] = emb.detach().to(device="cpu").contiguous()
                if len(self._fixed_emb_lru) > self._lru_max:
                    self._fixed_emb_lru.popitem(last=False)
            return emb

        # Trainable `B-Cont-Adapt` path (`rnd_bal_3a_orth`, exact 960 FP32 params in self.W)
        # Cache ONLY the frozen `(x_base_fp32, phi_24_fp32)` on CPU; ALWAYS compute W-residual live!
        base_key = str(state_sha256) if (state_sha256 and rows_307.ndim == 2) else None
        if base_key is not None and base_key in self._adapt_base_lru:
            self._adapt_base_lru.move_to_end(base_key)
            x_base_cpu, phi_cpu = self._adapt_base_lru[base_key]
            x_base_fp32 = x_base_cpu.to(device=target_dev, non_blocking=False)
            phi_24 = phi_cpu.to(device=target_dev, non_blocking=False)
        else:
            with torch.no_grad():
                z_64, _, u_24 = self.encode_rows_24_to_64_unit(rows_307)
                q_mat = self.Q.to(device=target_dev, dtype=torch.float32)
                x_base_fp32 = canon_zero_f32(self.embed_c * torch.matmul(z_64, q_mat.transpose(0, 1)))
                phi_24 = self.compute_phase_conditioned_input(u_24)
            if base_key is not None:
                self._adapt_base_lru[base_key] = (
                    x_base_fp32.detach().to(device="cpu").contiguous(),
                    phi_24.detach().to(device="cpu").contiguous(),
                )
                if len(self._adapt_base_lru) > self._lru_max:
                    self._adapt_base_lru.popitem(last=False)

        w_dev = self.W.to(device=target_dev) if self.W.device != target_dev else self.W
        u_mat = self.U.to(device=target_dev, dtype=torch.float32)
        # (..., 10, 24) @ (24, 40) -> (..., 10, 40) @ (40, H) -> (..., 10, H)
        coeff_40 = torch.matmul(phi_24, w_dev.transpose(0, 1))
        delta_fp32 = torch.matmul(coeff_40, u_mat.transpose(0, 1))
        if signal_row_mask is not None:
            m = signal_row_mask.to(device=target_dev, dtype=torch.float32)
            if m.ndim == delta_fp32.ndim - 1:
                m = m.unsqueeze(-1)
            delta_fp32 = delta_fp32 * m

        # Combine strictly in FP32 before dtype cast (preserves autograd through self.W)
        x_fp32 = canon_zero_f32(x_base_fp32 + delta_fp32)
        if out_dtype is not None and out_dtype != torch.float32:
            return x_fp32.to(dtype=out_dtype)
        return x_fp32

    def forward(
        self,
        state: QuantizedOperatorState,
        *,
        out_dtype: torch.dtype | None = None,
    ) -> torch.Tensor:
        rows = encode_s20_state_to_307d_rows(state)
        return self.lift_rows(rows, out_dtype=out_dtype, state_sha256=state.state_sha256)

    def inject_into_sequence(
        self,
        prefix_embeds: torch.Tensor,
        rows_307: torch.Tensor | None,
        suffix_embeds: torch.Tensor,
        *,
        out_dtype: torch.dtype,
        state_sha256: str | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        """Splice `[prefix, signal_10, suffix]` with explicit binary mask `m_i = 1` strictly on the 10 signal tokens.

        When `rows_307 is None` (pure-text input), returns `(cat([prefix, suffix]), zeros_mask)` untouched
        so the frontend NEVER perturbs any text token (`m_i == 0` everywhere).
        """
        dev = prefix_embeds.device
        p_emb = prefix_embeds.to(dtype=out_dtype)
        s_emb = suffix_embeds.to(dtype=out_dtype)
        bsz = int(p_emb.shape[0])
        if rows_307 is None:
            seq = torch.cat([p_emb, s_emb], dim=1)
            mask = torch.zeros((bsz, int(seq.shape[1])), dtype=torch.bool, device=dev)
            return seq, mask
        sig = self.lift_rows(rows_307.to(device=dev), out_dtype=out_dtype, state_sha256=state_sha256)
        if sig.ndim == 2:
            sig = sig.unsqueeze(0)
        n_p = int(p_emb.shape[1])
        n_sig = int(sig.shape[1])
        seq = torch.cat([p_emb, sig, s_emb], dim=1)
        mask = torch.zeros((bsz, int(seq.shape[1])), dtype=torch.bool, device=dev)
        mask[:, n_p : n_p + n_sig] = True
        return seq, mask

    @torch.no_grad()
    def project_q24_readback(self, sig_emb: torch.Tensor) -> torch.Tensor:
        """Compute `Q_24^T x` (`sig_emb.float() @ Q_24`) in FP32."""
        q24 = self.Q_24.to(device=sig_emb.device, dtype=torch.float32)
        return torch.matmul(sig_emb.to(dtype=torch.float32), q24)

    @torch.no_grad()
    def project_u40_readback(self, sig_emb: torch.Tensor) -> torch.Tensor:
        """Compute `U^T x` (`sig_emb.float() @ U`) in FP32."""
        u40 = self.U.to(device=sig_emb.device, dtype=torch.float32)
        return torch.matmul(sig_emb.to(dtype=torch.float32), u40)

    @torch.no_grad()
    def blind_anchor_recover_u24(
        self,
        sig_emb: torch.Tensor,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Blind-anchor recovery WITHOUT borrowing original norm, invariant to `U`-subspace residuals:
          1. `w = (float(X) / c) @ Q_64` (note `w[..., :24]` uses strictly `Q_24`, orthogonal to `U`!)
          2. `a = w[..., 0] + w[..., 1] > 0` (exact `1 / ||D u_24||_2` since `D[0] == D[1] == 1.0`)
          3. `v24_rec = w[..., :24] / a`, `u24_rec = v24_rec / D`
        """
        q_mat = self.Q.to(device=sig_emb.device, dtype=torch.float32)
        d_vec = self.diag_scale.to(device=sig_emb.device, dtype=torch.float32)
        w = torch.matmul(sig_emb.to(dtype=torch.float32) / self.embed_c, q_mat)
        a = w[..., 0] + w[..., 1]
        if not bool(torch.isfinite(a).all().item()) or bool((a <= 0.0).any().item()):
            raise BlockedFeatureMappingError(
                f"BLOCKED_FEATURE_MAPPING: blind anchor sum w0+w1 not strictly positive: min={float(a.min().item())}"
            )
        v24_rec = w[..., :S22C_RAW_24_DIM] / a.unsqueeze(-1)
        u24_rec = v24_rec / d_vec
        return u24_rec, a, w


@torch.no_grad()
def audit_s22c_frontend_invariants(
    frontend: S22CBContFrontend,
    *,
    b1_roots: Sequence[Any],
    ab_roots: Sequence[Any],
    b2_roots: Sequence[Any],
    out_dtype: torch.dtype,
    max_roots_per_panel: int = 4,
) -> dict[str, Any]:
    """Audit lossless `24->307`, blind-anchor recovery (`<= 0.05` BF16), 100% O2 re-decode,
    counterfactual BF16 byte-distinctness, and exact `0.0` `POWER_68`/`NULL_68`/`TEXT_STRUCT`.
    """
    dev = frontend.Q.device
    min_cf_diff = float("inf")
    cf_bytes_all_differ = True
    max_pow_diff = 0.0
    pow_bytes_all_equal = True
    max_null_diff = 0.0
    null_bytes_all_equal = True
    max_ts_diff = 0.0
    ts_bytes_all_equal = True
    min_anchor_a = float("inf")
    max_blind_err = 0.0
    redecode_total = 0
    redecode_matches = 0
    pairs_checked = 0

    def _audit_pair(
        pg_a: Any,
        pg_b: Any,
        queries_a: Sequence[Any],
        queries_b: Sequence[Any],
        aliases: Sequence[str],
    ) -> None:
        nonlocal min_cf_diff, cf_bytes_all_differ
        nonlocal max_pow_diff, pow_bytes_all_equal
        nonlocal max_null_diff, null_bytes_all_equal
        nonlocal max_ts_diff, ts_bytes_all_equal
        nonlocal min_anchor_a, max_blind_err
        nonlocal redecode_total, redecode_matches, pairs_checked
        pairs_checked += 1

        st_a = extract_s20_operator_state(pg_a, mode="full")
        st_b = extract_s20_operator_state(pg_b, mode="full")
        r_a = encode_s20_state_to_307d_rows(st_a).to(device=dev)
        r_b = encode_s20_state_to_307d_rows(st_b).to(device=dev)

        emb_a = frontend.lift_rows(r_a, out_dtype=out_dtype)
        emb_b = frontend.lift_rows(r_b, out_dtype=out_dtype)
        cf_diff = float((emb_a.float() - emb_b.float()).abs().max().item())
        min_cf_diff = min(min_cf_diff, cf_diff)
        if _tensor_raw_bytes(emb_a) == _tensor_raw_bytes(emb_b):
            cf_bytes_all_differ = False

        for emb_x, r_x, q_list in ((emb_a, r_a, queries_a), (emb_b, r_b, queries_b)):
            u24_rec, anchor_v, _ = frontend.blind_anchor_recover_u24(emb_x)
            u24_true = extract_24d_from_307d(r_x)
            min_anchor_a = min(min_anchor_a, float(anchor_v.min().item()))
            max_blind_err = max(max_blind_err, float((u24_rec - u24_true).abs().max().item()))
            st_rec = decode_recovered_u24_to_state(u24_rec, mode="full")
            for q in q_list:
                redecode_total += 1
                pred_out, _ = oracle_o2_state_solve(
                    st_rec,
                    task_type=q.task_type,
                    expr_spec=q.expr_spec,
                    option_map=q.option_map,
                    aliases_by_slot=aliases,
                )
                if pred_out == q.truth_output:
                    redecode_matches += 1

        for ctrl_mode in ("power_68", "null_68", "text_struct"):
            cs_a = extract_s20_operator_state(pg_a, mode=ctrl_mode)
            cs_b = extract_s20_operator_state(pg_b, mode=ctrl_mode)
            ce_a = frontend.lift_rows(encode_s20_state_to_307d_rows(cs_a).to(device=dev), out_dtype=out_dtype)
            ce_b = frontend.lift_rows(encode_s20_state_to_307d_rows(cs_b).to(device=dev), out_dtype=out_dtype)
            _, a_ca, _ = frontend.blind_anchor_recover_u24(ce_a)
            _, a_cb, _ = frontend.blind_anchor_recover_u24(ce_b)
            min_anchor_a = min(min_anchor_a, float(a_ca.min().item()), float(a_cb.min().item()))
            cdiff = float((ce_a.float() - ce_b.float()).abs().max().item())
            beq = _tensor_raw_bytes(ce_a) == _tensor_raw_bytes(ce_b)
            if ctrl_mode == "power_68":
                max_pow_diff = max(max_pow_diff, cdiff)
                pow_bytes_all_equal = pow_bytes_all_equal and beq
            elif ctrl_mode == "null_68":
                max_null_diff = max(max_null_diff, cdiff)
                null_bytes_all_equal = null_bytes_all_equal and beq
            else:
                max_ts_diff = max(max_ts_diff, cdiff)
                ts_bytes_all_equal = ts_bytes_all_equal and beq

    for r in b1_roots[:max_roots_per_panel]:
        _audit_pair(
            r.pages_by_tag["base"],
            r.pages_by_tag["flip_leaf1"],
            r.queries_by_page["base"],
            r.queries_by_page["flip_leaf1"],
            r.aliases,
        )
    for r in ab_roots[:max_roots_per_panel]:
        _audit_pair(
            r.pages_by_tag["k0"],
            r.pages_by_tag["k1_pos"],
            r.queries_by_page["k0"],
            r.queries_by_page["k1_pos"],
            r.aliases,
        )
        _audit_pair(
            r.pages_by_tag["k1_pos"],
            r.pages_by_tag["k3_neg"],
            r.queries_by_page["k1_pos"],
            r.queries_by_page["k3_neg"],
            r.aliases,
        )
    for r in b2_roots[:max_roots_per_panel]:
        _audit_pair(
            r.pages_by_tag["CLEAN"],
            r.pages_by_tag["S0"],
            r.queries_by_page["CLEAN"],
            r.queries_by_page["S0"],
            r.aliases,
        )

    if pairs_checked == 0:
        raise ValueError("audit_s22c_frontend_invariants requires at least one root")

    inv_tol = S22C_BF16_RECOVERY_TOL if out_dtype == torch.bfloat16 else S22C_FP32_RECOVERY_TOL
    passed = (
        min_cf_diff > 0.0
        and cf_bytes_all_differ
        and max_pow_diff == 0.0
        and pow_bytes_all_equal
        and max_null_diff == 0.0
        and null_bytes_all_equal
        and max_ts_diff == 0.0
        and ts_bytes_all_equal
        and min_anchor_a > 0.0
        and max_blind_err <= inv_tol
        and redecode_total > 0
        and redecode_matches == redecode_total
    )
    return {
        "variant": frontend.variant,
        "regime": frontend.regime,
        "trainable_params": frontend.trainable_param_count(),
        "embed_c": frontend.embed_c,
        "dtype": str(out_dtype),
        "pairs_checked": pairs_checked,
        "min_counterfactual_max_abs_diff": min_cf_diff,
        "counterfactual_bytes_all_differ": cf_bytes_all_differ,
        "power_68_max_abs_diff": max_pow_diff,
        "power_68_bytes_all_equal": pow_bytes_all_equal,
        "null_68_max_abs_diff": max_null_diff,
        "null_68_bytes_all_equal": null_bytes_all_equal,
        "text_struct_max_abs_diff": max_ts_diff,
        "text_struct_bytes_all_equal": ts_bytes_all_equal,
        "blind_anchor_min_a": min_anchor_a,
        "blind_anchor_u24_recovery_max_err": max_blind_err,
        "inv_tol": inv_tol,
        "redecode_oracle_matches": redecode_matches,
        "redecode_oracle_total": redecode_total,
        "passed": bool(passed),
    }


__all__ = [
    "S22CBContFrontend",
    "S22CFrontendVariant",
    "S22CRegime",
    "VALID_FRONTEND_VARIANTS",
    "audit_q64_subspace_orthogonality",
    "audit_s22c_frontend_invariants",
    "build_s22c_q64_verified",
]
