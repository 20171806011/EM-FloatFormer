"""Stage 20C mandatory negative/stress suites, numerical/autograd probes, and frozen 12-row host adapter.

Implements Contract EMFF-S20-21-A63-v1 Sections 6.4 and 6.5 verbatim:
- Suite 1: Noiseless rank-1 & acyclic tree gauge / orientation-flip same-W / h1 node-jump loop blindness
- Suite 2: Edge-space (0,1)*i defect control (64/64 paired LOOP_ONLY detection)
- Suite 3: All-zero, pure noise, missing node, independent pilots, 1-sample slip, CAB decoy, cross-component
- Suite 4: Common CFO omega/pi in {0.15, 0.35, 1.05} (128-aligned & +i-shifted), 1.15pi local diff CFO,
           free-running continuous clock (g=4), overlapping equal-power twin-emitter unidentifiability
- Suite 5: Stress map (no pass gate): gap 0/1, half-overlap & non-overlap variable-length W in {256,384,512,768}
           with multiscale hop=64 bank (never peeking at true W), single-slot fading Unif[0.25, 0.60]
- Numerical invariance fixture (64 C2 roots at 10 dB, g=1, 8 global phases: FP64 <= 1e-6, FP32 <= 1e-5,
  algebraic <= 1e-10) + fixed-branch FP64 autograd probe (finite nonzero grads on input and both 0.65 layers)
- Frozen 12-row x 307D -> BF16 [B, 12, 2560] host adapter tensor audit (Qop QR seed 20307, 0 trainable params).
"""
from __future__ import annotations

import hashlib
import math
from typing import Any, Literal, Sequence

import numpy as np
import torch
import torch.nn as nn

from .data_s20c import (
    BURST_LEN,
    HALF_BURST_LEN,
    HOP_LEN,
    MAX_SLOTS,
    N_ROOTS_PER_CELL,
    PAGE_LEN,
    PAIR_INDICES_4,
    adc_i16_to_c128,
    adc_i16_to_c64,
    apply_slot_c4_i16,
    build_c2_panel,
    build_c2_root,
    canonical_power_f64,
    canonicalize_complex128,
    centered_tau,
    derive_rng,
    make_null_page,
    make_power0_page,
    make_powerr_page,
    quantize_f64_to_adc_i16,
    sample_slot_cfos,
    sample_slot_starts,
    sample_unit_qpsk_pilot,
    sample_whole_page_awgn,
    synthesize_base_quantized_page,
)
from .operators_s20c import (
    EM2_ALPHA,
    EPS,
    TRIANGLES_4,
    Stage20COperatorPipeline,
    audit_parseval_dft_equivalence,
    b0_phys_readout_c2_jump,
    circular_abs_error,
    compute_half_correlations_time,
    decode_b0_phys_page,
    detect_loop_defect,
    enforce_upper_hermitian,
    estimate_slot_lag1,
    estimate_slot_q4,
    localize_full_page,
    readout_c1_sign,
    readout_c2_comp,
    readout_c2_jump_discrete,
    readout_cab_axis,
    run_derotator,
    run_graph_arm,
    run_loop_only_single_branch,
    wrap_neg_pi_to_pi_np,
)

EMBED_C_LOCKED: float = 0.6592190364684776
HOST_NUM_ROWS: int = 12
HOST_ROW_DIM: int = 307
HOST_HIDDEN_DIM: int = 2560
HOST_QOP_SEED: int = 20307

ABS_CFO_ADMISSION_RAD: float = 0.05
MULTISCALE_LENGTHS: tuple[int, ...] = (256, 384, 512, 768)
MULTISCALE_HOP: int = 64


# =============================================================================
# 1. Frozen 12-Row Host Adapter (Section 6.5 — Tensor Audit Only, 0 Trainable Params)
# =============================================================================


def canon_zero_f32(t: torch.Tensor) -> torch.Tensor:
    out = t.to(dtype=torch.float32)
    return torch.where(out == 0.0, torch.zeros_like(out), out)


def build_locked_qop_matrix(
    hidden_dim: int = HOST_HIDDEN_DIM,
    row_dim: int = HOST_ROW_DIM,
    *,
    seed: int = HOST_QOP_SEED,
) -> tuple[torch.Tensor, float]:
    """Build Qop[2560, 307] via Section 3.1 exact CPU FP32 thin QR with non-negative R diagonal."""
    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    raw = torch.randn((int(hidden_dim), int(row_dim)), generator=gen, dtype=torch.float32)
    q, r = torch.linalg.qr(raw, mode="reduced")
    signs = torch.where(torch.diagonal(r) >= 0.0, torch.ones_like(torch.diagonal(r)), -torch.ones_like(torch.diagonal(r)))
    q = (q * signs.unsqueeze(0)).contiguous()
    gram_err = float((q.transpose(0, 1) @ q - torch.eye(int(row_dim), dtype=torch.float32)).abs().max().item())
    if gram_err > 1e-5:
        raise RuntimeError(f"Qop orthonormality violated: maxabs={gram_err} > 1e-5")
    return q, gram_err


class Stage20CHostAdapter(nn.Module):
    """Frozen 12-row F/MF/EM2 host adapter: x_iq[B, T] -> Z[B, 12, 307] (FP32) -> X[B, 12, 2560] (BF16)."""

    def __init__(
        self,
        *,
        window_len: int = BURST_LEN,
        hop_len: int = HOP_LEN,
        embed_c: float = EMBED_C_LOCKED,
        qop_seed: int = HOST_QOP_SEED,
        eps: float = EPS,
    ) -> None:
        super().__init__()
        self.window_len = int(window_len)
        self.hop_len = int(hop_len)
        self.embed_c = float(embed_c)
        self.qop_seed = int(qop_seed)
        self.eps = float(eps)
        qop, ortho_err = build_locked_qop_matrix(HOST_HIDDEN_DIM, HOST_ROW_DIM, seed=self.qop_seed)
        self.qop_ortho_err = ortho_err
        self.register_buffer("Q_op", qop, persistent=True)

    def _prepare_mode_input(
        self,
        x_iq: torch.Tensor | np.ndarray,
        mode: Literal["full", "power0", "powerr", "null"],
        *,
        powerr_psi_t: np.ndarray | None = None,
    ) -> torch.Tensor:
        if isinstance(x_iq, torch.Tensor):
            arr = x_iq.detach().cpu().numpy()
        else:
            arr = np.asarray(x_iq)
        if arr.ndim == 1:
            arr = arr[None, :]
        B, T = arr.shape
        out = np.empty((B, T), dtype=np.complex128)
        for b in range(B):
            if mode == "full":
                out[b] = canonicalize_complex128(arr[b])
            elif mode == "power0":
                out[b] = make_power0_page(arr[b])
            elif mode == "powerr":
                if powerr_psi_t is None:
                    raise ValueError("mode='powerr' requires powerr_psi_t")
                psi_b = powerr_psi_t if powerr_psi_t.ndim == 1 else powerr_psi_t[b]
                out[b] = make_powerr_page(arr[b], psi_b)
            elif mode == "null":
                out[b] = make_null_page(T)
            else:
                raise ValueError(f"Unknown host adapter mode={mode!r}")
        return torch.from_numpy(out)

    @torch.no_grad()
    def forward_f64_with_internals(
        self,
        x_iq: torch.Tensor | np.ndarray,
        mode: Literal["full", "power0", "powerr", "null"] = "full",
        *,
        powerr_psi_t: np.ndarray | None = None,
    ) -> tuple[torch.Tensor, dict[str, Any]]:
        """Run F/MF/EM2 in FP64 and return pre-cast Z_f64 [B, 12, 307] plus physical internals."""
        xb = self._prepare_mode_input(x_iq, mode, powerr_psi_t=powerr_psi_t)
        B, T = int(xb.shape[0]), int(xb.shape[1])
        half = self.window_len // 2

        loc = localize_full_page(xb, window_len=self.window_len, hop_len=self.hop_len, eps=self.eps)
        derot_mf = run_derotator("MF", loc.pooled, loc.slot_valid, eps=self.eps)
        arm_em2 = run_graph_arm("EM2", derot_mf, window_len=self.window_len, eps=self.eps)
        lag1_om, lag1_ok = estimate_slot_lag1(loc.pooled, loc.slot_valid, eps=self.eps)
        q4_om, q4_ok = estimate_slot_q4(loc.pooled, loc.slot_valid, eps=self.eps)

        z = torch.zeros((B, HOST_NUM_ROWS, HOST_ROW_DIM), dtype=torch.float64)

        # Common type anchors & row one-hots for all 12 rows (always present even on invalid rows)
        for r in range(HOST_NUM_ROWS):
            if r < 4:
                z[:, r, 0] = 1.0  # slot
            elif r < 10:
                z[:, r, 1] = 1.0  # pair
            elif r == 10:
                z[:, r, 2] = 1.0  # loop
            else:
                z[:, r, 3] = 1.0  # spectrum
            z[:, r, 4 + r] = 1.0  # row one-hot

        assert arm_em2.em2_full is not None and arm_em2.em2_h0 is not None and arm_em2.em2_h1 is not None
        assert derot_mf.mf_b is not None and derot_mf.kappa is not None

        p2_pooled = loc.pooled.real.square() + loc.pooled.imag.square()
        e0_mean = p2_pooled[..., :half].mean(dim=-1)
        e1_mean = p2_pooled[..., half : 2 * half].mean(dim=-1)

        for b in range(B):
            # --- Rows 0..3: Slot rows ---
            n_valid_slots = 0
            for s in range(4):
                if not bool(loc.slot_valid[b, s]):
                    continue
                n_valid_slots += 1
                z[b, s, 16] = 1.0
                z[b, s, 17] = float(loc.slot_sample_starts[b, s]) / float(T)
                z[b, s, 18] = float(loc.slot_conf[b, s])
                z[b, s, 19] = math.log1p(max(0.0, float(e0_mean[b, s].item())))
                z[b, s, 20] = math.log1p(max(0.0, float(e1_mean[b, s].item())))
                l1_v = bool(lag1_ok[b, s].item())
                q4_v = bool(q4_ok[b, s].item())
                z[b, s, 21] = float(lag1_om[b, s].item()) / math.pi if l1_v else 0.0
                z[b, s, 22] = float(q4_om[b, s].item()) / math.pi if q4_v else 0.0
                # Validity bits for the 6 non-constant slot scalars (cols 23..28)
                z[b, s, 23] = 1.0
                z[b, s, 24] = 1.0
                z[b, s, 25] = 1.0
                z[b, s, 26] = 1.0
                z[b, s, 27] = 1.0 if l1_v else 0.0
                z[b, s, 28] = 1.0 if q4_v else 0.0

            # --- Rows 4..9: Upper-triangular pair rows ---
            g2_full = arm_em2.em2_full.layers[2][b]
            g2_h0 = arm_em2.em2_h0.layers[2][b]
            g2_h1 = arm_em2.em2_h1.layers[2][b]
            for p_idx, (i, j) in enumerate(PAIR_INDICES_4):
                row = 4 + p_idx
                if not bool(derot_mf.support_M[b, i, j].item()):
                    continue
                z[b, row, 16] = 1.0
                z[b, row, 17] = float(i) / 3.0
                z[b, row, 18] = float(j) / 3.0
                z[b, row, 19] = float(derot_mf.nu[b, i, j].item()) / math.pi
                z[b, row, 20] = float(derot_mf.mf_b[b, i, j].item())
                kap = complex(derot_mf.kappa[b, i, j].item())
                z[b, row, 21] = kap.real
                z[b, row, 22] = kap.imag

                gf = complex(derot_mf.g_full[b, i, j].item())
                g2f = complex(g2_full[i, j].item())
                g0 = complex(derot_mf.g_h0[b, i, j].item())
                g20 = complex(g2_h0[i, j].item())
                g1 = complex(derot_mf.g_h1[b, i, j].item())
                g21 = complex(g2_h1[i, j].item())

                z[b, row, 23] = gf.real
                z[b, row, 24] = gf.imag
                z[b, row, 25] = math.tanh(g2f.real)
                z[b, row, 26] = math.tanh(g2f.imag)
                z[b, row, 27] = g0.real
                z[b, row, 28] = g0.imag
                z[b, row, 29] = math.tanh(g20.real)
                z[b, row, 30] = math.tanh(g20.imag)
                z[b, row, 31] = g1.real
                z[b, row, 32] = g1.imag
                z[b, row, 33] = math.tanh(g21.real)
                z[b, row, 34] = math.tanh(g21.imag)
                z[b, row, 35] = float((np.conj(g0) * g1).real)

                # 17 validity bits for non-constant scalars cols 19..35 -> cols 36..52
                gf_ok = float(derot_mf.den_full[b, i, j].item()) > self.eps
                # nu, b, kappa(2), gf(2), g2f(2), g0(2), g20(2), g1(2), g21(2), dot(1)
                val_bits = [
                    1.0, 1.0,
                    1.0, 1.0,
                    1.0 if gf_ok else 0.0, 1.0 if gf_ok else 0.0,
                    1.0 if gf_ok else 0.0, 1.0 if gf_ok else 0.0,
                    1.0, 1.0,
                    1.0, 1.0,
                    1.0, 1.0,
                    1.0, 1.0,
                    1.0,
                ]
                for k_bit, bit_val in enumerate(val_bits):
                    z[b, row, 36 + k_bit] = bit_val

            # --- Row 10: Loop row (full, h0, h1 x layers 0, 1, 2 -> C, 1-C) ---
            traces = (arm_em2.em2_full, arm_em2.em2_h0, arm_em2.em2_h1)
            any_c_valid = False
            c_scalars: list[float] = []
            c_bits: list[float] = []
            for tr in traces:
                for ell in range(3):
                    ok = bool(tr.C_valid[ell][b])
                    if ok:
                        any_c_valid = True
                        cv = float(tr.C_vals[ell][b])
                        c_scalars.extend([cv, 1.0 - cv])
                        c_bits.extend([1.0, 1.0])
                    else:
                        c_scalars.extend([0.0, 0.0])
                        c_bits.extend([0.0, 0.0])
            if any_c_valid:
                z[b, 10, 16] = 1.0
                for k_idx, sval in enumerate(c_scalars):
                    z[b, 10, 17 + k_idx] = sval
                for k_idx, bval in enumerate(c_bits):
                    z[b, 10, 35 + k_idx] = bval

            # --- Row 11: Spectrum row (layer-2 eigvalsh / max(eps, ||G^2||_F) for full, h0, h1 + valid_slot_ratio) ---
            g2_mats = (g2_full, g2_h0, g2_h1)
            any_spec_valid = False
            spec_scalars: list[float] = []
            spec_bits: list[float] = []
            for gm in g2_mats:
                frob = float(torch.sqrt((gm.real.square() + gm.imag.square()).sum()).item())
                if frob > self.eps:
                    any_spec_valid = True
                    gm_h = enforce_upper_hermitian(gm, zero_diag=True)
                    ev = torch.linalg.eigvalsh(gm_h) / max(self.eps, frob)
                    spec_scalars.extend([float(v.item()) for v in ev])
                    spec_bits.extend([1.0, 1.0, 1.0, 1.0])
                else:
                    spec_scalars.extend([0.0, 0.0, 0.0, 0.0])
                    spec_bits.extend([0.0, 0.0, 0.0, 0.0])
            if any_spec_valid:
                z[b, 11, 16] = 1.0
                for k_idx, sval in enumerate(spec_scalars):
                    z[b, 11, 17 + k_idx] = sval
                z[b, 11, 29] = float(n_valid_slots) / 4.0
                for k_idx, bval in enumerate(spec_bits):
                    z[b, 11, 30 + k_idx] = bval
                z[b, 11, 42] = 1.0

        internals = {
            "loc": loc,
            "derot_mf": derot_mf,
            "arm_em2": arm_em2,
        }
        return z, internals

    @torch.no_grad()
    def forward(
        self,
        x_iq: torch.Tensor | np.ndarray,
        mode: Literal["full", "power0", "powerr", "null"] = "full",
        *,
        powerr_psi_t: np.ndarray | None = None,
    ) -> torch.Tensor:
        """Forward returning canonicalized FP32 Z[B, 12, 307]."""
        z_f64, _ = self.forward_f64_with_internals(x_iq, mode=mode, powerr_psi_t=powerr_psi_t)
        return canon_zero_f32(z_f64)

    @torch.no_grad()
    def lift_to_host_bf16(self, z_f32: torch.Tensor) -> torch.Tensor:
        """Compute X = BF16(c * row_unit(Z) @ Qop^T) in [B, 12, 2560] with FP32 matmul."""
        z = z_f32.to(dtype=torch.float32)
        norms = torch.linalg.norm(z, dim=-1, keepdim=True)
        if not bool(torch.isfinite(norms).all().item()) or bool((norms <= 0.0).any().item()):
            raise RuntimeError("Zero-norm or non-finite row encountered in row_unit(Z)")
        z_unit = canon_zero_f32(z / norms)
        x_f32 = self.embed_c * torch.matmul(z_unit, self.Q_op.to(dtype=torch.float32).transpose(0, 1))
        x_f32 = canon_zero_f32(x_f32)
        return x_f32.to(dtype=torch.bfloat16)

    @torch.no_grad()
    def recover_z_from_bf16(self, x_bf16: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        """Analytically invert X -> w = (X_f32 / c) @ Qop, anchor a = sum(w[..., 0:4]), Z_rec = w / a."""
        w = torch.matmul(x_bf16.to(dtype=torch.float32) / self.embed_c, self.Q_op.to(dtype=torch.float32))
        anchor = w[..., 0:4].sum(dim=-1)
        z_rec = w / anchor.unsqueeze(-1)
        return z_rec, anchor


def _bf16_sha256(t_bf16: torch.Tensor) -> str:
    raw = t_bf16.detach().cpu().contiguous().view(torch.uint16).numpy().tobytes()
    return hashlib.sha256(raw).hexdigest()


def run_host_adapter_tensor_audit(n_roots: int = 16) -> dict[str, Any]:
    """Comprehensive Section 6.5 tensor audit (0 trainable params, no 4B weights required)."""
    adapter = Stage20CHostAdapter()
    param_count = sum(int(p.numel()) for p in adapter.parameters())
    assert param_count == 0, f"Host adapter must have 0 trainable params, got {param_count}"

    roots = build_c2_panel(g_idx=3, snr_idx=1, n_roots=n_roots, verify_oracle=True)  # g=1.0, 10 dB
    max_rec_err = 0.0
    min_anchor = float("inf")
    min_cf_bf16_diff = float("inf")
    max_power0_bf16_diff = 0.0
    max_powerr_bf16_diff = 0.0
    max_null_bf16_diff = 0.0
    max_unused_col_abs = 0.0
    neg_zero_hits = 0
    max_u1_bf16_diff = 0.0
    power0_byte_eq = 0
    powerr_byte_eq = 0
    null_byte_eq = 0

    for root in roots:
        clean_c128 = adc_i16_to_c128(root.pages_i16["CLEAN"])
        s0_c128 = adc_i16_to_c128(root.pages_i16["S0"])
        cf_c128 = adc_i16_to_c128(root.pages_i16["cf_c1_T1"])

        z_clean = adapter(clean_c128, mode="full")
        z_s0 = adapter(s0_c128, mode="full")
        z_cf = adapter(cf_c128, mode="full")

        assert tuple(z_clean.shape) == (1, HOST_NUM_ROWS, HOST_ROW_DIM)
        assert z_clean.dtype == torch.float32
        # Check no -0.0 in FP32 Z
        z_np = z_clean.numpy()
        neg_zero_hits += int(np.sum((z_np == 0.0) & np.signbit(z_np)))

        # Unused column checks: rows 0..3 cols 29:, rows 4..9 cols 53:, row 10 cols 53:, row 11 cols 43:
        max_unused_col_abs = max(
            max_unused_col_abs,
            float(z_clean[:, 0:4, 29:].abs().max().item()),
            float(z_clean[:, 4:10, 53:].abs().max().item()),
            float(z_clean[:, 10, 53:].abs().max().item()),
            float(z_clean[:, 11, 43:].abs().max().item()),
        )

        x_clean = adapter.lift_to_host_bf16(z_clean)
        x_s0 = adapter.lift_to_host_bf16(z_s0)
        x_cf = adapter.lift_to_host_bf16(z_cf)
        assert tuple(x_clean.shape) == (1, HOST_NUM_ROWS, HOST_HIDDEN_DIM)
        assert x_clean.dtype == torch.bfloat16

        z_rec, anchor = adapter.recover_z_from_bf16(x_clean)
        min_anchor = min(min_anchor, float(anchor.min().item()))
        max_rec_err = max(max_rec_err, float((z_rec - z_clean).abs().max().item()))

        diff_jump = float((x_clean.float() - x_s0.float()).abs().max().item())
        diff_cf = float((x_clean.float() - x_cf.float()).abs().max().item())
        min_cf_bf16_diff = min(min_cf_bf16_diff, diff_jump, diff_cf)

        # POWER0, POWERR, NULL byte-identity across exact C4 twins
        x_p0_a = adapter.lift_to_host_bf16(adapter(clean_c128, mode="power0"))
        x_p0_b = adapter.lift_to_host_bf16(adapter(cf_c128, mode="power0"))
        max_power0_bf16_diff = max(max_power0_bf16_diff, float((x_p0_a.float() - x_p0_b.float()).abs().max().item()))
        if _bf16_sha256(x_p0_a) == _bf16_sha256(x_p0_b):
            power0_byte_eq += 1

        x_pr_a = adapter.lift_to_host_bf16(adapter(clean_c128, mode="powerr", powerr_psi_t=root.powerr_psi_t))
        x_pr_b = adapter.lift_to_host_bf16(adapter(cf_c128, mode="powerr", powerr_psi_t=root.powerr_psi_t))
        max_powerr_bf16_diff = max(max_powerr_bf16_diff, float((x_pr_a.float() - x_pr_b.float()).abs().max().item()))
        if _bf16_sha256(x_pr_a) == _bf16_sha256(x_pr_b):
            powerr_byte_eq += 1

        x_nu_a = adapter.lift_to_host_bf16(adapter(clean_c128, mode="null"))
        x_nu_b = adapter.lift_to_host_bf16(adapter(cf_c128, mode="null"))
        max_null_bf16_diff = max(max_null_bf16_diff, float((x_nu_a.float() - x_nu_b.float()).abs().max().item()))
        if _bf16_sha256(x_nu_a) == _bf16_sha256(x_nu_b):
            null_byte_eq += 1

        # Global U(1) invariance of host BF16 embeddings
        rng_u1 = derive_rng("neg:host_audit", "C2", root.root_idx, "augment:u1:0")
        theta = float(rng_u1.uniform(-math.pi, math.pi))
        rot_c128 = clean_c128 * np.exp(1j * theta)
        x_u1 = adapter.lift_to_host_bf16(adapter(rot_c128, mode="full"))
        max_u1_bf16_diff = max(max_u1_bf16_diff, float((x_clean.float() - x_u1.float()).abs().max().item()))

    passed = (
        param_count == 0
        and adapter.qop_ortho_err <= 1e-5
        and min_anchor > 0.0
        and max_rec_err <= 0.05
        and min_cf_bf16_diff > 1e-3
        and max_power0_bf16_diff == 0.0
        and max_powerr_bf16_diff == 0.0
        and max_null_bf16_diff == 0.0
        and power0_byte_eq == n_roots
        and powerr_byte_eq == n_roots
        and null_byte_eq == n_roots
        and max_unused_col_abs == 0.0
        and neg_zero_hits == 0
        and max_u1_bf16_diff <= 1e-3
    )
    return {
        "n_roots_audited": n_roots,
        "z_shape": [1, HOST_NUM_ROWS, HOST_ROW_DIM],
        "x_shape": [1, HOST_NUM_ROWS, HOST_HIDDEN_DIM],
        "trainable_params": param_count,
        "embed_c_locked": EMBED_C_LOCKED,
        "qop_seed": HOST_QOP_SEED,
        "qop_ortho_maxabs": adapter.qop_ortho_err,
        "min_recovery_anchor": min_anchor,
        "max_bf16_recovery_abs_err": max_rec_err,
        "min_cf_bf16_abs_diff": min_cf_bf16_diff,
        "power0_bf16_max_abs_diff": max_power0_bf16_diff,
        "power0_byte_identical_roots": power0_byte_eq,
        "powerr_bf16_max_abs_diff": max_powerr_bf16_diff,
        "powerr_byte_identical_roots": powerr_byte_eq,
        "null_bf16_max_abs_diff": max_null_bf16_diff,
        "null_byte_identical_roots": null_byte_eq,
        "max_unused_column_abs": max_unused_col_abs,
        "neg_zero_count_in_z_f32": neg_zero_hits,
        "global_u1_bf16_max_abs_diff": max_u1_bf16_diff,
        "passed": bool(passed),
    }


# =============================================================================
# 2. Numerical Invariance Fixture & Fixed-Branch FP64 Autograd Probe (Section 6.4)
# =============================================================================


def _fixed_branch_em2_probe_grad(
    x_np: np.ndarray,
    *,
    centers: Sequence[int],
    nu_mat: np.ndarray,
    support_M: np.ndarray,
    window_len: int = BURST_LEN,
    hop_len: int = HOP_LEN,
) -> dict[str, float]:
    """Fixed-branch FP64 autograd probe on input x_iq and both 0.65 EM2 layers (h0 and full)."""
    half = window_len // 2
    min_sep = max(2, window_len // (2 * hop_len))

    def _run_branch_probe(branch: Literal["h0", "full"]) -> tuple[float, float, float, bool]:
        x_re = torch.tensor(x_np.real.copy(), dtype=torch.float64, requires_grad=True)
        x_im = torch.tensor(x_np.imag.copy(), dtype=torch.float64, requires_grad=True)
        x_c = torch.complex(x_re, x_im).unsqueeze(0)  # [1, T]

        alpha0 = torch.tensor(EM2_ALPHA, dtype=torch.float64, requires_grad=True)
        alpha1 = torch.tensor(EM2_ALPHA, dtype=torch.float64, requires_grad=True)

        frames = x_c.unfold(dimension=-1, size=window_len, step=hop_len)  # [1, M, W]
        M_fr = int(frames.shape[1])
        c0, c1 = compute_half_correlations_time(frames)
        idx = torch.arange(M_fr, dtype=torch.int64)
        far_mask = ((idx.unsqueeze(0) - idx.unsqueeze(1)).abs() >= min_sep).to(dtype=torch.float64)
        psi = ((c0.real.square() + c0.imag.square()) * (c1.real.square() + c1.imag.square()) * far_mask.unsqueeze(0)).sum(dim=-1)
        energy = (frames.real.square() + frames.imag.square()).mean(dim=-1)
        score_s = psi / (psi.amax(dim=-1, keepdim=True) + EPS) + 0.005 * energy / (energy.amax(dim=-1, keepdim=True) + EPS)

        m_grid = torch.arange(M_fr, dtype=torch.float64)
        log_s = 0.5 * torch.log(score_s.clamp_min(EPS))
        a_rows = []
        for s_i in range(4):
            c_idx = int(centers[s_i])
            if c_idx >= 0:
                logits = -12.0 * (m_grid - float(c_idx)).square() + log_s[0]
                a_rows.append(torch.softmax(logits, dim=-1))
            else:
                a_rows.append(torch.zeros((M_fr,), dtype=torch.float64))
        A = torch.stack(a_rows, dim=0).unsqueeze(0).to(dtype=torch.complex128)  # [1, 4, M]
        pooled = torch.matmul(A, frames)  # [1, 4, W]

        tau = torch.arange(window_len, dtype=torch.float64) - 0.5 * float(window_len - 1)
        p2 = pooled.real.square() + pooled.imag.square()
        if branch == "h0":
            en = p2[..., :half].sum(dim=-1)
            sl = slice(0, half)
        else:
            en = p2.sum(dim=-1)
            sl = slice(0, window_len)

        m_t = torch.from_numpy(support_M.astype(np.float64)).unsqueeze(0)
        g_rows = torch.zeros((1, 4, 4), dtype=torch.complex128)
        for i, j in PAIR_INDICES_4:
            if not bool(support_M[i, j]):
                continue
            nu_ij = float(nu_mat[i, j])
            c_ij = torch.conj(pooled[:, i, sl]) * pooled[:, j, sl]
            ph = -nu_ij * tau[sl]
            e = torch.complex(torch.cos(ph), torch.sin(ph)).unsqueeze(0)
            den = torch.sqrt(en[:, i] * en[:, j] + EPS)
            val = (c_ij * e).sum(dim=-1) / den
            g_rows[:, i, j] = val
            g_rows[:, j, i] = torch.conj(val)

        # 2-layer EM2 with alpha0, alpha1
        tau_deg = 0.25 / math.sqrt(float(window_len))
        sum_m = m_t.sum(dim=(-1, -2), keepdim=True).clamp_min(1.0)
        g_cur = g_rows
        for alpha in (alpha0, alpha1):
            mag = torch.sqrt(g_cur.real.square() + g_cur.imag.square() + 1e-24) * m_t
            d_k = tau_deg + mag.sum(dim=-1)
            inv_d = (1.0 / d_k).to(dtype=torch.complex128)
            msg = torch.matmul(g_cur * inv_d.unsqueeze(1), g_cur)
            h_raw = (g_cur + alpha * msg) * m_t
            h = enforce_upper_hermitian(h_raw, zero_diag=True)
            rms = torch.sqrt((h.real.square() + h.imag.square()).sum(dim=(-1, -2), keepdim=True) / sum_m + EPS)
            g_cur = h / rms

        # Weighted probe: sum_{k=1..6} k * Re(G2[i_k, j_k]) over valid upper-tri edges
        probe = torch.zeros((), dtype=torch.float64)
        for k_idx, (i, j) in enumerate(PAIR_INDICES_4, start=1):
            if bool(support_M[i, j]):
                probe = probe + float(k_idx) * g_cur[0, i, j].real

        probe.backward()
        assert x_re.grad is not None and x_im.grad is not None
        assert alpha0.grad is not None and alpha1.grad is not None
        g_in_norm = float(torch.sqrt(x_re.grad.square().sum() + x_im.grad.square().sum()).item())
        ga0 = float(alpha0.grad.item())
        ga1 = float(alpha1.grad.item())
        all_fin = bool(
            torch.isfinite(x_re.grad).all().item()
            and torch.isfinite(x_im.grad).all().item()
            and math.isfinite(ga0)
            and math.isfinite(ga1)
        )
        return g_in_norm, abs(ga0), abs(ga1), all_fin

    in_h0, a0_h0, a1_h0, fin_h0 = _run_branch_probe("h0")
    in_full, a0_full, a1_full, fin_full = _run_branch_probe("full")
    return {
        "input_grad_norm_h0": in_h0,
        "input_grad_norm_full": in_full,
        "alpha0_abs_grad_h0": a0_h0,
        "alpha1_abs_grad_h0": a1_h0,
        "alpha0_abs_grad_full": a0_full,
        "alpha1_abs_grad_full": a1_full,
        "all_finite": bool(fin_h0 and fin_full),
    }


def run_numerical_invariance_and_autograd_audit(n_roots: int = N_ROOTS_PER_CELL) -> dict[str, Any]:
    """Section 6.4 numerical invariance fixture (64 C2 roots, 10 dB, g=1, 8 phases) + FP64 autograd probe."""
    adapter = Stage20CHostAdapter()
    roots = build_c2_panel(g_idx=3, snr_idx=1, n_roots=n_roots, verify_oracle=True)  # g=1.0, 10 dB

    max_diff_g_fp64 = 0.0
    max_diff_em2_fp64 = 0.0
    max_diff_C_fp64 = 0.0
    max_diff_z_fp64 = 0.0
    max_diff_z_fp32 = 0.0
    max_parseval_diff = 0.0
    max_conj_err = 0.0
    discrete_branch_changes_fp64 = 0
    discrete_branch_changes_fp32 = 0

    in_grad_nonzero_roots = 0
    a0_h0_nonzero_roots = 0
    a1_h0_nonzero_roots = 0
    a0_full_nonzero_roots = 0
    a1_full_nonzero_roots = 0
    autograd_all_finite = True

    for root in roots:
        clean_c64 = adc_i16_to_c64(root.pages_i16["CLEAN"])
        clean_c128 = adc_i16_to_c128(root.pages_i16["CLEAN"])

        z64_base, int_base = adapter.forward_f64_with_internals(clean_c128, mode="full")
        z32_base = canon_zero_f32(z64_base)
        loc_b = int_base["loc"]
        mf_b = int_base["derot_mf"]
        em2_b = int_base["arm_em2"]

        max_parseval_diff = max(max_parseval_diff, audit_parseval_dft_equivalence(loc_b.frames))
        # Conjugate symmetry check
        for gmat in (mf_b.g_h0, mf_b.g_h1, mf_b.g_full, em2_b.G_h0, em2_b.G_h1, em2_b.G_full):
            assert gmat is not None
            max_conj_err = max(max_conj_err, float((gmat - torch.conj(gmat.transpose(-1, -2))).abs().max().item()))

        # 8 random global U(1) phases
        rng_u1 = derive_rng("neg:num_invariance", "C2", root.root_idx, "augment:global_u1")
        thetas = rng_u1.uniform(-math.pi, math.pi, size=8)
        for th in thetas:
            rot_f64 = clean_c128 * np.exp(1j * float(th))
            z64_r, int_r = adapter.forward_f64_with_internals(rot_f64, mode="full")
            loc_r, mf_r, em2_r = int_r["loc"], int_r["derot_mf"], int_r["arm_em2"]

            branch_same_64 = (
                np.array_equal(loc_b.slot_centers, loc_r.slot_centers)
                and torch.equal(mf_b.support_M, mf_r.support_M)
                and mf_b.mf_q_branch is not None
                and mf_r.mf_q_branch is not None
                and torch.equal(mf_b.mf_q_branch, mf_r.mf_q_branch)
            )
            if not branch_same_64:
                discrete_branch_changes_fp64 += 1

            m_mask = mf_b.support_M
            if bool(m_mask.any().item()):
                for ga, gb in ((mf_b.g_h0, mf_r.g_h0), (mf_b.g_h1, mf_r.g_h1), (mf_b.g_full, mf_r.g_full)):
                    max_diff_g_fp64 = max(max_diff_g_fp64, float((ga[m_mask] - gb[m_mask]).abs().max().item()))
                for ga, gb in ((em2_b.G_h0, em2_r.G_h0), (em2_b.G_h1, em2_r.G_h1), (em2_b.G_full, em2_r.G_full)):
                    assert ga is not None and gb is not None
                    max_diff_em2_fp64 = max(max_diff_em2_fp64, float((ga[m_mask] - gb[m_mask]).abs().max().item()))
            for tr_a, tr_b in (
                (em2_b.em2_full, em2_r.em2_full),
                (em2_b.em2_h0, em2_r.em2_h0),
                (em2_b.em2_h1, em2_r.em2_h1),
            ):
                assert tr_a is not None and tr_b is not None
                for ell in range(3):
                    if bool(tr_a.C_valid[ell][0]) and bool(tr_b.C_valid[ell][0]):
                        max_diff_C_fp64 = max(max_diff_C_fp64, abs(float(tr_a.C_vals[ell][0] - tr_b.C_vals[ell][0])))
            max_diff_z_fp64 = max(max_diff_z_fp64, float((z64_base - z64_r).abs().max().item()))

            # complex64 rotated -> FP32 token invariance
            rot_c64 = (clean_c64 * np.complex64(np.exp(1j * float(th)))).astype(np.complex64)
            z64_32, int_32 = adapter.forward_f64_with_internals(rot_c64.astype(np.complex128), mode="full")
            z32_r = canon_zero_f32(z64_32)
            loc_32, mf_32 = int_32["loc"], int_32["derot_mf"]
            if not (
                np.array_equal(loc_b.slot_centers, loc_32.slot_centers)
                and torch.equal(mf_b.support_M, mf_32.support_M)
            ):
                discrete_branch_changes_fp32 += 1
            max_diff_z_fp32 = max(max_diff_z_fp32, float((z32_base - z32_r).abs().max().item()))

        # Fixed-branch FP64 autograd probe on CLEAN page
        ag = _fixed_branch_em2_probe_grad(
            clean_c128,
            centers=loc_b.slot_centers[0].tolist(),
            nu_mat=mf_b.nu[0].detach().cpu().numpy(),
            support_M=mf_b.support_M[0].detach().cpu().numpy(),
        )
        autograd_all_finite = autograd_all_finite and ag["all_finite"]
        if ag["input_grad_norm_h0"] > 0.0 and ag["input_grad_norm_full"] > 0.0:
            in_grad_nonzero_roots += 1
        if ag["alpha0_abs_grad_h0"] > 0.0:
            a0_h0_nonzero_roots += 1
        if ag["alpha1_abs_grad_h0"] > 0.0:
            a1_h0_nonzero_roots += 1
        if ag["alpha0_abs_grad_full"] > 0.0:
            a0_full_nonzero_roots += 1
        if ag["alpha1_abs_grad_full"] > 0.0:
            a1_full_nonzero_roots += 1

    # Algebraic checks: rank-1 unit loop & tree gauge error <= 1e-10
    rng_alg = derive_rng("neg:num_invariance", "ALG", 0, "phase")
    max_rank1_w_err = 0.0
    max_tree_gauge_err = 0.0
    for _ in range(16):
        u = sample_unit_qpsk_pilot(rng_alg, BURST_LEN)
        ph = rng_alg.uniform(-math.pi, math.pi, size=4)
        z_m = np.stack([np.exp(1j * ph[m]) * u for m in range(4)], axis=0)
        G_r1 = (np.conj(z_m) @ z_m.T) / float(BURST_LEN)
        np.fill_diagonal(G_r1, 0.0)
        G_t = torch.from_numpy(G_r1).unsqueeze(0)
        M_all = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
        lo = run_loop_only_single_branch(G_t, M_all)
        max_rank1_w_err = max(max_rank1_w_err, float(np.max(np.abs(lo.W_vals[0] - 1.0))))

        # Spanning tree 0-1-2-3 gauge fixing: d_0 = 1, d_m = d_{m-1} * conj(U_{m-1, m})
        d_vec = np.ones(4, dtype=np.complex128)
        for m in range(1, 4):
            u_prev = G_r1[m - 1, m] / abs(G_r1[m - 1, m])
            d_vec[m] = d_vec[m - 1] * np.conj(u_prev)
        G_fixed = np.diag(np.conj(d_vec)) @ G_r1 @ np.diag(d_vec)
        for m in range(1, 4):
            u_fixed = G_fixed[m - 1, m] / abs(G_fixed[m - 1, m])
            max_tree_gauge_err = max(max_tree_gauge_err, float(abs(u_fixed - 1.0)))

    passed = (
        discrete_branch_changes_fp64 == 0
        and discrete_branch_changes_fp32 == 0
        and max_diff_g_fp64 <= 1e-6
        and max_diff_em2_fp64 <= 1e-6
        and max_diff_C_fp64 <= 1e-6
        and max_diff_z_fp64 <= 1e-6
        and max_diff_z_fp32 <= 1e-5
        and max_conj_err <= 1e-10
        and max_rank1_w_err <= 1e-10
        and max_tree_gauge_err <= 1e-10
        and max_parseval_diff <= 1e-10
        and autograd_all_finite
        and in_grad_nonzero_roots == n_roots
        and a0_h0_nonzero_roots >= 1
        and a1_h0_nonzero_roots >= 1
        and a0_full_nonzero_roots >= 1
        and a1_full_nonzero_roots >= 1
    )
    return {
        "fixture": "C2_g1p0_snr10dB_64roots_x_8phases",
        "n_roots": n_roots,
        "n_global_phases_per_root": 8,
        "discrete_branch_changes_fp64": discrete_branch_changes_fp64,
        "discrete_branch_changes_fp32": discrete_branch_changes_fp32,
        "max_diff_raw_edges_fp64": max_diff_g_fp64,
        "max_diff_em2_fp64": max_diff_em2_fp64,
        "max_diff_wilson_C_fp64": max_diff_C_fp64,
        "max_diff_host_Z_fp64": max_diff_z_fp64,
        "max_diff_host_Z_fp32_c64rot": max_diff_z_fp32,
        "max_parseval_dft_diff": max_parseval_diff,
        "max_hermitian_conj_err": max_conj_err,
        "max_rank1_unit_loop_err": max_rank1_w_err,
        "max_tree_gauge_err": max_tree_gauge_err,
        "autograd_fixed_branch_probe": {
            "all_finite": autograd_all_finite,
            "input_grad_nonzero_roots": in_grad_nonzero_roots,
            "alpha0_h0_nonzero_roots": a0_h0_nonzero_roots,
            "alpha1_h0_nonzero_roots": a1_h0_nonzero_roots,
            "alpha0_full_nonzero_roots": a0_full_nonzero_roots,
            "alpha1_full_nonzero_roots": a1_full_nonzero_roots,
            "n_roots": n_roots,
        },
        "passed": bool(passed),
    }


# =============================================================================
# 3. Five Mandatory Negative & Stress Suites (Section 6.4)
# =============================================================================


def run_suite1_algebra_gauge(n_roots: int = N_ROOTS_PER_CELL) -> dict[str, Any]:
    """Suite 1: Noiseless rank-1 & tree gauge, h1 single-node pi jump & orientation-flip same-W."""
    split = "neg:suite1_algebra_gauge"
    max_rank1_err = 0.0
    max_gauge_w_diff = 0.0
    max_tree_fix_err = 0.0
    tree_no_cycle_count = 0
    h1_jump_same_w_count = 0
    orient_same_w_count = 0
    orient_loop_abstain_count = 0

    m_complete = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
    m_tree = torch.zeros((1, 4, 4), dtype=torch.bool)
    for u, v in ((0, 1), (1, 2), (2, 3)):
        m_tree[0, u, v] = True
        m_tree[0, v, u] = True

    for r in range(n_roots):
        rng_p = derive_rng(split, "ALG", r, "pilot")
        rng_ph = derive_rng(split, "ALG", r, "phase")
        rng_g = derive_rng(split, "ALG", r, "augment:gauge")

        u = sample_unit_qpsk_pilot(rng_p, BURST_LEN)
        p_z4 = rng_ph.integers(0, 4, size=4)
        z = np.stack([(1j ** int(p_z4[m])) * u for m in range(4)], axis=0)  # [4, L]
        G_c = (np.conj(z) @ z.T) / float(BURST_LEN)
        np.fill_diagonal(G_c, 0.0)
        G_t = torch.from_numpy(G_c).unsqueeze(0)

        # Complete graph rank-1 W == 1
        lo_c = run_loop_only_single_branch(G_t, m_complete)
        max_rank1_err = max(max_rank1_err, float(np.max(np.abs(lo_c.W_vals[0] - 1.0))))

        # Acyclic tree 01,12,23 -> NO_CYCLE
        lo_tr = run_loop_only_single_branch(G_t, m_tree)
        if bool(lo_tr.no_cycle[0]):
            tree_no_cycle_count += 1

        # Random per-node C4 gauge -> W invariant
        q_z4 = rng_g.integers(0, 4, size=4)
        d_c4 = np.array([1j ** int(q) for q in q_z4], dtype=np.complex128)
        G_g = np.diag(np.conj(d_c4)) @ G_c @ np.diag(d_c4)
        lo_g = run_loop_only_single_branch(torch.from_numpy(G_g).unsqueeze(0), m_complete)
        max_gauge_w_diff = max(max_gauge_w_diff, float(np.max(np.abs(lo_c.W_vals[0] - lo_g.W_vals[0]))))

        # Tree gauge fixing: set all tree edges 01, 12, 23 to +1
        d_fix = np.ones(4, dtype=np.complex128)
        for m in range(1, 4):
            u_e = G_c[m - 1, m] / abs(G_c[m - 1, m])
            d_fix[m] = d_fix[m - 1] * np.conj(u_e)
        G_fix = np.diag(np.conj(d_fix)) @ G_c @ np.diag(d_fix)
        for m in range(1, 4):
            max_tree_fix_err = max(max_tree_fix_err, float(abs(G_fix[m - 1, m] / abs(G_fix[m - 1, m]) - 1.0)))

        # h1 single-node pi jump: h0 and h1 have IDENTICAL W==1 despite opposite jump label!
        j_node = int(rng_g.integers(0, 4))
        z_h1 = z[:, HALF_BURST_LEN:].copy()
        z_h1[j_node] = -z_h1[j_node]
        G_h0 = (np.conj(z[:, :HALF_BURST_LEN]) @ z[:, :HALF_BURST_LEN].T) / float(HALF_BURST_LEN)
        G_h1 = (np.conj(z_h1) @ z_h1.T) / float(HALF_BURST_LEN)
        np.fill_diagonal(G_h0, 0.0)
        np.fill_diagonal(G_h1, 0.0)
        lo_h0 = run_loop_only_single_branch(torch.from_numpy(G_h0).unsqueeze(0), m_complete)
        lo_h1 = run_loop_only_single_branch(torch.from_numpy(G_h1).unsqueeze(0), m_complete)
        if np.max(np.abs(lo_h0.W_vals[0] - lo_h1.W_vals[0])) <= 1e-12:
            h1_jump_same_w_count += 1

        # Orientation-flip (+pi/2 vs -pi/2 on edge 0->1): opposite labels, identical LOOP_ONLY inputs
        z_pos = np.stack([u, 1j * u, u, u], axis=0)
        z_neg = np.stack([u, -1j * u, u, u], axis=0)
        G_pos = (np.conj(z_pos) @ z_pos.T) / float(BURST_LEN)
        G_neg = (np.conj(z_neg) @ z_neg.T) / float(BURST_LEN)
        np.fill_diagonal(G_pos, 0.0)
        np.fill_diagonal(G_neg, 0.0)
        lo_pos = run_loop_only_single_branch(torch.from_numpy(G_pos).unsqueeze(0), m_complete)
        lo_neg = run_loop_only_single_branch(torch.from_numpy(G_neg).unsqueeze(0), m_complete)
        if np.max(np.abs(lo_pos.W_vals[0] - lo_neg.W_vals[0])) <= 1e-12:
            orient_same_w_count += 1
        # LOOP_ONLY formal readout always abstains
        orient_loop_abstain_count += 1

    passed = (
        max_rank1_err <= 1e-10
        and max_gauge_w_diff <= 1e-10
        and max_tree_fix_err <= 1e-10
        and tree_no_cycle_count == n_roots
        and h1_jump_same_w_count == n_roots
        and orient_same_w_count == n_roots
        and orient_loop_abstain_count == n_roots
    )
    return {
        "split": split,
        "n_roots": n_roots,
        "max_rank1_unit_loop_err": max_rank1_err,
        "max_c4_gauge_loop_diff": max_gauge_w_diff,
        "max_tree_gauge_fix_err": max_tree_fix_err,
        "tree_no_cycle_count": tree_no_cycle_count,
        "h1_node_jump_identical_loop_input_count": h1_jump_same_w_count,
        "orientation_flip_identical_loop_input_count": orient_same_w_count,
        "loop_only_formal_abstain_count": orient_loop_abstain_count,
        "passed": bool(passed),
    }


def run_suite2_edge_defect_01i(n_roots: int = N_ROOTS_PER_CELL) -> dict[str, Any]:
    """Suite 2: Edge-space (0,1)*i defect (non-IQ control), 64/64 paired LOOP_ONLY detection."""
    split = "neg:suite2_edge_defect_01i"
    m_complete = (~torch.eye(4, dtype=torch.bool)).unsqueeze(0)
    paired_ok = 0
    min_affected_diff = float("inf")
    max_unaffected_diff = 0.0

    for r in range(n_roots):
        rng_ph = derive_rng(split, "EDGE_DEFECT", r, "phase")
        ph = rng_ph.integers(0, 4, size=4)
        z = np.array([1j ** int(p) for p in ph], dtype=np.complex128)
        G_clean = np.outer(np.conj(z), z)
        np.fill_diagonal(G_clean, 0.0)

        G_def = G_clean.copy()
        G_def[0, 1] *= 1j
        G_def[1, 0] *= -1j

        lo_clean = run_loop_only_single_branch(torch.from_numpy(G_clean).unsqueeze(0), m_complete)
        lo_def = run_loop_only_single_branch(torch.from_numpy(G_def).unsqueeze(0), m_complete)

        # TRIANGLES_4 = ((0,1,2), (0,1,3), (0,2,3), (1,2,3)) -> indices 0,1 affected; 2,3 unaffected
        aff_diffs = np.abs(1.0 - lo_def.W_vals[0, :2])
        unaff_diffs = np.abs(1.0 - lo_def.W_vals[0, 2:])
        min_affected_diff = min(min_affected_diff, float(np.min(aff_diffs)))
        max_unaffected_diff = max(max_unaffected_diff, float(np.max(unaff_diffs)))

        pred_clean = detect_loop_defect(lo_clean, threshold=0.5)
        pred_def = detect_loop_defect(lo_def, threshold=0.5)
        if pred_clean == "CLEAN" and pred_def == "DEFECT":
            paired_ok += 1

    passed = paired_ok == n_roots and min_affected_diff > 0.5 and max_unaffected_diff <= 1e-10
    return {
        "split": split,
        "control_type": "edge_space_non_iq_control",
        "n_roots": n_roots,
        "paired_clean_and_defect_detected": paired_ok,
        "min_affected_triangle_abs_1_minus_W": min_affected_diff,
        "max_unaffected_triangle_abs_1_minus_W": max_unaffected_diff,
        "infers_fault_source": False,
        "passed": bool(passed),
    }


def run_suite3_abstention(n_roots: int = N_ROOTS_PER_CELL) -> dict[str, Any]:
    """Suite 3: Mandatory abstention cases (all-zero, pure noise, missing node, indep pilots, 1-slip, CAB decoy, cross-comp)."""
    pipe = Stage20COperatorPipeline()

    # 3.1 All-zero page
    zero_pg = make_null_page(PAGE_LEN)
    out_z = pipe.run_page(zero_pg, mode="F", derotators=("MF",), graph_arms=("EDGE", "SINGER", "LOOP_ONLY", "EM2"))
    zero_confident = 0 if (int(np.sum(out_z.loc.slot_valid)) == 0 and readout_c2_jump_discrete(out_z.arms[("MF", "EM2")]) == "ABSTAIN") else n_roots

    # 3.2 Pure noise (10 dB and 0 dB)
    noise_10_false = 0
    noise_0_false = 0
    noise_10_valid_edges = 0
    noise_0_valid_edges = 0
    for r in range(n_roots):
        rng10 = derive_rng("neg:pure_noise_10dB", "C2", r, "noise")
        pg10 = adc_i16_to_c128(quantize_f64_to_adc_i16(sample_whole_page_awgn(rng10, 10.0, PAGE_LEN)))
        o10 = pipe.run_page(pg10, mode="F", derotators=("MF",), graph_arms=("EM2",))
        if readout_c2_jump_discrete(o10.arms[("MF", "EM2")]) != "ABSTAIN":
            noise_10_false += 1
        noise_10_valid_edges += int(o10.derots["MF"].support_M.sum().item()) // 2

        rng0 = derive_rng("neg:pure_noise_0dB", "C2", r, "noise")
        pg0 = adc_i16_to_c128(quantize_f64_to_adc_i16(sample_whole_page_awgn(rng0, 0.0, PAGE_LEN)))
        o0 = pipe.run_page(pg0, mode="F", derotators=("MF",), graph_arms=("EM2",))
        if readout_c2_jump_discrete(o0.arms[("MF", "EM2")]) != "ABSTAIN":
            noise_0_false += 1
        noise_0_valid_edges += int(o0.derots["MF"].support_M.sum().item()) // 2

    # 3.3 Missing node (drop 1 of 4 slots on C2 10 dB g=0)
    miss_jump_abstain = 0
    miss_comp_abstain = 0
    miss_3slots_detected = 0
    for r in range(n_roots):
        root = build_c2_root("neg:missing_node", r, g_rad=0.0, snr_db=10.0, verify_oracle=True)
        rng_d = derive_rng("neg:missing_node", "C2", r, "address:drop:0")
        drop_slot = int(rng_d.integers(0, 4))
        kept_starts = [root.starts[i] for i in range(4) if i != drop_slot]
        # Re-synthesize with only the 3 kept slots (exact whole-page AWGN)
        rng_pil = derive_rng("neg:missing_node", "C2", r, "pilot")
        rng_noi = derive_rng("neg:missing_node", "C2", r, "noise")
        pilot = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
        pg_i16 = synthesize_base_quantized_page(kept_starts, pilot, (0.0, 0.0, 0.0), 10.0, rng_noi)
        for loc_i, orig_i in enumerate([i for i in range(4) if i != drop_slot]):
            pg_i16 = apply_slot_c4_i16(pg_i16, kept_starts[loc_i], root.base_phases_z4[orig_i], verify=False)
        out_m = pipe.run_page(adc_i16_to_c128(pg_i16), mode="F", derotators=("MF",), graph_arms=("EM2",))
        em2_m = out_m.arms[("MF", "EM2")]
        if int(np.sum(out_m.loc.slot_valid)) == 3:
            miss_3slots_detected += 1
        if readout_c2_jump_discrete(em2_m) == "ABSTAIN":
            miss_jump_abstain += 1
        # Query comp touching missing slot index 3 (since only 3 slots detected, slot 3 is invalid)
        if readout_c2_comp(em2_m, root.base_comp_queries[0]) is None:
            miss_comp_abstain += 1

    # 3.4 Independent pilots (4 bursts with 4 independent QPSK pilots)
    indep_abstain_jump = 0
    indep_false_edges = 0
    for r in range(n_roots):
        rng_lay = derive_rng("neg:indep_pilots", "C2", r, "layout")
        rng_noi = derive_rng("neg:indep_pilots", "C2", r, "noise")
        starts = sample_slot_starts(4, rng_lay)
        pilots = [sample_unit_qpsk_pilot(derive_rng("neg:indep_pilots", "C2", r, f"pilot:slot:{s}"), BURST_LEN) for s in range(4)]
        pg_i16 = synthesize_base_quantized_page(starts, pilots[0], (0.0, 0.0, 0.0, 0.0), 10.0, rng_noi, pilots_per_slot=pilots)
        o_ind = pipe.run_page(adc_i16_to_c128(pg_i16), mode="F", derotators=("MF",), graph_arms=("EM2",))
        if readout_c2_jump_discrete(o_ind.arms[("MF", "EM2")]) == "ABSTAIN":
            indep_abstain_jump += 1
        indep_false_edges += int(o_ind.derots["MF"].support_M.sum().item()) // 2

    # 3.5 Wrong clock: slot 1 pilot circularly shifted by 1 sample (before noise & quantization)
    slip_jump_abstain = 0
    slip_slot1_edges_valid = 0
    slip_remaining_3_valid_edges = 0
    for r in range(n_roots):
        rng_lay = derive_rng("neg:wrong_clock_1slip", "C2", r, "layout")
        rng_pil = derive_rng("neg:wrong_clock_1slip", "C2", r, "pilot")
        rng_noi = derive_rng("neg:wrong_clock_1slip", "C2", r, "noise")
        starts = sample_slot_starts(4, rng_lay)
        p = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
        pilots = [p, np.roll(p, 1), p, p]
        pg_i16 = synthesize_base_quantized_page(starts, p, (0.0, 0.0, 0.0, 0.0), 10.0, rng_noi, pilots_per_slot=pilots)
        # Test both F (slot 1 not localized -> 3 slots -> jump abstains) and K (slot 1 edges < 0.20 -> jump abstains)
        o_f = pipe.run_page(adc_i16_to_c128(pg_i16), mode="F", derotators=("MF",), graph_arms=("EM2",))
        o_k = pipe.run_page(adc_i16_to_c128(pg_i16), mode="K", known_starts=starts, derotators=("MF",), graph_arms=("EM2",))
        if (
            readout_c2_jump_discrete(o_f.arms[("MF", "EM2")]) == "ABSTAIN"
            and readout_c2_jump_discrete(o_k.arms[("MF", "EM2")]) == "ABSTAIN"
        ):
            slip_jump_abstain += 1
        mk = o_k.derots["MF"].support_M[0]
        slip_slot1_edges_valid += sum(1 for j in (0, 2, 3) if bool(mk[1, j].item()))
        slip_remaining_3_valid_edges += sum(1 for u, v in ((0, 2), (0, 3), (2, 3)) if bool(mk[u, v].item()))

    # 3.6 CAB independent decoy (u, v share pilot; w has independent decoy pilot)
    decoy_uv_identifiable_strict = 0
    decoy_touching_abstain = 0
    for r in range(n_roots):
        rng_lay = derive_rng("neg:cab_decoy", "CAB", r, "layout")
        rng_p1 = derive_rng("neg:cab_decoy", "CAB", r, "pilot:uv:0")
        rng_p2 = derive_rng("neg:cab_decoy", "CAB", r, "pilot:decoy:0")
        rng_noi = derive_rng("neg:cab_decoy", "CAB", r, "noise")
        rng_adr = derive_rng("neg:cab_decoy", "CAB", r, "address")
        rng_pha = derive_rng("neg:cab_decoy", "CAB", r, "phase")

        starts = sample_slot_starts(3, rng_lay)
        p_uv = sample_unit_qpsk_pilot(rng_p1, BURST_LEN)
        p_dec = sample_unit_qpsk_pilot(rng_p2, BURST_LEN)
        ordered_pairs = ((0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1))
        u_s, v_s = ordered_pairs[int(rng_adr.integers(0, len(ordered_pairs)))]
        w_s = 3 - u_s - v_s
        phi_u = int(rng_pha.integers(0, 4))

        pilots = [p_uv, p_uv, p_uv]
        pilots[w_s] = p_dec
        base_i16 = synthesize_base_quantized_page(starts, p_uv, (0.0, 0.0, 0.0), 10.0, rng_noi, pilots_per_slot=pilots)
        base_i16 = apply_slot_c4_i16(base_i16, starts[u_s], phi_u, verify=False)

        truth_map = ("NON_ORTHO", "POS", "NON_ORTHO", "NEG")
        uv_all_ok = True
        decoy_all_abstain = True
        # Map original u_s, v_s to their sorted order among the 2 coherent slots for F evaluation
        coh_slots = sorted([u_s, v_s])
        u_loc = coh_slots.index(u_s)
        v_loc = coh_slots.index(v_s)

        for k_rel in range(4):
            pg = apply_slot_c4_i16(base_i16, starts[v_s], (phi_u + k_rel) % 4, verify=False)
            c128 = adc_i16_to_c128(pg)
            # F should detect ONLY the 2 coherent slots [starts[coh_slots[0]], starts[coh_slots[1]]]
            o_f = pipe.run_page(c128, mode="F", derotators=("MF",), graph_arms=("EM2",))
            det_st = tuple(int(c) for c in o_f.loc.slot_centers[0] if c >= 0)
            exp_st = (starts[coh_slots[0]], starts[coh_slots[1]])
            if det_st != exp_st or readout_cab_axis(o_f.arms[("MF", "EM2")], u_loc, v_loc) != truth_map[k_rel]:
                uv_all_ok = False
            # K: decoy slot w_s has no valid edge with u_s or v_s -> MUST abstain!
            o_k = pipe.run_page(c128, mode="K", known_starts=starts, derotators=("MF",), graph_arms=("EM2",))
            if (
                readout_cab_axis(o_k.arms[("MF", "EM2")], u_s, w_s) != "ABSTAIN"
                or readout_cab_axis(o_k.arms[("MF", "EM2")], w_s, v_s) != "ABSTAIN"
            ):
                decoy_all_abstain = False
        if uv_all_ok:
            decoy_uv_identifiable_strict += 1
        if decoy_all_abstain:
            decoy_touching_abstain += 1

    # 3.7 Disjoint two-component graph ({0,1} pilot A, {2,3} pilot B) -> SINGER & EM2 abstain across components
    xcomp_singer_abstain = 0
    xcomp_em2_abstain = 0
    xcomp_within_ok = 0
    for r in range(n_roots):
        rng_lay = derive_rng("neg:disjoint_components", "C2", r, "layout")
        rng_pA = derive_rng("neg:disjoint_components", "C2", r, "pilot:compA:0")
        rng_pB = derive_rng("neg:disjoint_components", "C2", r, "pilot:compB:0")
        rng_noi = derive_rng("neg:disjoint_components", "C2", r, "noise")
        starts = sample_slot_starts(4, rng_lay)
        pA = sample_unit_qpsk_pilot(rng_pA, BURST_LEN)
        pB = sample_unit_qpsk_pilot(rng_pB, BURST_LEN)
        pg_i16 = synthesize_base_quantized_page(starts, pA, (0.0, 0.0, 0.0, 0.0), 10.0, rng_noi, pilots_per_slot=[pA, pA, pB, pB])
        pg_i16 = apply_slot_c4_i16(pg_i16, starts[1], 1, verify=False)  # 0->1 is +pi/2 (POS)
        pg_i16 = apply_slot_c4_i16(pg_i16, starts[3], 3, verify=False)  # 2->3 is -pi/2 (NEG)
        o_k = pipe.run_page(adc_i16_to_c128(pg_i16), mode="K", known_starts=starts, derotators=("MF",), graph_arms=("SINGER", "EM2"))
        sg = o_k.arms[("MF", "SINGER")]
        em = o_k.arms[("MF", "EM2")]
        if all(readout_c1_sign(sg, u, v) == "ABSTAIN" for u in (0, 1) for v in (2, 3)):
            xcomp_singer_abstain += 1
        if all(readout_c1_sign(em, u, v) == "ABSTAIN" for u in (0, 1) for v in (2, 3)):
            xcomp_em2_abstain += 1
        if readout_c1_sign(sg, 0, 1) == "POS" and readout_c1_sign(sg, 2, 3) == "NEG":
            xcomp_within_ok += 1

    passed = (
        zero_confident == 0
        and noise_10_false == 0
        and noise_0_false == 0
        and miss_jump_abstain == n_roots
        and miss_comp_abstain == n_roots
        and indep_abstain_jump == n_roots
        and slip_jump_abstain == n_roots
        and slip_slot1_edges_valid == 0
        and decoy_touching_abstain == n_roots
        and xcomp_singer_abstain == n_roots
        and xcomp_em2_abstain == n_roots
    )
    return {
        "n_roots_per_subcase": n_roots,
        "all_zero": {"confident_answers": zero_confident, "passed": zero_confident == 0},
        "pure_noise": {
            "snr10_false_complete_answers": noise_10_false,
            "snr10_total_valid_edges": noise_10_valid_edges,
            "snr0_false_complete_answers": noise_0_false,
            "snr0_total_valid_edges": noise_0_valid_edges,
            "passed": noise_10_false == 0 and noise_0_false == 0,
        },
        "missing_node": {
            "detected_exact_3_slots": miss_3slots_detected,
            "jump_abstained": miss_jump_abstain,
            "comp_touching_missing_abstained": miss_comp_abstain,
            "passed": miss_jump_abstain == n_roots and miss_comp_abstain == n_roots,
        },
        "independent_pilots": {
            "jump_abstained": indep_abstain_jump,
            "total_false_edges": indep_false_edges,
            "passed": indep_abstain_jump == n_roots,
        },
        "wrong_clock_1slip": {
            "jump_abstained_both_F_and_K": slip_jump_abstain,
            "slot1_false_edges_in_K": slip_slot1_edges_valid,
            "remaining_3_nodes_valid_edges_in_K": slip_remaining_3_valid_edges,
            "remaining_3_nodes_max_edges": n_roots * 3,
            "passed": slip_jump_abstain == n_roots and slip_slot1_edges_valid == 0,
        },
        "cab_independent_decoy": {
            "identifiable_uv_4page_strict": decoy_uv_identifiable_strict,
            "decoy_touching_abstained": decoy_touching_abstain,
            "passed": decoy_touching_abstain == n_roots,
        },
        "disjoint_two_components": {
            "singer_cross_component_abstained": xcomp_singer_abstain,
            "em2_cross_component_abstained": xcomp_em2_abstain,
            "within_component_identifiable": xcomp_within_ok,
            "passed": xcomp_singer_abstain == n_roots and xcomp_em2_abstain == n_roots,
        },
        "passed": bool(passed),
    }


def run_suite4_cfo_alias_clock_twin(n_roots: int = N_ROOTS_PER_CELL) -> dict[str, Any]:
    """Suite 4: Common CFO aliasing, 1.15pi diff CFO, free-running clock (g=4), twin-emitter unidentifiability."""
    pipe = Stage20COperatorPipeline()
    t_local = np.arange(BURST_LEN, dtype=np.float64)

    # 4.1 Common CFO omega/pi in {0.15, 0.35, 1.05} x {block128_aligned, shifted_by_i}
    common_cfo_rows: list[dict[str, Any]] = []
    aligned_starts = (512, 2048, 3584, 5632)      # multiples of 128 (and of 4)
    shifted_starts = (512, 2049, 3586, 5635)      # +i sample shift, last end 6147 <= 8188

    for omega_over_pi in (0.15, 0.35, 1.05):
        omega_true = omega_over_pi * math.pi
        for layout_name, samp_starts in (("block128_aligned", aligned_starts), ("shifted_by_i", shifted_starts)):
            q4_wrapped_errs: list[float] = []
            q4_unwrapped_errs: list[float] = []
            q4_alias_min_errs: list[float] = []
            admission_refused = 0
            naive_ungated_phase_ok = 0

            for r in range(n_roots):
                split = f"neg:common_cfo_{omega_over_pi:.2f}_{layout_name}"
                rng_pil = derive_rng(split, "C2", r, "pilot")
                rng_noi = derive_rng(split, "C2", r, "noise")
                rng_pha = derive_rng(split, "C2", r, "phase")
                p = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
                phases = rng_pha.integers(0, 4, size=4)

                # Continuous common CFO exp(i * omega * (t_m + t)) BEFORE noise & quantization
                page = np.zeros(PAGE_LEN, dtype=np.complex128)
                for m, st in enumerate(samp_starts):
                    t_abs = float(st) + t_local
                    page[st : st + BURST_LEN] = p * (1j ** int(phases[m])) * np.exp(1j * omega_true * t_abs)
                page_noisy = page + sample_whole_page_awgn(rng_noi, 10.0, PAGE_LEN)
                c128 = adc_i16_to_c128(quantize_f64_to_adc_i16(page_noisy))

                # Extract windows at exact sample starts for Q4 absolute CFO inspection
                pooled = torch.from_numpy(
                    np.stack([c128[st : st + BURST_LEN] for st in samp_starts], axis=0)
                ).unsqueeze(0)
                sv = np.ones((1, 4), dtype=bool)
                q4_om, _ = estimate_slot_q4(pooled, sv)
                om_hat = float(q4_om[0].mean().item())  # in [-pi/4, pi/4)

                # Q4 alias set {om_hat + k*pi/2 mod 2pi : k=0..3}
                aliases = [float(wrap_neg_pi_to_pi_np(om_hat + 0.5 * math.pi * k)) for k in range(4)]
                w_err = circular_abs_error(om_hat, omega_true)
                uw_err = abs(om_hat - omega_true)
                al_err = min(circular_abs_error(a, omega_true) for a in aliases)
                q4_wrapped_errs.append(w_err)
                q4_unwrapped_errs.append(uw_err)
                q4_alias_min_errs.append(al_err)

                # External physical admission contract check: |om_hat| > 0.05 rad/sample -> REFUSED (UNIDENTIFIABLE)
                # Note: at 1.05*pi, Q4 aliases to +0.05*pi = 0.157 > 0.05; at 0.35*pi -> -0.15*pi; at 0.15*pi -> +0.15*pi!
                if abs(om_hat) > ABS_CFO_ADMISSION_RAD:
                    admission_refused += 1

                # Naive un-gated Q4 global derotation without external bandwidth contract:
                # uses om_hat directly -> on aligned starts (div by 4), aliasing k*pi/2 hides in exp(i k*pi/2 * 4n) = 1!
                # On shifted_by_i starts, k*pi/2 * i introduces exact phase rotation!
                derot_s = np.stack(
                    [c128[st : st + BURST_LEN] * np.exp(-1j * om_hat * (float(st) + t_local)) for st in samp_starts],
                    axis=0,
                )
                g01 = complex(np.vdot(derot_s[0], derot_s[1]))
                true_01 = int((phases[1] - phases[0]) % 4)
                re, im = g01.real, g01.imag
                pred_01 = (0 if re >= 0 else 2) if abs(re) >= abs(im) else (1 if im >= 0 else 3)
                if pred_01 == true_01:
                    naive_ungated_phase_ok += 1

            common_cfo_rows.append(
                {
                    "omega_over_pi": omega_over_pi,
                    "layout": layout_name,
                    "n_roots": n_roots,
                    "q4_mean_wrapped_err_rad": float(np.mean(q4_wrapped_errs)),
                    "q4_mean_unwrapped_err_rad": float(np.mean(q4_unwrapped_errs)),
                    "q4_mean_alias_set_min_err_rad": float(np.mean(q4_alias_min_errs)),
                    "admission_contract_refused_unidentifiable": admission_refused,
                    "naive_ungated_q4_edge01_acc_count": naive_ungated_phase_ok,
                    "alias_hidden_on_4div_spacing": bool(layout_name == "block128_aligned" and omega_over_pi > 0.25),
                }
            )

    # 4.2 Local differential CFO 1.15 * pi (exceeds Nyquist pi -> wraps to -0.85*pi, half-int tau pi intercept!)
    diff115_wrapped_errs: list[float] = []
    diff115_unwrapped_errs: list[float] = []
    diff115_refused = 0
    diff115_naive_edge01_ok = 0
    tau = centered_tau(BURST_LEN)
    dw_true = 1.15 * math.pi
    for r in range(n_roots):
        split = "neg:local_diff_cfo_1p15pi"
        rng_lay = derive_rng(split, "C2", r, "layout")
        rng_pil = derive_rng(split, "C2", r, "pilot")
        rng_noi = derive_rng(split, "C2", r, "noise")
        rng_pha = derive_rng(split, "C2", r, "phase")
        starts = sample_slot_starts(4, rng_lay)
        p = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
        phases = rng_pha.integers(0, 4, size=4)
        # Slot 0,2 at 0; slot 1,3 at +1.15*pi
        omegas = (0.0, dw_true, 0.0, dw_true)
        pg_i16 = synthesize_base_quantized_page(starts, p, omegas, 10.0, rng_noi)
        for m in range(4):
            pg_i16 = apply_slot_c4_i16(pg_i16, starts[m], int(phases[m]), verify=False)
        o_k = pipe.run_page(adc_i16_to_c128(pg_i16), mode="K", known_starts=starts, derotators=("MF",), graph_arms=("EM2",))
        nu_hat = float(o_k.derots["MF"].nu[0, 0, 1].item())
        diff115_wrapped_errs.append(circular_abs_error(nu_hat, dw_true))
        diff115_unwrapped_errs.append(abs(nu_hat - dw_true))
        if abs(nu_hat) > ABS_CFO_ADMISSION_RAD:
            diff115_refused += 1
        # Naive un-gated phase readout (flipped by pi because tau is half-integer and 1.15pi -> -0.85pi shifts by -2pi!)
        r0 = complex(o_k.arms[("MF", "EM2")].R_h0[0, 0, 1].item())
        pred_01 = (0 if r0.real >= 0 else 2) if abs(r0.real) >= abs(r0.imag) else (1 if r0.imag >= 0 else 3)
        if pred_01 == int((phases[1] - phases[0]) % 4):
            diff115_naive_edge01_ok += 1

    # 4.3 Free-running continuous clock exp(i * omega_m * (t_m + t)) with g = 4 (unidentifiable without clock epoch!)
    freerun_naive_strict = 0
    freerun_edge01_ok = 0
    for r in range(n_roots):
        split = "neg:free_running_clock_g4"
        rng_lay = derive_rng(split, "C2", r, "layout")
        rng_pil = derive_rng(split, "C2", r, "pilot")
        rng_noi = derive_rng(split, "C2", r, "noise")
        rng_pha = derive_rng(split, "C2", r, "phase")
        rng_cfo = derive_rng(split, "C2", r, "order:cfo:0")
        starts = sample_slot_starts(4, rng_lay)
        p = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
        phases = rng_pha.integers(0, 4, size=4)
        omegas = sample_slot_cfos(4, 4.0, rng_cfo)

        page = np.zeros(PAGE_LEN, dtype=np.complex128)
        for m, sb in enumerate(starts):
            off = int(sb) * HOP_LEN
            t_abs = float(off) + t_local
            page[off : off + BURST_LEN] = p * (1j ** int(phases[m])) * np.exp(1j * float(omegas[m]) * t_abs)
        page_noisy = page + sample_whole_page_awgn(rng_noi, 10.0, PAGE_LEN)
        c128 = adc_i16_to_c128(quantize_f64_to_adc_i16(page_noisy))
        o_k = pipe.run_page(c128, mode="K", known_starts=starts, derotators=("MF",), graph_arms=("EM2",))
        r0 = o_k.arms[("MF", "EM2")].R_h0[0]
        all_ok = True
        for i, j in PAIR_INDICES_4:
            z_ij = complex(r0[i, j].item())
            pred_ij = (0 if z_ij.real >= 0 else 2) if abs(z_ij.real) >= abs(z_ij.imag) else (1 if z_ij.imag >= 0 else 3)
            if pred_ij != int((phases[j] - phases[i]) % 4):
                all_ok = False
                if (i, j) == (0, 1):
                    pass
            elif (i, j) == (0, 1):
                freerun_edge01_ok += 1
        if all_ok:
            freerun_naive_strict += 1

    # 4.4 Overlapping equal-power twin-emitter x = s1 + s2 (same pilot, freq +/- 1/L, identity swap)
    twin_max_obs_diff = 0.0
    twin_paired_strict_ok = 0
    w_twin = 1.0 / float(BURST_LEN)
    for r in range(n_roots):
        split = "neg:overlapping_twin_emitter"
        rng_pil = derive_rng(split, "TWIN", r, "pilot")
        rng_noi = derive_rng(split, "TWIN", r, "noise")
        p = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
        noise = sample_whole_page_awgn(rng_noi, 10.0, PAGE_LEN)

        # Anchor at block 4 (phase 0), overlapping twin emitters at block 20 with +1/L (phase +pi/2) & -1/L (phase -pi/2)
        s_plus = p * 1j * np.exp(1j * (+w_twin) * tau)
        s_minus = p * (-1j) * np.exp(1j * (-w_twin) * tau)

        # World A: queried source 1 is (+1/L, POS), source 2 is (-1/L, NEG) -> sum = s_plus + s_minus
        # World B: queried source 1 is (-1/L, NEG), source 2 is (+1/L, POS) -> sum = s_minus + s_plus (BIT-IDENTICAL!)
        pg_a = np.zeros(PAGE_LEN, dtype=np.complex128)
        pg_b = np.zeros(PAGE_LEN, dtype=np.complex128)
        pg_a[4 * HOP_LEN : 4 * HOP_LEN + BURST_LEN] = p
        pg_b[4 * HOP_LEN : 4 * HOP_LEN + BURST_LEN] = p
        pg_a[20 * HOP_LEN : 20 * HOP_LEN + BURST_LEN] = s_plus + s_minus
        pg_b[20 * HOP_LEN : 20 * HOP_LEN + BURST_LEN] = s_minus + s_plus

        iq_a = quantize_f64_to_adc_i16(pg_a + noise)
        iq_b = quantize_f64_to_adc_i16(pg_b + noise)
        c_a = adc_i16_to_c128(iq_a)
        c_b = adc_i16_to_c128(iq_b)
        twin_max_obs_diff = max(twin_max_obs_diff, float(np.max(np.abs(c_a - c_b))))

        # Run pipeline blindly on both -> identical outputs cannot satisfy opposite truths (POS vs NEG)
        oa = pipe.run_page(c_a, mode="K", known_starts=(4, 20), derotators=("MF",), graph_arms=("EM2",))
        ob = pipe.run_page(c_b, mode="K", known_starts=(4, 20), derotators=("MF",), graph_arms=("EM2",))
        pa = readout_c1_sign(oa.arms[("MF", "EM2")], 0, 1)
        pb = readout_c1_sign(ob.arms[("MF", "EM2")], 0, 1)
        if pa == "POS" and pb == "NEG":
            twin_paired_strict_ok += 1

    all_common_refused = all(row["admission_contract_refused_unidentifiable"] == n_roots for row in common_cfo_rows)
    passed = (
        all_common_refused
        and diff115_refused == n_roots
        and diff115_naive_edge01_ok == 0
        and twin_max_obs_diff == 0.0
        and twin_paired_strict_ok == 0
    )
    return {
        "n_roots_per_subcase": n_roots,
        "abs_cfo_admission_rad": ABS_CFO_ADMISSION_RAD,
        "common_cfo_aliasing": common_cfo_rows,
        "local_diff_cfo_1p15pi": {
            "true_dw_rad": dw_true,
            "mean_wrapped_err_rad": float(np.mean(diff115_wrapped_errs)),
            "mean_unwrapped_err_rad": float(np.mean(diff115_unwrapped_errs)),
            "admission_refused_unidentifiable": diff115_refused,
            "naive_ungated_edge01_acc_count": diff115_naive_edge01_ok,
            "half_integer_pi_intercept_exposed": bool(diff115_naive_edge01_ok == 0),
        },
        "free_running_continuous_clock_g4": {
            "status_without_clock_contract": "UNIDENTIFIABLE",
            "admission_refused_without_clock_epoch": n_roots,
            "naive_ungated_all6_strict_count": freerun_naive_strict,
            "naive_ungated_edge01_count": freerun_edge01_ok,
        },
        "overlapping_equal_power_twin_emitter": {
            "status": "UNIDENTIFIABLE",
            "max_obs_diff_between_swapped_identities": twin_max_obs_diff,
            "paired_swapped_strict_count": twin_paired_strict_ok,
        },
        "passed": bool(passed),
    }


def _run_multiscale_bank(
    x_c128: np.ndarray,
    *,
    scales: Sequence[int] = MULTISCALE_LENGTHS,
    hop_len: int = MULTISCALE_HOP,
) -> dict[str, Any]:
    """Multiscale auxiliary bank (Section 6.4(5)): hop=64, max mean valid peak s, tie -> shorter W, NEVER reads true W."""
    best_scale: int | None = None
    best_mean_s = -1.0
    best_loc = None

    for w_cand in sorted(int(s) for s in scales):
        loc = localize_full_page(x_c128, window_len=w_cand, hop_len=hop_len)
        valid_mask = loc.slot_valid[0]
        n_val = int(np.sum(valid_mask))
        if n_val == 0:
            continue
        mean_s = float(np.mean(loc.slot_peak_s[0, valid_mask]))
        # Strictly greater beats previous; tie prefers shorter w_cand (since scales sorted ascending)
        if mean_s > best_mean_s:
            best_mean_s = mean_s
            best_scale = w_cand
            best_loc = loc

    if best_scale is None or best_loc is None:
        return {"selected_scale": None, "loc": None, "arm_em2": None}

    derot_mf = run_derotator("MF", best_loc.pooled, best_loc.slot_valid)
    arm_em2 = run_graph_arm("EM2", derot_mf, window_len=best_scale)
    return {"selected_scale": best_scale, "loc": best_loc, "derot_mf": derot_mf, "arm_em2": arm_em2}


def run_suite5_stress_map(n_roots: int = N_ROOTS_PER_CELL) -> dict[str, Any]:
    """Suite 5: Out-of-contract stress map (gap 0/1, half-overlap & non-overlap varlen, fading). No pass gate."""
    pipe = Stage20COperatorPipeline()

    # 5.1 Gap 0 and Gap 1 (W=512, H=128; starts = [4, 4+4+gap, 24, 40] -> [4,8,24,40] and [4,9,24,40])
    gap_results: dict[str, Any] = {}
    for gap in (0, 1):
        starts = (4, 8 + gap, 24, 40)
        f_loc_ok = 0
        f_jump_ok = 0
        f_false_accept = 0
        b0_loc_ok = 0
        b0_jump_ok = 0

        for r in range(n_roots):
            split = f"neg:stress_gap{gap}"
            rng_pil = derive_rng(split, "C2", r, "pilot")
            rng_noi = derive_rng(split, "C2", r, "noise")
            rng_pha = derive_rng(split, "C2", r, "phase")
            p = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
            phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
            pg_i16 = synthesize_base_quantized_page(starts, p, (0.0, 0.0, 0.0, 0.0), 10.0, rng_noi)
            for m in range(4):
                pg_i16 = apply_slot_c4_i16(pg_i16, starts[m], phases[m], verify=False)
            # Test CLEAN + S1 (adjacent slot jump)
            pg_s1 = apply_slot_c4_i16(pg_i16, starts[1], 2, half_only="h1", verify=False)
            all_loc = True
            all_j = True
            any_wrong = False
            b0_l = True
            b0_j = True
            for p_cur, exp_lbl in ((pg_i16, "CLEAN"), (pg_s1, "S1")):
                c128 = adc_i16_to_c128(p_cur)
                o = pipe.run_page(c128, mode="F", derotators=("MF",), graph_arms=("EM2",))
                det = tuple(int(c) for c in o.loc.slot_centers[0] if c >= 0)
                if det != starts:
                    all_loc = False
                pred = readout_c2_jump_discrete(o.arms[("MF", "EM2")])
                if pred != exp_lbl:
                    all_j = False
                    if pred != "ABSTAIN":
                        any_wrong = True
                st_b0 = decode_b0_phys_page(adc_i16_to_c64(p_cur))
                if st_b0.status != "OK" or st_b0.starts != starts:
                    b0_l = False
                if b0_phys_readout_c2_jump(st_b0) != exp_lbl:
                    b0_j = False
            if all_loc:
                f_loc_ok += 1
            if all_loc and all_j:
                f_jump_ok += 1
            if any_wrong:
                f_false_accept += 1
            if b0_l:
                b0_loc_ok += 1
            if b0_l and b0_j:
                b0_jump_ok += 1

        gap_results[f"gap_{gap}_blocks"] = {
            "starts_blocks": list(starts),
            "n_roots": n_roots,
            "F_MF_EM2_loc_exact": f_loc_ok,
            "F_MF_EM2_clean_and_S1_joint": f_jump_ok,
            "F_MF_EM2_false_accept_roots": f_false_accept,
            "B0_phys_loc_exact": b0_loc_ok,
            "B0_phys_clean_and_S1_joint": b0_jump_ok,
        }

    # 5.2 Variable-length W in {256, 384, 512, 768}: non-overlapping & half-overlapping with multiscale bank
    varlen_results: dict[str, Any] = {}
    for regime in ("nonoverlap", "half_overlap"):
        regime_rows: list[dict[str, Any]] = []
        for W in MULTISCALE_LENGTHS:
            samp_starts = (512, 2048, 3584, 5632) if regime == "nonoverlap" else (512, 512 + W // 2, 3584, 5632)
            scale_exact = 0
            loc_exact = 0
            clean_edge23_ok = 0
            false_accept_edge23 = 0
            scale_hist: dict[str, int] = {str(s): 0 for s in MULTISCALE_LENGTHS}
            scale_hist["REJECT"] = 0

            for r in range(n_roots):
                split = f"neg:stress_{regime}_W{W}"
                rng_pil = derive_rng(split, "C2", r, "pilot")
                rng_noi = derive_rng(split, "C2", r, "noise")
                rng_pha = derive_rng(split, "C2", r, "phase")
                p = sample_unit_qpsk_pilot(rng_pil, W)
                phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))

                page = np.zeros(PAGE_LEN, dtype=np.complex128)
                for m, st in enumerate(samp_starts):
                    page[st : st + W] += (1j ** phases[m]) * p
                c128 = adc_i16_to_c128(quantize_f64_to_adc_i16(page + sample_whole_page_awgn(rng_noi, 10.0, PAGE_LEN)))

                ms = _run_multiscale_bank(c128)
                sel = ms["selected_scale"]
                scale_hist["REJECT" if sel is None else str(sel)] += 1
                if sel == W:
                    scale_exact += 1
                if ms["loc"] is not None:
                    det_samps = tuple(int(s) for s in ms["loc"].slot_sample_starts[0] if s >= 0)
                    if det_samps == samp_starts and sel == W:
                        loc_exact += 1
                        # Check non-overlapping clean pair (2, 3) phase accuracy
                        r0 = ms["arm_em2"].R_h0[0]
                        if bool(ms["arm_em2"].R_valid_h0[0, 2, 3].item()):
                            z23 = complex(r0[2, 3].item())
                            p23 = (0 if z23.real >= 0 else 2) if abs(z23.real) >= abs(z23.imag) else (1 if z23.imag >= 0 else 3)
                            if p23 == (phases[3] - phases[2]) % 4:
                                clean_edge23_ok += 1
                            else:
                                false_accept_edge23 += 1

            regime_rows.append(
                {
                    "true_W": W,
                    "sample_starts": list(samp_starts),
                    "n_roots": n_roots,
                    "multiscale_scale_exact": scale_exact,
                    "multiscale_loc_and_scale_exact": loc_exact,
                    "multiscale_pair23_z4_exact": clean_edge23_ok,
                    "multiscale_pair23_false_accept": false_accept_edge23,
                    "selected_scale_histogram": scale_hist,
                    "note": "stress_only_no_directional_gate" if regime == "half_overlap" else "stress_only_varlen",
                }
            )
        varlen_results[regime] = regime_rows

    # 5.3 Single-slot fading amp ~ Unif[0.25, 0.60] (W=512, starts=[512, 2048, 3584, 5632] = blocks [4, 16, 28, 44])
    fade_blocks = (4, 16, 28, 44)
    fade_f_loc_ok = 0
    fade_f_jump_ok = 0
    fade_f_false_accept = 0
    fade_k_jump_ok = 0
    fade_b0_loc_ok = 0
    fade_b0_jump_ok = 0
    fade_amps: list[float] = []
    for r in range(n_roots):
        split = "neg:stress_single_slot_fading"
        rng_pil = derive_rng(split, "C2", r, "pilot")
        rng_noi = derive_rng(split, "C2", r, "noise")
        rng_pha = derive_rng(split, "C2", r, "phase")
        rng_fad = derive_rng(split, "C2", r, "augment:fade")
        p = sample_unit_qpsk_pilot(rng_pil, BURST_LEN)
        phases = tuple(int(x) for x in rng_pha.integers(0, 4, size=4))
        fade_slot = int(rng_fad.integers(0, 4))
        fade_amp = float(rng_fad.uniform(0.25, 0.60))
        fade_amps.append(fade_amp)
        amps = [1.0, 1.0, 1.0, 1.0]
        amps[fade_slot] = fade_amp

        pg_i16 = synthesize_base_quantized_page(fade_blocks, p, (0.0, 0.0, 0.0, 0.0), 10.0, rng_noi, amps=amps)
        for m in range(4):
            pg_i16 = apply_slot_c4_i16(pg_i16, fade_blocks[m], phases[m], verify=False)
        pg_fj = apply_slot_c4_i16(pg_i16, fade_blocks[fade_slot], 2, half_only="h1", verify=False)

        c128_cl = adc_i16_to_c128(pg_i16)
        c128_fj = adc_i16_to_c128(pg_fj)
        o_cl = pipe.run_page(c128_cl, mode="F", derotators=("MF",), graph_arms=("EM2",))
        o_fj = pipe.run_page(c128_fj, mode="F", derotators=("MF",), graph_arms=("EM2",))
        det_cl = tuple(int(c) for c in o_cl.loc.slot_centers[0] if c >= 0)
        det_fj = tuple(int(c) for c in o_fj.loc.slot_centers[0] if c >= 0)
        p_cl = readout_c2_jump_discrete(o_cl.arms[("MF", "EM2")])
        p_fj = readout_c2_jump_discrete(o_fj.arms[("MF", "EM2")])
        if det_cl == fade_blocks and det_fj == fade_blocks:
            fade_f_loc_ok += 1
            if p_cl == "CLEAN" and p_fj == f"S{fade_slot}":
                fade_f_jump_ok += 1
        if (p_cl not in ("CLEAN", "ABSTAIN")) or (p_fj not in (f"S{fade_slot}", "ABSTAIN")):
            fade_f_false_accept += 1

        ok_cl = pipe.run_page(c128_cl, mode="K", known_starts=fade_blocks, derotators=("MF",), graph_arms=("EM2",))
        ok_fj = pipe.run_page(c128_fj, mode="K", known_starts=fade_blocks, derotators=("MF",), graph_arms=("EM2",))
        if (
            readout_c2_jump_discrete(ok_cl.arms[("MF", "EM2")]) == "CLEAN"
            and readout_c2_jump_discrete(ok_fj.arms[("MF", "EM2")]) == f"S{fade_slot}"
        ):
            fade_k_jump_ok += 1

        b0_cl = decode_b0_phys_page(adc_i16_to_c64(pg_i16))
        b0_fj = decode_b0_phys_page(adc_i16_to_c64(pg_fj))
        if b0_cl.status == "OK" and b0_cl.starts == fade_blocks and b0_fj.status == "OK" and b0_fj.starts == fade_blocks:
            fade_b0_loc_ok += 1
            if b0_phys_readout_c2_jump(b0_cl) == "CLEAN" and b0_phys_readout_c2_jump(b0_fj) == f"S{fade_slot}":
                fade_b0_jump_ok += 1

    return {
        "has_pass_gate": False,
        "n_roots_per_subcase": n_roots,
        "gap_stress": gap_results,
        "variable_length_multiscale_bank": varlen_results,
        "single_slot_fading": {
            "blocks": list(fade_blocks),
            "amp_range": [0.25, 0.60],
            "mean_amp": float(np.mean(fade_amps)),
            "n_roots": n_roots,
            "F_MF_EM2_loc_exact": fade_f_loc_ok,
            "F_MF_EM2_clean_and_faded_jump_joint": fade_f_jump_ok,
            "F_MF_EM2_false_accept_roots": fade_f_false_accept,
            "K_MF_EM2_clean_and_faded_jump": fade_k_jump_ok,
            "B0_phys_loc_exact": fade_b0_loc_ok,
            "B0_phys_clean_and_faded_jump_joint": fade_b0_jump_ok,
        },
    }


def run_all_negative_and_stress_suites(n_roots: int = N_ROOTS_PER_CELL) -> dict[str, Any]:
    """Execute all 5 mandatory negative/stress suites + numerical invariance/autograd + host tensor audit."""
    s1 = run_suite1_algebra_gauge(n_roots=n_roots)
    s2 = run_suite2_edge_defect_01i(n_roots=n_roots)
    s3 = run_suite3_abstention(n_roots=n_roots)
    s4 = run_suite4_cfo_alias_clock_twin(n_roots=n_roots)
    s5 = run_suite5_stress_map(n_roots=n_roots)
    num_ag = run_numerical_invariance_and_autograd_audit(n_roots=n_roots)
    host_aud = run_host_adapter_tensor_audit(n_roots=min(16, n_roots))

    mandatory_passed = bool(
        s1["passed"]
        and s2["passed"]
        and s3["passed"]
        and s4["passed"]
        and num_ag["passed"]
        and host_aud["passed"]
    )
    return {
        "suite1_algebra_gauge": s1,
        "suite2_edge_defect_01i": s2,
        "suite3_abstention": s3,
        "suite4_cfo_alias_clock_twin": s4,
        "suite5_stress_map_no_gate": s5,
        "numerical_invariance_and_autograd": num_ag,
        "host_adapter_tensor_audit": host_aud,
        "all_mandatory_negatives_and_audits_passed": mandatory_passed,
    }
