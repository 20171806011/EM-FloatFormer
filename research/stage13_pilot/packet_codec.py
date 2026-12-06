"""EM-FloatFormer Stage 13 Pilot — U3 Packet Codec, Constant-Norm Phi & Isometric Write.

Zero imports of ``data_loader_v13``, ``eval_v13``, ``train_v13``, ``challenge_set_v13``,
or prompt parsers (safe inside ``bridge_v13.py`` and ``neural_worker_v13.py``).
"""
from __future__ import annotations

import math
from typing import Any, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

PACKET_BYTES: int = 34
QUANT_SCALE: float = 32.0
NUM_RF_SLOTS: int = 8
ERASED_PACKET_HEX: str = "00" * PACKET_BYTES

FLAG_VALID_OLD: int = 1 << 0
FLAG_VALID_NEW: int = 1 << 1
FLAG_CONE_PASS: int = 1 << 2
FLAG_RESIDUAL_PASS: int = 1 << 3
FLAG_UPDATE_ACCEPTED: int = 1 << 4
FLAG_FALLBACK_USED: int = 1 << 5
FLAG_LOW_ANCHOR: int = 1 << 6
FLAG_RESERVED: int = 1 << 7

ALPHA_LEVEL_MASK: int = 0x0F
MODE_BITS_SHIFT: int = 4
MODE_BITS_MASK: int = 0x0F


def _coerce_packet_bytes(item: str | bytes | bytearray | memoryview) -> tuple[bytes, str]:
    if isinstance(item, str):
        s = item.strip()
        raw = bytes.fromhex(s)
        if len(raw) != PACKET_BYTES:
            raise ValueError(f"Packet must be exactly {PACKET_BYTES} bytes, got {len(raw)}")
        return raw, raw.hex()
    raw = bytes(item)
    if len(raw) != PACKET_BYTES:
        raise ValueError(f"Packet must be exactly {PACKET_BYTES} bytes, got {len(raw)}")
    return raw, raw.hex()


def unpack_u3_packets(
    packet_hex_list: Sequence[str | bytes | bytearray | memoryview] | str | bytes | bytearray,
    device: torch.device | str = "cpu",
) -> dict[str, Any]:
    """Decode 34-byte U3 packets preserving native ``(Re, Im)`` in verbatim slot order 0..7.

    NEVER performs forced slot-0 re-anchoring (``anchor_slot_preserved=True``).
    """
    if isinstance(packet_hex_list, (str, bytes, bytearray, memoryview)):
        items: list[str | bytes | bytearray | memoryview] = [packet_hex_list]
    else:
        items = list(packet_hex_list)

    bsz = len(items)
    if bsz == 0:
        raise ValueError("packet_hex_list must be non-empty")

    re_np = np.empty((bsz, 2, NUM_RF_SLOTS), dtype=np.float32)
    im_np = np.empty((bsz, 2, NUM_RF_SLOTS), dtype=np.float32)
    pow_np = np.empty((bsz, 2, NUM_RF_SLOTS), dtype=np.float32)
    f0_np = np.empty((bsz,), dtype=np.int64)
    f1_np = np.empty((bsz,), dtype=np.int64)
    valid_old_np = np.empty((bsz,), dtype=bool)
    valid_new_np = np.empty((bsz,), dtype=bool)
    upd_acc_np = np.empty((bsz,), dtype=bool)
    fb_used_np = np.empty((bsz,), dtype=bool)
    low_anc_np = np.empty((bsz,), dtype=bool)
    alpha_np = np.empty((bsz,), dtype=np.float32)
    mode_np = np.empty((bsz,), dtype=np.int64)
    hexes: list[str] = []

    for i, item in enumerate(items):
        raw, phex = _coerce_packet_bytes(item)
        hexes.append(phex)
        old_f64 = np.frombuffer(raw[0:16], dtype=np.int8).astype(np.float64) / QUANT_SCALE
        safe_f64 = np.frombuffer(raw[16:32], dtype=np.int8).astype(np.float64) / QUANT_SCALE

        re_o = old_f64[0::2]
        im_o = old_f64[1::2]
        re_s = safe_f64[0::2]
        im_s = safe_f64[1::2]

        re_np[i, 0] = re_o.astype(np.float32)
        im_np[i, 0] = im_o.astype(np.float32)
        re_np[i, 1] = re_s.astype(np.float32)
        im_np[i, 1] = im_s.astype(np.float32)
        pow_np[i, 0] = (re_o * re_o + im_o * im_o).astype(np.float32)
        pow_np[i, 1] = (re_s * re_s + im_s * im_s).astype(np.float32)

        f0 = int(raw[32])
        f1 = int(raw[33])
        f0_np[i] = f0
        f1_np[i] = f1
        valid_old_np[i] = bool(f0 & FLAG_VALID_OLD)
        valid_new_np[i] = bool(f0 & FLAG_VALID_NEW)
        upd_acc_np[i] = bool(f0 & FLAG_UPDATE_ACCEPTED)
        fb_used_np[i] = bool(f0 & FLAG_FALLBACK_USED)
        low_anc_np[i] = bool(f0 & FLAG_LOW_ANCHOR)
        alpha_np[i] = float(f1 & ALPHA_LEVEL_MASK) / 15.0
        mode_np[i] = int((f1 >> MODE_BITS_SHIFT) & MODE_BITS_MASK)

    dev = torch.device(device)
    re_t = torch.from_numpy(re_np).to(dev)
    im_t = torch.from_numpy(im_np).to(dev)
    pow_t = torch.from_numpy(pow_np).to(dev)

    return {
        "re": re_t,
        "im": im_t,
        "power": pow_t,
        "m_old": pow_t[:, 0, :],
        "m_safe": pow_t[:, 1, :],
        "valid_old": torch.from_numpy(valid_old_np).to(dev),
        "valid_new": torch.from_numpy(valid_new_np).to(dev),
        "update_accepted": torch.from_numpy(upd_acc_np).to(dev),
        "fallback_used": torch.from_numpy(fb_used_np).to(dev),
        "low_anchor_flag": torch.from_numpy(low_anc_np).to(dev),
        "flags_0": torch.from_numpy(f0_np).to(dev),
        "flags_1": torch.from_numpy(f1_np).to(dev),
        "alpha_safe": torch.from_numpy(alpha_np).to(dev),
        "mode_id": torch.from_numpy(mode_np).to(dev),
        "packet_hexes": hexes,
        "anchor_slot_preserved": True,
    }


def apply_per_window_gating(
    E_old: torch.Tensor,
    E_safe: torch.Tensor,
    unpacked: dict[str, Any],
) -> tuple[torch.Tensor, torch.Tensor]:
    """Gate ``E_old`` and ``E_safe`` independently using ``valid_old``, ``valid_new``, and ``fallback_used``.

    Never discards ``E_old`` solely because ``low_anchor_flag`` is set.
    """
    vo = unpacked["valid_old"].to(device=E_old.device, dtype=torch.bool)
    vn = unpacked["valid_new"].to(device=E_old.device, dtype=torch.bool)
    fb = unpacked["fallback_used"].to(device=E_old.device, dtype=torch.bool)
    while vo.ndim < E_old.ndim:
        vo = vo.unsqueeze(-1)
        vn = vn.unsqueeze(-1)
        fb = fb.unsqueeze(-1)

    e_old_eff = torch.where(vo, E_old, torch.zeros_like(E_old))
    fallback_to_old = (~vn) & vo & fb
    e_safe_eff = torch.where(vn, E_safe, torch.where(fallback_to_old, e_old_eff, torch.zeros_like(E_safe)))
    return e_old_eff, e_safe_eff


def encode_phi_constant_norm(
    E: torch.Tensor,
    knots: torch.Tensor | Sequence[float],
    scale_c: float = 1.0,
    *,
    dtype: torch.dtype | None = None,
) -> torch.Tensor:
    """Compute exact C1 constant-norm ``(K+1)``-dim hard-step code ``phi(E)``.

    ``phi(E) = (c / sqrt(2)) * (1, sigma(E) / sqrt(K))`` where
    ``sigma_k(E) = +1`` if ``E >= c_k`` else ``-1``, guaranteeing ``||phi(E)||_2 == c``.
    """
    out_dtype = E.dtype if dtype is None else dtype
    if out_dtype not in (torch.float32, torch.float64):
        out_dtype = torch.float32
    x = E.to(dtype=out_dtype)
    k_tensor = torch.as_tensor(knots, device=x.device, dtype=out_dtype)
    if k_tensor.ndim != 1 or k_tensor.numel() < 1:
        raise ValueError(f"knots must be a non-empty 1-D sequence, got shape {tuple(k_tensor.shape)}")
    k_cnt = int(k_tensor.numel())
    c = float(scale_c)
    if not math.isfinite(c) or c <= 0.0:
        raise ValueError(f"scale_c must be finite and > 0, got {scale_c!r}")

    sigma = torch.where(
        x.unsqueeze(-1) >= k_tensor,
        torch.ones(x.shape + (k_cnt,), device=x.device, dtype=out_dtype),
        -torch.ones(x.shape + (k_cnt,), device=x.device, dtype=out_dtype),
    )
    anchor = torch.ones(x.shape + (1,), device=x.device, dtype=out_dtype)
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    inv_sqrtk = 1.0 / math.sqrt(float(k_cnt))
    return (c * inv_sqrt2) * torch.cat([anchor, sigma * inv_sqrtk], dim=-1)


def encode_psi_smooth_angular(
    E: torch.Tensor,
    a_bounds: torch.Tensor | Sequence[float],
    b_bounds: torch.Tensor | Sequence[float],
    scale_c: float = 1.0,
    *,
    dtype: torch.dtype | None = None,
) -> torch.Tensor:
    """Smooth angular paired constant-norm ``2K``-dim encoding (C1_audit.md:205)."""
    out_dtype = E.dtype if dtype is None else dtype
    if out_dtype not in (torch.float32, torch.float64):
        out_dtype = torch.float32
    x = E.to(dtype=out_dtype)
    a_t = torch.as_tensor(a_bounds, device=x.device, dtype=out_dtype)
    b_t = torch.as_tensor(b_bounds, device=x.device, dtype=out_dtype)
    if a_t.ndim != 1 or a_t.shape != b_t.shape or a_t.numel() < 1:
        raise ValueError("a_bounds and b_bounds must be non-empty 1-D sequences of matching shape")
    k_cnt = int(a_t.numel())
    c = float(scale_c)
    span = (b_t - a_t).clamp(min=1e-6)
    t = ((x.unsqueeze(-1) - a_t) / span).clamp(0.0, 1.0)
    s = (3.0 * t * t - 2.0 * t * t * t) * (math.pi * 0.5)
    coeff = c / math.sqrt(float(k_cnt))
    pairs = torch.stack([coeff * torch.cos(s), coeff * torch.sin(s)], dim=-1)
    return pairs.reshape(x.shape + (2 * k_cnt,))


def qr_positive(M: torch.Tensor) -> torch.Tensor:
    """Thin QR decomposition in FP32 with positive R-diagonal sign canonicalization."""
    Q_raw, R = torch.linalg.qr(M.float(), mode="reduced")
    diag_r = torch.diag(R)
    signs = torch.where(diag_r < 0, -torch.ones_like(diag_r), torch.ones_like(diag_r))
    return Q_raw * signs.unsqueeze(0)


class IsometricWindowWrite(nn.Module):
    """Scaled disjoint isometric write ``W_old = beta * Q_old, W_safe = beta * Q_safe``.

    Guarantees ``W_old^T W_old = beta^2 I``, ``W_safe^T W_safe = beta^2 I``,
    ``W_old^T W_safe = 0``, and ``kappa_2(G) = 1.0`` via Stiefel-QR parameterization.
    """

    def __init__(
        self,
        D: int,
        K_plus_1: int,
        beta: float = 1.5,
        *,
        learn_beta: bool = True,
        beta_min: float = 0.25,
        beta_max: float = 10.0,
        seed: int = 20261203,
    ) -> None:
        super().__init__()
        self.D = int(D)
        self.K_plus_1 = int(K_plus_1)
        if self.K_plus_1 < 1:
            raise ValueError(f"K_plus_1 must be >= 1, got {self.K_plus_1}")
        if self.D < 2 * self.K_plus_1:
            raise ValueError(
                f"Hidden size D={self.D} must be >= 2 * K_plus_1 = {2 * self.K_plus_1} "
                f"for disjoint isometric old/safe subspaces"
            )
        b_val = float(beta)
        if not math.isfinite(b_val) or b_val <= 0.0:
            raise ValueError(f"beta must be finite and > 0, got {beta!r}")

        eff_min = min(float(beta_min), 0.5 * b_val)
        eff_max = max(float(beta_max), 2.0 * b_val)
        self._log_min = math.log(eff_min)
        self._log_max = math.log(eff_max)
        self.learn_beta = bool(learn_beta)

        gen = torch.Generator(device="cpu")
        gen.manual_seed(int(seed))
        raw = torch.randn((self.D, 2 * self.K_plus_1), generator=gen, dtype=torch.float32)
        Q_init = qr_positive(raw)
        self.M_E = nn.Parameter(Q_init)

        init_log = torch.tensor(math.log(b_val), dtype=torch.float32)
        if self.learn_beta:
            self.scale_E_log = nn.Parameter(init_log)
        else:
            self.register_buffer("scale_E_log", init_log)

    def get_beta(self) -> torch.Tensor:
        return torch.exp(self.scale_E_log.float().clamp(self._log_min, self._log_max))

    def get_window_matrices(self) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        Q = qr_positive(self.M_E)
        Q_old = Q[:, : self.K_plus_1]
        Q_safe = Q[:, self.K_plus_1 :]
        beta_eff = self.get_beta()
        return beta_eff * Q_old, beta_eff * Q_safe, beta_eff

    @torch.no_grad()
    def retract_stiefel_(self) -> None:
        Q = qr_positive(self.M_E.data)
        self.M_E.data.copy_(Q)
        if self.learn_beta:
            self.scale_E_log.data.clamp_(self._log_min, self._log_max)

    def forward(self, phi_old: torch.Tensor, phi_safe: torch.Tensor) -> torch.Tensor:
        W_old, W_safe, _ = self.get_window_matrices()
        return F.linear(phi_old.float(), W_old) + F.linear(phi_safe.float(), W_safe)

    @torch.no_grad()
    def geometry_diagnostics(self) -> dict[str, float]:
        W_old, W_safe, beta_eff = self.get_window_matrices()
        Wo = W_old.double()
        Ws = W_safe.double()
        W = torch.cat([Wo, Ws], dim=1)
        G = W.T @ W
        b_val = float(beta_eff.double().item())
        b_sq = b_val * b_val
        eye1 = torch.eye(self.K_plus_1, dtype=torch.float64, device=W.device)
        eye2 = torch.eye(2 * self.K_plus_1, dtype=torch.float64, device=W.device)
        orth_err_old = float((Wo.T @ Wo - b_sq * eye1).abs().max().item())
        orth_err_safe = float((Ws.T @ Ws - b_sq * eye1).abs().max().item())
        cross_err = float((Wo.T @ Ws).abs().max().item())
        isometry_err = float((G - b_sq * eye2).abs().max().item())
        eigs = torch.linalg.eigvalsh(G)
        kappa2 = float((eigs.max() / eigs.min().clamp(min=1e-18)).item())
        return {
            "beta": b_val,
            "orth_err_old": orth_err_old,
            "orth_err_safe": orth_err_safe,
            "orth_err": max(orth_err_old, orth_err_safe),
            "cross_err": cross_err,
            "isometry_err": isometry_err,
            "kappa2_G": kappa2,
            "gram_kappa2": kappa2,
        }


__all__ = [
    "ERASED_PACKET_HEX",
    "FLAG_CONE_PASS",
    "FLAG_FALLBACK_USED",
    "FLAG_LOW_ANCHOR",
    "FLAG_RESERVED",
    "FLAG_RESIDUAL_PASS",
    "FLAG_UPDATE_ACCEPTED",
    "FLAG_VALID_NEW",
    "FLAG_VALID_OLD",
    "IsometricWindowWrite",
    "NUM_RF_SLOTS",
    "PACKET_BYTES",
    "QUANT_SCALE",
    "apply_per_window_gating",
    "encode_phi_constant_norm",
    "encode_psi_smooth_angular",
    "qr_positive",
    "unpack_u3_packets",
]
