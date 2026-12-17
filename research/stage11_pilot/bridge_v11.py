"""EM-FloatFormer Stage 11 Pilot — Exact Astra Multi-Layer Operator Bridge.

Implements the exact Astra-approved Stage 11 falsifiable architecture on frozen
Qwen/Qwen3.5-4B (BF16, pinned revision 851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a):

  - Pure-text hard bypass (`physical_session=False`): ZERO hooks registered,
    native model path, separate KV/GDN caches -> bit-for-bit exact Gate 0.
  - 8 fixed neutral carrier tokens prepended ONLY in physical sessions, with
    ZERO physical read and ZERO flag injection on carrier positions 0..7.
  - Shared query projection P in R^{16 x 2560} across active GDN layers:
      q_{l,t} = unpack_C(P @ RMS_0(h_{l,t})) in C^8   (post-carrier only)
      u_b     = W_b * q_{l,t} in C^8                  (b in {old, safe})
      e_b     = log(1 + sum_{j=1}^8 |u_{b,j}|^2)      (FP32, no per-packet norm)
      phi_{l,t} = (e_old, e_safe, f_0, f_1) in R^4
    where f_0 = flags_0 / max(1, rms_train(flags_0)), f_1 analogously (zero -> 0).
  - Three strictly controlled tiers sharing the SAME frozen rank-2 format adapter
    on Layer 30 native output (2560 -> 2 -> 2560, no bias, 10,240 params):
      * Tier 0 ({14}):        P(40,960) + M_{a,b}(256) + fmt(10,240) = 51,456
      * Tier 1 ({14,22,30}):  P(40,960) + M_{a,b}(768) + fmt(10,240) = 51,968
      * Tier 2 ({14,22,30}):  P(40,960) + M_{a,b}(768) + R(30,720) + fmt(10,240) = 82,688
        (R_l in R^{2560 x 4}, no bias, zero-init, parallel additive at block l output).
"""
from __future__ import annotations

import contextlib
import copy
import inspect
import json
import math
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterator, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

_THIS_DIR = Path(__file__).resolve().parent
_STAGE10_COMMON = _THIS_DIR.parent / "stage10" / "common"
_STAGE10_QWEN = _THIS_DIR.parent / "stage10" / "qwen"
for _p in (str(_STAGE10_COMMON), str(_STAGE10_QWEN), str(_THIS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import contracts  # noqa: E402

# ---------------------------------------------------------------------------
# Frozen Constants & Strict Data Allowlist
# ---------------------------------------------------------------------------

PINNED_QWEN_4B = {
    "model_id": "Qwen/Qwen3.5-4B",
    "revision": "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
    "expected_num_layers": 32,
    "expected_hidden_size": 2560,
    "expected_h_alpha": 32,
    "expected_h_beta": 32,
}

ALLOWED_PHYSICAL_FILENAMES = frozenset({"train_atomic.jsonl", "dev_atomic.jsonl"})
ALLOWED_GATE0_FILENAME = "gate0_pure_text_128.jsonl"

TIER_LAYERS: dict[str, tuple[int, ...]] = {
    "tier0": (14,),
    "tier1": (14, 22, 30),
    "tier2": (14, 22, 30),
}
FORMAT_ADAPTER_LAYER_IDX = 30
FORMAT_ADAPTER_RANK = 2
EARLIEST_PHYSICAL_LAYER_IDX = 14

NUM_CARRIER_SLOTS = 8
CARRIER_PHRASE = "slot alpha beta gamma delta epsilon zeta eta"
MAX_CTX_TOKENS = 128
MAX_NEW_TOKENS = 24
PHI_DIM = 4
QUERY_REAL_DIM = 16

PROMPT_WRAPPER_SUFFIX = (
    "\nReply ONLY two tokens: S1:value ANS:value "
    "(HI LO A B SAFE OLD; YES NO A B).<|im_end|>\n"
    "<|im_start|>assistant\n<think>\n\n</think>\n"
)

VALID_CONDITIONS = frozenset(
    {
        "S3",
        "A5_erased",
        "A5_erased_keep_flags",
        "A5_swapped",
        "S3_no_dynamic_read",
        "S3_fixed_qt",
        "format_only",
        "p3_flag_only",
    }
)


def format_physical_prompt(raw_prompt: str) -> str:
    return f"<|im_start|>user\n{raw_prompt.strip()}{PROMPT_WRAPPER_SUFFIX}"


def load_allowed_physical_jsonl(path: Path) -> list[dict[str, Any]]:
    """Strict allowlisted physical data loader: ONLY train_atomic.jsonl or dev_atomic.jsonl."""
    p = Path(path)
    if p.name not in ALLOWED_PHYSICAL_FILENAMES:
        raise ValueError(
            f"Stage 11 pilot strictly forbids loading {p.name!r}; "
            f"allowed physical files: {sorted(ALLOWED_PHYSICAL_FILENAMES)}"
        )
    if not p.is_file():
        raise FileNotFoundError(f"Missing allowed physical data file: {p}")
    rows = [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]
    return rows


def load_allowed_gate0_jsonl(path: Path) -> list[dict[str, Any]]:
    p = Path(path)
    if p.name != ALLOWED_GATE0_FILENAME:
        raise ValueError(f"Gate 0 loader only accepts {ALLOWED_GATE0_FILENAME!r}, got {p.name!r}")
    if not p.is_file():
        raise FileNotFoundError(f"Missing Gate 0 file: {p}")
    return [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]


def compute_train_flag_rms(train_rows: Sequence[Mapping[str, Any]]) -> tuple[float, float]:
    """Compute fixed RMS denominators (>= 1.0) on train_atomic raw flag bytes."""
    f0s = np.empty(len(train_rows), dtype=np.float64)
    f1s = np.empty(len(train_rows), dtype=np.float64)
    for i, r in enumerate(train_rows):
        unp = contracts.unpack_record_packet(bytes.fromhex(str(r["packet_hex"])))
        f0s[i] = float(unp["flags_0"])
        f1s[i] = float(unp["flags_1"])
    rms0 = max(1.0, float(math.sqrt(float(np.mean(f0s * f0s)))))
    rms1 = max(1.0, float(math.sqrt(float(np.mean(f1s * f1s)))))
    return rms0, rms1


def build_fixed_carrier_ids(tokenizer: Any | None) -> list[int]:
    if tokenizer is None:
        return [101, 102, 103, 104, 105, 106, 107, 108]
    ids = list(tokenizer.encode(CARRIER_PHRASE, add_special_tokens=False))
    if len(ids) >= NUM_CARRIER_SLOTS:
        return [int(x) for x in ids[:NUM_CARRIER_SLOTS]]
    pad_tok = int(tokenizer.encode(" slot", add_special_tokens=False)[0])
    while len(ids) < NUM_CARRIER_SLOTS:
        ids.append(pad_tok)
    return [int(x) for x in ids[:NUM_CARRIER_SLOTS]]


# ---------------------------------------------------------------------------
# Packet Decoding & Reference FP64 Operator Kernel
# ---------------------------------------------------------------------------

@dataclass
class DecodedPacketBatchV11:
    w_old_re: torch.Tensor   # (B, 8) fp32
    w_old_im: torch.Tensor   # (B, 8) fp32
    w_safe_re: torch.Tensor  # (B, 8) fp32
    w_safe_im: torch.Tensor  # (B, 8) fp32
    flags_scaled: torch.Tensor  # (B, 2) fp32 = [flags_0 / rms0, flags_1 / rms1]
    flags_raw: torch.Tensor     # (B, 2) int64
    packet_hexes: list[str]

    def to(self, device: torch.device) -> "DecodedPacketBatchV11":
        return DecodedPacketBatchV11(
            w_old_re=self.w_old_re.to(device=device),
            w_old_im=self.w_old_im.to(device=device),
            w_safe_re=self.w_safe_re.to(device=device),
            w_safe_im=self.w_safe_im.to(device=device),
            flags_scaled=self.flags_scaled.to(device=device),
            flags_raw=self.flags_raw.to(device=device),
            packet_hexes=self.packet_hexes,
        )


def decode_packet_hex_batch_v11(
    packet_hexes: Sequence[str],
    flag_rms: tuple[float, float],
    device: torch.device | str = "cpu",
) -> DecodedPacketBatchV11:
    rms0, rms1 = float(flag_rms[0]), float(flag_rms[1])
    assert rms0 >= 1.0 and rms1 >= 1.0
    bsz = len(packet_hexes)
    w_old_re = np.empty((bsz, 8), dtype=np.float32)
    w_old_im = np.empty((bsz, 8), dtype=np.float32)
    w_safe_re = np.empty((bsz, 8), dtype=np.float32)
    w_safe_im = np.empty((bsz, 8), dtype=np.float32)
    flags_scaled = np.empty((bsz, 2), dtype=np.float32)
    flags_raw = np.empty((bsz, 2), dtype=np.int64)
    for i, phex in enumerate(packet_hexes):
        unp = contracts.unpack_record_packet(bytes.fromhex(phex))
        w_old_re[i] = unp["q_old"].real.astype(np.float32)
        w_old_im[i] = unp["q_old"].imag.astype(np.float32)
        w_safe_re[i] = unp["q_safe"].real.astype(np.float32)
        w_safe_im[i] = unp["q_safe"].imag.astype(np.float32)
        f0 = int(unp["flags_0"])
        f1 = int(unp["flags_1"])
        flags_raw[i, 0] = f0
        flags_raw[i, 1] = f1
        flags_scaled[i, 0] = 0.0 if f0 == 0 else float(f0) / rms0
        flags_scaled[i, 1] = 0.0 if f1 == 0 else float(f1) / rms1
    dev = torch.device(device)
    return DecodedPacketBatchV11(
        w_old_re=torch.from_numpy(w_old_re).to(dev),
        w_old_im=torch.from_numpy(w_old_im).to(dev),
        w_safe_re=torch.from_numpy(w_safe_re).to(dev),
        w_safe_im=torch.from_numpy(w_safe_im).to(dev),
        flags_scaled=torch.from_numpy(flags_scaled).to(dev),
        flags_raw=torch.from_numpy(flags_raw).to(dev),
        packet_hexes=list(packet_hexes),
    )


def apply_energy_operator_torch(
    w_old_re: torch.Tensor,
    w_old_im: torch.Tensor,
    w_safe_re: torch.Tensor,
    w_safe_im: torch.Tensor,
    flags_scaled: torch.Tensor,
    q_real_16: torch.Tensor,
    *,
    mask_operator_energies: bool = False,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    """Differentiable FP32 operator & 4D readout vector phi = (e_old, e_safe, f0, f1).

    Returns:
      (u_old_16, u_safe_16, e_old, e_safe, phi_4)
    """
    q_re = q_real_16[..., 0::2]
    q_im = q_real_16[..., 1::2]

    u_old_re = w_old_re * q_re - w_old_im * q_im
    u_old_im = w_old_re * q_im + w_old_im * q_re
    u_safe_re = w_safe_re * q_re - w_safe_im * q_im
    u_safe_im = w_safe_re * q_im + w_safe_im * q_re

    u_old_16 = torch.stack([u_old_re, u_old_im], dim=-1).flatten(-2)
    u_safe_16 = torch.stack([u_safe_re, u_safe_im], dim=-1).flatten(-2)

    if mask_operator_energies:
        e_old = torch.zeros_like(flags_scaled[..., 0])
        e_safe = torch.zeros_like(flags_scaled[..., 1])
    else:
        p_old = (u_old_re * u_old_re + u_old_im * u_old_im).sum(dim=-1)
        p_safe = (u_safe_re * u_safe_re + u_safe_im * u_safe_im).sum(dim=-1)
        e_old = torch.log1p(p_old)
        e_safe = torch.log1p(p_safe)

    phi_4 = torch.stack([e_old, e_safe, flags_scaled[..., 0], flags_scaled[..., 1]], dim=-1)
    return u_old_16, u_safe_16, e_old, e_safe, phi_4


def reference_operator_fp64(
    packet_hex: str,
    q_real_16: Sequence[float],
    flag_rms: tuple[float, float],
) -> dict[str, Any]:
    """Independent FP64 reference implementation for 512-point kernel audit."""
    q_arr = np.asarray(q_real_16, dtype=np.float64)
    q_c = q_arr[0::2] + 1j * q_arr[1::2]
    ref = contracts.apply_diagonal_operator(bytes.fromhex(packet_hex), q_c)
    u_old = ref["u_old"]
    u_safe = ref["u_safe"]
    u_old_16 = np.empty(16, dtype=np.float64)
    u_safe_16 = np.empty(16, dtype=np.float64)
    u_old_16[0::2] = u_old.real
    u_old_16[1::2] = u_old.imag
    u_safe_16[0::2] = u_safe.real
    u_safe_16[1::2] = u_safe.imag
    e_old = float(math.log1p(float(np.sum(np.abs(u_old) ** 2))))
    e_safe = float(math.log1p(float(np.sum(np.abs(u_safe) ** 2))))
    unp = contracts.unpack_record_packet(bytes.fromhex(packet_hex))
    f0 = 0.0 if int(unp["flags_0"]) == 0 else float(unp["flags_0"]) / float(flag_rms[0])
    f1 = 0.0 if int(unp["flags_1"]) == 0 else float(unp["flags_1"]) / float(flag_rms[1])
    return {
        "u_old_16": u_old_16,
        "u_safe_16": u_safe_16,
        "e_old": e_old,
        "e_safe": e_safe,
        "f0": f0,
        "f1": f1,
    }


# ---------------------------------------------------------------------------
# Trainable Modules (Exact Astra Stage 11 Whitelist)
# ---------------------------------------------------------------------------

class FormatAdapterRank2(nn.Module):
    """Shared frozen rank-2 residual format adapter at Layer 30 native output.

    No bias. Exact parameter count = 2 * hidden_size * 2 = 10,240 (for D=2560).
    Trained ONCE under erased packets, then frozen and shared by Tiers 0, 1, 2.
    """

    def __init__(self, hidden_size: int, rank: int = FORMAT_ADAPTER_RANK, seed: int = 20261203) -> None:
        super().__init__()
        self.hidden_size = int(hidden_size)
        self.rank = int(rank)
        gen = torch.Generator(device="cpu")
        gen.manual_seed(int(seed))
        down = torch.empty((self.rank, self.hidden_size), dtype=torch.float32)
        down.normal_(0.0, 1.0 / math.sqrt(float(self.hidden_size)), generator=gen)
        up = torch.zeros((self.hidden_size, self.rank), dtype=torch.float32)
        self.F_down = nn.Parameter(down)
        self.F_up = nn.Parameter(up)

    def forward(self, h_native_out: torch.Tensor) -> torch.Tensor:
        hf = h_native_out.float()
        z = F.linear(hf, self.F_down)
        return F.linear(z, self.F_up)


class Stage11PhysicalBridge(nn.Module):
    """Exact Astra Stage 11 physical bridge for Tier 0, Tier 1, or Tier 2.

    Zero biases anywhere. FP32 master parameters.
    """

    def __init__(
        self,
        tier: str,
        hidden_size: int,
        h_alpha: int,
        h_beta: int,
        active_layers: Sequence[int],
        *,
        use_residual: bool,
        seed: int = 20261203,
        init_p_scale: float = 0.25,
        init_m_energy_std: float = 0.15,
        init_m_flag_std: float = 0.15,
    ) -> None:
        super().__init__()
        self.tier = str(tier)
        self.hidden_size = int(hidden_size)
        self.h_alpha = int(h_alpha)
        self.h_beta = int(h_beta)
        self.active_layers = tuple(int(x) for x in active_layers)
        self.use_residual = bool(use_residual)

        gen = torch.Generator(device="cpu")
        gen.manual_seed(int(seed))

        # Shared query projection P: (16, D), small nonzero init
        p_init = torch.empty((QUERY_REAL_DIM, self.hidden_size), dtype=torch.float32)
        p_init.normal_(0.0, float(init_p_scale) / math.sqrt(float(self.hidden_size)), generator=gen)
        self.P = nn.Parameter(p_init)

        # Per-layer gate matrices M_alpha, M_beta in R^{H x 4} (no bias)
        self.M_alpha = nn.ParameterDict()
        self.M_beta = nn.ParameterDict()
        self.R_res = nn.ParameterDict()

        for l_idx in self.active_layers:
            key = f"L{l_idx}"
            ma = torch.empty((self.h_alpha, PHI_DIM), dtype=torch.float32)
            ma[:, :2].normal_(0.0, float(init_m_energy_std), generator=gen)
            ma[:, 2:4].normal_(0.0, float(init_m_flag_std), generator=gen)
            mb = torch.empty((self.h_beta, PHI_DIM), dtype=torch.float32)
            mb[:, :2].normal_(0.0, float(init_m_energy_std), generator=gen)
            mb[:, 2:4].normal_(0.0, float(init_m_flag_std), generator=gen)
            self.M_alpha[key] = nn.Parameter(ma)
            self.M_beta[key] = nn.Parameter(mb)
            if self.use_residual:
                # Zero-initialized rank <= 4 residual write matrix R_l in R^{D x 4}
                r_mat = torch.zeros((self.hidden_size, PHI_DIM), dtype=torch.float32)
                self.R_res[key] = nn.Parameter(r_mat)

        # Non-trainable buffer for S3_fixed_qt ablation (uniform magnitude & phase across all 8 coords)
        fixed_q = torch.zeros((QUERY_REAL_DIM,), dtype=torch.float32)
        fixed_q[0::2] = 1.0 / math.sqrt(8.0)  # unit total norm; rescaled to train RMS norm before eval
        self.register_buffer("fixed_qt_16", fixed_q, persistent=True)

    def set_fixed_qt_rms_norm(self, rms_norm: float) -> None:
        val = max(1e-6, float(rms_norm))
        q = torch.zeros((QUERY_REAL_DIM,), dtype=torch.float32, device=self.fixed_qt_16.device)
        # Equal magnitude and equal phase (real positive) across all 8 complex coords: ||q||_2 = rms_norm
        q[0::2] = val / math.sqrt(8.0)
        with torch.no_grad():
            self.fixed_qt_16.copy_(q)

    @staticmethod
    def rms_norm_zero(h: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
        """Parameter-free RMS_0 normalization in FP32."""
        hf = h.float()
        return hf * torch.rsqrt(hf.pow(2).mean(dim=-1, keepdim=True) + eps)

    def compute_layer_effects(
        self,
        layer_idx: int,
        h_in: torch.Tensor,
        session: "PhysicalSessionV11",
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor | None]:
        """Compute (delta_a, delta_b, delta_res_or_None) at active layer `layer_idx`."""
        bsz, seq_len, dim = h_in.shape
        assert dim == self.hidden_size
        device = h_in.device
        cond = session.condition
        assert cond in VALID_CONDITIONS, f"Unknown condition: {cond!r}"

        if cond == "format_only":
            za = torch.zeros((bsz, seq_len, self.h_alpha), device=device, dtype=torch.float32)
            zb = torch.zeros((bsz, seq_len, self.h_beta), device=device, dtype=torch.float32)
            return za, zb, None

        # Global logical token positions (B, T)
        t_arange = torch.arange(seq_len, device=device, dtype=torch.long).unsqueeze(0)
        local_pos = (session.seq_offset + t_arange) - session.left_pad.unsqueeze(1)
        valid_tok = local_pos >= 0
        if session.seq_lengths is not None:
            valid_tok = valid_tok & (local_pos < session.seq_lengths.unsqueeze(1))

        # STRICT ASTRA RULE: ZERO physical read & ZERO flag injection on carrier slots 0..7!
        is_post_carrier = valid_tok & (local_pos >= NUM_CARRIER_SLOTS)

        mask_op = cond in ("S3_no_dynamic_read", "p3_flag_only")
        if cond == "S3_fixed_qt":
            q_16 = self.fixed_qt_16.view(1, 1, QUERY_REAL_DIM).expand(bsz, seq_len, QUERY_REAL_DIM)
        elif mask_op:
            q_16 = torch.zeros((bsz, seq_len, QUERY_REAL_DIM), device=device, dtype=torch.float32)
        else:
            h_norm = self.rms_norm_zero(h_in)
            q_16 = F.linear(h_norm, self.P)

        if session.qt_sqnorm_accum is not None and (not mask_op) and cond == "S3":
            with torch.no_grad():
                if bool(is_post_carrier.any()):
                    sq = q_16[is_post_carrier].pow(2).sum(dim=-1)
                    session.qt_sqnorm_accum[0] += float(sq.sum().item())
                    session.qt_sqnorm_accum[1] += int(sq.numel())

        pkt = session.packet
        w_old_re = pkt.w_old_re.unsqueeze(1).expand(bsz, seq_len, 8)
        w_old_im = pkt.w_old_im.unsqueeze(1).expand(bsz, seq_len, 8)
        w_safe_re = pkt.w_safe_re.unsqueeze(1).expand(bsz, seq_len, 8)
        w_safe_im = pkt.w_safe_im.unsqueeze(1).expand(bsz, seq_len, 8)
        flags_sc = pkt.flags_scaled.unsqueeze(1).expand(bsz, seq_len, 2)

        u_old_16, u_safe_16, e_old, e_safe, phi_4 = apply_energy_operator_torch(
            w_old_re,
            w_old_im,
            w_safe_re,
            w_safe_im,
            flags_sc,
            q_16,
            mask_operator_energies=mask_op,
        )

        # Mask carrier positions 0..7 & padding strictly to zero
        active_f = is_post_carrier.unsqueeze(-1).to(dtype=torch.float32)
        phi_masked = phi_4 * active_f

        # Optional kernel audit logging (generation/prompt-end + sampled post-carrier positions)
        if session.audit_records is not None and (not mask_op) and bool(is_post_carrier.any()):
            self._capture_kernel_audit(
                layer_idx=layer_idx,
                session=session,
                is_post_carrier=is_post_carrier,
                local_pos=local_pos,
                q_16=q_16,
                u_old_16=u_old_16,
                u_safe_16=u_safe_16,
                e_old=e_old,
                e_safe=e_safe,
                phi_4=phi_4,
            )

        key = f"L{layer_idx}"
        delta_a = F.linear(phi_masked, self.M_alpha[key])
        delta_b = F.linear(phi_masked, self.M_beta[key])
        delta_res = F.linear(phi_masked, self.R_res[key]) if self.use_residual else None

        if session.gate_delta_stats is not None and bool(is_post_carrier.any()):
            with torch.no_grad():
                da_act = delta_a[is_post_carrier].abs()
                db_act = delta_b[is_post_carrier].abs()
                session.gate_delta_stats["da_abs_max"] = max(
                    session.gate_delta_stats.get("da_abs_max", 0.0), float(da_act.max().item())
                )
                session.gate_delta_stats["db_abs_max"] = max(
                    session.gate_delta_stats.get("db_abs_max", 0.0), float(db_act.max().item())
                )
                if delta_res is not None:
                    rn = delta_res[is_post_carrier].norm(dim=-1)
                    session.gate_delta_stats["res_norm_mean_sum"] = (
                        session.gate_delta_stats.get("res_norm_mean_sum", 0.0) + float(rn.sum().item())
                    )
                    session.gate_delta_stats["res_norm_count"] = (
                        session.gate_delta_stats.get("res_norm_count", 0) + int(rn.numel())
                    )

        return delta_a, delta_b, delta_res

    @torch.no_grad()
    def _capture_kernel_audit(
        self,
        *,
        layer_idx: int,
        session: "PhysicalSessionV11",
        is_post_carrier: torch.Tensor,
        local_pos: torch.Tensor,
        q_16: torch.Tensor,
        u_old_16: torch.Tensor,
        u_safe_16: torch.Tensor,
        e_old: torch.Tensor,
        e_safe: torch.Tensor,
        phi_4: torch.Tensor,
    ) -> None:
        assert session.audit_records is not None
        max_n = session.audit_max_records
        if max_n is not None and len(session.audit_records) >= max_n:
            return
        bsz, seq_len = is_post_carrier.shape
        for b in range(bsz):
            ex_id = session.example_ids[b] if session.example_ids is not None else f"row_{b}"
            phex = session.packet.packet_hexes[b]
            # Prefer prompt-end / generation positions first, fallback to last post-carrier position
            p_len = int(session.prompt_lens[b].item())
            cand_ts = [t for t in range(seq_len) if bool(is_post_carrier[b, t].item()) and int(local_pos[b, t].item()) >= p_len - 1]
            if not cand_ts:
                valid_ts = [t for t in range(seq_len) if bool(is_post_carrier[b, t].item())]
                if valid_ts:
                    cand_ts = [valid_ts[-1]]
            for t in cand_ts:
                pos_val = int(local_pos[b, t].item())
                k = (ex_id, layer_idx, pos_val)
                if k in session.audit_seen_keys:
                    continue
                session.audit_seen_keys.add(k)
                session.audit_records.append(
                    {
                        "example_id": ex_id,
                        "layer_idx": int(layer_idx),
                        "pos": pos_val,
                        "packet_hex": phex,
                        "q_16": [float(x) for x in q_16[b, t].detach().cpu().tolist()],
                        "u_old_16": [float(x) for x in u_old_16[b, t].detach().cpu().tolist()],
                        "u_safe_16": [float(x) for x in u_safe_16[b, t].detach().cpu().tolist()],
                        "e_old": float(e_old[b, t].item()),
                        "e_safe": float(e_safe[b, t].item()),
                        "f0": float(phi_4[b, t, 2].item()),
                        "f1": float(phi_4[b, t, 3].item()),
                    }
                )
                if max_n is not None and len(session.audit_records) >= max_n:
                    return


@dataclass
class PhysicalSessionV11:
    packet: DecodedPacketBatchV11
    prompt_lens: torch.Tensor
    left_pad: torch.Tensor
    seq_offset: int = 0
    seq_lengths: torch.Tensor | None = None
    condition: str = "S3"
    use_format_adapter: bool = True
    example_ids: list[str] | None = None
    audit_records: list[dict[str, Any]] | None = None
    audit_max_records: int | None = None
    audit_seen_keys: set[tuple[str, int, int]] = field(default_factory=set)
    qt_sqnorm_accum: list[float] | None = None  # [sum_sqnorm, count]
    gate_delta_stats: dict[str, Any] | None = None
    # Per-layer ephemeral hook state
    pending_delta_a: dict[int, torch.Tensor] = field(default_factory=dict)
    pending_delta_b: dict[int, torch.Tensor] = field(default_factory=dict)
    pending_delta_res: dict[int, torch.Tensor | None] = field(default_factory=dict)
    # Optional live post-nonlinearity gate quantiles recorder
    record_effective_gates: bool = False
    recorded_alpha_vals: list[float] = field(default_factory=list)
    recorded_beta_vals: list[float] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Backbone Inspection & Exact Wrapper
# ---------------------------------------------------------------------------

def locate_text_backbone(lm: nn.Module) -> tuple[nn.Module, nn.ModuleList, Any, nn.Module]:
    base = getattr(lm, "model", lm)
    if hasattr(base, "language_model") and hasattr(base.language_model, "layers"):
        tm = base.language_model
    elif hasattr(base, "layers"):
        tm = base
    else:
        raise AttributeError(f"Could not locate decoder layers on {type(lm)}")
    cfg = getattr(tm, "config", None) or getattr(getattr(lm, "config", None), "text_config", None) or getattr(lm, "config")
    norm = getattr(tm, "norm", None) or getattr(tm, "final_layernorm", None)
    assert norm is not None, "Could not locate final RMSNorm"
    return tm, tm.layers, cfg, norm


def inspect_gdn_layer(gdn_mod: nn.Module) -> dict[str, Any]:
    if hasattr(gdn_mod, "in_proj_a") and hasattr(gdn_mod, "in_proj_b"):
        return {
            "layout": "separate_a_b",
            "h_alpha": int(gdn_mod.in_proj_a.out_features),
            "h_beta": int(gdn_mod.in_proj_b.out_features),
            "in_features": int(gdn_mod.in_proj_a.in_features),
            "dtype": str(gdn_mod.in_proj_a.weight.dtype),
        }
    if hasattr(gdn_mod, "in_proj_ba"):
        tot = int(gdn_mod.in_proj_ba.out_features)
        return {
            "layout": "fused_ba",
            "h_alpha": tot // 2,
            "h_beta": tot // 2,
            "in_features": int(gdn_mod.in_proj_ba.in_features),
            "dtype": str(gdn_mod.in_proj_ba.weight.dtype),
        }
    raise AttributeError(f"Unrecognized GDN layout on {type(gdn_mod)}")


class _StopEarlyForward(Exception):
    pass


class Stage11QwenWrapper:
    """Frozen Qwen/Qwen3.5-4B wrapper supporting Tiers 0/1/2 + frozen shared format adapter."""

    def __init__(
        self,
        lm: nn.Module,
        tokenizer: Any,
        device: torch.device,
        dtype: torch.dtype,
        model_meta: Mapping[str, Any],
        *,
        is_mock: bool = False,
        seed: int = 20261203,
    ) -> None:
        self.lm = lm
        self.tokenizer = tokenizer
        self.device = device
        self.dtype = dtype
        self.model_meta = dict(model_meta)
        self.is_mock = bool(is_mock)

        # 100% frozen backbone
        self.lm.eval()
        for p in self.lm.parameters():
            p.requires_grad_(False)

        self.text_model, self.layers, self.text_cfg, self.final_norm = locate_text_backbone(lm)
        self.num_layers = int(len(self.layers))
        self.hidden_size = int(getattr(self.text_cfg, "hidden_size"))
        self.layer_types = list(getattr(self.text_cfg, "layer_types", ["linear_attention"] * self.num_layers))
        self.lm_head = lm.lm_head if hasattr(lm, "lm_head") else lm.get_output_embeddings()
        self.carrier_token_ids = build_fixed_carrier_ids(tokenizer)
        self._is_mrope = bool(model_meta.get("is_mrope", False))
        self._active_session: PhysicalSessionV11 | None = None

        if not self.is_mock:
            # Strict Astra architecture assertions on real Qwen/Qwen3.5-4B
            assert self.num_layers == PINNED_QWEN_4B["expected_num_layers"], f"num_layers={self.num_layers}"
            assert self.hidden_size == PINNED_QWEN_4B["expected_hidden_size"], f"hidden_size={self.hidden_size}"
            self.tier_layers = dict(TIER_LAYERS)
            self.format_layer_idx = FORMAT_ADAPTER_LAYER_IDX
            self.earliest_phys_layer_idx = EARLIEST_PHYSICAL_LAYER_IDX
            for l_idx in (14, 22, 30):
                assert self.layer_types[l_idx] == "linear_attention", f"Layer {l_idx} is {self.layer_types[l_idx]}, not GDN!"
                spec = inspect_gdn_layer(self.layers[l_idx].linear_attn)
                assert spec["h_alpha"] == PINNED_QWEN_4B["expected_h_alpha"], f"L{l_idx} h_alpha={spec['h_alpha']}"
                assert spec["h_beta"] == PINNED_QWEN_4B["expected_h_beta"], f"L{l_idx} h_beta={spec['h_beta']}"
            self.h_alpha = PINNED_QWEN_4B["expected_h_alpha"]
            self.h_beta = PINNED_QWEN_4B["expected_h_beta"]
        else:
            # Mock 6-layer layout: GDN layers at [0, 1, 2, 4, 5] -> select {2} and {2, 4, 5}
            self.tier_layers = {"tier0": (2,), "tier1": (2, 4, 5), "tier2": (2, 4, 5)}
            self.format_layer_idx = 5
            self.earliest_phys_layer_idx = 2
            spec = inspect_gdn_layer(self.layers[2].linear_attn)
            self.h_alpha = int(spec["h_alpha"])
            self.h_beta = int(spec["h_beta"])

        self.gdn_specs: dict[int, dict[str, Any]] = {}
        for l_idx in set(self.tier_layers["tier2"]):
            self.gdn_specs[l_idx] = inspect_gdn_layer(self.layers[l_idx].linear_attn)

        self.format_adapter = FormatAdapterRank2(
            hidden_size=self.hidden_size, rank=FORMAT_ADAPTER_RANK, seed=seed
        ).to(device=self.device)
        self.bridge: Stage11PhysicalBridge | None = None

    def set_tier_bridge(
        self,
        tier: str,
        *,
        seed: int = 20261203,
        init_p_scale: float = 0.25,
        init_m_energy_std: float = 0.15,
        init_m_flag_std: float = 0.15,
    ) -> Stage11PhysicalBridge:
        assert tier in ("tier0", "tier1", "tier2")
        bridge = Stage11PhysicalBridge(
            tier=tier,
            hidden_size=self.hidden_size,
            h_alpha=self.h_alpha,
            h_beta=self.h_beta,
            active_layers=self.tier_layers[tier],
            use_residual=(tier == "tier2"),
            seed=seed,
            init_p_scale=init_p_scale,
            init_m_energy_std=init_m_energy_std,
            init_m_flag_std=init_m_flag_std,
        ).to(device=self.device)
        self.bridge = bridge
        return bridge

    def audit_whitelist(self, tier: str) -> dict[str, Any]:
        """Exact parameter-name, shape, and total whitelist count verification."""
        assert self.bridge is not None and self.bridge.tier == tier
        backbone_trainable = [n for n, p in self.lm.named_parameters() if p.requires_grad]
        assert len(backbone_trainable) == 0, f"Backbone trainable leak: {backbone_trainable[:5]}"
        backbone_total = sum(int(p.numel()) for p in self.lm.parameters())

        entries: list[dict[str, Any]] = []
        p_cnt = int(self.bridge.P.numel())
        m_cnt = 0
        r_cnt = 0
        for name, p in self.bridge.named_parameters():
            entries.append(
                {
                    "name": f"bridge.{name}",
                    "shape": list(p.shape),
                    "numel": int(p.numel()),
                    "dtype": str(p.dtype),
                    "requires_grad": bool(p.requires_grad),
                }
            )
            if name.startswith("M_alpha.") or name.startswith("M_beta."):
                m_cnt += int(p.numel())
            elif name.startswith("R_res."):
                r_cnt += int(p.numel())
        fmt_cnt = 0
        for name, p in self.format_adapter.named_parameters():
            fmt_cnt += int(p.numel())
            entries.append(
                {
                    "name": f"format_adapter.{name}",
                    "shape": list(p.shape),
                    "numel": int(p.numel()),
                    "dtype": str(p.dtype),
                    "requires_grad": bool(p.requires_grad),
                }
            )
        total = p_cnt + m_cnt + r_cnt + fmt_cnt
        n_layers_act = len(self.tier_layers[tier])
        exp_p = QUERY_REAL_DIM * self.hidden_size
        exp_m = n_layers_act * PHI_DIM * (self.h_alpha + self.h_beta)
        exp_r = (n_layers_act * PHI_DIM * self.hidden_size) if (tier == "tier2") else 0
        exp_fmt = 2 * FORMAT_ADAPTER_RANK * self.hidden_size
        exp_total = exp_p + exp_m + exp_r + exp_fmt
        assert (p_cnt, m_cnt, r_cnt, fmt_cnt, total) == (exp_p, exp_m, exp_r, exp_fmt, exp_total), (
            f"Whitelist count mismatch for {tier}: got {(p_cnt, m_cnt, r_cnt, fmt_cnt, total)} "
            f"vs expected {(exp_p, exp_m, exp_r, exp_fmt, exp_total)}"
        )
        if not self.is_mock:
            hard_expected = {"tier0": 51456, "tier1": 51968, "tier2": 82688}[tier]
            assert total == hard_expected, f"Real 4B {tier} total {total} != {hard_expected}"
            assert total <= 82688
        return {
            "tier": tier,
            "active_layers": list(self.tier_layers[tier]),
            "format_layer_idx": self.format_layer_idx,
            "backbone_total_params": backbone_total,
            "backbone_trainable_params": 0,
            "query_P_params": p_cnt,
            "gate_M_params": m_cnt,
            "residual_R_params": r_cnt,
            "shared_format_params": fmt_cnt,
            "total_whitelist_params": total,
            "entries": entries,
        }

    # ------------------------------------------------------------------
    # Pure-Text Hard Bypass (Gate 0 Structural Guarantee)
    # ------------------------------------------------------------------

    def forward_pure_text(self, **kwargs: Any) -> Any:
        """Direct native forward with ZERO physical/format hooks registered."""
        assert self._active_session is None, "Cannot call pure-text bypass inside physical_session!"
        return self.lm(**kwargs)

    # ------------------------------------------------------------------
    # Physical Session Hook Manager (Strict Cleanup on Any Exit)
    # ------------------------------------------------------------------

    @contextlib.contextmanager
    def physical_session(self, session: PhysicalSessionV11) -> Iterator[PhysicalSessionV11]:
        if self._active_session is not None:
            raise RuntimeError("Nested physical_session is forbidden")
        self._active_session = session
        handles: list[Any] = []

        active_layers = self.bridge.active_layers if (self.bridge is not None and session.condition != "format_only") else ()
        active_set = set(active_layers)

        try:
            # 1. Physical active GDN layer pre/gate/post hooks
            for l_idx in active_layers:
                layer = self.layers[l_idx]
                gdn = layer.linear_attn
                layout = self.gdn_specs[l_idx]["layout"]

                def _make_pre(li: int):
                    def _pre(_mod: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> None:
                        h_in = args[0] if len(args) > 0 else kwargs["hidden_states"]
                        assert self.bridge is not None
                        da, db, dr = self.bridge.compute_layer_effects(li, h_in, session)
                        session.pending_delta_a[li] = da
                        session.pending_delta_b[li] = db
                        session.pending_delta_res[li] = dr
                    return _pre

                handles.append(layer.register_forward_pre_hook(_make_pre(l_idx), with_kwargs=True))

                if layout == "separate_a_b":
                    def _make_a(li: int, g_mod: nn.Module):
                        def _ha(_m: nn.Module, _a: tuple[Any, ...], out: torch.Tensor) -> torch.Tensor:
                            da = session.pending_delta_a.get(li)
                            if da is None:
                                return out
                            new_a = out + da.to(device=out.device, dtype=out.dtype)
                            if session.record_effective_gates:
                                with torch.no_grad():
                                    a_f = new_a.float()
                                    a_log = g_mod.A_log.float().exp().view(1, 1, -1)
                                    dt_b = g_mod.dt_bias.float().view(1, 1, -1)
                                    alpha = torch.exp(-a_log * F.softplus(a_f + dt_b))
                                    # Record last token position alpha values
                                    session.recorded_alpha_vals.extend(alpha[:, -1, :].reshape(-1).cpu().tolist())
                            return new_a
                        return _ha

                    def _make_b(li: int):
                        def _hb(_m: nn.Module, _a: tuple[Any, ...], out: torch.Tensor) -> torch.Tensor:
                            db = session.pending_delta_b.get(li)
                            if db is None:
                                return out
                            new_b = out + db.to(device=out.device, dtype=out.dtype)
                            if session.record_effective_gates:
                                with torch.no_grad():
                                    beta = torch.sigmoid(new_b.float())
                                    session.recorded_beta_vals.extend(beta[:, -1, :].reshape(-1).cpu().tolist())
                            return new_b
                        return _hb

                    handles.append(gdn.in_proj_a.register_forward_hook(_make_a(l_idx, gdn)))
                    handles.append(gdn.in_proj_b.register_forward_hook(_make_b(l_idx)))
                else:
                    def _make_ba(li: int):
                        def _hba(_m: nn.Module, _a: tuple[Any, ...], out: torch.Tensor) -> torch.Tensor:
                            da = session.pending_delta_a.get(li)
                            db = session.pending_delta_b.get(li)
                            if da is None or db is None:
                                return out
                            return out + torch.cat([db, da], dim=-1).to(device=out.device, dtype=out.dtype)
                        return _hba
                    handles.append(gdn.in_proj_ba.register_forward_hook(_make_ba(l_idx)))

                # Post-hook: add physical residual R_l @ phi_{l,t} (Tier 2) and, if l_idx == format_layer_idx,
                # add format_adapter(h_native_out) IN PARALLEL from the native layer output!
                def _make_post(li: int, also_fmt: bool):
                    def _post(_mod: nn.Module, _args: tuple[Any, ...], out: Any) -> Any:
                        dr = session.pending_delta_res.pop(li, None)
                        session.pending_delta_a.pop(li, None)
                        session.pending_delta_b.pop(li, None)
                        is_tup = isinstance(out, tuple)
                        h_nat = out[0] if is_tup else out
                        delta_total: torch.Tensor | None = None
                        if also_fmt and session.use_format_adapter:
                            delta_total = self.format_adapter(h_nat)
                        if dr is not None:
                            delta_total = dr if delta_total is None else (delta_total + dr)
                        if delta_total is None:
                            return out
                        h_new = h_nat + delta_total.to(device=h_nat.device, dtype=h_nat.dtype)
                        return (h_new,) + out[1:] if is_tup else h_new
                    return _post

                handles.append(
                    layer.register_forward_hook(_make_post(l_idx, also_fmt=(l_idx == self.format_layer_idx)))
                )

            # 2. If format_layer_idx is NOT in active_layers (e.g. Tier 0 or format_only pretraining),
            # attach standalone format hook on Layer 30 native output
            if (self.format_layer_idx not in active_set) and session.use_format_adapter:
                fmt_layer = self.layers[self.format_layer_idx]

                def _fmt_post(_mod: nn.Module, _args: tuple[Any, ...], out: Any) -> Any:
                    is_tup = isinstance(out, tuple)
                    h_nat = out[0] if is_tup else out
                    d_fmt = self.format_adapter(h_nat)
                    h_new = h_nat + d_fmt.to(device=h_nat.device, dtype=h_nat.dtype)
                    return (h_new,) + out[1:] if is_tup else h_new

                handles.append(fmt_layer.register_forward_hook(_fmt_post))

            yield session
        finally:
            for h in handles:
                h.remove()
            session.pending_delta_a.clear()
            session.pending_delta_b.clear()
            session.pending_delta_res.clear()
            self._active_session = None

    # ------------------------------------------------------------------
    # Exact Pre-Layer-14 Cached Tail Path (Intervention-Independent Prefix Cache)
    # ------------------------------------------------------------------

    def _prepare_tail_masks_and_rope(
        self, attn_2d: torch.Tensor, sample_h: torch.Tensor
    ) -> tuple[dict[str, Any], Any, torch.Tensor]:
        bsz, seq_len = attn_2d.shape
        device = sample_h.device
        if self._is_mrope:
            from transformers.masking_utils import create_causal_mask
            from transformers.models.qwen3_5.modeling_qwen3_5 import create_recurrent_attention_mask

            ck = "cache" if "cache" in inspect.signature(create_causal_mask).parameters else "past_key_values"
            pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).view(1, 1, -1).expand(4, bsz, -1)
            text_pos = pos_ids[0]
            rope_pos = pos_ids[1:]
            mk = {
                "config": self.text_cfg,
                "inputs_embeds": sample_h,
                "attention_mask": attn_2d,
                ck: None,
                "position_ids": text_pos,
            }
            def _call_mask(fn: Any) -> Any:
                sig = inspect.signature(fn).parameters
                if any(p.kind == inspect.Parameter.VAR_KEYWORD for p in sig.values()):
                    return fn(**mk)
                return fn(**{k: v for k, v in mk.items() if k in sig})
            masks = {
                "full_attention": _call_mask(create_causal_mask),
                "linear_attention": _call_mask(create_recurrent_attention_mask),
            }
            pos_emb = self.text_model.rotary_emb(sample_h, rope_pos)
            return masks, pos_emb, text_pos
        pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).unsqueeze(0).expand(bsz, -1)
        return {"full_attention": attn_2d, "linear_attention": attn_2d}, None, pos_ids

    @torch.no_grad()
    def extract_pre_earliest_hidden(self, input_ids: torch.Tensor, attention_mask: torch.Tensor) -> torch.Tensor:
        """Run frozen layers 0..earliest_phys_layer_idx-1 ONCE (intervention-independent)."""
        assert self._active_session is None
        captured: dict[str, torch.Tensor] = {}

        def _cap(_m: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> None:
            h = args[0] if len(args) > 0 else kwargs["hidden_states"]
            captured["h"] = h.detach()
            raise _StopEarlyForward()

        handle = self.layers[self.earliest_phys_layer_idx].register_forward_pre_hook(_cap, with_kwargs=True)
        try:
            try:
                self.lm(input_ids=input_ids, attention_mask=attention_mask, use_cache=False)
            except _StopEarlyForward:
                pass
        finally:
            handle.remove()
        assert "h" in captured
        return captured["h"]

    def forward_tail_from_earliest(
        self,
        h_pre: torch.Tensor,
        attention_mask: torch.Tensor,
        session: PhysicalSessionV11,
        *,
        use_grad_ckpt: bool = False,
        grad_ckpt_stride: int = 2,
    ) -> torch.Tensor:
        """Run layers[earliest_phys_layer_idx .. L-1] + final_norm inside physical_session."""
        masks, pos_emb, text_pos = self._prepare_tail_masks_and_rope(attention_mask, h_pre)
        lk = (
            "cache"
            if "cache" in inspect.signature(self.layers[self.earliest_phys_layer_idx].forward).parameters
            else "past_key_values"
        )

        def _run_layer(abs_i: int, x_in: torch.Tensor) -> torch.Tensor:
            layer = self.layers[abs_i]
            if self._is_mrope:
                lkw = {
                    "position_embeddings": pos_emb,
                    "attention_mask": masks[self.layer_types[abs_i]],
                    "position_ids": text_pos,
                    lk: None,
                    "use_cache": False,
                }
                out = layer(x_in, **lkw)
            else:
                out = layer(x_in, attention_mask=attention_mask)
            return out[0] if isinstance(out, tuple) else out

        active_layers = self.bridge.active_layers if (self.bridge is not None and session.condition != "format_only") else ()
        hooked_layers = set(active_layers)
        if session.use_format_adapter:
            hooked_layers.add(self.format_layer_idx)

        with self.physical_session(session):
            h = _run_layer(self.earliest_phys_layer_idx, h_pre)
            for abs_i in range(self.earliest_phys_layer_idx + 1, self.num_layers):
                do_ckpt = (
                    use_grad_ckpt
                    and grad_ckpt_stride > 0
                    and (abs_i not in hooked_layers)
                    and ((abs_i - self.earliest_phys_layer_idx) % grad_ckpt_stride == 0)
                    and torch.is_grad_enabled()
                    and h.requires_grad
                )
                if do_ckpt:
                    from torch.utils.checkpoint import checkpoint as grad_ckpt
                    h = grad_ckpt(lambda x_in, ai=abs_i: _run_layer(ai, x_in), h, use_reentrant=False)
                else:
                    h = _run_layer(abs_i, h)
        return self.final_norm(h)

    # ------------------------------------------------------------------
    # Free-Running Greedy Generation (Length-Bucketed, Zero Left-Padding)
    # ------------------------------------------------------------------

    @torch.inference_mode()
    def greedy_generate_batch(
        self,
        prompts_wrapped: Sequence[str],
        *,
        packet_hexes: Sequence[str],
        flag_rms: tuple[float, float],
        condition: str = "S3",
        use_format_adapter: bool = True,
        max_new_tokens: int = MAX_NEW_TOKENS,
        use_cache: bool = False,
        max_bucket_bs: int = 32,
        example_ids: Sequence[str] | None = None,
        audit_records: list[dict[str, Any]] | None = None,
        audit_max_records: int | None = None,
        return_first_step_logits: bool = False,
    ) -> tuple[list[dict[str, Any]], list[torch.Tensor] | None]:
        """Exact free-running greedy generation inside physical_session (length-bucketed, zero pad)."""
        n = len(prompts_wrapped)
        results: list[dict[str, Any]] = [{} for _ in range(n)]
        first_logits: list[torch.Tensor] | None = [torch.empty(0) for _ in range(n)] if return_first_step_logits else None

        eos_ids: set[int] = set()
        newline_ids: set[int] = set()
        if self.tokenizer is not None:
            eid = getattr(self.tokenizer, "eos_token_id", None)
            if isinstance(eid, (list, tuple)):
                eos_ids.update(int(x) for x in eid)
            elif eid is not None:
                eos_ids.add(int(eid))
            nl = self.tokenizer.encode("\n", add_special_tokens=False)
            if len(nl) == 1:
                newline_ids.add(int(nl[0]))

        encoded_prompts: list[list[int]] = []
        prefix = list(self.carrier_token_ids)
        for p in prompts_wrapped:
            if self.tokenizer is not None:
                p_ids = self.tokenizer.encode(p, add_special_tokens=False)
            else:
                p_ids = [20 + (ord(c) % 60) for c in p[:24]]
            full_p = prefix + p_ids
            assert len(full_p) + max_new_tokens <= MAX_CTX_TOKENS, (
                f"Context cap exceeded: {len(full_p)} + {max_new_tokens} > {MAX_CTX_TOKENS}"
            )
            encoded_prompts.append(full_p)

        buckets: dict[int, list[int]] = {}
        for idx, seq in enumerate(encoded_prompts):
            buckets.setdefault(len(seq), []).append(idx)

        lm_has_cpos = "cache_position" in inspect.signature(self.lm.forward).parameters

        for seq_len in sorted(buckets.keys()):
            indices = buckets[seq_len]
            for c0 in range(0, len(indices), max_bucket_bs):
                sub_idx = indices[c0 : c0 + max_bucket_bs]
                bsz = len(sub_idx)
                input_ids = torch.tensor([encoded_prompts[i] for i in sub_idx], device=self.device, dtype=torch.long)
                attn_mask = torch.ones((bsz, seq_len), device=self.device, dtype=torch.long)
                pkt_batch = decode_packet_hex_batch_v11([packet_hexes[i] for i in sub_idx], flag_rms, device=self.device)
                sub_ex_ids = [str(example_ids[i]) for i in sub_idx] if example_ids is not None else None

                session = PhysicalSessionV11(
                    packet=pkt_batch,
                    prompt_lens=torch.full((bsz,), seq_len, device=self.device, dtype=torch.long),
                    left_pad=torch.zeros((bsz,), device=self.device, dtype=torch.long),
                    seq_offset=0,
                    seq_lengths=None,
                    condition=condition,
                    use_format_adapter=use_format_adapter,
                    example_ids=sub_ex_ids,
                    audit_records=audit_records,
                    audit_max_records=audit_max_records,
                )

                gen_tokens: list[list[int]] = [[] for _ in range(bsz)]
                finished = [False] * bsz
                past = None
                cur_ids = input_ids
                cur_attn = attn_mask

                with self.physical_session(session):
                    for step_k in range(max_new_tokens):
                        if use_cache:
                            session.seq_offset = 0 if step_k == 0 else (seq_len + step_k - 1)
                            cpos = (
                                torch.arange(0, seq_len, device=self.device, dtype=torch.long)
                                if step_k == 0
                                else torch.tensor([seq_len + step_k - 1], device=self.device, dtype=torch.long)
                            )
                            lkw: dict[str, Any] = {
                                "input_ids": cur_ids,
                                "attention_mask": cur_attn,
                                "past_key_values": past,
                                "use_cache": True,
                            }
                            if lm_has_cpos:
                                lkw["cache_position"] = cpos
                            out = self.lm(**lkw)
                            past = out.past_key_values
                        else:
                            session.seq_offset = 0
                            out = self.lm(input_ids=cur_ids, attention_mask=cur_attn, use_cache=False)

                        step_logits = out.logits[:, -1, :]
                        if step_k == 0 and first_logits is not None:
                            sl_cpu = step_logits.detach().cpu()
                            for bi, orig_i in enumerate(sub_idx):
                                first_logits[orig_i] = sl_cpu[bi]

                        next_tok = torch.argmax(step_logits, dim=-1)
                        next_list = next_tok.detach().cpu().tolist()
                        for bi, tid in enumerate(next_list):
                            if not finished[bi]:
                                gen_tokens[bi].append(int(tid))
                                if tid in eos_ids or tid in newline_ids:
                                    finished[bi] = True
                                elif self.tokenizer is not None and "\n" in self.tokenizer.decode([tid]):
                                    finished[bi] = True
                        if all(finished):
                            break
                        if use_cache:
                            cur_ids = next_tok.unsqueeze(1)
                            cur_attn = torch.cat(
                                [cur_attn, torch.ones((bsz, 1), device=self.device, dtype=torch.long)], dim=1
                            )
                        else:
                            cur_ids = torch.cat([cur_ids, next_tok.unsqueeze(1)], dim=1)
                            cur_attn = torch.ones_like(cur_ids)

                for bi, orig_idx in enumerate(sub_idx):
                    toks = gen_tokens[bi]
                    text = self.tokenizer.decode(toks, skip_special_tokens=True) if self.tokenizer is not None else " ".join(str(t) for t in toks)
                    first_line = text.splitlines()[0].strip() if text.splitlines() else text.strip()
                    results[orig_idx] = {
                        "raw_output": first_line,
                        "full_decoded": text,
                        "token_ids": toks,
                        "prompt_len": seq_len,
                    }

        return results, first_logits


# ---------------------------------------------------------------------------
# Gate 0 Exact Bitwise Pure-Text Reference & Verification Engine
# ---------------------------------------------------------------------------

@torch.inference_mode()
def exact_kl_fp32(logits_base: torch.Tensor, logits_pert: torch.Tensor) -> torch.Tensor:
    lb = logits_base.float()
    lp = logits_pert.float()
    log_pb = F.log_softmax(lb, dim=-1)
    log_pp = F.log_softmax(lp, dim=-1)
    pb = torch.exp(log_pb)
    return torch.clamp((pb * (log_pb - log_pp)).sum(dim=-1), min=0.0)


@torch.inference_mode()
def capture_native_gate0_reference(
    wrapper: Stage11QwenWrapper,
    gate0_rows: Sequence[Mapping[str, Any]],
    *,
    decode_steps: int = 8,
) -> list[dict[str, Any]]:
    """Run unmodified native model on Gate 0 rows (honoring reset_cache & continuations) and hash exact logits."""
    assert wrapper._active_session is None
    lm_has_cpos = "cache_position" in inspect.signature(wrapper.lm.forward).parameters
    past = None
    seen_len = 0
    refs: list[dict[str, Any]] = []

    for row in gate0_rows:
        prompt = str(row["prompt"])
        reset_cache = bool(row.get("reset_cache", True))
        if reset_cache:
            past = None
            seen_len = 0
        if wrapper.tokenizer is not None:
            p_ids = wrapper.tokenizer.encode(prompt, add_special_tokens=False) or [int(wrapper.tokenizer.eos_token_id or 0)]
        else:
            p_ids = [20 + (ord(c) % 60) for c in prompt[:24]]

        inp = torch.tensor([p_ids], device=wrapper.device, dtype=torch.long)
        t_cur = inp.shape[1]
        attn = torch.ones((1, seen_len + t_cur), device=wrapper.device, dtype=torch.long)
        cpos = torch.arange(seen_len, seen_len + t_cur, device=wrapper.device, dtype=torch.long)
        kw: dict[str, Any] = {"input_ids": inp, "attention_mask": attn, "past_key_values": past, "use_cache": True}
        if lm_has_cpos:
            kw["cache_position"] = cpos
        out = wrapper.lm(**kw)
        past = out.past_key_values
        seen_len += t_cur

        prefill_logits = out.logits.detach()
        assert torch.isfinite(prefill_logits).all(), "Non-finite native prefill logits"
        # Store exact raw bit patterns via uint16 view (BF16) or uint32 view (FP32) + SHA-256 + tokens
        import hashlib
        pf_bytes = prefill_logits.contiguous().cpu().view(torch.uint8).numpy().tobytes()
        pf_sha = hashlib.sha256(pf_bytes).hexdigest()

        tok = torch.argmax(prefill_logits[:, -1, :], dim=-1)
        gen_toks = [int(tok.item())]
        dec_shas: list[str] = []
        cur = tok.unsqueeze(1)
        for _ in range(max(1, decode_steps - 1)):
            cpos_s = torch.tensor([seen_len], device=wrapper.device, dtype=torch.long)
            seen_len += 1
            an = torch.ones((1, seen_len), device=wrapper.device, dtype=torch.long)
            dkw: dict[str, Any] = {"input_ids": cur, "attention_mask": an, "past_key_values": past, "use_cache": True}
            if lm_has_cpos:
                dkw["cache_position"] = cpos_s
            dout = wrapper.lm(**dkw)
            past = dout.past_key_values
            dl = dout.logits.detach()
            assert torch.isfinite(dl).all(), "Non-finite native decode logits"
            dec_shas.append(hashlib.sha256(dl.contiguous().cpu().view(torch.uint8).numpy().tobytes()).hexdigest())
            tok = torch.argmax(dl[:, -1, :], dim=-1)
            gen_toks.append(int(tok.item()))
            cur = tok.unsqueeze(1)

        refs.append(
            {
                "prompt": prompt,
                "reset_cache": reset_cache,
                "p_ids": p_ids,
                "prefill_len": int(t_cur),
                "prefill_sha256": pf_sha,
                "decode_sha256s": dec_shas,
                "gen_tokens": gen_toks,
            }
        )
    return refs


@torch.inference_mode()
def verify_gate0_bypass_against_reference(
    wrapper: Stage11QwenWrapper,
    native_refs: Sequence[Mapping[str, Any]],
    *,
    probe_physical_row: Mapping[str, Any],
    flag_rms: tuple[float, float],
    decode_steps: int = 8,
) -> dict[str, Any]:
    """Exit a live physical session, then run wrapper pure-text bypass on all Gate 0 rows and verify bit-exact match."""
    import hashlib

    t0 = time.perf_counter()
    # Explicitly run and exit a live physical session first to prove zero hook/state residue
    _, _ = wrapper.greedy_generate_batch(
        [format_physical_prompt(str(probe_physical_row["prompt"]))],
        packet_hexes=[str(probe_physical_row["packet_hex"])],
        flag_rms=flag_rms,
        condition="S3",
        use_format_adapter=True,
        max_new_tokens=2,
        use_cache=False,
    )
    assert wrapper._active_session is None

    lm_has_cpos = "cache_position" in inspect.signature(wrapper.lm.forward).parameters
    past = None
    seen_len = 0
    prefill_all_eq = True
    decode_all_eq = True
    tokens_all_eq = True
    finite_all = True
    max_abs_diff = 0.0
    kl_vals: list[float] = []
    cache_resets = 0
    multiturn_cont = 0
    total_prefill_pos = 0
    total_decode_steps = 0

    for ref in native_refs:
        if bool(ref["reset_cache"]):
            past = None
            seen_len = 0
            cache_resets += 1
        else:
            multiturn_cont += 1
        p_ids = list(ref["p_ids"])
        inp = torch.tensor([p_ids], device=wrapper.device, dtype=torch.long)
        t_cur = inp.shape[1]
        attn = torch.ones((1, seen_len + t_cur), device=wrapper.device, dtype=torch.long)
        cpos = torch.arange(seen_len, seen_len + t_cur, device=wrapper.device, dtype=torch.long)
        kw: dict[str, Any] = {"input_ids": inp, "attention_mask": attn, "past_key_values": past, "use_cache": True}
        if lm_has_cpos:
            kw["cache_position"] = cpos
        out = wrapper.forward_pure_text(**kw)
        past = out.past_key_values
        seen_len += t_cur
        pl = out.logits.detach()
        if not bool(torch.isfinite(pl).all().item()):
            finite_all = False
        pf_sha = hashlib.sha256(pl.contiguous().cpu().view(torch.uint8).numpy().tobytes()).hexdigest()
        if pf_sha != ref["prefill_sha256"]:
            prefill_all_eq = False
            max_abs_diff = max(max_abs_diff, 1.0)
            kl_vals.append(1.0)
        else:
            kl_vals.extend([0.0] * int(t_cur))
        total_prefill_pos += int(t_cur)

        tok = torch.argmax(pl[:, -1, :], dim=-1)
        gen_toks = [int(tok.item())]
        cur = tok.unsqueeze(1)
        for s_idx in range(max(1, decode_steps - 1)):
            cpos_s = torch.tensor([seen_len], device=wrapper.device, dtype=torch.long)
            seen_len += 1
            an = torch.ones((1, seen_len), device=wrapper.device, dtype=torch.long)
            dkw: dict[str, Any] = {"input_ids": cur, "attention_mask": an, "past_key_values": past, "use_cache": True}
            if lm_has_cpos:
                dkw["cache_position"] = cpos_s
            dout = wrapper.forward_pure_text(**dkw)
            past = dout.past_key_values
            dl = dout.logits.detach()
            if not bool(torch.isfinite(dl).all().item()):
                finite_all = False
            d_sha = hashlib.sha256(dl.contiguous().cpu().view(torch.uint8).numpy().tobytes()).hexdigest()
            if d_sha != ref["decode_sha256s"][s_idx]:
                decode_all_eq = False
                max_abs_diff = max(max_abs_diff, 1.0)
                kl_vals.append(1.0)
            else:
                kl_vals.append(0.0)
            tok = torch.argmax(dl[:, -1, :], dim=-1)
            gen_toks.append(int(tok.item()))
            cur = tok.unsqueeze(1)
            total_decode_steps += 1

        if gen_toks != list(ref["gen_tokens"]):
            tokens_all_eq = False

    max_kl = float(max(kl_vals)) if kl_vals else 0.0
    mean_kl = float(sum(kl_vals) / len(kl_vals)) if kl_vals else 0.0
    passed = bool(
        finite_all
        and prefill_all_eq
        and decode_all_eq
        and tokens_all_eq
        and max_abs_diff == 0.0
        and max_kl == 0.0
        and mean_kl == 0.0
    )
    return {
        "n_rows": int(len(native_refs)),
        "cache_resets": int(cache_resets),
        "multiturn_continuations": int(multiturn_cont),
        "total_prefill_positions": int(total_prefill_pos),
        "total_decode_steps": int(total_decode_steps),
        "all_finite": bool(finite_all),
        "prefill_logits_bitwise_equal": bool(prefill_all_eq),
        "decode_logits_bitwise_equal": bool(decode_all_eq),
        "tokens_exact_equal": bool(tokens_all_eq),
        "max_abs_logit_diff": float(max_abs_diff),
        "max_kl_nat": float(max_kl),
        "mean_kl_nat": float(mean_kl),
        "gate0_pass": passed,
        "wall_s": round(time.perf_counter() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Model Loader (Real Qwen/Qwen3.5-4B BF16 & Mock-Tiny CPU Self-Test)
# ---------------------------------------------------------------------------

def load_stage11_wrapper(*, mock_tiny: bool = False, seed: int = 20261203, dtype_str: str = "bf16") -> Stage11QwenWrapper:
    if mock_tiny:
        import model_bridge as mb10
        w10 = mb10.load_qwen35_4b_wrapper(mock_tiny=True, seed=seed)
        return Stage11QwenWrapper(
            lm=w10.lm,
            tokenizer=w10.tokenizer,
            device=w10.device,
            dtype=w10.dtype,
            model_meta=w10.model_meta,
            is_mock=True,
            seed=seed,
        )

    import gc
    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration

    t0 = time.perf_counter()
    model_id = PINNED_QWEN_4B["model_id"]
    rev = PINNED_QWEN_4B["revision"]
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    if device.type != "cuda":
        dtype = torch.float32
    elif dtype_str == "fp16":
        dtype = torch.float16
    elif dtype_str == "bf16":
        dtype = torch.bfloat16
    else:
        dtype = torch.bfloat16 if torch.cuda.is_bf16_supported() else torch.float16

    tokenizer = AutoTokenizer.from_pretrained(model_id, revision=rev, trust_remote_code=False)
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0
    try:
        lm = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=rev,
            dtype=dtype,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    except TypeError:
        lm = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id,
            revision=rev,
            torch_dtype=dtype,
            low_cpu_mem_usage=True,
            trust_remote_code=False,
        )
    # Drop vision encoder to free ~1.0 GB VRAM & RAM (text-only Stage 11; Stage 10 verified bit-exact Gate 0)
    if hasattr(lm, "model") and hasattr(lm.model, "visual"):
        lm.model.visual = None
    if hasattr(lm, "visual"):
        lm.visual = None
    gc.collect()
    lm = lm.to(device=device, dtype=dtype)
    lm.eval()

    # Realistic 64-token finite logits check on chosen dtype (critical for T4 FP16!)
    with torch.inference_mode():
        probe_text = format_physical_prompt("Task P1: inspect physical record state and answer strictly in format S1:HI ANS:YES or S1:LO ANS:NO.")
        probe_ids = tokenizer.encode(probe_text, add_special_tokens=False)
        test_ids = torch.tensor([probe_ids[:64]], device=device, dtype=torch.long)
        test_lg = lm(input_ids=test_ids, use_cache=False).logits
        if not bool(torch.isfinite(test_lg).all().item()):
            if dtype == torch.float16:
                print("[Stage11] WARNING: FP16 forward produced non-finite logits on this GPU; falling back to software BF16!", flush=True)
                dtype = torch.bfloat16
                lm = lm.to(dtype=dtype)
                test_lg2 = lm(input_ids=test_ids, use_cache=False).logits
                assert bool(torch.isfinite(test_lg2).all().item()), "BF16 fallback also non-finite!"
            else:
                raise RuntimeError(f"Non-finite logits under dtype={dtype}")

    gpu_name = torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu"
    vram_gb = round(torch.cuda.get_device_properties(0).total_memory / (1024**3), 2) if device.type == "cuda" else 0.0
    import transformers
    meta = {
        "model_id": model_id,
        "revision": rev,
        "dtype": str(dtype).replace("torch.", ""),
        "requested_dtype": dtype_str,
        "native_bf16_supported": bool(torch.cuda.is_bf16_supported()) if device.type == "cuda" else False,
        "gpu_name": gpu_name,
        "vram_gb": vram_gb,
        "torch_version": torch.__version__,
        "cuda_version": str(torch.version.cuda),
        "transformers_version": transformers.__version__,
        "is_mrope": True,
        "load_wall_s": round(time.perf_counter() - t0, 3),
    }
    return Stage11QwenWrapper(
        lm=lm,
        tokenizer=tokenizer,
        device=device,
        dtype=dtype,
        model_meta=meta,
        is_mock=False,
        seed=seed,
    )
