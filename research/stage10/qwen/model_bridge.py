"""EM-FloatFormer 2.0 Architecture on Qwen/Qwen3.5-4B (BF16).

Implements Astra Section 3.1 exact specification:
  - Frozen backbone (embeddings, all decoder layers, RMSNorms, LM head).
  - Median Gated-DeltaNet block selected strictly from config depth order
    (shallower median when count is even; never selected on test metrics).
  - 8 fixed natural-language carrier slots (identical native tokens, embeddings,
    positions, and causal mask across all slotted arms; slot j -> basis probe e_j).
  - Internal dynamic read port at fixed prefix-determined step positions:
      q_t = unpack_C(P * RMSNorm(h_t)) in C^8,   P in R^{16 x hidden_size}
      u_t = (W_old * q_t, W_safe * q_t) in C^16  (executed inside forward pass)
      gate_input_34 = [u_real_32, flags_0 / 255.0, flags_1 / 255.0]
      delta_a = M_alpha * gate_input_34   -> added to native alpha gate preactivation ONLY
      delta_b = M_beta  * gate_input_34   -> added to native beta  gate preactivation ONLY
  - Strict isolation: zero direct physical input or patches to z_t, v_t, Q/K, or
    any other layer; exact trainable count = 16 * hidden_size + 34 * (H_alpha + H_beta).
  - Pure-text bypass: when no physical session is active, zero hooks are attached
    and execution takes the 100% unmodified native model path (bit-exact logits &
    tokens, KL == 0.000000 nat).
"""
from __future__ import annotations

import contextlib
import gc
import inspect
import json
import math
import re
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
_STAGE10_COMMON = _THIS_DIR.parent / "common"
for _p in (str(_STAGE10_COMMON), str(_THIS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import contracts  # noqa: E402


PINNED_QWEN_4B: dict[str, Any] = {
    "model_id": "Qwen/Qwen3.5-4B",
    "revision": "851bf6e806efd8d0a36b00ddf55e13ccb7b8cd0a",
    "expected_hidden_size": 2560,
    "expected_num_layers": 32,
}

NUM_CARRIER_SLOTS = 8
MAX_CTX_TOKENS = 128
MAX_NEW_TOKENS = 24
PROMPT_WRAPPER_PREFIX = "<|im_start|>user\n"
PROMPT_WRAPPER_SUFFIX = (
    "\nReply ONLY two tokens: S1:value ANS:value (HI LO A B SAFE OLD; YES NO A B).<|im_end|>\n"
    "<|im_start|>assistant\n<think>\n\n</think>\n"
)

_PUBLIC_STEP_VALUES = frozenset(
    {"HI", "LO", "A", "B", "SAFE", "OLD", "MIX", "DIFF", "QMIX", "KEEP", "SWAP", "YES", "NO"}
)
_COMPLETED_FIELD_RE = re.compile(r"\b(?:S[1-4]|ANS):([A-Z]+)\b")


# ---------------------------------------------------------------------------
# Public prompt/step helpers (strictly prefix-only, zero future/target access)
# ---------------------------------------------------------------------------

def format_physical_prompt(
    raw_prompt: str,
    prefix: str = PROMPT_WRAPPER_PREFIX,
    suffix: str = PROMPT_WRAPPER_SUFFIX,
) -> str:
    """Wrap raw NL prompt in compact neutral public output-format cue."""
    return f"{prefix}{raw_prompt.strip()}{suffix}"


def infer_step_id_from_prefix_text(gen_prefix: str) -> int:
    """Determine current step index (1-based) strictly from already-generated prefix text."""
    upper = gen_prefix.upper()
    completed = 0
    for m in _COMPLETED_FIELD_RE.finditer(upper):
        if m.group(1) in _PUBLIC_STEP_VALUES:
            completed += 1
    return 1 + completed


def compute_step_ids_for_target_tokens(
    tokenizer: Any,
    target_token_ids: Sequence[int],
) -> list[int]:
    """Compute prefix-only step_id at every dynamic read position for a token sequence.

    Position ``0`` corresponds to ``prompt_end`` (before any target token is emitted,
    hence ``gen_prefix == ""`` -> ``step_id = 1``). Position ``k`` (``1 <= k <= len``)
    corresponds to after ``target_token_ids[:k]`` have been emitted.
    """
    step_ids: list[int] = [1]
    for k in range(1, len(target_token_ids)):
        if tokenizer is not None:
            prefix_txt = tokenizer.decode(list(target_token_ids[:k]), skip_special_tokens=True)
        else:
            prefix_txt = "".join(chr(32 + (int(t) % 90)) for t in target_token_ids[:k])
        step_ids.append(infer_step_id_from_prefix_text(prefix_txt))
    return step_ids


def build_fixed_carrier_ids(tokenizer: Any) -> list[int]:
    """Construct exact 8 fixed neutral native vocabulary token IDs for carrier slots 0..7.

    Identical across ALL slotted arms (`S3`, `A5_erased`, `A5_erased_keep_flags`,
    `A5_swapped`, and all `S3_*` ablations). Encodes zero record ID, answer, or class.
    """
    if tokenizer is None:
        return [10, 11, 12, 13, 14, 15, 16, 17]

    candidate_words = [
        "Channel",
        " state",
        " basis",
        " mode",
        " probe",
        " frame",
        " slot",
        " sync",
        " wave",
        " field",
        " grid",
        " port",
    ]
    special_ids = set(getattr(tokenizer, "all_special_ids", []) or [])
    chosen: list[int] = []
    for w in candidate_words:
        ids = tokenizer.encode(w, add_special_tokens=False)
        if len(ids) == 1 and ids[0] not in special_ids and ids[0] not in chosen:
            chosen.append(int(ids[0]))
            if len(chosen) == NUM_CARRIER_SLOTS:
                break
    if len(chosen) < NUM_CARRIER_SLOTS:
        # Deterministic fallback to distinct printable ASCII single tokens
        for ch in "ABCDEFGHJKLMNPQR":
            ids = tokenizer.encode(ch, add_special_tokens=False)
            if len(ids) == 1 and ids[0] not in special_ids and ids[0] not in chosen:
                chosen.append(int(ids[0]))
                if len(chosen) == NUM_CARRIER_SLOTS:
                    break
    assert len(chosen) == NUM_CARRIER_SLOTS, f"Expected {NUM_CARRIER_SLOTS} carrier tokens, got {len(chosen)}"
    return chosen


# ---------------------------------------------------------------------------
# Packet batch decoding (matches contracts.apply_diagonal_operator bit-for-bit)
# ---------------------------------------------------------------------------

@dataclass
class DecodedPacketBatch:
    w_old_re: torch.Tensor   # (B, 8) float32
    w_old_im: torch.Tensor   # (B, 8) float32
    w_safe_re: torch.Tensor  # (B, 8) float32
    w_safe_im: torch.Tensor  # (B, 8) float32
    flags_f: torch.Tensor    # (B, 2) float32 -> [flags_0 / 255.0, flags_1 / 255.0]
    packet_hexes: list[str]

    def to(self, device: torch.device) -> "DecodedPacketBatch":
        return DecodedPacketBatch(
            w_old_re=self.w_old_re.to(device=device),
            w_old_im=self.w_old_im.to(device=device),
            w_safe_re=self.w_safe_re.to(device=device),
            w_safe_im=self.w_safe_im.to(device=device),
            flags_f=self.flags_f.to(device=device),
            packet_hexes=self.packet_hexes,
        )


def decode_packet_hex_batch(
    packet_hexes: Sequence[str],
    device: torch.device | str = "cpu",
) -> DecodedPacketBatch:
    """Decode a batch of 34-byte packet hex strings into exact FP32 operator tensors."""
    bsz = len(packet_hexes)
    w_old_re = np.empty((bsz, 8), dtype=np.float32)
    w_old_im = np.empty((bsz, 8), dtype=np.float32)
    w_safe_re = np.empty((bsz, 8), dtype=np.float32)
    w_safe_im = np.empty((bsz, 8), dtype=np.float32)
    flags_f = np.empty((bsz, 2), dtype=np.float32)

    for i, phex in enumerate(packet_hexes):
        unp = contracts.unpack_record_packet(bytes.fromhex(phex))
        w_old_re[i] = unp["q_old"].real.astype(np.float32)
        w_old_im[i] = unp["q_old"].imag.astype(np.float32)
        w_safe_re[i] = unp["q_safe"].real.astype(np.float32)
        w_safe_im[i] = unp["q_safe"].imag.astype(np.float32)
        flags_f[i, 0] = float(unp["flags_0"]) / 255.0
        flags_f[i, 1] = float(unp["flags_1"]) / 255.0

    dev = torch.device(device)
    return DecodedPacketBatch(
        w_old_re=torch.from_numpy(w_old_re).to(dev),
        w_old_im=torch.from_numpy(w_old_im).to(dev),
        w_safe_re=torch.from_numpy(w_safe_re).to(dev),
        w_safe_im=torch.from_numpy(w_safe_im).to(dev),
        flags_f=torch.from_numpy(flags_f).to(dev),
        packet_hexes=list(packet_hexes),
    )


def apply_diagonal_operator_torch(
    w_old_re: torch.Tensor,
    w_old_im: torch.Tensor,
    w_safe_re: torch.Tensor,
    w_safe_im: torch.Tensor,
    flags_f: torch.Tensor,
    q_real_16: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Differentiable FP32 diagonal physical operator matching contracts.apply_diagonal_operator.

    Args:
      w_*_re/im: shape (..., 8) float32
      flags_f:   shape (..., 2) float32
      q_real_16: shape (..., 16) float32 interleaved [re0, im0, ..., re7, im7]

    Returns:
      (u_real_32, gate_input_34) in float32.
    """
    q_re = q_real_16[..., 0::2]
    q_im = q_real_16[..., 1::2]

    u_old_re = w_old_re * q_re - w_old_im * q_im
    u_old_im = w_old_re * q_im + w_old_im * q_re
    u_safe_re = w_safe_re * q_re - w_safe_im * q_im
    u_safe_im = w_safe_re * q_im + w_safe_im * q_re

    u_old_interleaved = torch.stack([u_old_re, u_old_im], dim=-1).flatten(-2)
    u_safe_interleaved = torch.stack([u_safe_re, u_safe_im], dim=-1).flatten(-2)
    u_real_32 = torch.cat([u_old_interleaved, u_safe_interleaved], dim=-1)
    gate_input_34 = torch.cat([u_real_32, flags_f], dim=-1)
    return u_real_32, gate_input_34


# ---------------------------------------------------------------------------
# Trainable Bridge Module (EXACT Astra §3.1 Whitelist: P, M_alpha, M_beta ONLY)
# ---------------------------------------------------------------------------

VALID_ABLATIONS = frozenset(
    {
        "full",
        "static_prefix_only",
        "no_dynamic_read",
        "fixed_qt",
        "alpha_only",
        "beta_only",
        "both_gates_off",
        "step_swap_intervention",
    }
)


class EMFloatFormerGateBridge(nn.Module):
    """Exact Astra Section 3.1 trainable module: ONLY P, M_alpha, M_beta (no bias).

    Total trainable parameters: ``16 * hidden_size + 34 * (h_alpha + h_beta)``.
    Stored in FP32 master precision for clean AdamW optimization.
    """

    def __init__(
        self,
        hidden_size: int,
        h_alpha: int,
        h_beta: int,
        *,
        init_m_std: float = 0.5,
        init_m_alpha_std: float | None = None,
        init_m_beta_std: float | None = None,
        init_m_flag_std: float = 3.0,
        init_p_scale: float = 1.0,
        seed: int = 20261001,
    ) -> None:
        super().__init__()
        self.hidden_size = int(hidden_size)
        self.h_alpha = int(h_alpha)
        self.h_beta = int(h_beta)

        gen = torch.Generator(device="cpu")
        gen.manual_seed(int(seed))

        # Nonzero initialization so dL/dP != 0 and dL/dM != 0 from step 0!
        p_std = float(init_p_scale) / math.sqrt(float(hidden_size))
        p_init = torch.empty((16, self.hidden_size), dtype=torch.float32)
        p_init.normal_(0.0, p_std, generator=gen)
        self.P = nn.Parameter(p_init)

        std_a = float(init_m_std if init_m_alpha_std is None else init_m_alpha_std)
        std_b = float(init_m_std if init_m_beta_std is None else init_m_beta_std)

        ma_init = torch.empty((self.h_alpha, 34), dtype=torch.float32)
        ma_init[:, :32].normal_(0.0, std_a, generator=gen)
        ma_init[:, 32:34].normal_(0.0, float(init_m_flag_std), generator=gen)
        self.M_alpha = nn.Parameter(ma_init)

        mb_init = torch.empty((self.h_beta, 34), dtype=torch.float32)
        mb_init[:, :32].normal_(0.0, std_b, generator=gen)
        mb_init[:, 32:34].normal_(0.0, float(init_m_flag_std), generator=gen)
        self.M_beta = nn.Parameter(mb_init)

        # Fixed basis probes e_0..e_7 as non-trainable buffer (8, 16)
        basis_16 = torch.zeros((NUM_CARRIER_SLOTS, 16), dtype=torch.float32)
        for j in range(NUM_CARRIER_SLOTS):
            basis_16[j, 2 * j] = 1.0
        self.register_buffer("carrier_basis_16", basis_16, persistent=False)

        # Optional frozen constant query buffer for fixed_qt ablation (non-trainable)
        default_q = torch.zeros((16,), dtype=torch.float32)
        default_q[0::2] = 1.0 / math.sqrt(8.0)
        self.register_buffer("fixed_qt_16", default_q, persistent=True)

        expected = 16 * self.hidden_size + 34 * (self.h_alpha + self.h_beta)
        actual = sum(p.numel() for p in self.parameters())
        assert actual == expected, f"Whitelist param count mismatch: {actual} != {expected}"

    def set_fixed_qt_16(self, q_16: torch.Tensor) -> None:
        assert q_16.shape == (16,), f"Expected shape (16,), got {tuple(q_16.shape)}"
        with torch.no_grad():
            self.fixed_qt_16.copy_(q_16.to(device=self.fixed_qt_16.device, dtype=torch.float32))

    @staticmethod
    def rms_norm_fp32(h: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
        hf = h.float()
        return hf * torch.rsqrt(hf.pow(2).mean(dim=-1, keepdim=True) + eps)

    def compute_gate_deltas(
        self,
        h_in: torch.Tensor,
        session: "PhysicalSessionState",
    ) -> tuple[torch.Tensor, torch.Tensor]:
        """Compute additive preactivation offsets (delta_a, delta_b) for the target GDN block."""
        bsz, seq_len, dim = h_in.shape
        assert dim == self.hidden_size
        device = h_in.device
        ablation = session.ablation
        assert ablation in VALID_ABLATIONS, f"Unknown ablation mode: {ablation!r}"

        if ablation == "both_gates_off":
            za = torch.zeros((bsz, seq_len, self.h_alpha), device=device, dtype=torch.float32)
            zb = torch.zeros((bsz, seq_len, self.h_beta), device=device, dtype=torch.float32)
            return za, zb

        pkt = session.packet
        donor = session.donor_packet

        # Global token indices for this forward call: (B, T)
        t_arange = torch.arange(seq_len, device=device, dtype=torch.long).unsqueeze(0)
        local_pos = (session.seq_offset + t_arange) - session.left_pad.unsqueeze(1)  # (B, T)

        valid_tok = local_pos >= 0
        if session.seq_lengths is not None:
            valid_tok = valid_tok & (local_pos < session.seq_lengths.unsqueeze(1))

        is_carrier = valid_tok & (local_pos >= 0) & (local_pos < NUM_CARRIER_SLOTS)
        # Strictly causal dynamic read port across post-carrier prompt + generation positions
        is_dyn = valid_tok & (local_pos >= NUM_CARRIER_SLOTS)
        is_audit_boundary = is_dyn & (local_pos >= (session.prompt_lens.unsqueeze(1) - 1))

        use_dyn = ablation not in ("static_prefix_only", "no_dynamic_read")
        if not use_dyn:
            is_dyn = torch.zeros_like(is_dyn)
            is_audit_boundary = torch.zeros_like(is_audit_boundary)

        # Compute query vectors q_16 of shape (B, T, 16)
        if use_dyn and bool(is_dyn.any()):
            if ablation == "fixed_qt":
                q_dyn_16 = self.fixed_qt_16.view(1, 1, 16).expand(bsz, seq_len, 16)
            else:
                h_norm = self.rms_norm_fp32(h_in)
                q_dyn_16 = F.linear(h_norm, self.P)
        else:
            q_dyn_16 = torch.zeros((bsz, seq_len, 16), device=device, dtype=torch.float32)

        slot_idx = local_pos.clamp(0, NUM_CARRIER_SLOTS - 1)
        q_carrier_16 = self.carrier_basis_16[slot_idx]  # (B, T, 16)

        q_16 = torch.where(is_carrier.unsqueeze(-1), q_carrier_16, q_dyn_16)

        # Select primary vs donor operator per (B, T)
        w_old_re = pkt.w_old_re.unsqueeze(1).expand(bsz, seq_len, 8)
        w_old_im = pkt.w_old_im.unsqueeze(1).expand(bsz, seq_len, 8)
        w_safe_re = pkt.w_safe_re.unsqueeze(1).expand(bsz, seq_len, 8)
        w_safe_im = pkt.w_safe_im.unsqueeze(1).expand(bsz, seq_len, 8)
        flags_f = pkt.flags_f.unsqueeze(1).expand(bsz, seq_len, 2)

        if ablation == "step_swap_intervention" and donor is not None and session.step_ids is not None and session.target_steps is not None:
            swap_mask = is_dyn & (session.step_ids == session.target_steps.unsqueeze(1))
            if bool(swap_mask.any()):
                sm8 = swap_mask.unsqueeze(-1)
                sm2 = swap_mask.unsqueeze(-1)
                w_old_re = torch.where(sm8, donor.w_old_re.unsqueeze(1).expand(bsz, seq_len, 8), w_old_re)
                w_old_im = torch.where(sm8, donor.w_old_im.unsqueeze(1).expand(bsz, seq_len, 8), w_old_im)
                w_safe_re = torch.where(sm8, donor.w_safe_re.unsqueeze(1).expand(bsz, seq_len, 8), w_safe_re)
                w_safe_im = torch.where(sm8, donor.w_safe_im.unsqueeze(1).expand(bsz, seq_len, 8), w_safe_im)
                flags_f = torch.where(sm2, donor.flags_f.unsqueeze(1).expand(bsz, seq_len, 2), flags_f)

        u_real_32, gate_input_34 = apply_diagonal_operator_torch(
            w_old_re, w_old_im, w_safe_re, w_safe_im, flags_f, q_16
        )

        # Optional kernel audit logging on step decision boundaries (eval only)
        if session.audit_records is not None and use_dyn and bool(is_audit_boundary.any()):
            self._capture_audit_records(
                session=session,
                is_dyn=is_audit_boundary,
                local_pos=local_pos,
                q_16=q_16,
                u_real_32=u_real_32,
                gate_input_34=gate_input_34,
            )

        # Optional q_t statistics capture (for computing empirical train mean q_const)
        if session.qt_collector is not None and use_dyn and bool(is_dyn.any()):
            session.qt_collector.append(q_dyn_16[is_dyn].detach().cpu())

        active = (is_carrier | is_dyn).unsqueeze(-1).to(dtype=torch.float32)
        gate_in_masked = gate_input_34 * active

        if ablation == "beta_only":
            delta_a = torch.zeros((bsz, seq_len, self.h_alpha), device=device, dtype=torch.float32)
        else:
            delta_a = F.linear(gate_in_masked, self.M_alpha)

        if ablation == "alpha_only":
            delta_b = torch.zeros((bsz, seq_len, self.h_beta), device=device, dtype=torch.float32)
        else:
            delta_b = F.linear(gate_in_masked, self.M_beta)

        return delta_a, delta_b

    @torch.no_grad()
    def _capture_audit_records(
        self,
        *,
        session: "PhysicalSessionState",
        is_dyn: torch.Tensor,
        local_pos: torch.Tensor,
        q_16: torch.Tensor,
        u_real_32: torch.Tensor,
        gate_input_34: torch.Tensor,
    ) -> None:
        assert session.audit_records is not None
        bsz, seq_len = is_dyn.shape
        for b in range(bsz):
            ex_id = session.example_ids[b] if session.example_ids is not None else f"row_{b}"
            phex = session.packet.packet_hexes[b]
            for t in range(seq_len):
                if not bool(is_dyn[b, t].item()):
                    continue
                step_val = int(session.step_ids[b, t].item()) if session.step_ids is not None else 1
                key = (ex_id, step_val)
                if key in session.audit_seen_keys:
                    continue
                if session.audit_max_records is not None and len(session.audit_records) >= session.audit_max_records:
                    return
                session.audit_seen_keys.add(key)
                session.audit_records.append(
                    {
                        "example_id": ex_id,
                        "step": step_val,
                        "dtype": "float32",
                        "packet_hex": phex,
                        "q_t_real_16": [float(v) for v in q_16[b, t].detach().cpu().tolist()],
                        "u_t_reported_real_32": [float(v) for v in u_real_32[b, t].detach().cpu().tolist()],
                        "gate_input_34_reported": [float(v) for v in gate_input_34[b, t].detach().cpu().tolist()],
                    }
                )


@dataclass
class PhysicalSessionState:
    packet: DecodedPacketBatch
    prompt_lens: torch.Tensor                  # (B,) long — includes 8 carrier slots
    left_pad: torch.Tensor                     # (B,) long — 0 for unpadded/right-padded
    seq_offset: int = 0                        # 0 for prefill/training; advances by T on cached decode
    seq_lengths: torch.Tensor | None = None    # (B,) long — valid length excluding right pad
    ablation: str = "full"
    step_ids: torch.Tensor | None = None       # (B, T) long — prefix-only step id at each pos
    donor_packet: DecodedPacketBatch | None = None
    target_steps: torch.Tensor | None = None   # (B,) long
    example_ids: list[str] | None = None
    audit_records: list[dict[str, Any]] | None = None
    audit_seen_keys: set[tuple[str, int]] = field(default_factory=set)
    audit_max_records: int | None = None
    qt_collector: list[torch.Tensor] | None = None

    # Transient per-layer forward cache (populated in target layer pre-hook, cleared in post-hook)
    pending_delta_a: torch.Tensor | None = None
    pending_delta_b: torch.Tensor | None = None


# ---------------------------------------------------------------------------
# Model Inspector, Frozen Backbone Wrapper & Hook Manager
# ---------------------------------------------------------------------------

def locate_text_backbone(lm: nn.Module) -> tuple[nn.Module, nn.ModuleList, Any, nn.Module]:
    """Locate (text_model, layers, text_config, final_norm) on real Qwen3.5 or mock model."""
    if hasattr(lm, "model") and hasattr(lm.model, "language_model") and hasattr(lm.model.language_model, "layers"):
        tm = lm.model.language_model
        return tm, tm.layers, tm.config, tm.norm
    if hasattr(lm, "model") and hasattr(lm.model, "layers"):
        tm = lm.model
        return tm, tm.layers, tm.config, tm.norm
    if hasattr(lm, "layers"):
        return lm, lm.layers, lm.config, lm.norm
    raise AttributeError(f"Cannot locate decoder layers on {type(lm)}")


def select_median_gdn_layer(layer_types: Sequence[str]) -> tuple[list[int], int]:
    """Select the exact median Gated-DeltaNet layer index (shallower if count is even)."""
    gdn_indices = [i for i, lt in enumerate(layer_types) if lt == "linear_attention"]
    if not gdn_indices:
        raise ValueError(f"No linear_attention (Gated-DeltaNet) layers found in {list(layer_types)}")
    median_pos = (len(gdn_indices) - 1) // 2
    return gdn_indices, int(gdn_indices[median_pos])


def inspect_gdn_gate_projections(gdn_mod: nn.Module) -> dict[str, Any]:
    """Inspect exact native alpha/beta preactivation projections on a Gated-DeltaNet block."""
    if hasattr(gdn_mod, "in_proj_a") and hasattr(gdn_mod, "in_proj_b"):
        proj_a = gdn_mod.in_proj_a
        proj_b = gdn_mod.in_proj_b
        return {
            "layout": "separate_a_b",
            "h_alpha": int(proj_a.out_features),
            "h_beta": int(proj_b.out_features),
            "in_features": int(proj_a.in_features),
            "dtype": str(proj_a.weight.dtype),
            "num_v_heads": int(getattr(gdn_mod, "num_v_heads", proj_a.out_features)),
            "num_k_heads": int(getattr(gdn_mod, "num_k_heads", -1)),
            "head_k_dim": int(getattr(gdn_mod, "head_k_dim", -1)),
            "head_v_dim": int(getattr(gdn_mod, "head_v_dim", -1)),
        }
    if hasattr(gdn_mod, "in_proj_ba"):
        proj_ba = gdn_mod.in_proj_ba
        num_v = int(getattr(gdn_mod, "num_v_heads", proj_ba.out_features // 2))
        assert int(proj_ba.out_features) == 2 * num_v
        return {
            "layout": "fused_ba",
            "h_alpha": num_v,
            "h_beta": num_v,
            "in_features": int(proj_ba.in_features),
            "dtype": str(proj_ba.weight.dtype),
            "num_v_heads": num_v,
            "num_k_heads": int(getattr(gdn_mod, "num_k_heads", -1)),
            "head_k_dim": int(getattr(gdn_mod, "head_k_dim", -1)),
            "head_v_dim": int(getattr(gdn_mod, "head_v_dim", -1)),
        }
    raise AttributeError(
        f"Unrecognized Gated-DeltaNet gate projection layout on {type(gdn_mod)}: "
        f"{[n for n, _ in gdn_mod.named_children()]}"
    )


class EMFloatFormerQwenWrapper:
    """Wraps frozen Qwen/Qwen3.5-4B with strict pure-text bypass and median-GDN dual-gate bridge."""

    def __init__(
        self,
        lm: nn.Module,
        tokenizer: Any,
        device: torch.device,
        dtype: torch.dtype,
        model_meta: Mapping[str, Any],
        *,
        init_m_std: float = 0.05,
        init_p_scale: float = 1.0,
        seed: int = 20261001,
    ) -> None:
        self.lm = lm
        self.tokenizer = tokenizer
        self.device = device
        self.dtype = dtype
        self.model_meta = dict(model_meta)

        # Guarantee 100% frozen backbone
        self.lm.eval()
        for p in self.lm.parameters():
            p.requires_grad_(False)

        self.text_model, self.layers, self.text_cfg, self.final_norm = locate_text_backbone(lm)
        self.num_layers = int(len(self.layers))
        self.hidden_size = int(getattr(self.text_cfg, "hidden_size"))
        self.layer_types = list(getattr(self.text_cfg, "layer_types", ["linear_attention"] * self.num_layers))
        self.gdn_indices, self.target_layer_idx = select_median_gdn_layer(self.layer_types)

        self.target_layer = self.layers[self.target_layer_idx]
        self.target_gdn = self.target_layer.linear_attn
        self.gdn_spec = inspect_gdn_gate_projections(self.target_gdn)
        self.h_alpha = int(self.gdn_spec["h_alpha"])
        self.h_beta = int(self.gdn_spec["h_beta"])
        self.gate_layout = str(self.gdn_spec["layout"])

        self.bridge = EMFloatFormerGateBridge(
            hidden_size=self.hidden_size,
            h_alpha=self.h_alpha,
            h_beta=self.h_beta,
            init_m_std=init_m_std,
            init_p_scale=init_p_scale,
            seed=seed,
        ).to(device=self.device)

        self.carrier_token_ids = build_fixed_carrier_ids(tokenizer)
        self.lm_head = lm.lm_head if hasattr(lm, "lm_head") else lm.get_output_embeddings()
        self.embed_tokens = lm.get_input_embeddings()

        # Verify zero active hooks at rest (pure-text bypass guarantee)
        self._active_session: PhysicalSessionState | None = None
        self._is_mrope = bool(model_meta.get("is_mrope", False))

    def build_param_whitelist(self) -> dict[str, Any]:
        """Audit and export exact trainable vs frozen parameter whitelist."""
        backbone_trainable: list[str] = []
        isolated_checks = {
            "in_proj_z_trainable": 0,
            "in_proj_qkv_trainable": 0,
            "embed_tokens_trainable": 0,
            "lm_head_trainable": 0,
            "other_layers_trainable": 0,
            "backbone_total_params": 0,
            "backbone_trainable_params": 0,
        }
        for name, p in self.lm.named_parameters():
            isolated_checks["backbone_total_params"] += int(p.numel())
            if p.requires_grad:
                backbone_trainable.append(name)
                isolated_checks["backbone_trainable_params"] += int(p.numel())
                if "in_proj_z" in name:
                    isolated_checks["in_proj_z_trainable"] += int(p.numel())
                if "in_proj_qkv" in name:
                    isolated_checks["in_proj_qkv_trainable"] += int(p.numel())
                if "embed_tokens" in name:
                    isolated_checks["embed_tokens_trainable"] += int(p.numel())
                if "lm_head" in name:
                    isolated_checks["lm_head_trainable"] += int(p.numel())
                if f"layers.{self.target_layer_idx}." not in name:
                    isolated_checks["other_layers_trainable"] += int(p.numel())

        assert len(backbone_trainable) == 0, f"Backbone parameters are trainable: {backbone_trainable[:5]}"

        bridge_params: list[dict[str, Any]] = []
        bridge_trainable_total = 0
        for name, p in self.bridge.named_parameters():
            assert p.requires_grad, f"Bridge parameter {name} must have requires_grad=True"
            bridge_trainable_total += int(p.numel())
            bridge_params.append(
                {
                    "name": f"bridge.{name}",
                    "shape": list(p.shape),
                    "numel": int(p.numel()),
                    "dtype": str(p.dtype),
                    "requires_grad": bool(p.requires_grad),
                }
            )

        expected_total = 16 * self.hidden_size + 34 * (self.h_alpha + self.h_beta)
        assert bridge_trainable_total == expected_total, (
            f"Trainable param count {bridge_trainable_total} != expected {expected_total}"
        )

        return {
            "schema_version": "stage10.qwen.param_whitelist.v1",
            "model_meta": self.model_meta,
            "layer_types": self.layer_types,
            "gdn_layer_indices": self.gdn_indices,
            "target_gdn_layer_idx": self.target_layer_idx,
            "target_gdn_spec": self.gdn_spec,
            "carrier_token_ids": self.carrier_token_ids,
            "carrier_slot_count": NUM_CARRIER_SLOTS,
            "prompt_wrapper_suffix": PROMPT_WRAPPER_SUFFIX,
            "expected_trainable_formula": f"16*{self.hidden_size} + 34*({self.h_alpha} + {self.h_beta})",
            "expected_trainable_params": expected_total,
            "actual_trainable_params": bridge_trainable_total,
            "trainable_whitelist": bridge_params,
            "isolation_audit": isolated_checks,
            "strict_isolation_passed": bool(
                isolated_checks["backbone_trainable_params"] == 0
                and bridge_trainable_total == expected_total
            ),
        }

    @contextlib.contextmanager
    def physical_session(self, session: PhysicalSessionState) -> Iterator[PhysicalSessionState]:
        """Temporarily attach exact target-layer hooks for a physical session; always remove on exit."""
        if self._active_session is not None:
            raise RuntimeError("Nested physical_session is not allowed")
        self._active_session = session
        handles: list[Any] = []

        def _layer_pre_hook(_mod: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> None:
            h_in = args[0] if len(args) > 0 else kwargs["hidden_states"]
            da, db = self.bridge.compute_gate_deltas(h_in, session)
            session.pending_delta_a = da
            session.pending_delta_b = db

        def _layer_post_hook(_mod: nn.Module, _args: tuple[Any, ...], _out: Any) -> None:
            session.pending_delta_a = None
            session.pending_delta_b = None

        handles.append(self.target_layer.register_forward_pre_hook(_layer_pre_hook, with_kwargs=True))
        handles.append(self.target_layer.register_forward_hook(_layer_post_hook))

        if self.gate_layout == "separate_a_b":
            def _hook_a(_mod: nn.Module, _args: tuple[Any, ...], out: torch.Tensor) -> torch.Tensor:
                da = session.pending_delta_a
                if da is None:
                    return out
                return out + da.to(device=out.device, dtype=out.dtype)

            def _hook_b(_mod: nn.Module, _args: tuple[Any, ...], out: torch.Tensor) -> torch.Tensor:
                db = session.pending_delta_b
                if db is None:
                    return out
                return out + db.to(device=out.device, dtype=out.dtype)

            handles.append(self.target_gdn.in_proj_a.register_forward_hook(_hook_a))
            handles.append(self.target_gdn.in_proj_b.register_forward_hook(_hook_b))
        else:
            def _hook_ba(_mod: nn.Module, _args: tuple[Any, ...], out: torch.Tensor) -> torch.Tensor:
                da = session.pending_delta_a
                db = session.pending_delta_b
                if da is None or db is None:
                    return out
                # Inspect ordering: Qwen3.5 fused in_proj_ba splits into (b, a) or (a, b);
                # assert exact split order if ever triggered.
                delta_ba = torch.cat([db, da], dim=-1).to(device=out.device, dtype=out.dtype)
                return out + delta_ba

            handles.append(self.target_gdn.in_proj_ba.register_forward_hook(_hook_ba))

        try:
            yield session
        finally:
            for h in handles:
                h.remove()
            session.pending_delta_a = None
            session.pending_delta_b = None
            self._active_session = None

    # ------------------------------------------------------------------
    # Pure-text bypass (100% unmodified native model path — Gate 0)
    # ------------------------------------------------------------------

    @torch.inference_mode()
    def forward_pure_text(
        self,
        input_ids: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        past_key_values: Any = None,
        use_cache: bool = True,
        cache_position: torch.Tensor | None = None,
    ) -> Any:
        """Pure-text bypass: asserts ZERO hooks and invokes native model directly."""
        assert self._active_session is None, "Pure-text bypass cannot run during a physical session"
        kwargs: dict[str, Any] = {"input_ids": input_ids, "use_cache": use_cache}
        if attention_mask is not None:
            kwargs["attention_mask"] = attention_mask
        if past_key_values is not None:
            kwargs["past_key_values"] = past_key_values
        if cache_position is not None:
            sig = inspect.signature(self.lm.forward).parameters
            if "cache_position" in sig:
                kwargs["cache_position"] = cache_position
        return self.lm(**kwargs)

    # ------------------------------------------------------------------
    # Fast cached-prefix tail runner (exact equivalence verified!)
    # ------------------------------------------------------------------

    def _prepare_tail_masks_and_rope(
        self,
        attn_2d: torch.Tensor,
        sample_h: torch.Tensor,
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
            masks = {
                "full_attention": create_causal_mask(**mk),
                "linear_attention": create_recurrent_attention_mask(**mk),
            }
            pos_emb = self.text_model.rotary_emb(sample_h, rope_pos)
            return masks, pos_emb, text_pos
        pos_ids = torch.arange(seq_len, device=device, dtype=torch.long).unsqueeze(0).expand(bsz, -1)
        return {"full_attention": attn_2d, "linear_attention": attn_2d}, None, pos_ids

    @torch.no_grad()
    def extract_pre_target_hidden(
        self,
        input_ids: torch.Tensor,
        attention_mask: torch.Tensor,
    ) -> torch.Tensor:
        """Run frozen layers 0..target_layer_idx-1 ONCE and return exact input to target_layer."""
        assert self._active_session is None
        captured: dict[str, torch.Tensor] = {}

        def _cap_pre(_mod: nn.Module, args: tuple[Any, ...], kwargs: dict[str, Any]) -> None:
            h = args[0] if len(args) > 0 else kwargs["hidden_states"]
            captured["h"] = h.detach()
            raise _StopEarlyForward()

        handle = self.target_layer.register_forward_pre_hook(_cap_pre, with_kwargs=True)
        try:
            try:
                self.lm(input_ids=input_ids, attention_mask=attention_mask, use_cache=False)
            except _StopEarlyForward:
                pass
        finally:
            handle.remove()
        assert "h" in captured, "Failed to capture pre-target hidden state"
        return captured["h"]

    def forward_tail_from_pre_target(
        self,
        h_pre_target: torch.Tensor,
        attention_mask: torch.Tensor,
        session: PhysicalSessionState,
        *,
        use_grad_ckpt: bool = False,
        grad_ckpt_stride: int = 1,
    ) -> torch.Tensor:
        """Run layers[target_layer_idx .. L-1] + final_norm inside physical_session."""
        masks, pos_emb, text_pos = self._prepare_tail_masks_and_rope(attention_mask, h_pre_target)
        lk = "cache" if "cache" in inspect.signature(self.target_layer.forward).parameters else "past_key_values"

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

        with self.physical_session(session):
            h = _run_layer(self.target_layer_idx, h_pre_target)
            for abs_i in range(self.target_layer_idx + 1, self.num_layers):
                do_ckpt = (
                    use_grad_ckpt
                    and grad_ckpt_stride > 0
                    and ((abs_i - self.target_layer_idx) % grad_ckpt_stride == 0)
                    and torch.is_grad_enabled()
                    and h.requires_grad
                )
                if do_ckpt:
                    from torch.utils.checkpoint import checkpoint as grad_ckpt
                    h = grad_ckpt(lambda x_in, ai=abs_i: _run_layer(ai, x_in), h, use_reentrant=False)
                else:
                    h = _run_layer(abs_i, h)
        return self.final_norm(h)

    @torch.no_grad()
    def extract_frozen_multilayer_features(
        self,
        prompts_wrapped: Sequence[str],
        batch_size: int = 32,
    ) -> np.ndarray:
        """Zero-intrusion frozen backbone multi-layer, multi-position feature extraction for S2."""
        assert self._active_session is None
        depth_layers = sorted(
            set(
                [
                    max(1, self.num_layers // 4),
                    max(1, self.num_layers // 2),
                    max(1, (3 * self.num_layers) // 4),
                    self.num_layers,
                ]
            )
        )
        pad_id = int(getattr(self.tokenizer, "pad_token_id", 0) or 0) if self.tokenizer is not None else 0
        encoded = [
            self.tokenizer.encode(p, add_special_tokens=False) if self.tokenizer is not None else [1 + (ord(c) % 60) for c in p[:32]]
            for p in prompts_wrapped
        ]
        n = len(encoded)
        feat_dim = len(depth_layers) * 2 * self.hidden_size
        out_feats = np.empty((n, feat_dim), dtype=np.float32)

        for s0 in range(0, n, batch_size):
            batch_ids = encoded[s0 : s0 + batch_size]
            b = len(batch_ids)
            max_l = max(len(x) for x in batch_ids)
            ids_t = torch.full((b, max_l), pad_id, device=self.device, dtype=torch.long)
            attn_t = torch.zeros((b, max_l), device=self.device, dtype=torch.long)
            last_pos = torch.empty((b,), device=self.device, dtype=torch.long)
            for i, ids in enumerate(batch_ids):
                ids_t[i, : len(ids)] = torch.tensor(ids, device=self.device, dtype=torch.long)
                attn_t[i, : len(ids)] = 1
                last_pos[i] = len(ids) - 1

            out = self.text_model(
                input_ids=ids_t,
                attention_mask=attn_t,
                output_hidden_states=True,
                use_cache=False,
            )
            hs = out.hidden_states
            row_idx = torch.arange(b, device=self.device)
            mask_f = attn_t.unsqueeze(-1).float()
            denom = mask_f.sum(dim=1).clamp(min=1.0)
            parts: list[torch.Tensor] = []
            for l_idx in depth_layers:
                h_l = hs[l_idx].float()
                h_last = h_l[row_idx, last_pos, :]
                h_mean = (h_l * mask_f).sum(dim=1) / denom
                parts.append(h_last)
                parts.append(h_mean)
            out_feats[s0 : s0 + b] = torch.cat(parts, dim=-1).cpu().numpy()

        return out_feats

    # ------------------------------------------------------------------
    # Free-Running Greedy Autoregressive Decoding (Slotted & Unslotted S0)
    # ------------------------------------------------------------------

    @torch.inference_mode()
    def greedy_generate_batch(
        self,
        prompts_wrapped: Sequence[str],
        *,
        packet_hexes: Sequence[str] | None = None,
        ablation: str = "full",
        use_carrier_slots: bool = True,
        max_new_tokens: int = MAX_NEW_TOKENS,
        use_cache: bool = True,
        example_ids: Sequence[str] | None = None,
        donor_packet_hexes: Sequence[str] | None = None,
        target_steps: Sequence[int] | None = None,
        audit_records: list[dict[str, Any]] | None = None,
        audit_max_records: int | None = None,
    ) -> list[dict[str, Any]]:
        """Free-running greedy autoregressive decoding (grouped by exact prompt length when batched).

        Grouping by exact prompt length eliminates all left-padding artifacts in
        Gated-DeltaNet conv1d/state while running fast batched GPU inference!
        """
        n = len(prompts_wrapped)
        results: list[dict[str, Any]] = [{} for _ in range(n)]

        eos_ids: set[int] = set()
        if self.tokenizer is not None:
            if getattr(self.tokenizer, "eos_token_id", None) is not None:
                eid = self.tokenizer.eos_token_id
                if isinstance(eid, (list, tuple)):
                    eos_ids.update(int(x) for x in eid)
                else:
                    eos_ids.add(int(eid))
        newline_tok_ids: set[int] = set()
        if self.tokenizer is not None:
            nl_enc = self.tokenizer.encode("\n", add_special_tokens=False)
            if len(nl_enc) == 1:
                newline_tok_ids.add(int(nl_enc[0]))

        # Encode all prompts and group by exact prefill length (zero left-padding!)
        encoded_prompts: list[list[int]] = []
        prefix = list(self.carrier_token_ids) if use_carrier_slots else []
        for p in prompts_wrapped:
            if self.tokenizer is not None:
                p_ids = self.tokenizer.encode(p, add_special_tokens=False)
            else:
                p_ids = [20 + (ord(c) % 60) for c in p[:24]]
            full_p = prefix + p_ids
            assert len(full_p) + max_new_tokens <= MAX_CTX_TOKENS, (
                f"Context budget exceeded: {len(full_p)} + {max_new_tokens} > {MAX_CTX_TOKENS}"
            )
            encoded_prompts.append(full_p)

        buckets: dict[int, list[int]] = {}
        for idx, seq in enumerate(encoded_prompts):
            buckets.setdefault(len(seq), []).append(idx)

        max_bucket_bs = 32
        for seq_len, indices in buckets.items():
            for chunk_start in range(0, len(indices), max_bucket_bs):
                sub_idx = indices[chunk_start : chunk_start + max_bucket_bs]
                bsz = len(sub_idx)
                input_ids = torch.tensor(
                    [encoded_prompts[i] for i in sub_idx], device=self.device, dtype=torch.long
                )
                attn_mask = torch.ones((bsz, seq_len), device=self.device, dtype=torch.long)

                gen_tokens: list[list[int]] = [[] for _ in range(bsz)]
                finished = [False] * bsz

                if not use_carrier_slots:
                    # Pure-text S0 bypass: ZERO physical session, ZERO hooks
                    past = None
                    cur_ids = input_ids
                    cur_attn = attn_mask
                    lm_has_cpos = "cache_position" in inspect.signature(self.lm.forward).parameters
                    for step_k in range(max_new_tokens):
                        if use_cache:
                            cpos = (
                                torch.arange(0, seq_len, device=self.device, dtype=torch.long)
                                if step_k == 0
                                else torch.tensor([seq_len + step_k - 1], device=self.device, dtype=torch.long)
                            )
                            out = self.forward_pure_text(
                                input_ids=cur_ids,
                                attention_mask=cur_attn,
                                past_key_values=past,
                                use_cache=True,
                                cache_position=cpos if lm_has_cpos else None,
                            )
                            past = out.past_key_values
                        else:
                            out = self.forward_pure_text(
                                input_ids=cur_ids,
                                attention_mask=cur_attn,
                                use_cache=False,
                            )
                        next_tok = torch.argmax(out.logits[:, -1, :], dim=-1)  # (B,)
                        next_list = next_tok.detach().cpu().tolist()
                        for bi, tid in enumerate(next_list):
                            if not finished[bi]:
                                gen_tokens[bi].append(int(tid))
                                if tid in eos_ids or tid in newline_tok_ids:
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
                else:
                    assert packet_hexes is not None
                    pkt_batch = decode_packet_hex_batch([packet_hexes[i] for i in sub_idx], device=self.device)
                    donor_batch = (
                        decode_packet_hex_batch([donor_packet_hexes[i] for i in sub_idx], device=self.device)
                        if donor_packet_hexes is not None
                        else None
                    )
                    t_steps = (
                        torch.tensor([int(target_steps[i]) for i in sub_idx], device=self.device, dtype=torch.long)
                        if target_steps is not None
                        else None
                    )
                    sub_ex_ids = [str(example_ids[i]) for i in sub_idx] if example_ids is not None else None

                    session = PhysicalSessionState(
                        packet=pkt_batch,
                        prompt_lens=torch.full((bsz,), seq_len, device=self.device, dtype=torch.long),
                        left_pad=torch.zeros((bsz,), device=self.device, dtype=torch.long),
                        seq_offset=0,
                        seq_lengths=None,
                        ablation=ablation,
                        step_ids=torch.ones((bsz, seq_len), device=self.device, dtype=torch.long),
                        donor_packet=donor_batch,
                        target_steps=t_steps,
                        example_ids=sub_ex_ids,
                        audit_records=audit_records,
                        audit_max_records=audit_max_records,
                    )

                    past = None
                    cur_ids = input_ids
                    cur_attn = attn_mask
                    lm_has_cpos = "cache_position" in inspect.signature(self.lm.forward).parameters
                    with self.physical_session(session):
                        for step_k in range(max_new_tokens):
                            if use_cache:
                                if step_k == 0:
                                    session.seq_offset = 0
                                    session.step_ids = torch.ones((bsz, seq_len), device=self.device, dtype=torch.long)
                                    cpos = torch.arange(0, seq_len, device=self.device, dtype=torch.long)
                                else:
                                    session.seq_offset = seq_len + step_k - 1
                                    cpos = torch.tensor([seq_len + step_k - 1], device=self.device, dtype=torch.long)
                                    cur_steps = []
                                    for bi in range(bsz):
                                        if self.tokenizer is not None:
                                            ptxt = self.tokenizer.decode(gen_tokens[bi], skip_special_tokens=True)
                                        else:
                                            ptxt = ""
                                        cur_steps.append(infer_step_id_from_prefix_text(ptxt))
                                    session.step_ids = torch.tensor(cur_steps, device=self.device, dtype=torch.long).unsqueeze(1)
                                lkw_step: dict[str, Any] = {
                                    "input_ids": cur_ids,
                                    "attention_mask": cur_attn,
                                    "past_key_values": past,
                                    "use_cache": True,
                                }
                                if lm_has_cpos:
                                    lkw_step["cache_position"] = cpos
                                out = self.lm(**lkw_step)
                                past = out.past_key_values
                            else:
                                session.seq_offset = 0
                                cur_total = cur_ids.shape[1]
                                step_mat = torch.ones((bsz, cur_total), device=self.device, dtype=torch.long)
                                for bi in range(bsz):
                                    if len(gen_tokens[bi]) > 0:
                                        s_list = compute_step_ids_for_target_tokens(self.tokenizer, gen_tokens[bi] + [0])
                                        for off_k, sv in enumerate(s_list[: len(gen_tokens[bi]) + 1]):
                                            pos_idx = seq_len - 1 + off_k
                                            if pos_idx < cur_total:
                                                step_mat[bi, pos_idx] = sv
                                session.step_ids = step_mat
                                out = self.lm(
                                    input_ids=cur_ids,
                                    attention_mask=cur_attn,
                                    use_cache=False,
                                )

                            next_tok = torch.argmax(out.logits[:, -1, :], dim=-1)
                            next_list = next_tok.detach().cpu().tolist()
                            for bi, tid in enumerate(next_list):
                                if not finished[bi]:
                                    gen_tokens[bi].append(int(tid))
                                    if tid in eos_ids or tid in newline_tok_ids:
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
                    if self.tokenizer is not None:
                        text = self.tokenizer.decode(toks, skip_special_tokens=True)
                    else:
                        text = " ".join(str(t) for t in toks)
                    first_line = text.splitlines()[0].strip() if text.splitlines() else text.strip()
                    results[orig_idx] = {
                        "raw_output": first_line,
                        "full_decoded": text,
                        "token_ids": toks,
                        "prompt_len": seq_len,
                    }

        return results


class _StopEarlyForward(Exception):
    pass


# ---------------------------------------------------------------------------
# Exact Full-Vocab Chunked KL (FP32 online-LSE) & Gate 0 Invariance Engine
# ---------------------------------------------------------------------------

@torch.inference_mode()
def exact_kl_from_logits(logits_base: torch.Tensor, logits_pert: torch.Tensor) -> torch.Tensor:
    """Compute exact FP32 forward KL(P_base || P_pert) per position (shape ``(...,)``)."""
    lb = logits_base.float()
    lp = logits_pert.float()
    log_pb = F.log_softmax(lb, dim=-1)
    log_pp = F.log_softmax(lp, dim=-1)
    pb = torch.exp(log_pb)
    kl = (pb * (log_pb - log_pp)).sum(dim=-1)
    return torch.clamp(kl, min=0.0)


@torch.inference_mode()
def run_gate0_invariance_audit(
    wrapper: EMFloatFormerQwenWrapper,
    gate0_rows: Sequence[Mapping[str, Any]],
    slotted_rows: Sequence[Mapping[str, Any]],
    *,
    decode_steps: int = 16,
) -> dict[str, Any]:
    """Run Gate 0: pure-text bit-exact prefill/decode invariance + slotted conditional KL.

    1. First runs a dummy physical session and exits it to prove zero hook/state residue.
    2. Evaluates all 128 ``gate0_pure_text_128.jsonl`` prompts honoring ``reset_cache``
       and continuous multi-turn ``past_key_values``, comparing unmodified native model
       vs wrapper pure-text bypass on BOTH prefill logits and per-token decode logits.
    3. Computes matched-vs-neutral carrier conditional KL (mean/p50/p95/max) on slotted
       physical prompts (`S3(packet_hex)` vs `S3(packet_erased_hex)` and `S3_both_gates_off`).
    """
    t0 = time.perf_counter()

    # Step 0: Run a transient physical session first, then exit cleanly to test zero residue
    if len(slotted_rows) > 0:
        _ = wrapper.greedy_generate_batch(
            [format_physical_prompt(str(slotted_rows[0]["prompt"]))],
            packet_hexes=[str(slotted_rows[0]["packet_hex"])],
            ablation="full",
            use_carrier_slots=True,
            max_new_tokens=2,
            use_cache=True,
        )
    assert wrapper._active_session is None

    prefill_all_equal = True
    decode_all_equal = True
    tokens_all_equal = True
    max_abs_logit_diff = 0.0
    kl_values: list[float] = []
    total_prefill_positions = 0
    total_decode_steps = 0
    multiturn_continuations = 0
    cache_resets = 0

    past_native: Any = None
    past_bypass: Any = None
    seen_len_native = 0
    seen_len_bypass = 0
    lm_has_cpos = "cache_position" in inspect.signature(wrapper.lm.forward).parameters

    for row in gate0_rows:
        prompt = str(row["prompt"])
        reset_cache = bool(row.get("reset_cache", True))
        if reset_cache:
            past_native = None
            past_bypass = None
            seen_len_native = 0
            seen_len_bypass = 0
            cache_resets += 1
        else:
            multiturn_continuations += 1

        if wrapper.tokenizer is not None:
            p_ids = wrapper.tokenizer.encode(prompt, add_special_tokens=False)
            if len(p_ids) == 0:
                p_ids = [int(wrapper.tokenizer.eos_token_id or 0)]
        else:
            p_ids = [20 + (ord(c) % 60) for c in prompt[:24]]

        inp = torch.tensor([p_ids], device=wrapper.device, dtype=torch.long)
        t_cur = inp.shape[1]
        attn_native = torch.ones((1, seen_len_native + t_cur), device=wrapper.device, dtype=torch.long)
        attn_bypass = torch.ones((1, seen_len_bypass + t_cur), device=wrapper.device, dtype=torch.long)
        cpos_nat = torch.arange(seen_len_native, seen_len_native + t_cur, device=wrapper.device, dtype=torch.long)
        cpos_byp = torch.arange(seen_len_bypass, seen_len_bypass + t_cur, device=wrapper.device, dtype=torch.long)

        # Native unmodified forward
        nat_kw: dict[str, Any] = {
            "input_ids": inp,
            "attention_mask": attn_native,
            "past_key_values": past_native,
            "use_cache": True,
        }
        if lm_has_cpos:
            nat_kw["cache_position"] = cpos_nat
        out_nat = wrapper.lm(**nat_kw)
        # Wrapper pure-text bypass forward
        out_byp = wrapper.forward_pure_text(
            input_ids=inp,
            attention_mask=attn_bypass,
            past_key_values=past_bypass,
            use_cache=True,
            cache_position=cpos_byp if lm_has_cpos else None,
        )

        lb = out_nat.logits
        lp = out_byp.logits
        if not torch.equal(lb, lp):
            prefill_all_equal = False
        diff_p = float((lb.float() - lp.float()).abs().max().item())
        max_abs_logit_diff = max(max_abs_logit_diff, diff_p)
        if torch.equal(lb, lp):
            kl_values.extend([0.0] * int(lb.shape[1]))
        else:
            kl_p = exact_kl_from_logits(lb, lp).reshape(-1).cpu().tolist()
            kl_values.extend(float(v) for v in kl_p)
        total_prefill_positions += int(lb.shape[1])

        past_native = out_nat.past_key_values
        past_bypass = out_byp.past_key_values
        seen_len_native += t_cur
        seen_len_bypass += t_cur

        # Greedy autoregressive decode steps comparing per-token logits & token IDs
        tok_nat = torch.argmax(lb[:, -1, :], dim=-1)
        tok_byp = torch.argmax(lp[:, -1, :], dim=-1)
        if not torch.equal(tok_nat, tok_byp):
            tokens_all_equal = False

        cur_nat = tok_nat.unsqueeze(1)
        cur_byp = tok_byp.unsqueeze(1)
        for _ in range(max(1, decode_steps - 1)):
            cpos_n_step = torch.tensor([seen_len_native], device=wrapper.device, dtype=torch.long)
            cpos_b_step = torch.tensor([seen_len_bypass], device=wrapper.device, dtype=torch.long)
            seen_len_native += 1
            seen_len_bypass += 1
            an = torch.ones((1, seen_len_native), device=wrapper.device, dtype=torch.long)
            ab = torch.ones((1, seen_len_bypass), device=wrapper.device, dtype=torch.long)
            dn_kw: dict[str, Any] = {"input_ids": cur_nat, "attention_mask": an, "past_key_values": past_native, "use_cache": True}
            if lm_has_cpos:
                dn_kw["cache_position"] = cpos_n_step
            dn = wrapper.lm(**dn_kw)
            db = wrapper.forward_pure_text(
                input_ids=cur_byp,
                attention_mask=ab,
                past_key_values=past_bypass,
                use_cache=True,
                cache_position=cpos_b_step if lm_has_cpos else None,
            )
            past_native = dn.past_key_values
            past_bypass = db.past_key_values

            dlb = dn.logits
            dlp = db.logits
            if not torch.equal(dlb, dlp):
                decode_all_equal = False
            diff_d = float((dlb.float() - dlp.float()).abs().max().item())
            max_abs_logit_diff = max(max_abs_logit_diff, diff_d)
            if torch.equal(dlb, dlp):
                kl_values.append(0.0)
            else:
                kl_d = float(exact_kl_from_logits(dlb[:, -1, :], dlp[:, -1, :]).item())
                kl_values.append(kl_d)

            tn = torch.argmax(dlb[:, -1, :], dim=-1)
            tb = torch.argmax(dlp[:, -1, :], dim=-1)
            if not torch.equal(tn, tb):
                tokens_all_equal = False
            cur_nat = tn.unsqueeze(1)
            cur_byp = tb.unsqueeze(1)
            total_decode_steps += 1

    # Conditional KL on slotted prompts: matched S3(packet_hex) vs neutral S3(packet_erased_hex)
    # and matched S3(packet_hex) vs S3_both_gates_off (evaluated at prompt-end next-token distribution)
    cond_kl_vs_erased: list[float] = []
    cond_kl_vs_gates_off: list[float] = []
    sample_slotted = list(slotted_rows[:128])
    for row in sample_slotted:
        p_wrap = format_physical_prompt(str(row["prompt"]))
        if wrapper.tokenizer is not None:
            p_ids = wrapper.carrier_token_ids + wrapper.tokenizer.encode(p_wrap, add_special_tokens=False)
        else:
            p_ids = wrapper.carrier_token_ids + [20 + (ord(c) % 60) for c in p_wrap[:24]]
        inp = torch.tensor([p_ids], device=wrapper.device, dtype=torch.long)
        attn = torch.ones_like(inp)
        seq_len = inp.shape[1]

        def _next_logits(phex: str, abl: str) -> torch.Tensor:
            sess = PhysicalSessionState(
                packet=decode_packet_hex_batch([phex], device=wrapper.device),
                prompt_lens=torch.tensor([seq_len], device=wrapper.device, dtype=torch.long),
                left_pad=torch.tensor([0], device=wrapper.device, dtype=torch.long),
                seq_offset=0,
                ablation=abl,
                step_ids=torch.ones((1, seq_len), device=wrapper.device, dtype=torch.long),
            )
            with wrapper.physical_session(sess):
                out = wrapper.lm(input_ids=inp, attention_mask=attn, use_cache=False)
            return out.logits[:, -1, :]

        l_match = _next_logits(str(row["packet_hex"]), "full")
        erased_hex = str(row.get("packet_erased_hex", "00" * 34))
        l_erased = _next_logits(erased_hex, "full")
        l_off = _next_logits(str(row["packet_hex"]), "both_gates_off")

        cond_kl_vs_erased.append(float(exact_kl_from_logits(l_erased, l_match).item()))
        cond_kl_vs_gates_off.append(float(exact_kl_from_logits(l_off, l_match).item()))

    def _quantiles(vals: Sequence[float]) -> dict[str, float]:
        if not vals:
            return {"mean": 0.0, "p50": 0.0, "p95": 0.0, "max": 0.0}
        arr = np.asarray(vals, dtype=np.float64)
        return {
            "mean": float(np.mean(arr)),
            "p50": float(np.percentile(arr, 50)),
            "p95": float(np.percentile(arr, 95)),
            "max": float(np.max(arr)),
        }

    mean_kl = float(np.mean(kl_values)) if kl_values else 0.0
    max_kl = float(np.max(kl_values)) if kl_values else 0.0
    gate0_pass = bool(
        prefill_all_equal
        and decode_all_equal
        and tokens_all_equal
        and max_abs_logit_diff == 0.0
        and max_kl == 0.0
        and mean_kl == 0.0
    )

    return {
        "schema_version": "stage10.qwen.gate0_report.v1",
        "num_pure_text_rows": int(len(gate0_rows)),
        "cache_resets": int(cache_resets),
        "multiturn_continuations": int(multiturn_continuations),
        "total_prefill_positions": int(total_prefill_positions),
        "total_decode_steps": int(total_decode_steps),
        "prefill_logits_bitwise_equal": bool(prefill_all_equal),
        "decode_logits_bitwise_equal": bool(decode_all_equal),
        "tokens_exact_equal": bool(tokens_all_equal),
        "max_abs_logit_diff": float(max_abs_logit_diff),
        "max_kl_nat": float(max_kl),
        "mean_kl_nat": float(mean_kl),
        "gate0_pass": gate0_pass,
        "slotted_conditional_kl_matched_vs_neutral_erased": _quantiles(cond_kl_vs_erased),
        "slotted_conditional_kl_matched_vs_neutral_gates_off": _quantiles(cond_kl_vs_gates_off),
        "slotted_conditional_kl_rows": int(len(sample_slotted)),
        "wall_s": round(time.perf_counter() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Model Loaders (Real Qwen/Qwen3.5-4B BF16 on CUDA & Mock-Tiny CPU Self-Test)
# ---------------------------------------------------------------------------

class _MockRMSNormGated(nn.Module):
    def __init__(self, head_v_dim: int, eps: float = 1e-6) -> None:
        super().__init__()
        self.weight = nn.Parameter(torch.ones(head_v_dim))
        self.eps = eps

    def forward(self, x: torch.Tensor, gate: torch.Tensor) -> torch.Tensor:
        xf = x.float()
        normed = xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + self.eps) * self.weight.float()
        return (normed * F.silu(gate.float())).to(x.dtype)


class _MockQwen35GatedDeltaNet(nn.Module):
    """Minimal faithful Gated-DeltaNet submodule with exact in_proj_a/in_proj_b & cache."""

    def __init__(self, hidden_size: int = 64, num_k_heads: int = 2, num_v_heads: int = 4, head_dim: int = 16) -> None:
        super().__init__()
        self.num_k_heads = num_k_heads
        self.num_v_heads = num_v_heads
        self.head_k_dim = head_dim
        self.head_v_dim = head_dim
        self.key_dim = num_k_heads * head_dim
        self.value_dim = num_v_heads * head_dim
        conv_dim = 2 * self.key_dim + self.value_dim
        self.in_proj_qkv = nn.Linear(hidden_size, conv_dim, bias=False)
        self.in_proj_a = nn.Linear(hidden_size, num_v_heads, bias=False)
        self.in_proj_b = nn.Linear(hidden_size, num_v_heads, bias=False)
        self.in_proj_z = nn.Linear(hidden_size, self.value_dim, bias=False)
        self.A_log = nn.Parameter(torch.zeros(num_v_heads))
        self.dt_bias = nn.Parameter(torch.full((num_v_heads,), -1.0))
        self.norm = _MockRMSNormGated(head_dim)
        self.out_proj = nn.Linear(self.value_dim, hidden_size, bias=False)

    def forward(
        self,
        hidden_states: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        state: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        bsz, seq_len, _ = hidden_states.shape
        qkv = F.silu(self.in_proj_qkv(hidden_states))
        q_raw, k_raw, v_raw = torch.split(qkv, [self.key_dim, self.key_dim, self.value_dim], dim=-1)
        q_t = F.normalize(q_raw.reshape(bsz, seq_len, self.num_k_heads, self.head_k_dim).float(), dim=-1)
        k_t = F.normalize(k_raw.reshape(bsz, seq_len, self.num_k_heads, self.head_k_dim).float(), dim=-1)
        v_t = v_raw.reshape(bsz, seq_len, self.num_v_heads, self.head_v_dim).float()
        rep = self.num_v_heads // self.num_k_heads
        q_t = q_t.repeat_interleave(rep, dim=2) * (self.head_k_dim ** -0.5)
        k_t = k_t.repeat_interleave(rep, dim=2)

        a_pre = self.in_proj_a(hidden_states).float()
        b_pre = self.in_proj_b(hidden_states).float()
        alpha_t = torch.exp(-self.A_log.float().exp() * F.softplus(a_pre + self.dt_bias.float()))
        beta_t = torch.sigmoid(b_pre)
        z_t = self.in_proj_z(hidden_states).reshape(bsz, seq_len, self.num_v_heads, self.head_v_dim)

        m = (
            torch.zeros((bsz, self.num_v_heads, self.head_k_dim, self.head_v_dim), device=hidden_states.device, dtype=torch.float32)
            if state is None
            else state.clone()
        )
        ys = []
        for t in range(seq_len):
            at = alpha_t[:, t].unsqueeze(-1).unsqueeze(-1)
            bt = beta_t[:, t].unsqueeze(-1)
            kt = k_t[:, t]
            qt = q_t[:, t]
            vt = v_t[:, t]
            m = m * at
            kv_mem = torch.sum(m * kt.unsqueeze(-1), dim=-2)
            delta = (vt - kv_mem) * bt
            m = m + kt.unsqueeze(-1) * delta.unsqueeze(-2)
            yt = torch.sum(m * qt.unsqueeze(-1), dim=-2)
            ys.append(yt)
        core = torch.stack(ys, dim=1)
        normed = self.norm(core.reshape(-1, self.head_v_dim).to(z_t.dtype), z_t.reshape(-1, self.head_v_dim))
        y_out = self.out_proj(normed.reshape(bsz, seq_len, self.value_dim))
        return y_out, m


class _MockDecoderLayer(nn.Module):
    def __init__(self, hidden_size: int, layer_type: str) -> None:
        super().__init__()
        self.layer_type = layer_type
        self.input_layernorm = nn.RMSNorm(hidden_size, eps=1e-6)
        self.post_attention_layernorm = nn.RMSNorm(hidden_size, eps=1e-6)
        if layer_type == "linear_attention":
            self.linear_attn = _MockQwen35GatedDeltaNet(hidden_size=hidden_size)
        else:
            self.self_attn = nn.Linear(hidden_size, hidden_size, bias=False)
        self.mlp = nn.Sequential(
            nn.Linear(hidden_size, hidden_size * 2, bias=False),
            nn.SiLU(),
            nn.Linear(hidden_size * 2, hidden_size, bias=False),
        )

    def forward(
        self,
        hidden_states: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        past_key_values: Any = None,
        layer_idx: int = 0,
        **_: Any,
    ) -> torch.Tensor:
        normed = self.input_layernorm(hidden_states)
        if self.layer_type == "linear_attention":
            st = past_key_values.get(layer_idx) if isinstance(past_key_values, dict) else None
            attn_out, new_st = self.linear_attn(normed, attention_mask=attention_mask, state=st)
            if isinstance(past_key_values, dict):
                past_key_values[layer_idx] = new_st
        else:
            attn_out = self.self_attn(normed)
        h = hidden_states + attn_out
        return h + self.mlp(self.post_attention_layernorm(h))


class _MockQwen35LM(nn.Module):
    def __init__(self, vocab_size: int = 128, hidden_size: int = 64) -> None:
        super().__init__()
        layer_types = ["linear_attention", "linear_attention", "linear_attention", "full_attention", "linear_attention", "linear_attention"]
        self.config = type(
            "MockCfg", (), {"hidden_size": hidden_size, "num_hidden_layers": len(layer_types), "layer_types": layer_types}
        )()
        self.embed_tokens = nn.Embedding(vocab_size, hidden_size)
        self.layers = nn.ModuleList([_MockDecoderLayer(hidden_size, lt) for lt in layer_types])
        self.norm = nn.RMSNorm(hidden_size, eps=1e-6)
        self.lm_head = nn.Linear(hidden_size, vocab_size, bias=False)

    def get_input_embeddings(self) -> nn.Embedding:
        return self.embed_tokens

    def forward(
        self,
        input_ids: torch.Tensor,
        attention_mask: torch.Tensor | None = None,
        past_key_values: Any = None,
        use_cache: bool = False,
        output_hidden_states: bool = False,
        **_: Any,
    ) -> Any:
        cache = {} if (use_cache and past_key_values is None) else (dict(past_key_values) if (use_cache and isinstance(past_key_values, dict)) else None)
        h = self.embed_tokens(input_ids)
        hs = [h] if output_hidden_states else None
        for idx, layer in enumerate(self.layers):
            h = layer(h, attention_mask=attention_mask, past_key_values=cache, layer_idx=idx)
            if hs is not None:
                hs.append(h)
        h = self.norm(h)
        if hs is not None:
            hs[-1] = h
        logits = self.lm_head(h)
        return type("MockOut", (), {"logits": logits, "past_key_values": cache, "hidden_states": tuple(hs) if hs else None})()


def load_qwen35_4b_wrapper(
    *,
    mock_tiny: bool = False,
    init_m_std: float = 0.05,
    init_p_scale: float = 1.0,
    seed: int = 20261001,
) -> EMFloatFormerQwenWrapper:
    """Load real frozen Qwen/Qwen3.5-4B (BF16 on CUDA) or CPU mock-tiny for self-test."""
    t0 = time.perf_counter()
    if mock_tiny:
        torch.manual_seed(seed)
        lm = _MockQwen35LM(vocab_size=128, hidden_size=64)
        meta = {
            "model_id": "mock_qwen35_tiny",
            "revision": "mock_local_cpu",
            "dtype": "float32",
            "is_mrope": False,
            "gpu_name": "cpu",
            "vram_gb": 0.0,
            "torch_version": torch.__version__,
            "cuda_version": str(torch.version.cuda),
            "load_wall_s": round(time.perf_counter() - t0, 3),
        }
        return EMFloatFormerQwenWrapper(
            lm=lm,
            tokenizer=None,
            device=torch.device("cpu"),
            dtype=torch.float32,
            model_meta=meta,
            init_m_std=init_m_std,
            init_p_scale=init_p_scale,
            seed=seed,
        )

    import transformers
    from transformers import AutoTokenizer, Qwen3_5ForConditionalGeneration

    assert torch.cuda.is_available(), "Real Qwen/Qwen3.5-4B requires CUDA GPU (Colab A100/L4)"
    device = torch.device("cuda:0")
    dtype = torch.bfloat16
    model_id = PINNED_QWEN_4B["model_id"]
    revision = PINNED_QWEN_4B["revision"]

    tokenizer = AutoTokenizer.from_pretrained(model_id, revision=revision)
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token_id = tokenizer.eos_token_id or 0

    try:
        lm = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id, revision=revision, dtype=dtype, low_cpu_mem_usage=True
        )
    except TypeError:
        lm = Qwen3_5ForConditionalGeneration.from_pretrained(
            model_id, revision=revision, torch_dtype=dtype, low_cpu_mem_usage=True
        )

    # Drop vision encoder to free VRAM (text-only Stage 10; verified bit-exact vs bypass)
    if hasattr(lm, "model") and hasattr(lm.model, "visual"):
        lm.model.visual = None
    if hasattr(lm, "visual"):
        lm.visual = None
    gc.collect()

    lm = lm.to(device=device, dtype=dtype)
    lm.eval()
    for p in lm.parameters():
        p.requires_grad_(False)

    props = torch.cuda.get_device_properties(0)
    text_cfg = getattr(lm.config, "text_config", lm.config)
    assert int(text_cfg.hidden_size) == PINNED_QWEN_4B["expected_hidden_size"]
    assert int(text_cfg.num_hidden_layers) == PINNED_QWEN_4B["expected_num_layers"]

    meta = {
        "model_id": model_id,
        "revision": revision,
        "dtype": "bfloat16",
        "is_mrope": True,
        "gpu_name": str(torch.cuda.get_device_name(0)),
        "vram_gb": round(float(props.total_memory) / (1024 ** 3), 2),
        "torch_version": str(torch.__version__),
        "cuda_version": str(torch.version.cuda),
        "transformers_version": str(transformers.__version__),
        "hidden_size": int(text_cfg.hidden_size),
        "num_layers": int(text_cfg.num_hidden_layers),
        "load_wall_s": round(time.perf_counter() - t0, 3),
    }
    return EMFloatFormerQwenWrapper(
        lm=lm,
        tokenizer=tokenizer,
        device=device,
        dtype=dtype,
        model_meta=meta,
        init_m_std=init_m_std,
        init_p_scale=init_p_scale,
        seed=seed,
    )


# ---------------------------------------------------------------------------
# Self-Test (CPU --mock-tiny): verifies whitelist, grad flow, Gate 0, kernel audit, cache eq
# ---------------------------------------------------------------------------

def run_cpu_self_test() -> dict[str, Any]:
    """Comprehensive pure-CPU unit test of EMFloatFormerQwenWrapper before touching Colab."""
    wrapper = load_qwen35_4b_wrapper(mock_tiny=True, seed=20261001)
    wl = wrapper.build_param_whitelist()
    assert wl["strict_isolation_passed"], "Parameter whitelist isolation failed"
    assert wrapper.gdn_indices == [0, 1, 2, 4, 5]
    assert wrapper.target_layer_idx == 2  # median of 5 GDN layers

    # 1. Verify cached-prefix tail equivalence vs full model forward
    dummy_pkt = contracts.pack_record_packet(
        np.array([1.0, 0.5 - 0.25j, -0.75 + 0.5j, 0.25j, 1.25, -0.5, 0.75j, 0.5 + 0.5j]),
        np.array([1.0, -0.25 + 0.5j, 0.5 + 0.25j, -0.5j, 0.75, 1.0, -0.25j, -0.5 + 0.25j]),
        flags_0=0x1F,
        flags_1=0x2E,
    ).hex()
    ids = torch.tensor([wrapper.carrier_token_ids + [25, 26, 27, 28, 29, 30]], dtype=torch.long)
    attn = torch.ones_like(ids)
    h_pre = wrapper.extract_pre_target_hidden(ids, attn)

    sess_full = PhysicalSessionState(
        packet=decode_packet_hex_batch([dummy_pkt]),
        prompt_lens=torch.tensor([11], dtype=torch.long),
        left_pad=torch.tensor([0], dtype=torch.long),
        ablation="full",
        step_ids=torch.ones_like(ids),
    )
    with wrapper.physical_session(sess_full):
        out_full = wrapper.lm(input_ids=ids, attention_mask=attn, use_cache=False).logits
    sess_tail = PhysicalSessionState(
        packet=decode_packet_hex_batch([dummy_pkt]),
        prompt_lens=torch.tensor([11], dtype=torch.long),
        left_pad=torch.tensor([0], dtype=torch.long),
        ablation="full",
        step_ids=torch.ones_like(ids),
    )
    h_tail = wrapper.forward_tail_from_pre_target(h_pre, attn, sess_tail)
    out_tail = wrapper.lm_head(h_tail)
    tail_err = float((out_full - out_tail).abs().max().item())
    assert tail_err < 1e-5, f"Tail equivalence failed: {tail_err}"

    # 2. Verify non-zero finite gradient flow to ALL 3 trainable params (P, M_alpha, M_beta)
    wrapper.bridge.zero_grad()
    loss = out_tail[:, -3:, :].pow(2).mean()
    loss.backward()
    g_p = float(wrapper.bridge.P.grad.norm().item())
    g_a = float(wrapper.bridge.M_alpha.grad.norm().item())
    g_b = float(wrapper.bridge.M_beta.grad.norm().item())
    assert g_p > 0.0 and g_a > 0.0 and g_b > 0.0, f"Zero gradient detected: P={g_p}, Ma={g_a}, Mb={g_b}"
    assert all(p.grad is None for p in wrapper.lm.parameters()), "Frozen backbone received grad!"

    # 3. Verify use_cache=True matches use_cache=False greedy generation + kernel audit
    audit_recs: list[dict[str, Any]] = []
    g_cached = wrapper.greedy_generate_batch(
        ["Probe P=1.0e1 test"],
        packet_hexes=[dummy_pkt],
        ablation="full",
        use_carrier_slots=True,
        max_new_tokens=6,
        use_cache=True,
        example_ids=["mock_0"],
        audit_records=audit_recs,
    )
    g_uncached = wrapper.greedy_generate_batch(
        ["Probe P=1.0e1 test"],
        packet_hexes=[dummy_pkt],
        ablation="full",
        use_carrier_slots=True,
        max_new_tokens=6,
        use_cache=False,
        example_ids=["mock_0"],
    )
    assert g_cached[0]["token_ids"] == g_uncached[0]["token_ids"], "use_cache mismatch!"
    assert len(audit_recs) >= 1, "No kernel audit records captured!"
    rec0 = audit_recs[0]
    q_arr = np.array(rec0["q_t_real_16"][0::2]) + 1j * np.array(rec0["q_t_real_16"][1::2])
    ref = contracts.apply_diagonal_operator(bytes.fromhex(rec0["packet_hex"]), q_arr)
    kern_err = float(np.max(np.abs(np.array(rec0["gate_input_34_reported"]) - ref["gate_input_34"])))
    assert kern_err < 1e-5, f"Kernel audit mismatch: {kern_err}"

    # 4. Verify Gate 0 pure-text bit-exact invariance
    g0_rows = [
        {"example_id": "m0", "prompt": "Hello world", "reset_cache": True},
        {"example_id": "m1", "prompt": "Follow up", "reset_cache": False},
        {"example_id": "m2", "prompt": "Reset turn", "reset_cache": True},
    ]
    sl_rows = [{"example_id": "s0", "prompt": "Probe P=1.0e1", "packet_hex": dummy_pkt, "packet_erased_hex": "00" * 34}]
    g0_rep = run_gate0_invariance_audit(wrapper, g0_rows, sl_rows, decode_steps=4)
    assert g0_rep["gate0_pass"], f"Mock Gate 0 failed: {g0_rep}"

    return {
        "ok": True,
        "tail_max_err": tail_err,
        "grad_norms": {"P": g_p, "M_alpha": g_a, "M_beta": g_b},
        "kernel_audit_max_err": kern_err,
        "gate0_pass": g0_rep["gate0_pass"],
        "trainable_params": wl["actual_trainable_params"],
    }


if __name__ == "__main__":
    print(json.dumps(run_cpu_self_test(), indent=2))
