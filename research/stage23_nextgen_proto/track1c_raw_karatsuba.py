"""`Track 1C-Raw` Karatsuba Raw-I/Q Conjugation Benchmark (`STAGE23_NEW_ARCH`).

Strictly distinct from pre-correlated `Z_corr` `Track 1C` (`research/stage22_bcont_1c`):
- Inputs are **raw un-correlated complex I/Q pairs** `(Re(u[t]), Im(u[t]))` and
  `(Re(v[t]), Im(v[t]))` placed on separate sequence tokens `[s_sys, u_0, v_0, ..., q_tok]`.
- Zero `np.vdot`, zero `torch.vdot`, zero pre-computed cross-correlations, and zero
  holonomy features enter the model input (`holonomy_wc=None`, `use_holonomy_injector=False`).
- Labels alone are derived via the exact 3-product Karatsuba conjugation identity:
      p1 = x_u * x_v
      p2 = y_u * y_v
      p3 = (x_u - y_u) * (x_v + y_v)
      Re(conj(u) * v) = p1 + p2
      Im(conj(u) * v) = p3 - p1 + p2 = x_u * y_v - y_u * x_v
- Classes:
  - `0` (`NEG`): `ACTIVE` raw pair with `Im(G_{uv}) < 0`
  - `1` (`POS`): `ACTIVE` raw pair with `Im(G_{uv}) > 0`
    Every `ACTIVE` root emits BOTH `(u, v)` and its exact `Z2_rev`-swapped twin
    `(v, u)`, matching `||u||`, `||v||`, `Re(G_{uv})`, and per-slot marginals
    identically while flipping `Im(G_{uv})` sign.
  - `2` (`ABSTAIN`): Matched zero-chirality controls:
    - `POWER_68`: matched per-sample RMS burst power `||u||^2 == ||v||^2 == P_active`,
      colinear (`v = +-u`), exact `Im(G_{uv}) == 0` (up to FP32 trig rounding).
    - `NULL_68`: zero-energy / zero-phase baseline (`u = v = 0`), exact
      `Im(G_{uv}) == 0`, identical sequence length and token roles.

Honest scientific control suite:
- `biprefix_skew`: `BiPrefix-GDN-v1` with explicit antisymmetric NoPE `[64:128]`
  `q^T J k` kernel (`skew_gate` initialized to `0.0`).
- `sym_only_ctrl`: Exact same block with `symmetric_only=True` (`W_K == W_Q`, skew
  disabled). In `mode="attn_kernel"` (no MLP/GDN cross-term confound), the score
  matrix is strictly symmetric PSD and pinned near `50%` `ACTIVE` chance.
- `unconstrained_dot_ctrl`: Separate `W_Q != W_K` standard softmax dot-product
  attention without explicit `J`. Included transparently because an unconstrained
  `W_Q^T W_K` product can itself approximate antisymmetric `J` inside the logit;
  no claim is made that only explicit `J` can solve synthetic `Track 1C-Raw`.
"""
from __future__ import annotations

from dataclasses import dataclass
import json
import math
import time
from typing import Any, Literal

import torch
import torch.nn as nn
import torch.nn.functional as F

from .biprefix_gdn_emff import (
    ARCH_TAG,
    BLOCK_NAME,
    BiPrefixGDNConfig,
    BiPrefixGDNEMFF,
    EMFFBypassLatch,
    SkewBilinearNoPEAttention,
)

BENCHMARK_NAME: str = "Track 1C-Raw"
STRATUM_ACTIVE: int = 0
STRATUM_POWER_68: int = 1
STRATUM_NULL_68: int = 2

LABEL_NEG: int = 0
LABEL_POS: int = 1
LABEL_ABSTAIN: int = 2

ArmKind = Literal["biprefix_skew", "sym_only_ctrl", "unconstrained_dot_ctrl"]
ReadoutMode = Literal["attn_kernel", "full_biprefix_gdn"]


def karatsuba_conj_mul(
    x_u: torch.Tensor,
    y_u: torch.Tensor,
    x_v: torch.Tensor,
    y_v: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Exact 3-product Karatsuba complex conjugation `conj(u) * v`.

    Computes `p1 = x_u * x_v`, `p2 = y_u * y_v`, `p3 = (x_u - y_u) * (x_v + y_v)`:
      - `re = p1 + p2 = x_u * x_v + y_u * y_v` (`Z2_rev`-even)
      - `im = p3 - p1 + p2 = x_u * y_v - y_u * x_v` (`Z2_rev`-odd wedge product)
    Used strictly for label generation and algebraic verification — NEVER fed as
    a model input feature in `Track 1C-Raw`.
    """
    p1 = x_u * x_v
    p2 = y_u * y_v
    p3 = (x_u - y_u) * (x_v + y_v)
    re = p1 + p2
    im = p3 - p1 + p2
    return re, im


@dataclass(frozen=True)
class Track1CRawBatch:
    """Raw un-correlated I/Q batch for `Track 1C-Raw`."""

    iq_tokens: torch.Tensor
    labels: torch.Tensor
    strata: torch.Tensor
    pair_ids: torch.Tensor
    im_truth: torch.Tensor
    re_truth: torch.Tensor
    power_truth: torch.Tensor

    @property
    def batch_size(self) -> int:
        return int(self.iq_tokens.shape[0])

    @property
    def burst_len(self) -> int:
        return int(self.iq_tokens.shape[1] // 2)


@dataclass(frozen=True)
class Track1CRawConfig:
    """Configuration for the fast CPU `Track 1C-Raw` Karatsuba conjugation benchmark."""

    burst_len: int = 4
    n_train_active_pairs: int = 256
    n_test_active_pairs: int = 96
    n_train_power_ctrl: int = 128
    n_train_null_ctrl: int = 128
    n_test_power_ctrl: int = 68
    n_test_null_ctrl: int = 68
    phi_min: float = 0.45
    phi_max: float = 2.65
    noise_std: float = 0.0
    burst_amplitude: float = 1.0
    d_model: int = 32
    head_dim: int = 128
    n_heads: int = 1
    n_gdn_heads: int = 1
    gdn_head_dim: int = 16
    nope_start: int = 64
    nope_end: int = 128
    n_biprefix_layers: int = 1
    n_gdn_layers: int = 1
    readout_mode: ReadoutMode = "attn_kernel"
    steps: int = 200
    batch_size: int = 64
    lr: float = 8e-3
    weight_decay: float = 0.0
    embed_init_std: float = 0.5
    seed: int = 23001
    arch_tag: str = ARCH_TAG

    def __post_init__(self) -> None:
        if self.arch_tag != ARCH_TAG:
            raise ValueError(f"Track1CRawConfig must be tagged {ARCH_TAG!r}")
        if self.burst_len < 1:
            raise ValueError("burst_len must be >= 1")
        if self.n_train_active_pairs < 1 or self.n_test_active_pairs < 1:
            raise ValueError("active pair counts must be >= 1")
        if not (0.0 < self.phi_min < self.phi_max < math.pi):
            raise ValueError("Require 0 < phi_min < phi_max < pi")
        if self.burst_amplitude <= 0.0:
            raise ValueError("burst_amplitude must be positive")
        if self.noise_std < 0.0:
            raise ValueError("noise_std must be non-negative")
        if self.readout_mode not in ("attn_kernel", "full_biprefix_gdn"):
            raise ValueError(f"Unknown readout_mode: {self.readout_mode!r}")


def _compute_burst_truth(
    u_re: torch.Tensor, u_im: torch.Tensor, v_re: torch.Tensor, v_im: torch.Tensor
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    re_s, im_s = karatsuba_conj_mul(u_re, u_im, v_re, v_im)
    re_mean = re_s.mean(dim=-1)
    im_mean = im_s.mean(dim=-1)
    pow_mean = 0.5 * (u_re * u_re + u_im * u_im + v_re * v_re + v_im * v_im).mean(dim=-1)
    return re_mean, im_mean, pow_mean


def build_track1c_raw_split(
    *,
    n_active_pairs: int,
    n_power_ctrl: int,
    n_null_ctrl: int,
    burst_len: int = 4,
    phi_min: float = 0.45,
    phi_max: float = 2.65,
    noise_std: float = 0.0,
    burst_amplitude: float = 1.0,
    seed: int = 23001,
) -> Track1CRawBatch:
    """Build a raw un-correlated complex I/Q split with matched `POWER_68` / `NULL_68` twins.

    Every active pair contributes BOTH `(u, v)` and `(v, u)` with the same
    `pair_id`, guaranteeing identical `||u||`, `||v||`, `Re(G_{uv})`, and slot
    marginals across `POS` and `NEG` classes while negating `Im(G_{uv})`.
    """
    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(seed))

    amp = float(burst_amplitude)
    u_re_parts: list[torch.Tensor] = []
    u_im_parts: list[torch.Tensor] = []
    v_re_parts: list[torch.Tensor] = []
    v_im_parts: list[torch.Tensor] = []
    labels_parts: list[torch.Tensor] = []
    strata_parts: list[torch.Tensor] = []
    pair_parts: list[torch.Tensor] = []

    if n_active_pairs > 0:
        theta = torch.rand((n_active_pairs, burst_len), generator=gen) * (2.0 * math.pi)
        phi = phi_min + torch.rand((n_active_pairs, 1), generator=gen) * (phi_max - phi_min)
        u_re = amp * torch.cos(theta)
        u_im = amp * torch.sin(theta)
        v_re = amp * torch.cos(theta + phi)
        v_im = amp * torch.sin(theta + phi)
        if noise_std > 0.0:
            u_re = u_re + noise_std * torch.randn(u_re.shape, generator=gen)
            u_im = u_im + noise_std * torch.randn(u_im.shape, generator=gen)
            v_re = v_re + noise_std * torch.randn(v_re.shape, generator=gen)
            v_im = v_im + noise_std * torch.randn(v_im.shape, generator=gen)

        _, im_fwd, _ = _compute_burst_truth(u_re, u_im, v_re, v_im)
        lbl_fwd = torch.where(
            im_fwd >= 0.0,
            torch.full((n_active_pairs,), LABEL_POS, dtype=torch.long),
            torch.full((n_active_pairs,), LABEL_NEG, dtype=torch.long),
        )
        lbl_rev = 1 - lbl_fwd  # Exact Z2_rev negation: POS <-> NEG
        pids = torch.arange(n_active_pairs, dtype=torch.long)

        # Forward (u, v) and exact reversed twin (v, u)
        u_re_parts.extend([u_re, v_re])
        u_im_parts.extend([u_im, v_im])
        v_re_parts.extend([v_re, u_re])
        v_im_parts.extend([v_im, u_im])
        labels_parts.extend([lbl_fwd, lbl_rev])
        strata_parts.extend(
            [
                torch.full((n_active_pairs,), STRATUM_ACTIVE, dtype=torch.long),
                torch.full((n_active_pairs,), STRATUM_ACTIVE, dtype=torch.long),
            ]
        )
        pair_parts.extend([pids, pids])

    if n_power_ctrl > 0:
        # Matched power twin: same RMS power amp^2, colinear v = +-u => Im(G_{uv}) == 0.
        theta_p = torch.rand((n_power_ctrl, burst_len), generator=gen) * (2.0 * math.pi)
        signs = torch.where(
            torch.rand((n_power_ctrl, 1), generator=gen) < 0.5,
            -torch.ones((n_power_ctrl, 1)),
            torch.ones((n_power_ctrl, 1)),
        )
        pu_re = amp * torch.cos(theta_p)
        pu_im = amp * torch.sin(theta_p)
        pv_re = signs * pu_re
        pv_im = signs * pu_im
        u_re_parts.append(pu_re)
        u_im_parts.append(pu_im)
        v_re_parts.append(pv_re)
        v_im_parts.append(pv_im)
        labels_parts.append(torch.full((n_power_ctrl,), LABEL_ABSTAIN, dtype=torch.long))
        strata_parts.append(torch.full((n_power_ctrl,), STRATUM_POWER_68, dtype=torch.long))
        pair_parts.append(torch.full((n_power_ctrl,), -1, dtype=torch.long))

    if n_null_ctrl > 0:
        # Zero-energy / zero-phase control twin: u = v = 0 => Im(G_{uv}) == 0 exact.
        zeros = torch.zeros((n_null_ctrl, burst_len), dtype=torch.float32)
        u_re_parts.append(zeros)
        u_im_parts.append(zeros.clone())
        v_re_parts.append(zeros.clone())
        v_im_parts.append(zeros.clone())
        labels_parts.append(torch.full((n_null_ctrl,), LABEL_ABSTAIN, dtype=torch.long))
        strata_parts.append(torch.full((n_null_ctrl,), STRATUM_NULL_68, dtype=torch.long))
        pair_parts.append(torch.full((n_null_ctrl,), -1, dtype=torch.long))

    u_re_all = torch.cat(u_re_parts, dim=0)
    u_im_all = torch.cat(u_im_parts, dim=0)
    v_re_all = torch.cat(v_re_parts, dim=0)
    v_im_all = torch.cat(v_im_parts, dim=0)
    labels = torch.cat(labels_parts, dim=0)
    strata = torch.cat(strata_parts, dim=0)
    pair_ids = torch.cat(pair_parts, dim=0)

    # Interleave raw un-correlated tokens: [u_0, v_0, u_1, v_1, ..., u_{L-1}, v_{L-1}].
    u_pair = torch.stack([u_re_all, u_im_all], dim=-1)
    v_pair = torch.stack([v_re_all, v_im_all], dim=-1)
    iq_tokens = (
        torch.stack([u_pair, v_pair], dim=2)
        .reshape(u_re_all.shape[0], 2 * burst_len, 2)
        .contiguous()
    )

    re_truth, im_truth, power_truth = _compute_burst_truth(u_re_all, u_im_all, v_re_all, v_im_all)
    return Track1CRawBatch(
        iq_tokens=iq_tokens,
        labels=labels,
        strata=strata,
        pair_ids=pair_ids,
        im_truth=im_truth,
        re_truth=re_truth,
        power_truth=power_truth,
    )


class Track1CRawClassifier(nn.Module):
    """Tiny `BiPrefix-GDN-v1` classifier on raw un-correlated I/Q pairs.

    Supports two readout modes:
    - `"attn_kernel"` (default): Isolated single `SkewBilinearNoPEAttention`
      layer (`L3`-style NoPE `[64:128]` `q^T J k`, no MLP or GDN cross-term
      confound) with pooled signal-prefix readout — directly proves the
      antisymmetric `J` kernel breaks the `Z2_rev` saddle while `symmetric_only`
      stays pinned near `50%` chance.
    - `"full_biprefix_gdn"`: Full `BiPrefix-GDN-v1` stack (`L0` biprefix +
      `L3` skew-bilinear NoPE `[64:128]` + `L4` streaming causal GDN) with late
      query-token readout at position `2*L_burst + 1`.
    """

    arch_tag: str = ARCH_TAG
    block_name: str = BLOCK_NAME

    def __init__(self, cfg: Track1CRawConfig, *, arm: ArmKind) -> None:
        super().__init__()
        if arm not in ("biprefix_skew", "sym_only_ctrl", "unconstrained_dot_ctrl"):
            raise ValueError(f"Unknown arm: {arm!r}")
        self.cfg = cfg
        self.arm: ArmKind = arm

        use_skew = arm == "biprefix_skew"
        sym_only = arm == "sym_only_ctrl"
        std = float(cfg.embed_init_std)

        # Strictly bias-free per-token raw I/Q encoder (no cross-token correlation).
        self.iq_proj = nn.Linear(2, cfg.d_model, bias=False)
        self.s_sys_embed = nn.Parameter(torch.randn(1, 1, cfg.d_model) * std)
        self.query_embed = nn.Parameter(torch.randn(1, 1, cfg.d_model) * std)
        self.role_embed = nn.Parameter(torch.randn(2, cfg.d_model) * std)  # 0=u, 1=v
        self.time_embed = nn.Parameter(torch.randn(cfg.burst_len, cfg.d_model) * std)

        if cfg.readout_mode == "attn_kernel":
            self.backbone_cfg: BiPrefixGDNConfig | None = None
            self.attn_block: SkewBilinearNoPEAttention | None = SkewBilinearNoPEAttention(
                d_model=cfg.d_model,
                head_dim=cfg.head_dim,
                n_heads=cfg.n_heads,
                nope_start=cfg.nope_start,
                nope_end=cfg.nope_end,
                use_skew_bilinear=use_skew,
                symmetric_only=sym_only,
                skew_gate_init=0.0,
                use_biprefix_mask=True,
            )
            self.backbone: BiPrefixGDNEMFF | None = None
        else:
            self.attn_block = None
            self.backbone_cfg = BiPrefixGDNConfig(
                d_model=cfg.d_model,
                head_dim=cfg.head_dim,
                n_heads=cfg.n_heads,
                n_gdn_heads=cfg.n_gdn_heads,
                gdn_head_dim=cfg.gdn_head_dim,
                nope_start=cfg.nope_start,
                nope_end=cfg.nope_end,
                n_biprefix_layers=cfg.n_biprefix_layers,
                n_gdn_layers=cfg.n_gdn_layers,
                use_skew_bilinear=use_skew,
                symmetric_only=sym_only,
                biprefix_uses_skew=use_skew,
                use_holonomy_injector=False,
                use_short_conv=False,
                skew_gate_init=0.0,
                mlp_ratio=1.0,
                arch_tag=ARCH_TAG,
            )
            self.backbone = BiPrefixGDNEMFF(self.backbone_cfg)

        self.head = nn.Linear(cfg.d_model, 3, bias=False)

    def embed_sequence(self, iq_tokens: torch.Tensor) -> tuple[torch.Tensor, EMFFBypassLatch]:
        bsz, n_sig, two = iq_tokens.shape
        if two != 2 or n_sig != 2 * self.cfg.burst_len:
            raise ValueError(
                f"Expected iq_tokens [B, {2 * self.cfg.burst_len}, 2], got {tuple(iq_tokens.shape)}"
            )
        sig_h = self.iq_proj(iq_tokens)  # strictly token-local raw I/Q!
        role_idx = torch.arange(n_sig, device=iq_tokens.device) % 2
        time_idx = torch.arange(n_sig, device=iq_tokens.device) // 2
        sig_h = (
            sig_h
            + self.role_embed[role_idx].unsqueeze(0)
            + self.time_embed[time_idx].unsqueeze(0)
        )

        s_sys = self.s_sys_embed.expand(bsz, -1, -1)
        q_tok = self.query_embed.expand(bsz, -1, -1)
        seq = torch.cat([s_sys, sig_h, q_tok], dim=1)

        sig_mask = torch.zeros((bsz, n_sig + 2), dtype=torch.bool, device=iq_tokens.device)
        sig_mask[:, 1 : 1 + n_sig] = True
        # Track 1C-Raw strictly forbids holonomy_wc injection.
        latch = EMFFBypassLatch(mode="active", sig_mask=sig_mask, holonomy_wc=None)
        return seq, latch

    def forward(
        self,
        iq_tokens: torch.Tensor,
        *,
        latch_override: EMFFBypassLatch | None = None,
    ) -> torch.Tensor:
        seq, default_latch = self.embed_sequence(iq_tokens)
        latch = default_latch if latch_override is None else latch_override
        n_sig = 2 * self.cfg.burst_len
        if self.attn_block is not None:
            h = self.attn_block(seq, latch=latch)
            return self.head(h[:, 1 : 1 + n_sig, :].mean(dim=1))
        assert self.backbone is not None
        h = self.backbone(seq, latch=latch)
        return self.head(h[:, -1, :])


@torch.no_grad()
def evaluate_track1c_raw(
    model: nn.Module,
    batch: Track1CRawBatch,
) -> dict[str, Any]:
    """Evaluate `Track 1C-Raw` metrics separately per stratum (`ACTIVE`, `POWER_68`, `NULL_68`)."""
    model.eval()
    logits = model(batch.iq_tokens)
    preds = logits.argmax(dim=-1)

    active_mask = batch.strata == STRATUM_ACTIVE
    power_mask = batch.strata == STRATUM_POWER_68
    null_mask = batch.strata == STRATUM_NULL_68

    active_signed_acc = 0.0
    active_binary_acc = 0.0
    strict_pair_acc = 0.0
    z2_flip_rate = 0.0
    n_pairs = 0
    if bool(active_mask.any().item()):
        a_logits = logits[active_mask]
        a_preds = preds[active_mask]
        a_labels = batch.labels[active_mask]
        a_pids = batch.pair_ids[active_mask]
        active_signed_acc = float((a_preds == a_labels).float().mean().item())
        bin_preds = (a_logits[:, LABEL_POS] > a_logits[:, LABEL_NEG]).long()
        active_binary_acc = float((bin_preds == a_labels).float().mean().item())

        unique_pids = torch.unique(a_pids)
        both_ok = 0
        flipped = 0
        for pid in unique_pids.tolist():
            idxs = torch.nonzero(a_pids == pid, as_tuple=False).squeeze(-1)
            if idxs.numel() != 2:
                continue
            n_pairs += 1
            i0, i1 = int(idxs[0].item()), int(idxs[1].item())
            if int(a_preds[i0].item()) == int(a_labels[i0].item()) and int(
                a_preds[i1].item()
            ) == int(a_labels[i1].item()):
                both_ok += 1
            if int(bin_preds[i0].item()) != int(bin_preds[i1].item()):
                flipped += 1
        if n_pairs > 0:
            strict_pair_acc = both_ok / float(n_pairs)
            z2_flip_rate = flipped / float(n_pairs)

    def _ctrl_metrics(mask: torch.Tensor) -> dict[str, float]:
        if not bool(mask.any().item()):
            return {"n": 0.0, "abstain_acc": 0.0, "false_chirality_rate": 0.0, "signed_margin": 0.0}
        c_logits = logits[mask]
        c_preds = preds[mask]
        return {
            "n": float(int(mask.sum().item())),
            "abstain_acc": float((c_preds == LABEL_ABSTAIN).float().mean().item()),
            "false_chirality_rate": float((c_preds != LABEL_ABSTAIN).float().mean().item()),
            "signed_margin": float(
                (c_logits[:, LABEL_POS] - c_logits[:, LABEL_NEG]).abs().mean().item()
            ),
        }

    p_stats = _ctrl_metrics(power_mask)
    n_stats = _ctrl_metrics(null_mask)
    power_im_max = (
        float(batch.im_truth[power_mask].abs().max().item()) if bool(power_mask.any()) else 0.0
    )
    null_im_max = (
        float(batch.im_truth[null_mask].abs().max().item()) if bool(null_mask.any()) else 0.0
    )
    active_power_mean = (
        float(batch.power_truth[active_mask].mean().item()) if bool(active_mask.any()) else 0.0
    )
    power_ctrl_mean = (
        float(batch.power_truth[power_mask].mean().item()) if bool(power_mask.any()) else 0.0
    )

    return {
        "arm": getattr(model, "arm", "unknown"),
        "arch_tag": ARCH_TAG,
        "benchmark": BENCHMARK_NAME,
        "overall_acc": float((preds == batch.labels).float().mean().item()),
        "active_signed_acc": active_signed_acc,
        "active_binary_acc": active_binary_acc,
        "strict_pair_acc": strict_pair_acc,
        "z2_flip_rate": z2_flip_rate,
        "n_active_pairs": n_pairs,
        "power_68": p_stats,
        "null_68": n_stats,
        "power_68_im_truth_max_abs": power_im_max,
        "null_68_im_truth_max_abs": null_im_max,
        "active_power_mean": active_power_mean,
        "power_68_power_mean": power_ctrl_mean,
    }


def _count_trainable_params(model: nn.Module) -> int:
    return int(sum(p.numel() for p in model.parameters() if p.requires_grad))


def train_track1c_raw_arm(
    cfg: Track1CRawConfig,
    *,
    arm: ArmKind,
    train_batch: Track1CRawBatch,
    test_batch: Track1CRawBatch,
) -> dict[str, Any]:
    """Train one `Track 1C-Raw` arm on CPU and return metrics + step-1 saddle diagnostics."""
    torch.manual_seed(int(cfg.seed))
    model = Track1CRawClassifier(cfg, arm=arm)
    opt = torch.optim.AdamW(model.parameters(), lr=cfg.lr, weight_decay=cfg.weight_decay)

    gen = torch.Generator(device="cpu")
    gen.manual_seed(int(cfg.seed) + 17)

    t0 = time.perf_counter()
    n_train = train_batch.batch_size
    bsz = min(int(cfg.batch_size), n_train)
    step1_skew_gate_grad_norm = 0.0
    final_loss = 0.0

    model.train()
    for step in range(1, cfg.steps + 1):
        idx = torch.randint(0, n_train, (bsz,), generator=gen)
        xb = train_batch.iq_tokens[idx]
        yb = train_batch.labels[idx]

        opt.zero_grad(set_to_none=True)
        logits = model(xb)
        loss = F.cross_entropy(logits, yb)
        loss.backward()

        if step == 1 and arm == "biprefix_skew":
            grads: list[float] = []
            for name, param in model.named_parameters():
                if "skew_gate" in name and param.grad is not None:
                    grads.append(float(param.grad.detach().float().norm().item()))
            if grads:
                step1_skew_gate_grad_norm = math.sqrt(sum(g * g for g in grads))

        torch.nn.utils.clip_grad_norm_(model.parameters(), max_norm=1.0)
        opt.step()
        final_loss = float(loss.detach().item())

    wall_s = time.perf_counter() - t0
    metrics = evaluate_track1c_raw(model, test_batch)
    metrics.update(
        {
            "readout_mode": cfg.readout_mode,
            "trainable_params": _count_trainable_params(model),
            "steps": int(cfg.steps),
            "wall_seconds": float(wall_s),
            "final_train_loss": final_loss,
            "step1_skew_gate_grad_norm": step1_skew_gate_grad_norm,
        }
    )
    return metrics


def run_track1c_raw_comparison(
    cfg: Track1CRawConfig | None = None,
    *,
    include_unconstrained_dot: bool = True,
) -> dict[str, Any]:
    """Run matched `biprefix_skew` vs `sym_only_ctrl` (and optional unconstrained dot) benchmark."""
    if cfg is None:
        cfg = Track1CRawConfig()
    train_batch = build_track1c_raw_split(
        n_active_pairs=cfg.n_train_active_pairs,
        n_power_ctrl=cfg.n_train_power_ctrl,
        n_null_ctrl=cfg.n_train_null_ctrl,
        burst_len=cfg.burst_len,
        phi_min=cfg.phi_min,
        phi_max=cfg.phi_max,
        noise_std=cfg.noise_std,
        burst_amplitude=cfg.burst_amplitude,
        seed=cfg.seed,
    )
    test_batch = build_track1c_raw_split(
        n_active_pairs=cfg.n_test_active_pairs,
        n_power_ctrl=cfg.n_test_power_ctrl,
        n_null_ctrl=cfg.n_test_null_ctrl,
        burst_len=cfg.burst_len,
        phi_min=cfg.phi_min,
        phi_max=cfg.phi_max,
        noise_std=cfg.noise_std,
        burst_amplitude=cfg.burst_amplitude,
        seed=cfg.seed + 100003,
    )
    arms: list[ArmKind] = ["biprefix_skew", "sym_only_ctrl"]
    if include_unconstrained_dot:
        arms.append("unconstrained_dot_ctrl")

    results: dict[str, Any] = {}
    for arm in arms:
        results[arm] = train_track1c_raw_arm(
            cfg, arm=arm, train_batch=train_batch, test_batch=test_batch
        )

    return {
        "arch_tag": ARCH_TAG,
        "block_name": BLOCK_NAME,
        "benchmark": BENCHMARK_NAME,
        "readout_mode": cfg.readout_mode,
        "distinct_from_z_corr_track1c": True,
        "seed": int(cfg.seed),
        "steps": int(cfg.steps),
        "burst_len": int(cfg.burst_len),
        "arms": results,
    }


def main() -> None:
    torch.set_num_threads(1)
    report = run_track1c_raw_comparison()
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
