"""Phase 1 Option A `$0` CPU Diagnostic Controls (Part A: F.A1-F.A4).

Executes all four Astra-prescribed CPU diagnostic controls strictly on CPU
(``$0.00`` Modal / ``$0.00`` Colab) without modifying ``iq_frontend.py``,
``phase1_legibility_probe.py``, ``phase1_option_a_probe.py``, or any legacy
result directory:

1. F.A1 — Amplitude Factorized Row-Space + Fixed-Slot Readout Check
2. F.A2 — Timing 64-Block Local Energy / Change-Edge Probe Check
3. F.A3 — Token-Level Directed C5 (``c2 * conj(c1)``) Check
4. F.A4 — Frequency Within-Band Coherence & Zero-Train Hann ``L=64, H=16`` Check
"""
from __future__ import annotations

import argparse
import datetime as dt
import gc
import json
import math
import time
from dataclasses import replace
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .colab_utils import repo_rel_posix
from .iq_frontend import (
    ASINH_KAPPA,
    COMPAND_KAPPA,
    META_TOKEN_IN_DIM,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    RAW_GAIN_KNOTS,
    RAW_GAIN_MAX,
    RAW_GAIN_MIN,
    RAW_TOKEN_IN_DIM,
    RAW_W_GAIN,
    RAW_W_WAVE,
    RAW_WAVE_DIMS,
    SAMPLES_PER_RAW_TOKEN,
    SPEC_FREQ_BANDS,
    SPEC_HEADER_DIMS,
    SPEC_PER_BAND_DIMS,
    SPEC_TIME_REGIONS,
    SPEC_TOKEN_IN_DIM,
    STFT_SCALES,
    TOTAL_PAGE_TOKENS,
    AcquisitionMetadata,
    ReversibleIQFrontend,
    _as_complex_page_tensor,
    build_metadata_features,
    build_raw_block_features,
    build_spectral_coherence_features,
    decode_c1_bit,
    decode_c1_paired_scalar,
    encode_c1_bit,
    encode_c1_paired_scalar,
    sphere_lift_unit,
)
from .phase1_legibility_probe import (
    PHASE1_COORD_DIM,
    PHASE1_MAX_READER_PARAMS,
    PHASE1_NUM_HEADS,
    PHASE1_NUM_POOL_QUERIES,
    PHASE1_PROBE_WIDTH,
    Phase1EndpointSuite,
    Phase1Example,
    Phase1LinearProbe,
    Phase1TwinPair,
    _build_targets_tensor,
    _compute_probe_loss,
    _decode_probe_predictions,
    _encode_meta_only_batch,
    _endpoint_out_dim,
    _equalize_timing_twin_meta_only_bf16,
    _make_raised_cosine_envelope,
    _sanitize_text_full,
    build_phase1_coord_features,
    build_phase1_token_valid_mask,
    clone_frontend_ablation_modes,
    count_trainable_params,
    load_phase1_frontend_checkpoint,
    score_endpoint_prediction,
    wilson_ci,
    wrap_pi,
    write_phase1_sanitized_json,
)
from .phase1_option_a_probe import (
    OPT_A_ALPHA_MAX,
    OPT_A_ALPHA_MIN,
    OPT_A_CALIB_EPS,
    OPT_A_PROBE_FIT_SEED,
    CalibratedPhase1ShallowProbe,
    check_no_constant_pair_output,
    compute_train_only_coord_scale,
    generate_opt_a_endpoint_suite,
)
from .public_datasets import assert_allowlist_clean, default_external_cache_dir

STAGE14B_EXPECTED_SHA256: str = (
    "ba4822a0dcffb81cfbb2cbc70f59f27290e7f55ea99bb367537f738dad2fe698"
)
ZERO_TRAIN_L64_NFFT: int = 64
ZERO_TRAIN_L64_HOP: int = 16
BAND_CENTERS_16: np.ndarray = np.array(
    [(float(b) - 7.5) / float(SPEC_FREQ_BANDS) for b in range(SPEC_FREQ_BANDS)],
    dtype=np.float64,
)
MAX_REPORT_BYTES: int = 4 * 1024 * 1024


# ---------------------------------------------------------------------------
# 0. Portable Checkpoint Resolution & Cached Orthogonal Projector
# ---------------------------------------------------------------------------


def resolve_stage14b_checkpoint(
    checkpoint_path: Path | str | None = None,
    repo_root: Path | str | None = None,
) -> Path:
    """Resolve ``stage14b_full_final.pt`` portably via ``default_external_cache_dir``."""
    if checkpoint_path is not None and str(checkpoint_path).strip():
        p = Path(checkpoint_path).expanduser().resolve()
        if not p.is_file():
            raise FileNotFoundError(f"Requested checkpoint does not exist: {p.name}")
        return p
    rr = (
        Path(repo_root).resolve()
        if repo_root is not None
        else Path(__file__).resolve().parents[2]
    )
    cache_dir = default_external_cache_dir(rr)
    ckpt = cache_dir / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
    if not ckpt.is_file():
        raise FileNotFoundError(
            "Default external Stage 14B checkpoint stage14b_full_final.pt not found"
        )
    return ckpt


class CachedOrthoProjector:
    """Caches orthonormal ``Q_raw``, ``Q_spec``, ``Q_meta`` and scalar betas once.

    Avoids recomputing LAPACK ``torch.linalg.qr`` on ``(2560, 307)`` every batch
    while remaining float-exact to ``ReversibleIQFrontend``.
    """

    def __init__(self, fe_full: ReversibleIQFrontend) -> None:
        fe_full.eval()
        self.hidden_size = int(fe_full.hidden_size)
        self.q_raw = fe_full.raw_proj.orthogonal_weight().detach().cpu().float()
        self.q_spec = fe_full.spec_proj.orthogonal_weight().detach().cpu().float()
        self.q_meta = fe_full.meta_proj.orthogonal_weight().detach().cpu().float()
        self.beta_raw = float(fe_full.raw_proj.beta.detach().cpu().item())
        self.beta_spec = float(fe_full.spec_proj.beta.detach().cpu().item())
        self.beta_meta = float(fe_full.meta_proj.beta.detach().cpu().item())

    def project_raw(self, raw_feats: torch.Tensor) -> torch.Tensor:
        return F.linear(raw_feats.to(dtype=torch.float32), self.q_raw) * self.beta_raw

    def project_spec(self, spec_feats: torch.Tensor) -> torch.Tensor:
        return F.linear(spec_feats.to(dtype=torch.float32), self.q_spec) * self.beta_spec

    def project_meta(self, meta_feats: torch.Tensor) -> torch.Tensor:
        return F.linear(meta_feats.to(dtype=torch.float32), self.q_meta) * self.beta_meta

    def invert_raw(self, raw_emb: torch.Tensor) -> torch.Tensor:
        return torch.matmul(raw_emb.to(dtype=torch.float32) / self.beta_raw, self.q_raw)

    def invert_spec(self, spec_emb: torch.Tensor) -> torch.Tensor:
        return torch.matmul(spec_emb.to(dtype=torch.float32) / self.beta_spec, self.q_spec)

    def invert_meta(self, meta_emb: torch.Tensor) -> torch.Tensor:
        return torch.matmul(meta_emb.to(dtype=torch.float32) / self.beta_meta, self.q_meta)

    @torch.no_grad()
    def encode_components(
        self,
        examples: Sequence[Phase1Example],
        *,
        batch_size: int = 128,
        include_spec: bool = True,
        include_spec_pow: bool = False,
        include_meta: bool = True,
        return_spec_feats: bool = False,
    ) -> dict[str, torch.Tensor]:
        """Encode frozen components in FP32 CPU using cached orthonormal weights."""
        bsz = max(1, int(batch_size))
        raw_chunks: list[torch.Tensor] = []
        spec_full_chunks: list[torch.Tensor] = []
        spec_pow_chunks: list[torch.Tensor] = []
        meta_chunks: list[torch.Tensor] = []
        spec_feats_chunks: list[torch.Tensor] = []

        for st in range(0, len(examples), bsz):
            sub = examples[st : st + bsz]
            bx = np.stack([ex.waveform for ex in sub], axis=0)
            bm = [ex.metadata for ex in sub]
            iq_t = _as_complex_page_tensor(bx, device="cpu")
            valid_samples = torch.tensor(
                [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in bm],
                dtype=torch.long,
            )
            raw_feats, _ = build_raw_block_features(iq_t, valid_samples)
            raw_chunks.append(self.project_raw(raw_feats))

            if include_spec:
                sf = build_spectral_coherence_features(iq_t, valid_samples, power_only=False)
                spec_full_chunks.append(self.project_spec(sf))
                if return_spec_feats:
                    spec_feats_chunks.append(sf)
            if include_spec_pow:
                sp = build_spectral_coherence_features(iq_t, valid_samples, power_only=True)
                spec_pow_chunks.append(self.project_spec(sp))
            if include_meta:
                s_idx = torch.arange(PAGE_SAMPLES).unsqueeze(0)
                vm = s_idx < valid_samples.unsqueeze(1)
                x_c = torch.where(vm, iq_t, torch.zeros_like(iq_t))
                page_pow = (x_c.real.pow(2) + x_c.imag.pow(2)).sum(dim=-1) / valid_samples.float().clamp(min=1.0)
                page_rms = torch.sqrt(page_pow.clamp(min=0.0))
                mf = build_metadata_features(bm, page_rms, device="cpu")
                meta_chunks.append(self.project_meta(mf))

        out: dict[str, torch.Tensor] = {"raw_emb": torch.cat(raw_chunks, dim=0)}
        raw_chunks.clear()
        if include_spec:
            out["spec_full_emb"] = torch.cat(spec_full_chunks, dim=0)
            spec_full_chunks.clear()
        if include_spec_pow:
            out["spec_pow_emb"] = torch.cat(spec_pow_chunks, dim=0)
            spec_pow_chunks.clear()
        if include_meta:
            out["meta_emb"] = torch.cat(meta_chunks, dim=0)
            meta_chunks.clear()
        if return_spec_feats and spec_feats_chunks:
            out["spec_full_feats"] = torch.cat(spec_feats_chunks, dim=0)
            spec_feats_chunks.clear()
        return out

    @torch.no_grad()
    def extract_preproj_features(
        self,
        examples: Sequence[Phase1Example],
        *,
        batch_size: int = 128,
        include_spec: bool = True,
        include_meta: bool = True,
    ) -> dict[str, torch.Tensor]:
        """Extract compact pre-projection FP32 features (~9x less RAM than D=2560 tokens)."""
        bsz = max(1, int(batch_size))
        raw_chunks: list[torch.Tensor] = []
        spec_chunks: list[torch.Tensor] = []
        meta_chunks: list[torch.Tensor] = []

        for st in range(0, len(examples), bsz):
            sub = examples[st : st + bsz]
            bx = np.stack([ex.waveform for ex in sub], axis=0)
            bm = [ex.metadata for ex in sub]
            iq_t = _as_complex_page_tensor(bx, device="cpu")
            valid_samples = torch.tensor(
                [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in bm],
                dtype=torch.long,
            )
            rf, _ = build_raw_block_features(iq_t, valid_samples)
            raw_chunks.append(rf)
            if include_spec:
                spec_chunks.append(build_spectral_coherence_features(iq_t, valid_samples, power_only=False))
            if include_meta:
                s_idx = torch.arange(PAGE_SAMPLES).unsqueeze(0)
                vm = s_idx < valid_samples.unsqueeze(1)
                x_c = torch.where(vm, iq_t, torch.zeros_like(iq_t))
                page_pow = (x_c.real.pow(2) + x_c.imag.pow(2)).sum(dim=-1) / valid_samples.float().clamp(min=1.0)
                page_rms = torch.sqrt(page_pow.clamp(min=0.0))
                meta_chunks.append(build_metadata_features(bm, page_rms, device="cpu"))

        out: dict[str, torch.Tensor] = {"raw_feats": torch.cat(raw_chunks, dim=0)}
        raw_chunks.clear()
        if include_spec:
            out["spec_feats"] = torch.cat(spec_chunks, dim=0)
            spec_chunks.clear()
        if include_meta:
            out["meta_feats"] = torch.cat(meta_chunks, dim=0)
            meta_chunks.clear()
        return out

    def project_full_batch(
        self,
        raw_feats_b: torch.Tensor,
        spec_feats_b: torch.Tensor | None,
        meta_feats_b: torch.Tensor,
        *,
        erase_raw: bool = False,
    ) -> torch.Tensor:
        bsz = int(raw_feats_b.shape[0])
        r_e = (
            torch.zeros((bsz, NUM_RAW_TOKENS, self.hidden_size), dtype=torch.float32)
            if erase_raw
            else self.project_raw(raw_feats_b)
        )
        s_e = (
            self.project_spec(spec_feats_b)
            if spec_feats_b is not None
            else torch.zeros((bsz, NUM_SPEC_TOKENS, self.hidden_size), dtype=torch.float32)
        )
        m_e = self.project_meta(meta_feats_b)
        return torch.cat([r_e, s_e, m_e], dim=1)


@torch.no_grad()
def _compute_coord_scale_from_feats(
    probe: CalibratedPhase1ShallowProbe,
    projector: CachedOrthoProjector,
    raw_feats: torch.Tensor,
    spec_feats: torch.Tensor,
    meta_feats: torch.Tensor,
    coord_feats: torch.Tensor,
    token_valid_mask: torch.Tensor,
    *,
    erase_raw: bool = False,
    calib_split_id: str = "opt_a_train",
    batch_size: int = 256,
) -> dict[str, Any]:
    """Chunked exact parity to ``compute_train_only_coord_scale`` without holding full [N,92,D]."""
    n_samples = int(raw_feats.shape[0])
    w_t = probe.tok_proj.weight.detach().to(dtype=torch.float32)
    sum_sq_t = 0.0
    sum_sq_c = 0.0
    valid_tok_cnt = 0
    width = int(probe.width)
    for st in range(0, n_samples, max(1, int(batch_size))):
        en = min(st + max(1, int(batch_size)), n_samples)
        bx = projector.project_full_batch(
            raw_feats[st:en], spec_feats[st:en], meta_feats[st:en], erase_raw=erase_raw
        )
        bc = coord_feats[st:en].to(dtype=torch.float32)
        bm = token_valid_mask[st:en].to(dtype=torch.bool)
        bx = bx * bm.unsqueeze(-1).to(dtype=torch.float32)
        zt = F.linear(bx, w_t, bias=None)
        zc = probe.coord_proj(bc)
        pzt = zt - zt.mean(dim=-1, keepdim=True)
        pzc = zc - zc.mean(dim=-1, keepdim=True)
        cnt = int(bm.sum().item())
        if cnt > 0:
            sum_sq_t += float(pzt[bm].to(dtype=torch.float64).pow(2).sum().item())
            sum_sq_c += float(pzc[bm].to(dtype=torch.float64).pow(2).sum().item())
            valid_tok_cnt += cnt
    denom = float(valid_tok_cnt * width)
    s_t = math.sqrt(sum_sq_t / denom)
    s_c = math.sqrt(sum_sq_c / denom)
    eps_f = float(OPT_A_CALIB_EPS)
    a_min, a_max = float(OPT_A_ALPHA_MIN), float(OPT_A_ALPHA_MAX)
    if s_t <= eps_f:
        alpha, raw_alpha, alpha_clipped, st_zero_fallback = 1.0, 1.0, False, True
    else:
        raw_alpha = s_t / max(s_c, eps_f)
        alpha = min(max(raw_alpha, a_min), a_max)
        alpha_clipped = bool(alpha != raw_alpha)
        st_zero_fallback = False
    return {
        "alpha": float(alpha),
        "raw_alpha": float(raw_alpha),
        "S_t": float(s_t),
        "S_c": float(s_c),
        "alpha_min": a_min,
        "alpha_max": a_max,
        "alpha_clipped": alpha_clipped,
        "st_zero_fallback": st_zero_fallback,
        "eps": eps_f,
        "calib_split_id": str(calib_split_id),
        "valid_token_count": int(valid_tok_cnt),
    }


def _assemble_full_tokens(comp: Mapping[str, torch.Tensor], *, dtype: torch.dtype = torch.float32) -> torch.Tensor:
    out = torch.cat([comp["raw_emb"], comp["spec_full_emb"], comp["meta_emb"]], dim=1)
    return out.to(dtype=dtype)


# ---------------------------------------------------------------------------
# 1. Item 1: Amplitude Factorized Row-Space + Fixed-Slot Readout Check (F.A1)
# ---------------------------------------------------------------------------


def build_linear_probe_routing_matrix(
    coord_feats: torch.Tensor,
    token_valid_mask: torch.Tensor,
) -> torch.Tensor:
    """Build exact ``[B, 19, 92]`` slot-routing matrix ``C(q)`` matching ``Phase1LinearProbe.pool_tokens``."""
    cf = coord_feats.to(dtype=torch.float32)
    m = token_valid_mask.to(dtype=torch.float32, device=cf.device)
    bsz = int(cf.shape[0])
    c_mat = torch.zeros((bsz, Phase1LinearProbe.NUM_POOLED_VECS, TOTAL_PAGE_TOKENS), dtype=torch.float32, device=cf.device)

    for k in range(8):
        sl = slice(k * 8, (k + 1) * 8)
        den = m[:, sl].sum(dim=1, keepdim=True).clamp(min=1.0)
        c_mat[:, k, sl] = m[:, sl] / den

    for s_idx in range(3):
        sl = slice(NUM_RAW_TOKENS + s_idx * 8, NUM_RAW_TOKENS + (s_idx + 1) * 8)
        den = m[:, sl].sum(dim=1, keepdim=True).clamp(min=1.0)
        c_mat[:, 8 + s_idx, sl] = m[:, sl] / den

    for j in range(NUM_META_TOKENS):
        c_mat[:, 11 + j, NUM_RAW_TOKENS + NUM_SPEC_TOKENS + j] = m[:, NUM_RAW_TOKENS + NUM_SPEC_TOKENS + j]

    for iv_i in range(2):
        ov = cf[:, :, 10 + 2 * iv_i] * m
        fl = cf[:, 0, 11 + 2 * iv_i].unsqueeze(-1)
        ov_raw = ov[:, :NUM_RAW_TOKENS]
        ov_spec = ov[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS]
        den_raw = ov_raw.sum(dim=1, keepdim=True).clamp(min=1e-6)
        den_spec = ov_spec.sum(dim=1, keepdim=True).clamp(min=1e-6)
        c_mat[:, 15 + 2 * iv_i, :NUM_RAW_TOKENS] = (ov_raw / den_raw) * fl
        c_mat[:, 16 + 2 * iv_i, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS] = (ov_spec / den_spec) * fl

    return c_mat


def extract_linear_probe_row_space(probe: Phase1LinearProbe) -> dict[str, torch.Tensor]:
    """Extract query-independent per-token row space ``W_rows`` and QR basis ``Q_rows``."""
    w = probe.head.weight.detach().cpu().float()  # [out_dim, 19 * D]
    b = probe.head.bias.detach().cpu().float()    # [out_dim]
    d_model = int(probe.d_model)
    out_dim = int(probe.out_dim)
    w_slots = w.reshape(out_dim, Phase1LinearProbe.NUM_POOLED_VECS, d_model)
    w_rows = w_slots.reshape(out_dim * Phase1LinearProbe.NUM_POOLED_VECS, d_model)  # [19*out_dim, D]
    q_rows, _ = torch.linalg.qr(w_rows.transpose(0, 1), mode="reduced")  # [D, r]
    return {
        "w_rows": w_rows,
        "bias": b,
        "q_rows": q_rows,
    }


def build_orthogonal_complement_basis(
    q_base: torch.Tensor,
    target_width: int,
    *,
    seed: int = 1341901,
) -> torch.Tensor:
    """Extend orthonormal ``q_base [D, r]`` deterministically to ``[D, target_width]``."""
    d_model, r = int(q_base.shape[0]), int(q_base.shape[1])
    if target_width < r:
        raise ValueError(f"target_width={target_width} < rank={r}")
    if target_width == r:
        q_out, _ = torch.linalg.qr(q_base.float(), mode="reduced")
        return q_out
    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    rand_cols = torch.randn((d_model, target_width - r), generator=gen, dtype=torch.float32)
    # Two-pass Gram-Schmidt orthogonalization against q_base
    for _ in range(2):
        rand_cols = rand_cols - q_base @ (q_base.transpose(0, 1) @ rand_cols)
    q_comp, _ = torch.linalg.qr(rand_cols, mode="reduced")
    q_full = torch.cat([q_base, q_comp], dim=1)
    q_full, r_mat = torch.linalg.qr(q_full, mode="reduced")
    diag_sign = torch.where(torch.diagonal(r_mat) >= 0.0, 1.0, -1.0)
    return q_full * diag_sign.unsqueeze(0)


def factorized_linear_probe_forward(
    tokens: torch.Tensor,
    coord_feats: torch.Tensor,
    token_valid_mask: torch.Tensor,
    w_rows: torch.Tensor,
    bias: torch.Tensor,
    *,
    out_dim: int = 1,
    slot_mask: torch.Tensor | None = None,
) -> torch.Tensor:
    """Compute ``y_l = b_l + sum_{a,j} C_{a,j}(q) (w_{a,l}^T x_j)`` via query-blind token projection."""
    x = tokens.to(dtype=torch.float32)
    z = F.linear(x, w_rows.to(device=x.device, dtype=torch.float32))  # [B, 92, out_dim*19]
    c_mat = build_linear_probe_routing_matrix(coord_feats, token_valid_mask)
    if slot_mask is not None:
        c_mat = c_mat * slot_mask.to(device=c_mat.device, dtype=torch.float32).view(1, -1, 1)
    bsz, n_tok = int(x.shape[0]), int(x.shape[1])
    z_r = z.view(bsz, n_tok, int(out_dim), Phase1LinearProbe.NUM_POOLED_VECS)
    return bias.to(device=x.device, dtype=torch.float32).unsqueeze(0) + torch.einsum(
        "baj,bjla->bl", c_mat, z_r
    )


def prepool_linear_probe_fit(
    *,
    endpoint: str,
    train_tokens: torch.Tensor | None,
    train_coords: torch.Tensor,
    train_mask: torch.Tensor,
    train_examples: Sequence[Phase1Example] | None = None,
    d_model: int,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    weight_decay: float = 1e-2,
    seed: int = OPT_A_PROBE_FIT_SEED,
    slot_mask: torch.Tensor | None = None,
    precomputed_pooled_all: torch.Tensor | None = None,
    train_targets: torch.Tensor | None = None,
) -> tuple[Phase1LinearProbe, dict[str, Any]]:
    """Train ``Phase1LinearProbe`` using pre-pooled ``C(q) @ tokens`` (exact algebraic match)."""
    torch.manual_seed(int(seed))
    out_dim = _endpoint_out_dim(endpoint)
    probe = Phase1LinearProbe(d_model=d_model, out_dim=out_dim)
    probe.train()

    if precomputed_pooled_all is not None:
        pooled_all = precomputed_pooled_all
    else:
        assert train_tokens is not None
        with torch.no_grad():
            c_mat = build_linear_probe_routing_matrix(train_coords, train_mask)
            if slot_mask is not None:
                c_mat = c_mat * slot_mask.to(dtype=torch.float32).view(1, -1, 1)
            pooled_all = torch.bmm(c_mat, train_tokens.to(dtype=torch.float32)).reshape(
                int(train_tokens.shape[0]), Phase1LinearProbe.NUM_POOLED_VECS * int(d_model)
            )
    y_all = train_targets if train_targets is not None else _build_targets_tensor(endpoint, train_examples)  # type: ignore[arg-type]

    opt = torch.optim.AdamW(probe.parameters(), lr=float(lr), weight_decay=float(weight_decay))
    n_samples = int(pooled_all.shape[0])
    bsz = max(1, int(batch_size))
    n_epochs = max(1, int(epochs))
    steps_per_ep = max(1, (n_samples + bsz - 1) // bsz)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(
        opt, T_max=n_epochs * steps_per_ep, eta_min=float(lr) * 0.05
    )
    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    final_loss = 0.0
    step_idx = 0

    for _ in range(n_epochs):
        perm = torch.randperm(n_samples, generator=gen)
        for st in range(0, n_samples, bsz):
            step_idx += 1
            idx = perm[st : st + bsz]
            opt.zero_grad(set_to_none=True)
            pred = probe.head(pooled_all[idx])
            loss = _compute_probe_loss(endpoint, pred, y_all[idx])
            loss.backward()
            torch.nn.utils.clip_grad_norm_(probe.parameters(), 1.0)
            opt.step()
            sched.step()
            final_loss = float(loss.item())

    probe.eval()
    n_params = count_trainable_params(probe)
    for p in probe.parameters():
        p.requires_grad_(False)
    return probe, {
        "n_params": int(n_params),
        "total_steps": step_idx,
        "final_loss": final_loss,
    }


class FactorizedFixedSlotProbe(nn.Module):
    """Fixed 19-slot ``C(q)`` reader isolating rank, LN placement, and coord mixing."""

    def __init__(
        self,
        d_model: int,
        width: int,
        out_dim: int = 1,
        *,
        proj_trainable: bool = True,
        proj_bias: bool = True,
        ln_mode: str = "none",
        coord_mode: str = "none",
        coord_scale: float = 1.0,
        coord_trainable: bool = True,
        tok_only_zero_tokens: bool = False,
        slot_mask: torch.Tensor | None = None,
    ) -> None:
        super().__init__()
        if ln_mode not in ("none", "pre", "post"):
            raise ValueError(f"Invalid ln_mode={ln_mode!r}")
        if coord_mode not in ("none", "with_coords", "coords_only"):
            raise ValueError(f"Invalid coord_mode={coord_mode!r}")
        self.d_model = int(d_model)
        self.width = int(width)
        self.out_dim = int(out_dim)
        self.ln_mode = ln_mode
        self.coord_mode = coord_mode
        self.tok_only_zero_tokens = bool(tok_only_zero_tokens)

        self.tok_proj = nn.Linear(self.d_model, self.width, bias=bool(proj_bias))
        if not proj_trainable:
            for p in self.tok_proj.parameters():
                p.requires_grad_(False)

        if coord_mode != "none":
            self.coord_proj: nn.Linear | None = nn.Linear(PHASE1_COORD_DIM, self.width, bias=False)
            if not coord_trainable:
                for p in self.coord_proj.parameters():
                    p.requires_grad_(False)
        else:
            self.coord_proj = None

        self.register_buffer("coord_scale", torch.tensor(float(coord_scale), dtype=torch.float32))
        if ln_mode in ("pre", "post"):
            self.norm: nn.LayerNorm | None = nn.LayerNorm(self.width)
        else:
            self.norm = None

        if slot_mask is None:
            sm = torch.ones((Phase1LinearProbe.NUM_POOLED_VECS,), dtype=torch.float32)
        else:
            sm = slot_mask.to(dtype=torch.float32).clone()
        self.register_buffer("slot_mask", sm)
        self.head = nn.Linear(Phase1LinearProbe.NUM_POOLED_VECS * self.width, self.out_dim)

    def forward_precomputed_proj(
        self,
        proj_tok: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> torch.Tensor:
        h = proj_tok
        if self.coord_mode == "coords_only":
            h = torch.zeros_like(h)
        if self.coord_proj is not None:
            h = h + self.coord_scale * self.coord_proj(coord_feats.to(dtype=torch.float32, device=h.device))
        if self.ln_mode == "pre" and self.norm is not None:
            h = self.norm(h)
        c_mat = build_linear_probe_routing_matrix(coord_feats, token_valid_mask)
        c_mat = c_mat * self.slot_mask.view(1, -1, 1)
        pooled = torch.bmm(c_mat, h)
        if self.ln_mode == "post" and self.norm is not None:
            pooled = self.norm(pooled)
        return self.head(pooled.reshape(h.shape[0], -1))

    def forward(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> torch.Tensor:
        x = tokens.to(dtype=torch.float32)
        vm = token_valid_mask.to(dtype=torch.float32, device=x.device).unsqueeze(-1)
        if self.coord_mode == "coords_only" or self.tok_only_zero_tokens:
            h = torch.zeros((x.shape[0], x.shape[1], self.width), dtype=torch.float32, device=x.device)
        else:
            h = self.tok_proj(x * vm)
        if self.coord_proj is not None:
            h = h + self.coord_scale * self.coord_proj(coord_feats.to(dtype=torch.float32, device=x.device))
        if self.ln_mode == "pre" and self.norm is not None:
            h = self.norm(h)
        c_mat = build_linear_probe_routing_matrix(coord_feats, token_valid_mask)
        c_mat = c_mat * self.slot_mask.view(1, -1, 1)
        pooled = torch.bmm(c_mat, h)
        if self.ln_mode == "post" and self.norm is not None:
            pooled = self.norm(pooled)
        return self.head(pooled.reshape(x.shape[0], -1))


def _manual_mha(
    mha: nn.MultiheadAttention,
    q_in: torch.Tensor,
    kv_in: torch.Tensor,
    key_padding_mask: torch.Tensor,
    *,
    is_self: bool,
) -> torch.Tensor:
    """CPU-fast manual multihead attention mathematically matching ``nn.MultiheadAttention``."""
    bsz, l_q, width = int(q_in.shape[0]), int(q_in.shape[1]), int(q_in.shape[2])
    l_k = int(kv_in.shape[1])
    n_heads = int(mha.num_heads)
    head_dim = width // n_heads
    w_in = mha.in_proj_weight
    b_in = mha.in_proj_bias

    if is_self and q_in is kv_in:
        qkv = F.linear(q_in, w_in, b_in).view(bsz, l_q, 3, n_heads, head_dim).permute(2, 0, 3, 1, 4)
        q, k, v = qkv[0], qkv[1], qkv[2]
    else:
        w_q, w_k, w_v = w_in.chunk(3, dim=0)
        b_q, b_k, b_v = b_in.chunk(3, dim=0)
        q = F.linear(q_in, w_q, b_q).view(bsz, l_q, n_heads, head_dim).transpose(1, 2)
        k = F.linear(kv_in, w_k, b_k).view(bsz, l_k, n_heads, head_dim).transpose(1, 2)
        v = F.linear(kv_in, w_v, b_v).view(bsz, l_k, n_heads, head_dim).transpose(1, 2)

    scores = torch.matmul(q, k.transpose(-2, -1)) / math.sqrt(float(head_dim))
    if bool(key_padding_mask.any().item()):
        scores = scores.masked_fill(key_padding_mask.view(bsz, 1, 1, l_k), float("-inf"))
    attn = torch.softmax(scores, dim=-1)
    out = torch.matmul(attn, v).transpose(1, 2).reshape(bsz, l_q, width)
    return F.linear(out, mha.out_proj.weight, mha.out_proj.bias)


class FastCalibratedShallowProbe(CalibratedPhase1ShallowProbe):
    """CPU-fast ``CalibratedPhase1ShallowProbe`` supporting ``no_in_norm`` and ``raw_is_zero``."""

    def __init__(
        self,
        d_model: int,
        out_dim: int,
        *,
        coord_scale: float = 1.0,
        no_in_norm: bool = False,
        freeze_tok_proj: bool = False,
        zero_coords: bool = False,
        raw_is_zero: bool = False,
    ) -> None:
        super().__init__(d_model=d_model, out_dim=out_dim, coord_scale=coord_scale)
        self.no_in_norm = bool(no_in_norm)
        self.freeze_tok_proj = bool(freeze_tok_proj)
        self.zero_coords = bool(zero_coords)
        self.raw_is_zero = bool(raw_is_zero)
        if self.freeze_tok_proj:
            for p in self.tok_proj.parameters():
                p.requires_grad_(False)

    def forward_with_diagnostics(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
        *,
        precomputed_tok: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, dict[str, torch.Tensor]]:
        vm = token_valid_mask.to(dtype=torch.bool, device=coord_feats.device)
        if precomputed_tok is not None:
            tok_out = precomputed_tok
            tok_weight_only = precomputed_tok
        else:
            x = tokens.to(dtype=torch.float32) * vm.unsqueeze(-1).to(dtype=torch.float32)
            if self.raw_is_zero:
                tail_w = F.linear(x[:, NUM_RAW_TOKENS:, :], self.tok_proj.weight, bias=None)
                raw_w = torch.zeros((x.shape[0], NUM_RAW_TOKENS, self.width), dtype=torch.float32, device=x.device)
                tok_weight_only = torch.cat([raw_w, tail_w], dim=1)
                tok_out = tok_weight_only + self.tok_proj.bias.view(1, 1, -1)
            else:
                tok_weight_only = F.linear(x, self.tok_proj.weight, bias=None)
                tok_out = tok_weight_only + self.tok_proj.bias.view(1, 1, -1)

        if self.zero_coords:
            coord_scaled = torch.zeros_like(tok_out)
        else:
            coord_raw = self.coord_proj(coord_feats.to(dtype=torch.float32, device=tok_out.device))
            scale_val = float(self.coord_scale.item())
            coord_scaled = coord_raw if scale_val == 1.0 else (self.coord_scale * coord_raw)

        pre_ln = tok_out + coord_scaled
        h_in = pre_ln if self.no_in_norm else self.in_norm(pre_ln)

        kpm = ~vm
        all_masked = kpm.all(dim=1)
        if bool(all_masked.any().item()):
            kpm = kpm.clone()
            kpm[all_masked, 0] = False

        sa_out = _manual_mha(self.self_attn, h_in, h_in, kpm, is_self=True)
        h_sa = self.sa_norm(h_in + sa_out)
        q = self.pool_queries.expand(h_in.shape[0], -1, -1)
        p_out = _manual_mha(self.pool_attn, q, h_sa, kpm, is_self=False)
        p_flat = self.pool_norm(p_out).reshape(h_in.shape[0], self.num_queries * self.width)
        logits = self.mlp(p_flat)
        return logits, {
            "tok_weight_only": tok_weight_only,
            "coord_scaled": coord_scaled,
            "pre_ln": pre_ln,
            "post_ln": h_in,
            "post_pool": p_flat,
            "valid_mask": vm,
        }


def _fit_fixed_slot_probe(
    probe: FactorizedFixedSlotProbe,
    endpoint: str,
    train_tokens: torch.Tensor | None,
    train_coords: torch.Tensor,
    train_mask: torch.Tensor,
    train_examples: Sequence[Phase1Example] | None,
    *,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    weight_decay: float = 1e-2,
    seed: int = OPT_A_PROBE_FIT_SEED,
    precomputed_pooled_x: torch.Tensor | None = None,
    precomputed_pooled_c: torch.Tensor | None = None,
    precomputed_c_sum: torch.Tensor | None = None,
    precomputed_pre_tok: torch.Tensor | None = None,
    train_targets: torch.Tensor | None = None,
) -> FactorizedFixedSlotProbe:
    probe.train()
    y_all = train_targets if train_targets is not None else _build_targets_tensor(endpoint, train_examples)  # type: ignore[arg-type]
    n_samples = int(train_coords.shape[0])
    bsz = max(1, int(batch_size))
    n_epochs = max(1, int(epochs))
    steps_per_ep = max(1, (n_samples + bsz - 1) // bsz)

    # Fast pre-computation when tok_proj is frozen or precomputed tensors supplied
    tok_frozen = not any(p.requires_grad for p in probe.tok_proj.parameters())
    pre_tok: torch.Tensor | None = precomputed_pre_tok
    pre_pooled: torch.Tensor | None = None
    pooled_x: torch.Tensor | None = precomputed_pooled_x
    pooled_c: torch.Tensor | None = precomputed_pooled_c
    c_sum: torch.Tensor | None = precomputed_c_sum

    if pre_tok is not None:
        if probe.coord_mode == "none" and probe.ln_mode == "none":
            with torch.no_grad():
                c_mat = build_linear_probe_routing_matrix(train_coords, train_mask)
                c_mat = c_mat * probe.slot_mask.view(1, -1, 1)
                pre_pooled = torch.bmm(c_mat, pre_tok).reshape(n_samples, -1)
    elif pooled_x is not None:
        if tok_frozen and probe.coord_mode == "none" and probe.ln_mode == "none":
            with torch.no_grad():
                h_p = F.linear(pooled_x, probe.tok_proj.weight, bias=None)
                if probe.tok_proj.bias is not None and c_sum is not None:
                    h_p = h_p + c_sum * probe.tok_proj.bias.view(1, 1, -1)
                pre_pooled = h_p.reshape(n_samples, -1)
    elif tok_frozen:
        with torch.no_grad():
            if probe.coord_mode == "coords_only" or probe.tok_only_zero_tokens:
                pre_tok = torch.zeros((n_samples, TOTAL_PAGE_TOKENS, probe.width), dtype=torch.float32)
            else:
                assert train_tokens is not None
                vm = train_mask.to(dtype=torch.float32).unsqueeze(-1)
                pre_tok = probe.tok_proj(train_tokens.to(dtype=torch.float32) * vm)
            if probe.coord_mode == "none" and probe.ln_mode == "none":
                c_mat = build_linear_probe_routing_matrix(train_coords, train_mask)
                c_mat = c_mat * probe.slot_mask.view(1, -1, 1)
                pre_pooled = torch.bmm(c_mat, pre_tok).reshape(n_samples, -1)
    elif probe.ln_mode in ("none", "post") and probe.coord_mode in ("none", "with_coords") and not probe.tok_only_zero_tokens:
        # Pool tokens & coords once when linear tok_proj/coord_proj commute with C(q)
        assert train_tokens is not None
        with torch.no_grad():
            c_mat = build_linear_probe_routing_matrix(train_coords, train_mask)
            c_mat = c_mat * probe.slot_mask.view(1, -1, 1)
            pooled_x = torch.bmm(c_mat, train_tokens.to(dtype=torch.float32))
            pooled_c = torch.bmm(c_mat, train_coords.to(dtype=torch.float32)) if probe.coord_proj is not None else None
            c_sum = c_mat.sum(dim=-1, keepdim=True)  # [N, 19, 1]

    opt = torch.optim.AdamW([p for p in probe.parameters() if p.requires_grad], lr=float(lr), weight_decay=float(weight_decay))
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=n_epochs * steps_per_ep, eta_min=float(lr) * 0.05)
    gen = torch.Generator(device="cpu").manual_seed(int(seed))

    for _ in range(n_epochs):
        perm = torch.randperm(n_samples, generator=gen)
        for st in range(0, n_samples, bsz):
            idx = perm[st : st + bsz]
            opt.zero_grad(set_to_none=True)
            if pre_pooled is not None:
                pred = probe.head(pre_pooled[idx])
            elif pre_tok is not None:
                pred = probe.forward_precomputed_proj(pre_tok[idx], train_coords[idx], train_mask[idx])
            elif pooled_x is not None:
                h_p = F.linear(pooled_x[idx], probe.tok_proj.weight, bias=None)
                if probe.tok_proj.bias is not None:
                    h_p = h_p + c_sum[idx] * probe.tok_proj.bias.view(1, 1, -1)
                if probe.coord_proj is not None and pooled_c is not None:
                    h_p = h_p + probe.coord_scale * probe.coord_proj(pooled_c[idx])
                if probe.ln_mode == "post" and probe.norm is not None:
                    h_p = probe.norm(h_p)
                pred = probe.head(h_p.reshape(len(idx), -1))
            else:
                pred = probe(train_tokens[idx], train_coords[idx], train_mask[idx])
            loss = _compute_probe_loss(endpoint, pred, y_all[idx])
            loss.backward()
            torch.nn.utils.clip_grad_norm_([p for p in probe.parameters() if p.requires_grad], 1.0)
            opt.step()
            sched.step()

    probe.eval()
    for p in probe.parameters():
        p.requires_grad_(False)
    return probe


def _fit_fast_shallow_probe(
    probe: FastCalibratedShallowProbe,
    endpoint: str,
    train_tokens: torch.Tensor | None,
    train_coords: torch.Tensor,
    train_mask: torch.Tensor,
    train_examples: Sequence[Phase1Example] | None,
    *,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    weight_decay: float = 1e-2,
    seed: int = OPT_A_PROBE_FIT_SEED,
    precomputed_pre_tok: torch.Tensor | None = None,
    train_targets: torch.Tensor | None = None,
) -> FastCalibratedShallowProbe:
    probe.train()
    y_all = train_targets if train_targets is not None else _build_targets_tensor(endpoint, train_examples)  # type: ignore[arg-type]
    n_samples = int(train_coords.shape[0])
    bsz = max(1, int(batch_size))
    n_epochs = max(1, int(epochs))
    steps_per_ep = max(1, (n_samples + bsz - 1) // bsz)

    pre_tok: torch.Tensor | None = precomputed_pre_tok
    if pre_tok is None and probe.freeze_tok_proj:
        assert train_tokens is not None
        with torch.no_grad():
            vm = train_mask.to(dtype=torch.float32).unsqueeze(-1)
            pre_tok = probe.tok_proj(train_tokens.to(dtype=torch.float32) * vm)

    opt = torch.optim.AdamW([p for p in probe.parameters() if p.requires_grad], lr=float(lr), weight_decay=float(weight_decay))
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=n_epochs * steps_per_ep, eta_min=float(lr) * 0.05)
    gen = torch.Generator(device="cpu").manual_seed(int(seed))

    for _ in range(n_epochs):
        perm = torch.randperm(n_samples, generator=gen)
        for st in range(0, n_samples, bsz):
            idx = perm[st : st + bsz]
            opt.zero_grad(set_to_none=True)
            pt_b = pre_tok[idx] if pre_tok is not None else None
            tok_b = train_tokens[idx] if train_tokens is not None else pt_b  # unused when precomputed_tok is not None
            pred, _ = probe.forward_with_diagnostics(
                tok_b, train_coords[idx], train_mask[idx], precomputed_tok=pt_b  # type: ignore[arg-type]
            )
            loss = _compute_probe_loss(endpoint, pred, y_all[idx])
            loss.backward()
            torch.nn.utils.clip_grad_norm_([p for p in probe.parameters() if p.requires_grad], 1.0)
            opt.step()
            sched.step()

    probe.eval()
    for p in probe.parameters():
        p.requires_grad_(False)
    return probe


def _swap_ab_coords(coords: torch.Tensor) -> torch.Tensor:
    out = coords.clone()
    out[:, :, 10:12] = coords[:, :, 12:14]
    out[:, :, 12:14] = coords[:, :, 10:12]
    return out


@torch.no_grad()
def _eval_binary_probe_arm(
    probe: nn.Module,
    pairs: Sequence[Phase1TwinPair],
    t0: torch.Tensor,
    t1: torch.Tensor,
    c0: torch.Tensor,
    c1: torch.Tensor,
    mk0: torch.Tensor,
    mk1: torch.Tensor,
    *,
    batch_size: int = 256,
    compute_route_swap: bool = True,
) -> dict[str, Any]:
    probe.eval()
    n_pairs = len(pairs)
    out0_list: list[np.ndarray] = []
    out1_list: list[np.ndarray] = []
    sw0_list: list[np.ndarray] = []
    sw1_list: list[np.ndarray] = []

    for st in range(0, n_pairs, batch_size):
        en = min(st + batch_size, n_pairs)
        o0 = probe(t0[st:en], c0[st:en], mk0[st:en]).cpu().float().numpy()
        o1 = probe(t1[st:en], c1[st:en], mk1[st:en]).cpu().float().numpy()
        out0_list.append(o0)
        out1_list.append(o1)
        if compute_route_swap:
            s0 = probe(t0[st:en], _swap_ab_coords(c0[st:en]), mk0[st:en]).cpu().float().numpy()
            s1 = probe(t1[st:en], _swap_ab_coords(c1[st:en]), mk1[st:en]).cpu().float().numpy()
            sw0_list.append(s0)
            sw1_list.append(s1)

    a0 = np.concatenate(out0_list, axis=0)
    a1 = np.concatenate(out1_list, axis=0)
    p0 = [1 if float(a0[i, 0]) >= 0.0 else -1 for i in range(n_pairs)]
    p1 = [1 if float(a1[i, 0]) >= 0.0 else -1 for i in range(n_pairs)]
    ok0 = [int(p0[i] == int(pairs[i].member_0.target_value)) for i in range(n_pairs)]
    ok1 = [int(p1[i] == int(pairs[i].member_1.target_value)) for i in range(n_pairs)]
    both = [int(ok0[i] and ok1[i]) for i in range(n_pairs)]
    const_d = check_no_constant_pair_output(a0, a1, endpoint="amplitude_ordering")
    w_ci = wilson_ci(int(sum(both)), n_pairs, alpha=0.10, one_sided=True)

    res: dict[str, Any] = {
        "both_correct_acc": float(np.mean(both)),
        "marginal_acc": float(sum(ok0) + sum(ok1)) / float(2 * n_pairs),
        "lcb90": float(w_ci["lcb"]),
        "pair_outcomes": both,
        "logits_0": a0[:, 0],
        "logits_1": a1[:, 0],
        "no_constant_pair_output": bool(const_d["no_constant_pair_output"]),
        "same_sign_frac": float(const_d["same_sign_frac"]),
        "delta_logit_mean_abs": float(np.mean(np.abs(a0[:, 0] - a1[:, 0]))),
    }
    if compute_route_swap:
        sa0 = np.concatenate(sw0_list, axis=0)
        sa1 = np.concatenate(sw1_list, axis=0)
        orig_all = np.concatenate([a0[:, 0], a1[:, 0]], axis=0)
        swap_all = np.concatenate([sa0[:, 0], sa1[:, 0]], axis=0)
        flips = (orig_all >= 0.0) != (swap_all >= 0.0)
        anti_err = np.abs(orig_all + swap_all)
        res["route_swap_flip_rate"] = float(np.mean(flips))
        res["route_swap_antisym_err_mean"] = float(np.mean(anti_err))
        res["route_swap_antisym_err_max"] = float(np.max(anti_err))
    return res


def _compute_amp_pair_strata_stats(
    pairs: Sequence[Phase1TwinPair],
    pair_outcomes: Sequence[int],
) -> dict[str, Any]:
    """Stratify amplitude pairs by ``base_amp``, ``sep_db``, and ``is_calibrated``."""
    log_bases: list[float] = []
    sep_dbs: list[float] = []
    cals: list[bool] = []
    for p in pairs:
        ex = p.member_0
        (on_a, off_a), (on_b, off_b) = ex.query_intervals
        rms_a = float(np.sqrt(np.mean(np.abs(ex.waveform[on_a:off_a].astype(np.complex128)) ** 2)))
        rms_b = float(np.sqrt(np.mean(np.abs(ex.waveform[on_b:off_b].astype(np.complex128)) ** 2)))
        lo = max(min(rms_a, rms_b), 1e-12)
        hi = max(rms_a, rms_b)
        log_bases.append(math.log10(lo))
        sep_dbs.append(20.0 * math.log10(hi / lo))
        cals.append(bool(ex.metadata.is_calibrated))

    outcomes = np.asarray(pair_outcomes, dtype=np.float64)
    lb = np.asarray(log_bases, dtype=np.float64)
    sd = np.asarray(sep_dbs, dtype=np.float64)
    ca = np.asarray(cals, dtype=bool)

    def _bin_stats(mask: np.ndarray) -> dict[str, Any]:
        cnt = int(np.sum(mask))
        return {"count": cnt, "both_correct_acc": float(np.mean(outcomes[mask])) if cnt > 0 else 0.0}

    return {
        "base_amp_log10": {
            "[-3,-1.5)": _bin_stats((lb >= -3.5) & (lb < -1.5)),
            "[-1.5,0)": _bin_stats((lb >= -1.5) & (lb < 0.0)),
            "[0,1.5]": _bin_stats(lb >= 0.0),
        },
        "sep_db": {
            "[4.5,8)": _bin_stats(sd < 8.0),
            "[8,11)": _bin_stats((sd >= 8.0) & (sd < 11.0)),
            "[11,14]": _bin_stats(sd >= 11.0),
        },
        "is_calibrated": {
            "True": _bin_stats(ca),
            "False": _bin_stats(~ca),
        },
    }


@torch.no_grad()
def _compute_twin_diff_subspace_coverage(
    q_basis: torch.Tensor,
    t0: torch.Tensor,
    t1: torch.Tensor,
    c0: torch.Tensor,
    mk0: torch.Tensor,
    mk1: torch.Tensor,
) -> dict[str, float]:
    """Compute ``||Q^T (x0 - x1)||_2 / ||x0 - x1||_2`` token-wise and slot-pooled."""
    q = q_basis.to(dtype=torch.float32)
    diff = (t0 - t1).to(dtype=torch.float32)
    # Token-wise over raw tokens overlapping iv1 or iv2
    ov_any = ((c0[:, :NUM_RAW_TOKENS, 10] + c0[:, :NUM_RAW_TOKENS, 12]) > 0.0) & mk0[:, :NUM_RAW_TOKENS] & mk1[:, :NUM_RAW_TOKENS]
    d_tok = diff[:, :NUM_RAW_TOKENS, :][ov_any]
    tok_den = d_tok.norm(dim=-1).clamp(min=1e-12)
    tok_num = (d_tok @ q).norm(dim=-1)
    tok_cov = float((tok_num / tok_den).mean().item()) if d_tok.shape[0] > 0 else 0.0

    # Slot-pooled (slots 15..18 and all 19)
    cm0 = build_linear_probe_routing_matrix(c0, mk0)
    pooled_diff = torch.bmm(cm0, diff)  # [N, 19, D]
    d_q = pooled_diff[:, 15:19, :].reshape(-1, diff.shape[-1])
    q_den = d_q.norm(dim=-1).clamp(min=1e-12)
    q_num = (d_q @ q).norm(dim=-1)
    slot_cov_15_18 = float((q_num / q_den).mean().item()) if d_q.shape[0] > 0 else 0.0

    d_all = pooled_diff.reshape(-1, diff.shape[-1])
    a_den = d_all.norm(dim=-1).clamp(min=1e-12)
    a_num = (d_all @ q).norm(dim=-1)
    slot_cov_all = float((a_num / a_den).mean().item()) if d_all.shape[0] > 0 else 0.0

    return {
        "token_iv_overlap_cov": tok_cov,
        "slot_15_18_cov": slot_cov_15_18,
        "slot_all_19_cov": slot_cov_all,
    }


def run_amplitude_cpu_controls(
    projector: CachedOrthoProjector,
    *,
    num_train_pairs: int = 2048,
    num_eval_pairs: int = 512,
    num_heldout_pairs: int = 512,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    skip_learned_pool: bool = False,
) -> dict[str, Any]:
    """Execute Item 1: Amplitude Factorized Row-Space + Fixed-Slot Readout Check."""
    ep = "amplitude_ordering"
    d_model = projector.hidden_size

    tr_suite = generate_opt_a_endpoint_suite(ep, split="opt_a_train", num_pairs=int(num_train_pairs))
    tr_exs = [ex for p in tr_suite.pairs for ex in (p.member_0, p.member_1)]
    tr_coords = build_phase1_coord_features(tr_exs)
    tr_mask = build_phase1_token_valid_mask(tr_exs)
    y_tr = _build_targets_tensor(ep, tr_exs)

    # Template-ID invariance check on first 8 examples
    mutated_exs = [replace(ex, template_id="mutated_tpl_xyz", split="mutated_split") for ex in tr_exs[:8]]
    c_orig = projector.encode_components(tr_exs[:8], batch_size=8, include_spec=True, include_meta=True)
    c_mut = projector.encode_components(mutated_exs, batch_size=8, include_spec=True, include_meta=True)
    tpl_inv_max_diff = max(
        float((c_orig[k] - c_mut[k]).abs().max().item()) for k in ("raw_emb", "spec_full_emb", "meta_emb")
    )
    del c_orig, c_mut, mutated_exs

    tr_feats = projector.extract_preproj_features(tr_exs, batch_size=batch_size, include_spec=True, include_meta=True)
    tr_raw_feats = tr_feats["raw_feats"]
    tr_spec_feats = tr_feats["spec_feats"]
    tr_meta_feats = tr_feats["meta_feats"]
    del tr_feats, tr_exs, tr_suite
    gc.collect()

    n_tr = int(tr_raw_feats.shape[0])
    bsz = max(1, int(batch_size))

    # Shared init state dict matching Option A
    torch.manual_seed(OPT_A_PROBE_FIT_SEED)
    base_cal_init = CalibratedPhase1ShallowProbe(d_model=d_model, out_dim=1, coord_scale=1.0)
    shared_init_sd = {k: v.detach().cpu().clone() for k, v in base_cal_init.state_dict().items()}
    cal_info = _compute_coord_scale_from_feats(
        base_cal_init, projector, tr_raw_feats, tr_spec_feats, tr_meta_feats, tr_coords, tr_mask,
        erase_raw=False, calib_split_id="opt_a_train",
    )
    alpha_calib = float(cal_info["alpha"])
    del base_cal_init

    # Precompute pooled_tr [N, 19, D] (~0.79 GB) and pre_tok_init [N, 92, 64] (~96 MB) in batches
    c_mat_tr = build_linear_probe_routing_matrix(tr_coords, tr_mask)
    pooled_tr = torch.empty((n_tr, Phase1LinearProbe.NUM_POOLED_VECS, d_model), dtype=torch.float32)
    pre_tok_init = torch.empty((n_tr, TOTAL_PAGE_TOKENS, PHASE1_PROBE_WIDTH), dtype=torch.float32)
    w_init_tp = shared_init_sd["tok_proj.weight"]
    b_init_tp = shared_init_sd["tok_proj.bias"]
    with torch.no_grad():
        for st in range(0, n_tr, bsz):
            en = min(st + bsz, n_tr)
            xb = projector.project_full_batch(tr_raw_feats[st:en], tr_spec_feats[st:en], tr_meta_feats[st:en])
            pooled_tr[st:en] = torch.bmm(c_mat_tr[st:en], xb)
            vm_b = tr_mask[st:en].to(dtype=torch.float32).unsqueeze(-1)
            pre_tok_init[st:en] = F.linear(xb * vm_b, w_init_tp, b_init_tp)
        pooled_c = torch.bmm(c_mat_tr, tr_coords.to(dtype=torch.float32))
        c_sum = c_mat_tr.sum(dim=-1, keepdim=True)
    del c_mat_tr

    # 1) Exact Phase1LinearProbe refit + W_rows extraction
    lin_probe, lin_tel = prepool_linear_probe_fit(
        endpoint=ep, train_tokens=None, train_coords=tr_coords, train_mask=tr_mask,
        d_model=d_model, epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
        precomputed_pooled_all=pooled_tr.reshape(n_tr, -1), train_targets=y_tr,
    )
    row_info = extract_linear_probe_row_space(lin_probe)
    w_rows = row_info["w_rows"]       # [19, D]
    lin_bias = row_info["bias"]       # [1]
    q_rows = row_info["q_rows"]       # [D, 19]
    q_rows_64 = build_orthogonal_complement_basis(q_rows, 64, seed=1341901)

    # Train fixed-slot arms on opt_a_train
    arms: dict[str, tuple[str, Any]] = {}
    arms["D2560_fixed_slot"] = ("linear", lin_probe)
    arms["Wrows19_factorized"] = ("wrows", (w_rows, lin_bias))

    # Qrows64_fixed_slot (fixed Q_rows_64^T projection + Linear(19*64, 1))
    p_qr64 = FactorizedFixedSlotProbe(d_model, 64, 1, proj_trainable=False, proj_bias=False, ln_mode="none", coord_mode="none")
    with torch.no_grad():
        p_qr64.tok_proj.weight.copy_(q_rows_64.transpose(0, 1))
    arms["Qrows64_fixed_slot"] = ("fixed_slot", _fit_fixed_slot_probe(
        p_qr64, ep, None, tr_coords, tr_mask, None, epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
        precomputed_pooled_x=pooled_tr, precomputed_c_sum=c_sum, train_targets=y_tr,
    ))

    # W64_init_fixed_slot & W64_joint_fixed_slot across LN (none, pre, post) and coord_mode (none, with_coords)
    joint_pre_arms: list[tuple[str, FactorizedFixedSlotProbe]] = []
    for proj_lbl, is_tr in (("W64_init_fixed_slot", False), ("W64_joint_fixed_slot", True)):
        for ln_m in ("none", "pre", "post"):
            for cm_lbl, cm_arg in (("tok_only", "none"), ("with_coords", "with_coords")):
                arm_name = f"{proj_lbl}_{ln_m}_{cm_lbl}"
                torch.manual_seed(OPT_A_PROBE_FIT_SEED)
                pm = FactorizedFixedSlotProbe(
                    d_model, 64, 1,
                    proj_trainable=is_tr, proj_bias=True, ln_mode=ln_m,
                    coord_mode=cm_arg, coord_scale=alpha_calib, coord_trainable=is_tr,
                )
                with torch.no_grad():
                    pm.tok_proj.weight.copy_(shared_init_sd["tok_proj.weight"])
                    pm.tok_proj.bias.copy_(shared_init_sd["tok_proj.bias"])
                    if pm.coord_proj is not None:
                        pm.coord_proj.weight.copy_(shared_init_sd["coord_proj.weight"])
                if ln_m == "pre" and is_tr:
                    joint_pre_arms.append((arm_name, pm))
                elif ln_m == "pre":
                    arms[arm_name] = ("fixed_slot", _fit_fixed_slot_probe(
                        pm, ep, None, tr_coords, tr_mask, None, epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
                        precomputed_pre_tok=pre_tok_init, train_targets=y_tr,
                    ))
                else:
                    arms[arm_name] = ("fixed_slot", _fit_fixed_slot_probe(
                        pm, ep, None, tr_coords, tr_mask, None, epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
                        precomputed_pooled_x=pooled_tr, precomputed_pooled_c=pooled_c, precomputed_c_sum=c_sum, train_targets=y_tr,
                    ))

    # Random orthonormal subspace controls (rank 19 & 64, 3 seeds: 1, 2, 3)
    for r_dim in (19, 64):
        for r_seed in (1, 2, 3):
            gen_r = torch.Generator(device="cpu").manual_seed(1345000 + r_dim * 10 + r_seed)
            q_r, _ = torch.linalg.qr(torch.randn((d_model, r_dim), generator=gen_r), mode="reduced")
            pr = FactorizedFixedSlotProbe(d_model, r_dim, 1, proj_trainable=False, proj_bias=False, ln_mode="none", coord_mode="none")
            with torch.no_grad():
                pr.tok_proj.weight.copy_(q_r.transpose(0, 1))
            arms[f"Wrand{r_dim}_fixed_slot_s{r_seed}"] = ("fixed_slot", _fit_fixed_slot_probe(
                pr, ep, None, tr_coords, tr_mask, None, epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
                precomputed_pooled_x=pooled_tr, precomputed_c_sum=c_sum, train_targets=y_tr,
            ))

    # Slot ablations: slots_15_18_only vs slots_0_14_only (retrained linear AND acute mask)
    mask_15_18 = torch.zeros((19,), dtype=torch.float32); mask_15_18[15:19] = 1.0
    mask_0_14 = torch.zeros((19,), dtype=torch.float32); mask_0_14[0:15] = 1.0
    lin_15_18, _ = prepool_linear_probe_fit(
        endpoint=ep, train_tokens=None, train_coords=tr_coords, train_mask=tr_mask,
        d_model=d_model, epochs=epochs, batch_size=batch_size, lr=lr,
        seed=OPT_A_PROBE_FIT_SEED, slot_mask=mask_15_18,
        precomputed_pooled_all=(pooled_tr * mask_15_18.view(1, -1, 1)).reshape(n_tr, -1), train_targets=y_tr,
    )
    lin_0_14, _ = prepool_linear_probe_fit(
        endpoint=ep, train_tokens=None, train_coords=tr_coords, train_mask=tr_mask,
        d_model=d_model, epochs=epochs, batch_size=batch_size, lr=lr,
        seed=OPT_A_PROBE_FIT_SEED, slot_mask=mask_0_14,
        precomputed_pooled_all=(pooled_tr * mask_0_14.view(1, -1, 1)).reshape(n_tr, -1), train_targets=y_tr,
    )
    arms["D2560_slots_15_18_only_retrained"] = ("linear_slot_mask", (lin_15_18, mask_15_18))
    arms["D2560_slots_0_14_only_retrained"] = ("linear_slot_mask", (lin_0_14, mask_0_14))
    arms["Wrows19_slots_15_18_only_acute"] = ("wrows_slot_mask", (w_rows, lin_bias, mask_15_18))
    arms["Wrows19_slots_0_14_only_acute"] = ("wrows_slot_mask", (w_rows, lin_bias, mask_0_14))

    del pooled_tr, pooled_c, c_sum, pre_tok_init
    gc.collect()

    # coords_only fixed-slot control (uses zero tokens)
    p_co_fs = FactorizedFixedSlotProbe(d_model, 64, 1, proj_trainable=False, ln_mode="pre", coord_mode="coords_only", coord_scale=1.0)
    arms["coords_only_fixed_slot"] = ("fixed_slot", _fit_fixed_slot_probe(
        p_co_fs, ep, None, tr_coords, tr_mask, None, epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
        precomputed_pre_tok=torch.zeros((n_tr, TOTAL_PAGE_TOKENS, 64), dtype=torch.float32), train_targets=y_tr,
    ))

    # Learned attention-pooling arms (FastCalibratedShallowProbe)
    joint_shallow_arms: list[tuple[str, FastCalibratedShallowProbe]] = []
    if not skip_learned_pool:
        pre_tok_qr64 = torch.empty((n_tr, TOTAL_PAGE_TOKENS, PHASE1_PROBE_WIDTH), dtype=torch.float32)
        w_qr64_t = q_rows_64.transpose(0, 1)
        with torch.no_grad():
            for st in range(0, n_tr, bsz):
                en = min(st + bsz, n_tr)
                xb = projector.project_full_batch(tr_raw_feats[st:en], tr_spec_feats[st:en], tr_meta_feats[st:en])
                vm_b = tr_mask[st:en].to(dtype=torch.float32).unsqueeze(-1)
                pre_tok_qr64[st:en] = F.linear(xb * vm_b, w_qr64_t, bias=None)

        for lp_name, use_qrows, freeze_tp, no_ln, zero_c in (
            ("W64_learned_pool_pre_ln_with_coords", False, False, False, False),
            ("W64_learned_pool_no_ln_with_coords", False, False, True, False),
            ("W64_learned_pool_no_ln_tok_only", False, False, True, True),
            ("Qrows64_learned_pool_frozen_pre_ln_with_coords", True, True, False, False),
            ("Qrows64_learned_pool_frozen_no_ln_with_coords", True, True, True, False),
            ("Qrows64_learned_pool_frozen_no_ln_tok_only", True, True, True, True),
        ):
            torch.manual_seed(OPT_A_PROBE_FIT_SEED)
            sp = FastCalibratedShallowProbe(
                d_model=d_model, out_dim=1, coord_scale=alpha_calib,
                no_in_norm=no_ln, freeze_tok_proj=freeze_tp, zero_coords=zero_c,
            )
            sp.load_state_dict(shared_init_sd, strict=True)
            sp.set_coord_scale(alpha_calib)
            if use_qrows:
                with torch.no_grad():
                    sp.tok_proj.weight.copy_(w_qr64_t)
                    sp.tok_proj.bias.zero_()
            if freeze_tp:
                for p in sp.tok_proj.parameters():
                    p.requires_grad_(False)
                arms[lp_name] = ("shallow", _fit_fast_shallow_probe(
                    sp, ep, None, tr_coords, tr_mask, None, epochs=epochs, batch_size=batch_size, lr=lr, seed=OPT_A_PROBE_FIT_SEED,
                    precomputed_pre_tok=pre_tok_qr64, train_targets=y_tr,
                ))
            else:
                joint_shallow_arms.append((lp_name, sp))
        del pre_tok_qr64
        gc.collect()

    # Shared-batch training loop for trainable-tok_proj full-token arms (all share seed=OPT_A_PROBE_FIT_SEED)
    if joint_pre_arms or joint_shallow_arms:
        n_epochs = max(1, int(epochs))
        steps_per_ep = max(1, (n_tr + bsz - 1) // bsz)
        gen = torch.Generator(device="cpu").manual_seed(int(OPT_A_PROBE_FIT_SEED))
        fs_states: list[tuple[str, FactorizedFixedSlotProbe, torch.optim.Optimizer, Any]] = []
        for arm_name, pm in joint_pre_arms:
            pm.train()
            p_list = [p for p in pm.parameters() if p.requires_grad]
            opt = torch.optim.AdamW(p_list, lr=float(lr), weight_decay=1e-2)
            sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=n_epochs * steps_per_ep, eta_min=float(lr) * 0.05)
            fs_states.append((arm_name, pm, opt, sched))
        sh_states: list[tuple[str, FastCalibratedShallowProbe, torch.optim.Optimizer, Any]] = []
        for arm_name, sp in joint_shallow_arms:
            sp.train()
            p_list = [p for p in sp.parameters() if p.requires_grad]
            opt = torch.optim.AdamW(p_list, lr=float(lr), weight_decay=1e-2)
            sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=n_epochs * steps_per_ep, eta_min=float(lr) * 0.05)
            sh_states.append((arm_name, sp, opt, sched))

        for _ in range(n_epochs):
            perm = torch.randperm(n_tr, generator=gen)
            for st in range(0, n_tr, bsz):
                idx = perm[st : st + bsz]
                xb = projector.project_full_batch(tr_raw_feats[idx], tr_spec_feats[idx], tr_meta_feats[idx])
                cb = tr_coords[idx]
                mkb = tr_mask[idx]
                yb = y_tr[idx]
                for _name, pm, opt, sched in fs_states:
                    opt.zero_grad(set_to_none=True)
                    pred = pm(xb, cb, mkb)
                    loss = _compute_probe_loss(ep, pred, yb)
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_([p for p in pm.parameters() if p.requires_grad], 1.0)
                    opt.step()
                    sched.step()
                for _name, sp, opt, sched in sh_states:
                    opt.zero_grad(set_to_none=True)
                    pred, _ = sp.forward_with_diagnostics(xb, cb, mkb)
                    loss = _compute_probe_loss(ep, pred, yb)
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_([p for p in sp.parameters() if p.requires_grad], 1.0)
                    opt.step()
                    sched.step()

        for arm_name, pm, _o, _s in fs_states:
            pm.eval()
            for p in pm.parameters():
                p.requires_grad_(False)
            arms[arm_name] = ("fixed_slot", pm)
        for arm_name, sp, _o, _s in sh_states:
            sp.eval()
            for p in sp.parameters():
                p.requires_grad_(False)
            arms[arm_name] = ("shallow", sp)

    # Compute QR bases of W64_init and W64_joint for subspace twin-diff coverage
    q_w64_init, _ = torch.linalg.qr(shared_init_sd["tok_proj.weight"].float().transpose(0, 1), mode="reduced")
    w64_joint_w = arms["W64_joint_fixed_slot_none_tok_only"][1].tok_proj.weight.detach().float()
    q_w64_joint, _ = torch.linalg.qr(w64_joint_w.transpose(0, 1), mode="reduced")
    q_wrand64 = arms["Wrand64_fixed_slot_s1"][1].tok_proj.weight.detach().float().transpose(0, 1)

    del tr_raw_feats, tr_spec_feats, tr_meta_feats, tr_coords, tr_mask, y_tr
    gc.collect()

    # Evaluate all arms one split at a time on opt_a_eval and opt_a_heldout_tpl (FP32 and BF16)
    splits_out: dict[str, Any] = {}
    equiv_checks: dict[str, Any] = {}
    subspace_cov: dict[str, Any] = {}

    for split_name, n_p_split in (("opt_a_eval", int(num_eval_pairs)), ("opt_a_heldout_tpl", int(num_heldout_pairs))):
        suite = generate_opt_a_endpoint_suite(ep, split=split_name, num_pairs=n_p_split)
        m0_exs = [p.member_0 for p in suite.pairs]
        m1_exs = [p.member_1 for p in suite.pairs]
        c0 = build_phase1_coord_features(m0_exs)
        c1 = build_phase1_coord_features(m1_exs)
        mk0 = build_phase1_token_valid_mask(m0_exs)
        mk1 = build_phase1_token_valid_mask(m1_exs)

        comp0 = projector.encode_components(m0_exs, batch_size=batch_size, include_spec=True, include_meta=True)
        t0_fp32 = _assemble_full_tokens(comp0, dtype=torch.float32)
        del comp0
        comp1 = projector.encode_components(m1_exs, batch_size=batch_size, include_spec=True, include_meta=True)
        t1_fp32 = _assemble_full_tokens(comp1, dtype=torch.float32)
        del comp1
        t0_bf16 = t0_fp32.to(dtype=torch.bfloat16)
        t1_bf16 = t1_fp32.to(dtype=torch.bfloat16)

        subspace_cov[split_name] = {
            "Q_rows_19": _compute_twin_diff_subspace_coverage(q_rows, t0_fp32, t1_fp32, c0, mk0, mk1),
            "Q_rows_64": _compute_twin_diff_subspace_coverage(q_rows_64, t0_fp32, t1_fp32, c0, mk0, mk1),
            "W64_init": _compute_twin_diff_subspace_coverage(q_w64_init, t0_fp32, t1_fp32, c0, mk0, mk1),
            "W64_joint": _compute_twin_diff_subspace_coverage(q_w64_joint, t0_fp32, t1_fp32, c0, mk0, mk1),
            "Wrand64_s1": _compute_twin_diff_subspace_coverage(q_wrand64, t0_fp32, t1_fp32, c0, mk0, mk1),
        }

        arm_results: dict[str, Any] = {}
        for arm_name, (kind, obj) in arms.items():
            if kind == "wrows":
                w_r, b_r = obj
                wrapper = _FactorizedWrapper(w_r, b_r, out_dim=1, slot_mask=None)
            elif kind == "wrows_slot_mask":
                w_r, b_r, sm = obj
                wrapper = _FactorizedWrapper(w_r, b_r, out_dim=1, slot_mask=sm)
            elif kind == "linear_slot_mask":
                lp_m, sm = obj
                wrapper = _SlotMaskedLinearWrapper(lp_m, sm)
            else:
                wrapper = obj

            res_fp32 = _eval_binary_probe_arm(wrapper, suite.pairs, t0_fp32, t1_fp32, c0, c1, mk0, mk1, compute_route_swap=True)
            res_bf16 = _eval_binary_probe_arm(wrapper, suite.pairs, t0_bf16, t1_bf16, c0, c1, mk0, mk1, compute_route_swap=True)

            entry = {
                "fp32_both_correct_acc": res_fp32["both_correct_acc"],
                "bf16_both_correct_acc": res_bf16["both_correct_acc"],
                "bf16_degradation_pp": (res_fp32["both_correct_acc"] - res_bf16["both_correct_acc"]) * 100.0,
                "bf16_marginal_acc": res_bf16["marginal_acc"],
                "bf16_lcb90": res_bf16["lcb90"],
                "no_constant_pair_output_bf16": res_bf16["no_constant_pair_output"],
                "same_sign_frac_bf16": res_bf16["same_sign_frac"],
                "delta_logit_mean_abs_bf16": res_bf16["delta_logit_mean_abs"],
                "route_swap_flip_rate_bf16": res_bf16["route_swap_flip_rate"],
                "route_swap_antisym_err_mean_bf16": res_bf16["route_swap_antisym_err_mean"],
                "route_swap_antisym_err_max_bf16": res_bf16["route_swap_antisym_err_max"],
                "strata_bf16": _compute_amp_pair_strata_stats(suite.pairs, res_bf16["pair_outcomes"]),
            }
            arm_results[arm_name] = entry

            if arm_name == "D2560_fixed_slot":
                orig_fp32 = (res_fp32["logits_0"], res_fp32["logits_1"])
                orig_bf16 = (res_bf16["logits_0"], res_bf16["logits_1"])
                orig_acc_fp32 = res_fp32["both_correct_acc"]
                orig_acc_bf16 = res_bf16["both_correct_acc"]
            elif arm_name == "Wrows19_factorized":
                d_fp32 = float(max(
                    np.max(np.abs(res_fp32["logits_0"] - orig_fp32[0])),
                    np.max(np.abs(res_fp32["logits_1"] - orig_fp32[1])),
                ))
                d_bf16 = float(max(
                    np.max(np.abs(res_bf16["logits_0"] - orig_bf16[0])),
                    np.max(np.abs(res_bf16["logits_1"] - orig_bf16[1])),
                ))
                flips_fp32 = int(
                    np.sum((res_fp32["logits_0"] >= 0.0) != (orig_fp32[0] >= 0.0))
                    + np.sum((res_fp32["logits_1"] >= 0.0) != (orig_fp32[1] >= 0.0))
                )
                flips_bf16 = int(
                    np.sum((res_bf16["logits_0"] >= 0.0) != (orig_bf16[0] >= 0.0))
                    + np.sum((res_bf16["logits_1"] >= 0.0) != (orig_bf16[1] >= 0.0))
                )
                equiv_checks[split_name] = {
                    "fp32_max_abs_logit_diff": d_fp32,
                    "bf16_max_abs_logit_diff": d_bf16,
                    "fp32_threshold_flip_count": flips_fp32,
                    "bf16_threshold_flip_count": flips_bf16,
                    "fp32_acc_match": bool(abs(res_fp32["both_correct_acc"] - orig_acc_fp32) < 1e-12),
                    "bf16_acc_match": bool(abs(res_bf16["both_correct_acc"] - orig_acc_bf16) < 1e-12),
                }

        splits_out[split_name] = arm_results
        del t0_fp32, t1_fp32, t0_bf16, t1_bf16, c0, c1, mk0, mk1
        gc.collect()

    wrows_equiv_ok = all(
        v["fp32_max_abs_logit_diff"] < 1e-5
        and v["fp32_threshold_flip_count"] == 0
        and v["bf16_threshold_flip_count"] == 0
        for v in equiv_checks.values()
    )
    w64_joint_eval = splits_out["opt_a_eval"]["W64_joint_fixed_slot_none_tok_only"]["bf16_both_correct_acc"]
    w64_joint_heldout = splits_out["opt_a_heldout_tpl"]["W64_joint_fixed_slot_none_tok_only"]["bf16_both_correct_acc"]
    w64_learned_eval = (
        splits_out["opt_a_eval"]["W64_learned_pool_pre_ln_with_coords"]["bf16_both_correct_acc"]
        if not skip_learned_pool
        else 0.0
    )
    readiness = {
        "w_rows_exact_equivalence_passed": bool(wrows_equiv_ok),
        "fixed_slot_recovery_at_w64": {
            "w64_joint_fixed_slot_eval_bf16": w64_joint_eval,
            "w64_joint_fixed_slot_heldout_bf16": w64_joint_heldout,
            "w64_learned_pool_pre_ln_eval_bf16": w64_learned_eval,
        },
        "matched_routing_required": True,
        "ready_for_b1_secondary_control": bool(wrows_equiv_ok and w64_joint_eval >= 0.80),
    }

    return {
        "linear_probe_refit": lin_tel,
        "calibration_alpha": cal_info,
        "template_id_invariance_max_diff": tpl_inv_max_diff,
        "w_rows_shape": list(w_rows.shape),
        "w_rows_equivalence": equiv_checks,
        "subspace_twin_diff_coverage": subspace_cov,
        "splits": splits_out,
        "amplitude_b1_matched_routing_readiness": readiness,
    }


class _FactorizedWrapper(nn.Module):
    def __init__(self, w_rows: torch.Tensor, bias: torch.Tensor, *, out_dim: int, slot_mask: torch.Tensor | None) -> None:
        super().__init__()
        self.register_buffer("w_rows", w_rows.float())
        self.register_buffer("bias", bias.float())
        self.out_dim = int(out_dim)
        self.slot_mask = slot_mask

    def forward(self, tokens: torch.Tensor, coord_feats: torch.Tensor, token_valid_mask: torch.Tensor) -> torch.Tensor:
        return factorized_linear_probe_forward(
            tokens, coord_feats, token_valid_mask, self.w_rows, self.bias,
            out_dim=self.out_dim, slot_mask=self.slot_mask,
        )


class _SlotMaskedLinearWrapper(nn.Module):
    def __init__(self, probe: Phase1LinearProbe, slot_mask: torch.Tensor) -> None:
        super().__init__()
        self.probe = probe
        self.register_buffer("slot_mask", slot_mask.float())

    def forward(self, tokens: torch.Tensor, coord_feats: torch.Tensor, token_valid_mask: torch.Tensor) -> torch.Tensor:
        c_mat = build_linear_probe_routing_matrix(coord_feats, token_valid_mask)
        c_mat = c_mat * self.slot_mask.view(1, -1, 1)
        pooled = torch.bmm(c_mat, tokens.to(dtype=torch.float32)).reshape(int(tokens.shape[0]), -1)
        return self.probe.head(pooled)


# ---------------------------------------------------------------------------
# 2. Item 2: Timing 64-Block Local Energy / Change-Edge Probe Check (F.A2)
# ---------------------------------------------------------------------------


class Timing64BlockLocalEdgeProbe(nn.Module):
    """64-block local energy + change-edge + sub-block 128-sample refine probe (<=250k params)."""

    def __init__(self, d_model: int, *, w_blk: int = 32) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.w_blk = int(w_blk)
        self.blk_proj = nn.Sequential(
            nn.Linear(self.d_model, self.w_blk),
            nn.GELU(),
            nn.Linear(self.w_blk, self.w_blk),
        )
        self.conv = nn.Conv1d(self.w_blk, self.w_blk, kernel_size=3, padding=1)
        self.mlp = nn.Sequential(
            nn.Linear(4 * self.w_blk + 1, 64),
            nn.GELU(),
            nn.Linear(64, 64),
            nn.GELU(),
            nn.Linear(64, 4),
        )
        t_clk = ((torch.arange(NUM_RAW_TOKENS, dtype=torch.float32) + 0.5) / float(NUM_RAW_TOKENS)).view(1, NUM_RAW_TOKENS, 1)
        self.register_buffer("t_clk", t_clk)
        n_params = count_trainable_params(self)
        if n_params > PHASE1_MAX_READER_PARAMS:
            raise ValueError(f"Timing64BlockLocalEdgeProbe exceeded param cap: {n_params}")

    def forward(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
        *,
        mode: str = "local_energy_plus_edge_refine",
        shuffle_seed: int = 1543200,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Return ``(sample_preds [B, 2], logit_on [B, 64], logit_off [B, 64])``.

        Strictly operates ONLY on the 64 raw blocks + fixed physical block clock;
        never reads ``coord_feats[:, :, 10:14]``.
        """
        raw_tok = tokens[:, :NUM_RAW_TOKENS, :].to(dtype=torch.float32)
        raw_vm = token_valid_mask[:, :NUM_RAW_TOKENS].to(dtype=torch.bool, device=raw_tok.device)

        if mode == "coords_only":
            raw_tok = torch.zeros_like(raw_tok)
        elif mode == "shuffled_64_blocks":
            gen = torch.Generator(device="cpu").manual_seed(int(shuffle_seed))
            bsz = int(raw_tok.shape[0])
            perm = torch.stack([torch.randperm(NUM_RAW_TOKENS, generator=gen) for _ in range(bsz)], dim=0)
            raw_tok = torch.gather(raw_tok, 1, perm.unsqueeze(-1).expand(-1, -1, self.d_model))
            raw_vm = torch.gather(raw_vm, 1, perm)

        raw_tok = raw_tok * raw_vm.unsqueeze(-1).to(dtype=torch.float32)
        u = self.blk_proj(raw_tok)  # [B, 64, w_blk]
        d_minus = torch.cat([torch.zeros_like(u[:, :1, :]), u[:, 1:, :] - u[:, :-1, :]], dim=1)
        d_plus = torch.cat([u[:, 1:, :] - u[:, :-1, :], torch.zeros_like(u[:, :1, :])], dim=1)
        conv_u = F.gelu(self.conv(u.transpose(1, 2)).transpose(1, 2))

        if mode == "change_edge_only":
            u_use = torch.zeros_like(u)
            conv_use = torch.zeros_like(conv_u)
            dm_use, dp_use = d_minus, d_plus
        elif mode == "local_energy_only":
            u_use = u
            dm_use = torch.zeros_like(d_minus)
            dp_use = torch.zeros_like(d_plus)
            conv_use = torch.zeros_like(conv_u)
        else:
            u_use, dm_use, dp_use, conv_use = u, d_minus, d_plus, conv_u

        clk = self.t_clk.expand(raw_tok.shape[0], -1, -1)
        feat = torch.cat([u_use, dm_use, dp_use, conv_use, clk], dim=-1)
        out = self.mlp(feat)  # [B, 64, 4]
        logit_on = out[:, :, 0].masked_fill(~raw_vm, -1e9)
        logit_off = out[:, :, 1].masked_fill(~raw_vm, -1e9)
        p_on = torch.softmax(logit_on, dim=-1)
        p_off = torch.softmax(logit_off, dim=-1)

        if mode == "coarse_block_only":
            delta_on = torch.full_like(p_on, 0.5)
            delta_off = torch.full_like(p_off, 0.5)
        else:
            delta_on = torch.sigmoid(out[:, :, 2])
            delta_off = torch.sigmoid(out[:, :, 3])

        idx_f = torch.arange(NUM_RAW_TOKENS, dtype=torch.float32, device=raw_tok.device).unsqueeze(0)
        on_hat = float(SAMPLES_PER_RAW_TOKEN) * (p_on * (idx_f + delta_on)).sum(dim=-1)
        off_hat = float(SAMPLES_PER_RAW_TOKEN) * (p_off * (idx_f + delta_off)).sum(dim=-1)
        return torch.stack([on_hat, off_hat], dim=-1), logit_on, logit_off


def _fit_timing_64block_probe(
    d_model: int,
    train_raw_emb: torch.Tensor,
    train_coords: torch.Tensor,
    train_mask: torch.Tensor,
    train_examples: Sequence[Phase1Example],
    *,
    train_mode: str = "local_energy_plus_edge_refine",
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    seed: int = OPT_A_PROBE_FIT_SEED,
) -> Timing64BlockLocalEdgeProbe:
    torch.manual_seed(int(seed))
    probe = Timing64BlockLocalEdgeProbe(d_model=d_model)
    probe.train()
    y_norm = _build_targets_tensor("onset_and_offset", train_examples)  # [N, 2] in [0, 1]
    y_samples = y_norm * float(PAGE_SAMPLES)
    blk_on = torch.clamp((y_samples[:, 0] / float(SAMPLES_PER_RAW_TOKEN)).floor().long(), 0, NUM_RAW_TOKENS - 1)
    blk_off = torch.clamp(((y_samples[:, 1] - 1.0) / float(SAMPLES_PER_RAW_TOKEN)).floor().long(), 0, NUM_RAW_TOKENS - 1)

    n_samples = int(train_raw_emb.shape[0])
    bsz = max(1, int(batch_size))
    n_epochs = max(1, int(epochs))
    steps_per_ep = max(1, (n_samples + bsz - 1) // bsz)
    opt = torch.optim.AdamW(probe.parameters(), lr=float(lr), weight_decay=1e-2)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=n_epochs * steps_per_ep, eta_min=float(lr) * 0.05)
    gen = torch.Generator(device="cpu").manual_seed(int(seed))

    for _ in range(n_epochs):
        perm = torch.randperm(n_samples, generator=gen)
        for st in range(0, n_samples, bsz):
            idx = perm[st : st + bsz]
            opt.zero_grad(set_to_none=True)
            preds, lon, loff = probe(train_raw_emb[idx], train_coords[idx], train_mask[idx], mode=train_mode)
            loss_reg = F.smooth_l1_loss(preds / float(PAGE_SAMPLES), y_norm[idx], beta=0.005)
            loss_ce = 1.0 * (F.cross_entropy(lon, blk_on[idx]) + F.cross_entropy(loff, blk_off[idx]))
            loss = loss_reg + loss_ce
            loss.backward()
            torch.nn.utils.clip_grad_norm_(probe.parameters(), 1.0)
            opt.step()
            sched.step()

    probe.eval()
    for p in probe.parameters():
        p.requires_grad_(False)
    return probe


@torch.no_grad()
def evaluate_timing_probe_on_pairs(
    probe: Timing64BlockLocalEdgeProbe,
    pairs: Sequence[Phase1TwinPair],
    t0: torch.Tensor,
    t1: torch.Tensor,
    c0: torch.Tensor,
    c1: torch.Tensor,
    mk0: torch.Tensor,
    mk1: torch.Tensor,
    *,
    mode: str = "local_energy_plus_edge_refine",
    batch_size: int = 256,
) -> dict[str, Any]:
    probe.eval()
    n_pairs = len(pairs)
    p0_list: list[np.ndarray] = []
    p1_list: list[np.ndarray] = []
    for st in range(0, n_pairs, batch_size):
        en = min(st + batch_size, n_pairs)
        o0, _, _ = probe(t0[st:en], c0[st:en], mk0[st:en], mode=mode, shuffle_seed=1543200 + st)
        o1, _, _ = probe(t1[st:en], c1[st:en], mk1[st:en], mode=mode, shuffle_seed=1543300 + st)
        p0_list.append(o0.cpu().numpy())
        p1_list.append(o1.cpu().numpy())
    arr0 = np.concatenate(p0_list, axis=0)
    arr1 = np.concatenate(p1_list, axis=0)

    on_errs: list[float] = []
    off_errs: list[float] = []
    mem_both_ok: list[int] = []
    pair_both_ok: list[int] = []
    for i, p in enumerate(pairs):
        on0_t, off0_t = float(p.member_0.target_value[0]), float(p.member_0.target_value[1])
        on1_t, off1_t = float(p.member_1.target_value[0]), float(p.member_1.target_value[1])
        on0_p, off0_p = float(arr0[i, 0]), float(arr0[i, 1])
        on1_p, off1_p = float(arr1[i, 0]), float(arr1[i, 1])
        on_errs.extend([abs(on0_p - on0_t), abs(on1_p - on1_t)])
        off_errs.extend([abs(off0_p - off0_t), abs(off1_p - off1_t)])
        ok0 = int(score_endpoint_prediction("onset_and_offset", (on0_p, off0_p), (on0_t, off0_t)))
        ok1 = int(score_endpoint_prediction("onset_and_offset", (on1_p, off1_p), (on1_t, off1_t)))
        mem_both_ok.extend([ok0, ok1])
        pair_both_ok.append(int(ok0 and ok1))

    w_ci = wilson_ci(int(sum(pair_both_ok)), n_pairs, alpha=0.10, one_sided=True)
    oe = np.asarray(on_errs, dtype=np.float64)
    fe = np.asarray(off_errs, dtype=np.float64)
    return {
        "onset_mae": float(np.mean(oe)),
        "onset_median": float(np.median(oe)),
        "onset_sd": float(np.std(oe)),
        "offset_mae": float(np.mean(fe)),
        "offset_median": float(np.median(fe)),
        "offset_sd": float(np.std(fe)),
        "member_both_acc": float(np.mean(mem_both_ok)),
        "pair_both_acc": float(np.mean(pair_both_ok)),
        "lcb90": float(w_ci["lcb"]),
        "pred_0": arr0,
        "pred_1": arr1,
    }


def build_near_boundary_timing_stress_suite(
    fe_meta_check: ReversibleIQFrontend,
    *,
    num_pairs: int = 128,
    seed: int = 1699100,
) -> Phase1EndpointSuite:
    """Construct synthetic timing stress suite with near-boundary bursts & sub-block offsets."""
    if int(num_pairs) < 2:
        raise ValueError(f"num_pairs must be >= 2 for swap derangement, got {num_pairs}")
    rng = np.random.default_rng(int(seed))
    swap_rng = np.random.default_rng(int(seed) + 1)
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    pairs: list[Phase1TwinPair] = []
    for i in range(int(num_pairs)):
        # Bursts starting inside block 0 [16, 112] OR ending inside block 63 [8080, 8176], or non-aligned %128 == 64
        mode_i = i % 3
        if mode_i == 0:
            on_0 = int(rng.integers(16, 113))
            dur = int(rng.integers(1280, 2049))
            on_1 = int(rng.integers(3200, 5120))
        elif mode_i == 1:
            dur = int(rng.integers(1280, 2049))
            off_0 = int(rng.integers(8080, 8177))
            on_0 = off_0 - dur
            on_1 = int(rng.integers(1024, 3200))
        else:
            on_0 = int(rng.integers(4, 24)) * 128 + 64
            dur = int(rng.integers(10, 18)) * 128 + 64
            on_1 = int(rng.integers(30, 44)) * 128 + 64
        off_0 = on_0 + dur
        off_1 = on_1 + dur
        rise = int(rng.choice([48, 64, 96]))
        amp = float(10.0 ** rng.uniform(-2.0, 1.0))
        snr_db = float(rng.uniform(16.0, 28.0))
        f_norm = float(rng.choice([-1.0, 1.0]) * rng.uniform(0.15, 0.35))
        phi0 = float(rng.uniform(-math.pi, math.pi))
        noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)

        env0 = _make_raised_cosine_envelope(n, on_0, off_0, rise)
        noise0 = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
        x0 = (amp * env0 * np.exp(1j * (2.0 * math.pi * f_norm * t + phi0)) + noise0).astype(np.complex64)
        x1 = np.roll(x0, on_1 - on_0).astype(np.complex64)
        meta = AcquisitionMetadata(sample_rate_hz=520_000.0, center_freq_hz=482_600_000.0, valid_samples=n, is_calibrated=False)
        assert_allowlist_clean(meta.to_allowlist_dict())
        pid = f"timing_stress_{i:04d}"
        m0 = Phase1Example(f"{pid}_m0", "timing_stress", "onset_and_offset", pid, "timing_stress", "stress", x0, meta, pid, 0, 1, (), (on_0, off_0), (i,))
        m1 = Phase1Example(f"{pid}_m1", "timing_stress", "onset_and_offset", pid, "timing_stress", "stress", x1, meta, pid, 1, -1, (), (on_1, off_1), (i,))
        pairs.append(Phase1TwinPair(pid, "onset_and_offset", "timing_stress", "timing_stress", "stress", m0, m1))

    timing_meta_eq_count = 0
    if fe_meta_check is not None:
        with torch.no_grad():
            for st in range(0, len(pairs), 128):
                en = min(st + 128, len(pairs))
                bx0 = np.stack([pairs[j].member_0.waveform for j in range(st, en)], axis=0)
                bx1 = np.stack([pairs[j].member_1.waveform for j in range(st, en)], axis=0)
                bm = [pairs[j].member_0.metadata for j in range(st, en)]
                em0 = _encode_meta_only_batch(fe_meta_check, bx0, bm, out_dtype=torch.bfloat16)
                em1 = _encode_meta_only_batch(fe_meta_check, bx1, bm, out_dtype=torch.bfloat16)
                for off_j in range(en - st):
                    idx_j = st + off_j
                    if torch.equal(em0[off_j], em1[off_j]):
                        timing_meta_eq_count += 1
                    else:
                        p_orig = pairs[idx_j]
                        xw1_fixed = _equalize_timing_twin_meta_only_bf16(
                            fe_meta_check,
                            p_orig.member_0.waveform,
                            p_orig.member_1.waveform,
                            p_orig.member_1.metadata,
                            em0[off_j : off_j + 1],
                            p_orig.pair_id,
                        )
                        pairs[idx_j] = replace(
                            p_orig,
                            member_1=replace(p_orig.member_1, waveform=xw1_fixed),
                        )
                        timing_meta_eq_count += 1

    # Construct true bijective derangement with zero timing conflicts
    n_p = len(pairs)

    def _is_timing_conflict(rec_i: int, don_i: int) -> bool:
        if don_i == rec_i:
            return True
        r_p = pairs[rec_i]
        d_p = pairs[don_i]
        on0_r, off0_r = r_p.member_0.target_value
        on0_d, off0_d = d_p.member_0.target_value
        on1_r, off1_r = r_p.member_1.target_value
        on1_d, off1_d = d_p.member_1.target_value
        return (abs(on0_d - on0_r) <= 256 and abs(off0_d - off0_r) <= 256) or (
            abs(on1_d - on1_r) <= 256 and abs(off1_d - off1_r) <= 256
        )

    order = np.arange(n_p, dtype=int)
    swap_rng.shuffle(order)
    perm = np.empty(n_p, dtype=int)
    for pos_i in range(n_p):
        perm[int(order[pos_i])] = int(order[(pos_i + 1) % n_p])

    for _pass in range(8):
        any_conflict = False
        for rec_i in range(n_p):
            if _is_timing_conflict(rec_i, int(perm[rec_i])):
                any_conflict = True
                for cand_j in range(n_p):
                    if cand_j == rec_i:
                        continue
                    d_i = int(perm[rec_i])
                    d_j = int(perm[cand_j])
                    if (not _is_timing_conflict(rec_i, d_j)) and (not _is_timing_conflict(cand_j, d_i)):
                        perm[rec_i], perm[cand_j] = d_j, d_i
                        break
        if not any_conflict:
            break

    if any(_is_timing_conflict(rec_i, int(perm[rec_i])) for rec_i in range(n_p)):
        raise RuntimeError("Failed to construct conflict-free timing stress swap derangement")
    if len(set(perm.tolist())) != n_p or any(int(perm[i]) == i for i in range(n_p)):
        raise RuntimeError("Stress swap mapping is not a true bijective derangement")

    swapped_pairs: list[Phase1TwinPair] = []
    for i, p_orig in enumerate(pairs):
        donor = pairs[int(perm[i])]
        sw_pid = f"{p_orig.pair_id}_swap"
        sw_m0 = replace(
            p_orig.member_0,
            example_id=f"{p_orig.member_0.example_id}_swap",
            waveform=donor.member_0.waveform,
            pair_id=sw_pid,
            donor_pair_id=donor.pair_id,
            donor_target_value=donor.member_0.target_value,
        )
        sw_m1 = replace(
            p_orig.member_1,
            example_id=f"{p_orig.member_1.example_id}_swap",
            waveform=donor.member_1.waveform,
            pair_id=sw_pid,
            donor_pair_id=donor.pair_id,
            donor_target_value=donor.member_1.target_value,
        )
        swapped_pairs.append(
            Phase1TwinPair(sw_pid, "onset_and_offset", "timing_stress", "timing_stress", "stress", sw_m0, sw_m1)
        )
    return Phase1EndpointSuite("onset_and_offset", "timing_stress", tuple(pairs), tuple(swapped_pairs), {"timing_stress": len(pairs)}, 0, timing_meta_eq_count)


def run_timing_cpu_controls(
    projector: CachedOrthoProjector,
    fe_full: ReversibleIQFrontend,
    *,
    num_train_pairs: int = 2048,
    num_eval_pairs: int = 512,
    num_heldout_pairs: int = 512,
    num_stress_pairs: int = 128,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
) -> dict[str, Any]:
    """Execute Item 2: Timing 64-Block Local Energy / Change-Edge Probe Check."""
    ep = "onset_and_offset"
    d_model = projector.hidden_size
    fe_meta = clone_frontend_ablation_modes(fe_full, device="cpu")["meta_only"]

    tr_suite = generate_opt_a_endpoint_suite(ep, split="opt_a_train", num_pairs=int(num_train_pairs), fe_meta_check=fe_meta)
    tr_exs = [ex for p in tr_suite.pairs for ex in (p.member_0, p.member_1)]
    tr_coords = build_phase1_coord_features(tr_exs)
    tr_mask = build_phase1_token_valid_mask(tr_exs)
    if float(tr_coords[:, :, 10:14].abs().max().item()) != 0.0:
        raise RuntimeError("Timing coordinate boundary leakage detected on train")

    tr_raw_feats = projector.extract_preproj_features(
        tr_exs, batch_size=batch_size, include_spec=False, include_meta=False
    )["raw_feats"]
    y_norm = _build_targets_tensor(ep, tr_exs)
    y_samples = y_norm * float(PAGE_SAMPLES)
    blk_on = torch.clamp((y_samples[:, 0] / float(SAMPLES_PER_RAW_TOKEN)).floor().long(), 0, NUM_RAW_TOKENS - 1)
    blk_off = torch.clamp(((y_samples[:, 1] - 1.0) / float(SAMPLES_PER_RAW_TOKEN)).floor().long(), 0, NUM_RAW_TOKENS - 1)
    del tr_exs, tr_suite, y_samples
    gc.collect()

    # Train all 3 timing probes in a shared-batch 40-epoch loop (bit-exact weights, ~0.35 GB peak RAM)
    n_tr = int(tr_raw_feats.shape[0])
    bsz = max(1, int(batch_size))
    n_epochs = max(1, int(epochs))
    steps_per_ep = max(1, (n_tr + bsz - 1) // bsz)
    gen = torch.Generator(device="cpu").manual_seed(int(OPT_A_PROBE_FIT_SEED))

    timing_probes: list[tuple[str, Timing64BlockLocalEdgeProbe, torch.optim.Optimizer, Any]] = []
    for t_mode in ("local_energy_plus_edge_refine", "change_edge_only", "local_energy_only"):
        torch.manual_seed(int(OPT_A_PROBE_FIT_SEED))
        pr_m = Timing64BlockLocalEdgeProbe(d_model=d_model)
        pr_m.train()
        opt_m = torch.optim.AdamW(pr_m.parameters(), lr=float(lr), weight_decay=1e-2)
        sched_m = torch.optim.lr_scheduler.CosineAnnealingLR(opt_m, T_max=n_epochs * steps_per_ep, eta_min=float(lr) * 0.05)
        timing_probes.append((t_mode, pr_m, opt_m, sched_m))

    for _ in range(n_epochs):
        perm = torch.randperm(n_tr, generator=gen)
        for st in range(0, n_tr, bsz):
            idx = perm[st : st + bsz]
            raw_b = projector.project_raw(tr_raw_feats[idx])
            cb = tr_coords[idx]
            mkb = tr_mask[idx]
            yb = y_norm[idx]
            bon = blk_on[idx]
            boff = blk_off[idx]
            for t_mode, pr_m, opt_m, sched_m in timing_probes:
                opt_m.zero_grad(set_to_none=True)
                preds, lon, loff = pr_m(raw_b, cb, mkb, mode=t_mode)
                loss_reg = F.smooth_l1_loss(preds / float(PAGE_SAMPLES), yb, beta=0.005)
                loss_ce = 1.0 * (F.cross_entropy(lon, bon) + F.cross_entropy(loff, boff))
                loss = loss_reg + loss_ce
                loss.backward()
                torch.nn.utils.clip_grad_norm_(pr_m.parameters(), 1.0)
                opt_m.step()
                sched_m.step()

    for _tm, pr_m, _om, _sm in timing_probes:
        pr_m.eval()
        for p in pr_m.parameters():
            p.requires_grad_(False)
    probe_full, probe_edge, probe_ener = timing_probes[0][1], timing_probes[1][1], timing_probes[2][1]
    param_count = sum(int(p.numel()) for p in probe_full.parameters())
    del tr_raw_feats, tr_coords, tr_mask, y_norm, blk_on, blk_off
    gc.collect()

    splits_out: dict[str, Any] = {}
    circ_shift_out: dict[str, Any] = {}

    for split_name in ("opt_a_eval", "opt_a_heldout_tpl", "near_boundary_stress"):
        if split_name == "near_boundary_stress":
            suite = build_near_boundary_timing_stress_suite(fe_meta, num_pairs=int(num_stress_pairs))
        elif split_name == "opt_a_eval":
            suite = generate_opt_a_endpoint_suite(ep, split="opt_a_eval", num_pairs=int(num_eval_pairs), fe_meta_check=fe_meta)
        else:
            suite = generate_opt_a_endpoint_suite(ep, split="opt_a_heldout_tpl", num_pairs=int(num_heldout_pairs), fe_meta_check=fe_meta)
        m0_exs = [p.member_0 for p in suite.pairs]
        m1_exs = [p.member_1 for p in suite.pairs]
        c0 = build_phase1_coord_features(m0_exs)
        c1 = build_phase1_coord_features(m1_exs)
        mk0 = build_phase1_token_valid_mask(m0_exs)
        mk1 = build_phase1_token_valid_mask(m1_exs)
        if float(c0[:, :, 10:14].abs().max().item()) != 0.0 or float(c1[:, :, 10:14].abs().max().item()) != 0.0:
            raise RuntimeError(f"Timing coordinate boundary leakage detected on {split_name}")

        comp0 = projector.encode_components(m0_exs, batch_size=batch_size, include_spec=False, include_meta=True)
        comp1 = projector.encode_components(m1_exs, batch_size=batch_size, include_spec=False, include_meta=True)
        r0_fp32, r1_fp32 = comp0["raw_emb"], comp1["raw_emb"]
        r0_bf16, r1_bf16 = r0_fp32.to(dtype=torch.bfloat16), r1_fp32.to(dtype=torch.bfloat16)
        meta_eq_ok = all(
            torch.equal(comp0["meta_emb"][i].to(dtype=torch.bfloat16), comp1["meta_emb"][i].to(dtype=torch.bfloat16))
            for i in range(len(suite.pairs))
        )
        if not meta_eq_ok:
            raise RuntimeError(f"Timing meta_only_bf16_torch_equal_all failed on {split_name}")
        del comp0, comp1

        res_fp32 = evaluate_timing_probe_on_pairs(probe_full, suite.pairs, r0_fp32, r1_fp32, c0, c1, mk0, mk1, mode="local_energy_plus_edge_refine")
        res_bf16 = evaluate_timing_probe_on_pairs(probe_full, suite.pairs, r0_bf16, r1_bf16, c0, c1, mk0, mk1, mode="local_energy_plus_edge_refine")
        res_coarse = evaluate_timing_probe_on_pairs(probe_full, suite.pairs, r0_bf16, r1_bf16, c0, c1, mk0, mk1, mode="coarse_block_only")
        res_edge_re = evaluate_timing_probe_on_pairs(probe_edge, suite.pairs, r0_bf16, r1_bf16, c0, c1, mk0, mk1, mode="change_edge_only")
        res_ener_re = evaluate_timing_probe_on_pairs(probe_ener, suite.pairs, r0_bf16, r1_bf16, c0, c1, mk0, mk1, mode="local_energy_only")
        res_shuf = evaluate_timing_probe_on_pairs(probe_full, suite.pairs, r0_bf16, r1_bf16, c0, c1, mk0, mk1, mode="shuffled_64_blocks")
        res_co = evaluate_timing_probe_on_pairs(probe_full, suite.pairs, r0_bf16, r1_bf16, c0, c1, mk0, mk1, mode="coords_only")

        # Swap control (evaluating on swapped waveforms from suite.swapped_pairs)
        sw0_exs = [p.member_0 for p in suite.swapped_pairs]
        sw1_exs = [p.member_1 for p in suite.swapped_pairs]
        cs0 = projector.encode_components(sw0_exs, batch_size=batch_size, include_spec=False, include_meta=False)["raw_emb"].to(dtype=torch.bfloat16)
        cs1 = projector.encode_components(sw1_exs, batch_size=batch_size, include_spec=False, include_meta=False)["raw_emb"].to(dtype=torch.bfloat16)
        res_swap = evaluate_timing_probe_on_pairs(probe_full, suite.pairs, cs0, cs1, c0, c1, mk0, mk1, mode="local_energy_plus_edge_refine")
        del cs0, cs1

        def _strip_preds(d: dict[str, Any]) -> dict[str, Any]:
            return {k: v for k, v in d.items() if k not in ("pred_0", "pred_1")}

        splits_out[split_name] = {
            "meta_only_bf16_torch_equal_all": bool(meta_eq_ok),
            "bf16_degradation_pp": float((res_fp32["pair_both_acc"] - res_bf16["pair_both_acc"]) * 100.0),
            "local_energy_plus_edge_refine_fp32": _strip_preds(res_fp32),
            "local_energy_plus_edge_refine_bf16": _strip_preds(res_bf16),
            "coarse_block_only_bf16": _strip_preds(res_coarse),
            "change_edge_only_retrained_bf16": _strip_preds(res_edge_re),
            "local_energy_only_retrained_bf16": _strip_preds(res_ener_re),
            "shuffled_64_blocks_bf16": _strip_preds(res_shuf),
            "coords_only_bf16": _strip_preds(res_co),
            "swap_bf16": _strip_preds(res_swap),
            "metadata_only_bf16_pair_both_acc": _strip_preds(res_co)["pair_both_acc"],  # zeroed raw == coords_only since meta unused
        }

        # Circular-shift stress on opt_a_eval
        if split_name == "opt_a_eval":
            base_p0, base_p1 = res_bf16["pred_0"], res_bf16["pred_1"]
            n_shift_sub = min(128, len(suite.pairs))
            for sh in (-512, -192, 192, 512):
                valid_idx: list[int] = []
                sh_pairs: list[Phase1TwinPair] = []
                for idx_p in range(n_shift_sub):
                    pr = suite.pairs[idx_p]
                    on0, off0 = pr.member_0.target_value
                    on1, off1 = pr.member_1.target_value
                    if 0 <= (on0 + sh) and (off0 + sh) <= PAGE_SAMPLES and 0 <= (on1 + sh) and (off1 + sh) <= PAGE_SAMPLES:
                        valid_idx.append(idx_p)
                        sh_pairs.append(
                            Phase1TwinPair(
                                pr.pair_id, ep, "circ_shift", pr.stratum_id, pr.template_id,
                                replace(pr.member_0, waveform=np.roll(pr.member_0.waveform, sh).astype(np.complex64), target_value=(on0 + sh, off0 + sh)),
                                replace(pr.member_1, waveform=np.roll(pr.member_1.waveform, sh).astype(np.complex64), target_value=(on1 + sh, off1 + sh)),
                            )
                        )
                if sh_pairs:
                    sm0 = [p.member_0 for p in sh_pairs]
                    sm1 = [p.member_1 for p in sh_pairs]
                    sc0 = build_phase1_coord_features(sm0)
                    sc1 = build_phase1_coord_features(sm1)
                    smk0 = build_phase1_token_valid_mask(sm0)
                    smk1 = build_phase1_token_valid_mask(sm1)
                    sr0 = projector.encode_components(sm0, batch_size=batch_size, include_spec=False, include_meta=False)["raw_emb"].to(dtype=torch.bfloat16)
                    sr1 = projector.encode_components(sm1, batch_size=batch_size, include_spec=False, include_meta=False)["raw_emb"].to(dtype=torch.bfloat16)
                    sh_res = evaluate_timing_probe_on_pairs(probe_full, sh_pairs, sr0, sr1, sc0, sc1, smk0, smk1)
                    sp0, sp1 = sh_res["pred_0"], sh_res["pred_1"]
                    track_ok = [
                        int(
                            abs((sp0[j, 0] - base_p0[valid_idx[j], 0]) - sh) <= 128.0
                            and abs((sp0[j, 1] - base_p0[valid_idx[j], 1]) - sh) <= 128.0
                            and abs((sp1[j, 0] - base_p1[valid_idx[j], 0]) - sh) <= 128.0
                            and abs((sp1[j, 1] - base_p1[valid_idx[j], 1]) - sh) <= 128.0
                        )
                        for j in range(len(sh_pairs))
                    ]
                    circ_shift_out[f"shift_{sh:+d}"] = {
                        "n_valid_pairs": len(sh_pairs),
                        "shifted_pair_both_acc": sh_res["pair_both_acc"],
                        "shift_tracking_acc": float(np.mean(track_ok)),
                        "onset_mae": sh_res["onset_mae"],
                        "offset_mae": sh_res["offset_mae"],
                    }
                    del sr0, sr1

        del r0_fp32, r1_fp32, r0_bf16, r1_bf16, c0, c1, mk0, mk1
        gc.collect()

    return {
        "trainable_params": int(param_count),
        "max_reader_params_cap": PHASE1_MAX_READER_PARAMS,
        "zero_coord_boundary_leakage_verified": True,
        "splits": splits_out,
        "circular_shift_stress": circ_shift_out,
    }


# ---------------------------------------------------------------------------
# 3. Item 3: Token-Level Directed C5 (c2 * conj(c1)) Check (F.A3)
# ---------------------------------------------------------------------------


def _invert_raw_emb_to_companded_and_gain(
    raw_emb: torch.Tensor,
    q_raw: torch.Tensor,
    beta_raw: float,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Pure linear left-inverse ``Q_raw^T (e_j / beta_raw)`` -> companded complex ``u_tilde [B, 64, 128]`` + ``a_hat [B, 64]``."""
    f = torch.matmul(raw_emb.to(dtype=torch.float32) / float(beta_raw), q_raw.to(dtype=torch.float32, device=raw_emb.device))
    v_lift = f[..., :RAW_WAVE_DIMS] / math.sqrt(RAW_W_WAVE)
    u_vec = v_lift[..., : 2 * SAMPLES_PER_RAW_TOKEN] * math.sqrt(float(2 * SAMPLES_PER_RAW_TOKEN))
    u_re = u_vec[..., :SAMPLES_PER_RAW_TOKEN]
    u_im = u_vec[..., SAMPLES_PER_RAW_TOKEN:]
    u_tilde = torch.complex(u_re, u_im)

    gain_psi = f[..., RAW_WAVE_DIMS : RAW_WAVE_DIMS + 2 * RAW_GAIN_KNOTS] / math.sqrt(RAW_W_GAIN)
    log_a_hat = decode_c1_paired_scalar(gain_psi, RAW_GAIN_MIN, RAW_GAIN_MAX, RAW_GAIN_KNOTS)
    a_hat = torch.pow(10.0, log_a_hat)
    return u_tilde, a_hat


@torch.no_grad()
def estimate_common_carrier_from_tokens(
    u_tilde: torch.Tensor,
    ov1: torch.Tensor,
    ov2: torch.Tensor,
    *,
    n_fft: int = 65536,
    refine_iters: int = 20,
) -> torch.Tensor:
    """Estimate common carrier ``f0_hat`` purely from token-level ``u_tilde`` and ``ov1``/``ov2``.

    Uses ``n_fft = 65536`` coarse peak followed by batched golden-section continuous
    refinement maximizing ``|c1(nu)| + |c2(nu)|``, eliminating bin-quantization drift
    across wide pulse separations (``gap >= 1536``).
    """
    bsz = int(u_tilde.shape[0])
    dev = u_tilde.device
    w1_blk = ov1.clamp(min=0.0).unsqueeze(-1)  # [B, 64, 1]
    w2_blk = ov2.clamp(min=0.0).unsqueeze(-1)  # [B, 64, 1]
    s1 = (u_tilde * w1_blk).reshape(bsz, PAGE_SAMPLES)
    s2 = (u_tilde * w2_blk).reshape(bsz, PAGE_SAMPLES)
    z1 = torch.fft.fft(s1, n=int(n_fft), dim=-1)
    z2 = torch.fft.fft(s2, n=int(n_fft), dim=-1)
    pwr = (z1.real.pow(2) + z1.imag.pow(2)) + (z2.real.pow(2) + z2.imag.pow(2))
    k_pk = torch.argmax(pwr, dim=-1)
    f0_coarse = torch.where(
        k_pk < (n_fft // 2),
        k_pk.to(dtype=torch.float64) / float(n_fft),
        (k_pk - int(n_fft)).to(dtype=torch.float64) / float(n_fft),
    )

    if refine_iters <= 0:
        return f0_coarse.to(dtype=torch.float32)

    # Batched golden-section refinement over active samples only
    min_len = torch.minimum(
        ov1.sum(dim=-1).clamp(min=1.0) * float(SAMPLES_PER_RAW_TOKEN),
        ov2.sum(dim=-1).clamp(min=1.0) * float(SAMPLES_PER_RAW_TOKEN),
    ).clamp(min=64.0).to(dtype=torch.float64)
    half_bw = 1.5 / min_len
    a = f0_coarse - half_bw
    b = f0_coarse + half_bw
    inv_phi = (math.sqrt(5.0) - 1.0) / 2.0
    c = b - inv_phi * (b - a)
    d = a + inv_phi * (b - a)

    # Gather non-zero active sample indices per batch element? Even faster: evaluate on active mask or full 8192 in complex64
    t_idx = torch.arange(PAGE_SAMPLES, device=dev, dtype=torch.float64).unsqueeze(0)  # [1, 8192]
    s1_64 = s1.to(dtype=torch.complex128)
    s2_64 = s2.to(dtype=torch.complex128)

    def _obj(nu: torch.Tensor) -> torch.Tensor:
        ph = -2.0 * math.pi * nu.unsqueeze(1) * t_idx
        rot = torch.complex(torch.cos(ph), torch.sin(ph))
        c1 = (s1_64 * rot).sum(dim=-1).abs()
        c2 = (s2_64 * rot).sum(dim=-1).abs()
        return c1 + c2

    fc = _obj(c)
    fd = _obj(d)
    for _ in range(int(refine_iters)):
        go_left = fc > fd
        b_new = torch.where(go_left, d, b)
        a_new = torch.where(go_left, a, c)
        d_new = torch.where(go_left, c, a_new + inv_phi * (b_new - a_new))
        c_new = torch.where(go_left, b_new - inv_phi * (b_new - a_new), d)
        fd_new = torch.where(go_left, fc, _obj(d_new))
        fc_new = torch.where(go_left, _obj(c_new), fd)
        a, b, c, d, fc, fd = a_new, b_new, c_new, d_new, fc_new, fd_new
    return (0.5 * (a + b)).to(dtype=torch.float32)


class TokenLinearDirectedC5(nn.Module):
    """0-learned-param directed ``c2 * conj(c1)`` readout on linear ``Q_raw^T (e_j / beta)``."""

    def __init__(self, q_raw: torch.Tensor, beta_raw: float, *, gain_scaled: bool = False) -> None:
        super().__init__()
        self.register_buffer("q_raw", q_raw.float())
        self.register_buffer("beta_raw", torch.tensor(float(beta_raw), dtype=torch.float32))
        self.gain_scaled = bool(gain_scaled)
        t_idx = torch.arange(PAGE_SAMPLES, dtype=torch.float32).reshape(1, NUM_RAW_TOKENS, SAMPLES_PER_RAW_TOKEN)
        self.register_buffer("t_idx", t_idx)

    @torch.no_grad()
    def forward_directed(
        self,
        raw_emb: torch.Tensor,
        coords: torch.Tensor,
        *,
        cross_block: bool = True,
    ) -> dict[str, torch.Tensor]:
        u_tilde, a_hat = _invert_raw_emb_to_companded_and_gain(raw_emb, self.q_raw, float(self.beta_raw.item()))
        if self.gain_scaled:
            u_mag = u_tilde.abs().clamp(max=1.0)
            safe_umag = torch.where(u_mag > 1e-12, u_mag, torch.ones_like(u_mag))
            x_rel = torch.where(u_mag > 1e-12, torch.sinh(u_mag * ASINH_KAPPA) / COMPAND_KAPPA, torch.zeros_like(u_mag))
            u_use = u_tilde * (x_rel / safe_umag) * a_hat.unsqueeze(-1)
        else:
            u_use = u_tilde

        ov1 = coords[:, :NUM_RAW_TOKENS, 10].to(dtype=torch.float32, device=raw_emb.device)
        ov2 = coords[:, :NUM_RAW_TOKENS, 12].to(dtype=torch.float32, device=raw_emb.device)
        f0_hat = estimate_common_carrier_from_tokens(u_use, ov1, ov2)  # [B]
        phase = -2.0 * math.pi * f0_hat.view(-1, 1, 1) * self.t_idx
        demod = u_use * torch.complex(torch.cos(phase), torch.sin(phase))
        z_blk = demod.sum(dim=-1)  # [B, 64] complex per-block phasor

        if cross_block:
            c1 = (z_blk * ov1).sum(dim=-1)
            c2 = (z_blk * ov2).sum(dim=-1)
            z21 = c2 * torch.conj(c1)
        else:
            # Restrict bilinear interaction to |j2 - j1| <= 2
            idx = torch.arange(NUM_RAW_TOKENS, device=raw_emb.device)
            adj = (idx.unsqueeze(0) - idx.unsqueeze(1)).abs() <= 2
            w_pair = (ov2.unsqueeze(2) * ov1.unsqueeze(1)) * adj.unsqueeze(0).to(dtype=torch.float32)
            pair_prod = z_blk.unsqueeze(2) * torch.conj(z_blk.unsqueeze(1))
            z21 = (w_pair * pair_prod).sum(dim=(1, 2))

        dphi_hat = torch.atan2(z21.imag, z21.real)
        return {"z21": z21, "dphi_hat": dphi_hat, "f0_hat": f0_hat}


class ConstrainedDirectedC5Probe(nn.Module):
    """Constrained token-conditioned directed C5 probe (<=250k params, exact U(1)/conj/swap symmetry)."""

    def __init__(self, q_raw: torch.Tensor, beta_raw: float, *, channels: int = 32) -> None:
        super().__init__()
        self.register_buffer("q_raw", q_raw.float())
        self.register_buffer("beta_raw", torch.tensor(float(beta_raw), dtype=torch.float32))
        self.channels = int(channels)
        t_idx = torch.arange(PAGE_SAMPLES, dtype=torch.float32).reshape(1, NUM_RAW_TOKENS, SAMPLES_PER_RAW_TOKEN)
        self.register_buffer("t_idx", t_idx)

        # Shared bias-free real filter bank applied identically to Re and Im of carrier-demodulated blocks
        self.filt = nn.Linear(SAMPLES_PER_RAW_TOKEN, self.channels, bias=False)
        with torch.no_grad():
            self.filt.weight.fill_(1.0 / float(SAMPLES_PER_RAW_TOKEN))
            self.filt.weight.add_(torch.randn_like(self.filt.weight) * 0.01)

        # Separate bias-free linear heads on Re(e21) and Im(e21) preserving exact conj/swap antisymmetry
        self.cos_head = nn.Linear(self.channels, 1, bias=False)
        self.sin_head = nn.Linear(self.channels, 1, bias=False)
        n_params = count_trainable_params(self)
        if n_params > PHASE1_MAX_READER_PARAMS:
            raise ValueError(f"ConstrainedDirectedC5Probe exceeded param cap: {n_params}")

    def forward_directed(
        self,
        raw_emb: torch.Tensor,
        coords: torch.Tensor,
        *,
        cross_block: bool = True,
    ) -> dict[str, torch.Tensor]:
        u_tilde, _ = _invert_raw_emb_to_companded_and_gain(raw_emb, self.q_raw, float(self.beta_raw.item()))
        ov1 = coords[:, :NUM_RAW_TOKENS, 10].to(dtype=torch.float32, device=raw_emb.device)
        ov2 = coords[:, :NUM_RAW_TOKENS, 12].to(dtype=torch.float32, device=raw_emb.device)

        with torch.no_grad():
            f0_hat = estimate_common_carrier_from_tokens(u_tilde, ov1, ov2)
            phase = -2.0 * math.pi * f0_hat.view(-1, 1, 1) * self.t_idx
            demod = u_tilde * torch.complex(torch.cos(phase), torch.sin(phase))

        z_re = self.filt(demod.real)  # [B, 64, C]
        z_im = self.filt(demod.imag)  # [B, 64, C]

        if cross_block:
            c1_re = (z_re * ov1.unsqueeze(-1)).sum(dim=1)
            c1_im = (z_im * ov1.unsqueeze(-1)).sum(dim=1)
            c2_re = (z_re * ov2.unsqueeze(-1)).sum(dim=1)
            c2_im = (z_im * ov2.unsqueeze(-1)).sum(dim=1)
            e_re = c2_re * c1_re + c2_im * c1_im
            e_im = c2_im * c1_re - c2_re * c1_im
        else:
            idx = torch.arange(NUM_RAW_TOKENS, device=raw_emb.device)
            adj = ((idx.unsqueeze(0) - idx.unsqueeze(1)).abs() <= 2).to(dtype=torch.float32)
            w_pair = (ov2.unsqueeze(2) * ov1.unsqueeze(1)) * adj.unsqueeze(0)  # [B, 64, 64]
            prod_re = z_re.unsqueeze(2) * z_re.unsqueeze(1) + z_im.unsqueeze(2) * z_im.unsqueeze(1)
            prod_im = z_im.unsqueeze(2) * z_re.unsqueeze(1) - z_re.unsqueeze(2) * z_im.unsqueeze(1)
            e_re = (w_pair.unsqueeze(-1) * prod_re).sum(dim=(1, 2))
            e_im = (w_pair.unsqueeze(-1) * prod_im).sum(dim=(1, 2))

        pred_vec = torch.cat([self.cos_head(e_re), self.sin_head(e_im)], dim=-1)  # [B, 2]
        return {"pred_vec": pred_vec, "e_re": e_re, "e_im": e_im}

    def forward(self, raw_emb: torch.Tensor, coords: torch.Tensor) -> torch.Tensor:
        return self.forward_directed(raw_emb, coords, cross_block=True)["pred_vec"]


def _fit_constrained_c5_probe(
    q_raw: torch.Tensor,
    beta_raw: float,
    train_raw_emb: torch.Tensor | None,
    train_coords: torch.Tensor,
    train_examples: Sequence[Phase1Example],
    *,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    seed: int = OPT_A_PROBE_FIT_SEED,
    projector: CachedOrthoProjector | None = None,
) -> ConstrainedDirectedC5Probe:
    torch.manual_seed(int(seed))
    probe = ConstrainedDirectedC5Probe(q_raw=q_raw, beta_raw=beta_raw, channels=32)
    probe.train()
    y_all = _build_targets_tensor("continuous_c5_phase", train_examples)
    n_samples = len(train_examples)
    # Precompute carrier-demodulated u_tilde once (no trainable params precede self.filt)
    with torch.no_grad():
        demod_chunks: list[torch.Tensor] = []
        ov1_all = train_coords[:, :NUM_RAW_TOKENS, 10].to(dtype=torch.float32)
        ov2_all = train_coords[:, :NUM_RAW_TOKENS, 12].to(dtype=torch.float32)
        for st in range(0, n_samples, max(1, int(batch_size))):
            en = min(st + max(1, int(batch_size)), n_samples)
            if train_raw_emb is not None:
                raw_b = train_raw_emb[st:en]
            else:
                assert projector is not None
                raw_b = projector.encode_components(
                    train_examples[st:en], batch_size=(en - st), include_spec=False, include_meta=False
                )["raw_emb"]
            u_t, _ = _invert_raw_emb_to_companded_and_gain(raw_b, probe.q_raw, float(probe.beta_raw.item()))
            f0_h = estimate_common_carrier_from_tokens(u_t, ov1_all[st:en], ov2_all[st:en])
            ph = -2.0 * math.pi * f0_h.view(-1, 1, 1) * probe.t_idx
            demod_chunks.append(u_t * torch.complex(torch.cos(ph), torch.sin(ph)))
        demod_all = torch.cat(demod_chunks, dim=0)
        demod_chunks.clear()

    bsz = max(1, int(batch_size))
    n_epochs = max(1, int(epochs))
    steps_per_ep = max(1, (n_samples + bsz - 1) // bsz)
    opt = torch.optim.AdamW(probe.parameters(), lr=float(lr), weight_decay=1e-2)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=n_epochs * steps_per_ep, eta_min=float(lr) * 0.05)
    gen = torch.Generator(device="cpu").manual_seed(int(seed))

    for _ in range(n_epochs):
        perm = torch.randperm(n_samples, generator=gen)
        for st in range(0, n_samples, bsz):
            idx = perm[st : st + bsz]
            opt.zero_grad(set_to_none=True)
            dm = demod_all[idx]
            z_re = probe.filt(dm.real)
            z_im = probe.filt(dm.imag)
            ov1 = ov1_all[idx].unsqueeze(-1)
            ov2 = ov2_all[idx].unsqueeze(-1)
            c1_re = (z_re * ov1).sum(dim=1)
            c1_im = (z_im * ov1).sum(dim=1)
            c2_re = (z_re * ov2).sum(dim=1)
            c2_im = (z_im * ov2).sum(dim=1)
            e_re = c2_re * c1_re + c2_im * c1_im
            e_im = c2_im * c1_re - c2_re * c1_im
            pred = torch.cat([probe.cos_head(e_re), probe.sin_head(e_im)], dim=-1)
            loss = _compute_probe_loss("continuous_c5_phase", pred, y_all[idx])
            loss.backward()
            torch.nn.utils.clip_grad_norm_(probe.parameters(), 1.0)
            opt.step()
            sched.step()

    probe.eval()
    for p in probe.parameters():
        p.requires_grad_(False)
    return probe


@torch.no_grad()
def _eval_directed_c5_model(
    model: TokenLinearDirectedC5 | ConstrainedDirectedC5Probe,
    pairs: Sequence[Phase1TwinPair],
    r0: torch.Tensor,
    r1: torch.Tensor,
    c0: torch.Tensor,
    c1: torch.Tensor,
    *,
    cross_block: bool = True,
    batch_size: int = 256,
) -> dict[str, Any]:
    model.eval()
    n_pairs = len(pairs)
    dphi0_list: list[np.ndarray] = []
    dphi1_list: list[np.ndarray] = []
    vec0_list: list[np.ndarray] = []
    vec1_list: list[np.ndarray] = []

    for st in range(0, n_pairs, batch_size):
        en = min(st + batch_size, n_pairs)
        o0 = model.forward_directed(r0[st:en], c0[st:en], cross_block=cross_block)
        o1 = model.forward_directed(r1[st:en], c1[st:en], cross_block=cross_block)
        if isinstance(model, TokenLinearDirectedC5):
            a0 = o0["dphi_hat"].cpu().numpy()
            a1 = o1["dphi_hat"].cpu().numpy()
            v0 = np.stack([np.cos(a0), np.sin(a0)], axis=-1)
            v1 = np.stack([np.cos(a1), np.sin(a1)], axis=-1)
        else:
            pv0 = o0["pred_vec"].cpu().numpy()
            pv1 = o1["pred_vec"].cpu().numpy()
            a0 = np.arctan2(pv0[:, 1], pv0[:, 0])
            a1 = np.arctan2(pv1[:, 1], pv1[:, 0])
            n0 = np.maximum(np.linalg.norm(pv0, axis=-1, keepdims=True), 1e-8)
            n1 = np.maximum(np.linalg.norm(pv1, axis=-1, keepdims=True), 1e-8)
            v0, v1 = pv0 / n0, pv1 / n1
        dphi0_list.append(a0)
        dphi1_list.append(a1)
        vec0_list.append(v0)
        vec1_list.append(v1)

    p0 = np.concatenate(dphi0_list, axis=0)
    p1 = np.concatenate(dphi1_list, axis=0)
    u0 = np.concatenate(vec0_list, axis=0)
    u1 = np.concatenate(vec1_list, axis=0)

    errs: list[float] = []
    circ_losses: list[float] = []
    l2_re_im: list[float] = []
    mem_ok: list[int] = []
    both_ok: list[int] = []
    true_dphis: list[float] = []
    log_amps: list[float] = []

    for i, pr in enumerate(pairs):
        t0_v = float(pr.member_0.target_value)
        t1_v = float(pr.member_1.target_value)
        true_dphis.extend([t0_v, t1_v])
        e0 = abs(float(wrap_pi(float(p0[i]) - t0_v)))
        e1 = abs(float(wrap_pi(float(p1[i]) - t1_v)))
        errs.extend([e0, e1])
        tv0 = np.array([math.cos(t0_v), math.sin(t0_v)])
        tv1 = np.array([math.cos(t1_v), math.sin(t1_v)])
        circ_losses.extend([1.0 - float(np.dot(u0[i], tv0)), 1.0 - float(np.dot(u1[i], tv1))])
        l2_re_im.extend([float(np.linalg.norm(u0[i] - tv0)), float(np.linalg.norm(u1[i] - tv1))])
        ok0 = int(e0 <= (math.pi / 4.0))
        ok1 = int(e1 <= (math.pi / 4.0))
        mem_ok.extend([ok0, ok1])
        both_ok.append(int(ok0 and ok1))

        (on1, off1), _ = pr.member_0.query_intervals
        a_pk = float(np.max(np.abs(pr.member_0.waveform[on1:off1])))
        log_a = math.log10(max(a_pk, 1e-12))
        log_amps.extend([log_a, log_a])

    err_arr = np.asarray(errs, dtype=np.float64)
    td_arr = np.asarray(true_dphis, dtype=np.float64)
    la_arr = np.asarray(log_amps, dtype=np.float64)
    mok_arr = np.asarray(mem_ok, dtype=np.float64)

    def _strata_stats(mask: np.ndarray) -> dict[str, Any]:
        cnt = int(np.sum(mask))
        return {
            "count": cnt,
            "member_acc": float(np.mean(mok_arr[mask])) if cnt > 0 else 0.0,
            "wrapped_err_median_rad": float(np.median(err_arr[mask])) if cnt > 0 else 0.0,
        }

    abs_td = np.abs(td_arr)
    w_ci = wilson_ci(int(sum(both_ok)), n_pairs, alpha=0.10, one_sided=True)
    return {
        "both_correct_acc": float(np.mean(both_ok)),
        "member_acc": float(np.mean(mem_ok)),
        "lcb90": float(w_ci["lcb"]),
        "wrapped_err_median_rad": float(np.median(err_arr)),
        "wrapped_err_p90_rad": float(np.quantile(err_arr, 0.90)),
        "circular_loss_mean": float(np.mean(circ_losses)),
        "l2_re_im_mean": float(np.mean(l2_re_im)),
        "pred_dphi_0": p0,
        "pred_vec_0": u0,
        "phase_diff_strata": {
            "[0, pi/4)": _strata_stats(abs_td < (math.pi / 4.0)),
            "[pi/4, pi/2)": _strata_stats((abs_td >= (math.pi / 4.0)) & (abs_td < (math.pi / 2.0))),
            "[pi/2, 3pi/4)": _strata_stats((abs_td >= (math.pi / 2.0)) & (abs_td < (3.0 * math.pi / 4.0))),
            "[3pi/4, pi]": _strata_stats(abs_td >= (3.0 * math.pi / 4.0)),
            "dphi_gt_0": _strata_stats(td_arr > 0.0),
            "dphi_lt_0": _strata_stats(td_arr < 0.0),
        },
        "amp_strata_log10": {
            "[-2, -0.5)": _strata_stats(la_arr < -0.5),
            "[-0.5, 0.5)": _strata_stats((la_arr >= -0.5) & (la_arr < 0.5)),
            "[0.5, 1.5]": _strata_stats(la_arr >= 0.5),
        },
    }


def _build_low_snr_c5_stress_suite(num_pairs: int = 64, seed: int = 1699200) -> Phase1EndpointSuite:
    """Separate optional low-SNR (-10 dB) unidentifiable C5 stress slice."""
    rng = np.random.default_rng(int(seed))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    from .analytic_sim import _hann_pulse

    pairs: list[Phase1TwinPair] = []
    for i in range(int(num_pairs)):
        on1, off1, on2, off2 = 256, 1280, 3840, 4864
        p1 = _hann_pulse(n, 0.5 * (on1 + off1), off1 - on1)
        p2 = _hann_pulse(n, 0.5 * (on2 + off2), off2 - on2)
        amp = 1.0
        f0 = float(rng.uniform(-0.25, 0.25))
        phi0 = float(rng.uniform(-math.pi, math.pi))
        dphi0 = float(rng.uniform(-math.pi, math.pi))
        dphi1 = float(wrap_pi(dphi0 + math.pi))
        noise_std = amp * (10.0 ** (10.0 / 20.0)) / math.sqrt(2.0)  # SNR = -10 dB
        noise = noise_std * (rng.standard_normal(n) + 1j * rng.standard_normal(n))
        carr = np.exp(1j * (2.0 * math.pi * f0 * t + phi0))
        x0 = (amp * p1 * carr + amp * p2 * carr * np.exp(1j * dphi0) + noise).astype(np.complex64)
        x1 = (amp * p1 * carr - amp * p2 * carr * np.exp(1j * dphi0) + noise).astype(np.complex64)
        meta = AcquisitionMetadata(sample_rate_hz=1_900_000.0, center_freq_hz=978_500_000.0, valid_samples=n, is_calibrated=False)
        pid = f"c5_low_snr_{i:04d}"
        m0 = Phase1Example(f"{pid}_m0", "c5_low_snr", "continuous_c5_phase", pid, "low_snr_m10db", "low_snr", x0, meta, pid, 0, 1, ((on1, off1), (on2, off2)), dphi0, (i,))
        m1 = Phase1Example(f"{pid}_m1", "c5_low_snr", "continuous_c5_phase", pid, "low_snr_m10db", "low_snr", x1, meta, pid, 1, -1, ((on1, off1), (on2, off2)), dphi1, (i,))
        pairs.append(Phase1TwinPair(pid, "continuous_c5_phase", "c5_low_snr", "low_snr_m10db", "low_snr", m0, m1))
    return Phase1EndpointSuite("continuous_c5_phase", "c5_low_snr", tuple(pairs), tuple(pairs), {"low_snr_m10db": len(pairs)}, 0, 0)


def run_c5_cpu_controls(
    projector: CachedOrthoProjector,
    fe_full: ReversibleIQFrontend,
    *,
    num_train_pairs: int = 2048,
    num_eval_pairs: int = 512,
    num_heldout_pairs: int = 512,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
) -> dict[str, Any]:
    """Execute Item 3: Token-Level Directed C5 (``c2 * conj(c1)``) Check."""
    ep = "continuous_c5_phase"
    fe_pow = clone_frontend_ablation_modes(fe_full, device="cpu")["power_only"]

    tr_suite = generate_opt_a_endpoint_suite(ep, split="opt_a_train", num_pairs=int(num_train_pairs), fe_power_check=fe_pow)
    tr_exs = [ex for p in tr_suite.pairs for ex in (p.member_0, p.member_1)]
    tr_coords = build_phase1_coord_features(tr_exs)

    m_lin_uncomp = TokenLinearDirectedC5(projector.q_raw, projector.beta_raw, gain_scaled=False)
    m_lin_scaled = TokenLinearDirectedC5(projector.q_raw, projector.beta_raw, gain_scaled=True)
    m_learned = _fit_constrained_c5_probe(
        projector.q_raw, projector.beta_raw, None, tr_coords, tr_exs,
        epochs=epochs, batch_size=batch_size, lr=lr, projector=projector,
    )
    learned_params = sum(int(p.numel()) for p in m_learned.parameters())
    del tr_coords, tr_exs, tr_suite
    gc.collect()

    splits_out: dict[str, Any] = {}
    for split_name in ("opt_a_eval", "opt_a_heldout_tpl", "low_snr_m10db_stress"):
        if split_name == "low_snr_m10db_stress":
            suite = _build_low_snr_c5_stress_suite(num_pairs=64)
        elif split_name == "opt_a_eval":
            suite = generate_opt_a_endpoint_suite(ep, split="opt_a_eval", num_pairs=int(num_eval_pairs), fe_power_check=fe_pow)
        else:
            suite = generate_opt_a_endpoint_suite(ep, split="opt_a_heldout_tpl", num_pairs=int(num_heldout_pairs), fe_power_check=fe_pow)
        m0_exs = [p.member_0 for p in suite.pairs]
        m1_exs = [p.member_1 for p in suite.pairs]
        c0 = build_phase1_coord_features(m0_exs)
        c1 = build_phase1_coord_features(m1_exs)
        comp0 = projector.encode_components(m0_exs, batch_size=batch_size, include_spec=False, include_spec_pow=(split_name != "low_snr_m10db_stress"), include_meta=False)
        comp1 = projector.encode_components(m1_exs, batch_size=batch_size, include_spec=False, include_spec_pow=(split_name != "low_snr_m10db_stress"), include_meta=False)
        r0_bf16 = comp0["raw_emb"].to(dtype=torch.bfloat16)
        r1_bf16 = comp1["raw_emb"].to(dtype=torch.bfloat16)

        power_only_eq = True
        if split_name != "low_snr_m10db_stress":
            sp0 = comp0["spec_pow_emb"].to(dtype=torch.bfloat16)
            sp1 = comp1["spec_pow_emb"].to(dtype=torch.bfloat16)
            power_only_eq = all(torch.equal(sp0[i], sp1[i]) and torch.equal(c0[i], c1[i]) for i in range(len(suite.pairs)))
            if not power_only_eq:
                raise RuntimeError(f"C5 power_only_bf16_torch_equal_all failed on {split_name}")
        del comp0, comp1

        def _clean(d: dict[str, Any]) -> dict[str, Any]:
            return {k: v for k, v in d.items() if k not in ("pred_dphi_0", "pred_vec_0")}

        r_lu = _eval_directed_c5_model(m_lin_uncomp, suite.pairs, r0_bf16, r1_bf16, c0, c1, cross_block=True)
        r_lu_loc = _eval_directed_c5_model(m_lin_uncomp, suite.pairs, r0_bf16, r1_bf16, c0, c1, cross_block=False)
        r_ls = _eval_directed_c5_model(m_lin_scaled, suite.pairs, r0_bf16, r1_bf16, c0, c1, cross_block=True)
        r_lr = _eval_directed_c5_model(m_learned, suite.pairs, r0_bf16, r1_bf16, c0, c1, cross_block=True)
        r_lr_loc = _eval_directed_c5_model(m_learned, suite.pairs, r0_bf16, r1_bf16, c0, c1, cross_block=False)

        # Symmetry checks on member_0 (conjugation, swap, global phase rotation for pi/3, pi/2, pi)
        n_sym = min(128, len(m0_exs))
        conj_exs = [replace(ex, waveform=np.conj(ex.waveform).astype(np.complex64)) for ex in m0_exs[:n_sym]]
        r_conj = projector.encode_components(conj_exs, batch_size=batch_size, include_spec=False, include_meta=False)["raw_emb"].to(dtype=torch.bfloat16)

        rot_tensors: dict[str, torch.Tensor] = {}
        for rot_lbl, theta in (("pi_3", math.pi / 3.0), ("pi_2", math.pi / 2.0), ("pi", math.pi)):
            rot_exs = [replace(ex, waveform=(ex.waveform * np.exp(1j * theta)).astype(np.complex64)) for ex in m0_exs[:n_sym]]
            rot_tensors[rot_lbl] = projector.encode_components(rot_exs, batch_size=batch_size, include_spec=False, include_meta=False)["raw_emb"].to(dtype=torch.bfloat16)

        c0_swap = _swap_ab_coords(c0[:n_sym])

        with torch.no_grad():
            orig_o = m_learned.forward_directed(r0_bf16[:n_sym], c0[:n_sym], cross_block=True)
            conj_o = m_learned.forward_directed(r_conj, c0[:n_sym], cross_block=True)
            swap_o = m_learned.forward_directed(r0_bf16[:n_sym], c0_swap, cross_block=True)

            sin_orig = orig_o["pred_vec"][:, 1].cpu().numpy()
            cos_orig = orig_o["pred_vec"][:, 0].cpu().numpy()
            sin_conj = conj_o["pred_vec"][:, 1].cpu().numpy()
            cos_conj = conj_o["pred_vec"][:, 0].cpu().numpy()
            sin_swap = swap_o["pred_vec"][:, 1].cpu().numpy()
            cos_swap = swap_o["pred_vec"][:, 0].cpu().numpy()

            ang_orig = np.arctan2(sin_orig, cos_orig)
            ang_conj = np.arctan2(sin_conj, cos_conj)
            ang_swap = np.arctan2(sin_swap, cos_swap)

            non_axis = np.abs(np.sin(ang_orig)) > 0.05
            conj_flips = (sin_orig >= 0.0) != (sin_conj >= 0.0)
            swap_flips = (sin_orig >= 0.0) != (sin_swap >= 0.0)
            conj_anti_errs = np.abs(np.array([float(wrap_pi(float(ang_conj[k] + ang_orig[k]))) for k in range(n_sym)]))
            swap_anti_errs = np.abs(np.array([float(wrap_pi(float(ang_swap[k] + ang_orig[k]))) for k in range(n_sym)]))

            rot_summary: dict[str, float] = {}
            all_rot_errs: list[float] = []
            for rot_lbl, r_rot in rot_tensors.items():
                rot_o = m_learned.forward_directed(r_rot, c0[:n_sym], cross_block=True)
                ang_rot = np.arctan2(rot_o["pred_vec"][:, 1].cpu().numpy(), rot_o["pred_vec"][:, 0].cpu().numpy())
                r_errs = np.abs(np.array([float(wrap_pi(float(ang_rot[k] - ang_orig[k]))) for k in range(n_sym)]))
                rot_summary[f"{rot_lbl}_max_err_rad"] = float(np.max(r_errs))
                rot_summary[f"{rot_lbl}_median_err_rad"] = float(np.median(r_errs))
                all_rot_errs.extend(r_errs.tolist())

        # Power-only zeroed-raw check on ConstrainedDirectedC5Probe
        pow_zero_raw = torch.zeros_like(r0_bf16[:16])
        r_pow_ctrl = m_learned.forward_directed(pow_zero_raw, c0[:16])["pred_vec"]

        splits_out[split_name] = {
            "power_only_bf16_torch_equal_all": bool(power_only_eq),
            "power_only_probe_max_abs": float(r_pow_ctrl.abs().max().item()),
            "token_linear_uncompanded": _clean(r_lu),
            "token_linear_uncompanded_no_cross_block": _clean(r_lu_loc),
            "token_linear_gain_scaled": _clean(r_ls),
            "constrained_learned_probe": _clean(r_lr),
            "constrained_learned_probe_no_cross_block": _clean(r_lr_loc),
            "symmetries_bf16": {
                "conjugate_im_sign_flip_rate_all": float(np.mean(conj_flips)),
                "conjugate_im_sign_flip_rate_non_axis": float(np.mean(conj_flips[non_axis])) if np.any(non_axis) else 1.0,
                "conjugate_angle_anti_err_median_rad": float(np.median(conj_anti_errs)),
                "swap_im_sign_flip_rate_all": float(np.mean(swap_flips)),
                "swap_im_sign_flip_rate_non_axis": float(np.mean(swap_flips[non_axis])) if np.any(non_axis) else 1.0,
                "swap_angle_anti_err_median_rad": float(np.median(swap_anti_errs)),
                "global_rot_max_err_rad": float(max(all_rot_errs)),
                "global_rot_median_err_rad": float(np.median(all_rot_errs)),
                **rot_summary,
            },
        }
        del r0_bf16, r1_bf16, c0, c1
        gc.collect()

    return {
        "constrained_probe_trainable_params": int(learned_params),
        "max_reader_params_cap": PHASE1_MAX_READER_PARAMS,
        "splits": splits_out,
    }


# ---------------------------------------------------------------------------
# 4. Item 4: Frequency Within-Band Coherence & Zero-Train Hann L=64, H=16 (F.A4)
# ---------------------------------------------------------------------------


def extract_spec_subfeatures(spec_feats: torch.Tensor) -> dict[str, torch.Tensor]:
    """Invert ``build_spectral_coherence_features`` packing into physical per-scale/region/band arrays.

    Input shape: ``[..., 24, 271]`` -> reshaped to ``[..., 3, 8, ...]``.
    """
    sf = spec_feats.to(dtype=torch.float32)
    lead = sf.shape[:-2]
    sf_sr = sf.reshape(*lead, len(STFT_SCALES), SPEC_TIME_REGIONS, SPEC_TOKEN_IN_DIM)
    bands_raw = (sf_sr[..., :256] / math.sqrt(0.90)) * math.sqrt(float(SPEC_FREQ_BANDS))
    bands = bands_raw.reshape(*lead, len(STFT_SCALES), SPEC_TIME_REGIONS, SPEC_FREQ_BANDS, SPEC_PER_BAND_DIMS)

    c1_rel = bands[..., 0:4] / math.sqrt(0.25)
    c1_abs = bands[..., 4:8] / math.sqrt(0.20)
    coh_t = bands[..., 8:11] / math.sqrt(0.25)
    coh_f = bands[..., 11:14] / math.sqrt(0.25)
    c1_val = bands[..., 14:16] / math.sqrt(0.05)

    rel_lp = decode_c1_paired_scalar(c1_rel, -8.0, 2.0, 2)
    abs_lp = decode_c1_paired_scalar(c1_abs, -18.0, 6.0, 2)
    valid_b = decode_c1_bit(c1_val)
    gt = torch.complex(coh_t[..., 0], coh_t[..., 1])
    gf = torch.complex(coh_f[..., 0], coh_f[..., 1])
    header = sf_sr[..., 256:]
    return {
        "rel_lp": rel_lp,
        "abs_lp": abs_lp,
        "valid_b": valid_b,
        "gt": gt,
        "gf": gf,
        "coh_t_raw": coh_t,
        "coh_f_raw": coh_f,
        "c1_rel_raw": c1_rel,
        "c1_abs_raw": c1_abs,
        "c1_val_raw": c1_val,
        "header": header,
    }


def repack_spec_feats(
    spec_feats: torch.Tensor,
    *,
    coh_t_override: torch.Tensor | None = None,
    coh_f_override: torch.Tensor | None = None,
    zero_scales: Sequence[int] = (),
) -> torch.Tensor:
    """Repack ``spec_feats [..., 24, 271]`` keeping ``c1_rel/c1_abs/c1_val/header`` 100% intact."""
    sf = spec_feats.to(dtype=torch.float32).clone()
    lead = sf.shape[:-2]
    sf_sr = sf.reshape(*lead, len(STFT_SCALES), SPEC_TIME_REGIONS, SPEC_TOKEN_IN_DIM)
    bands = (sf_sr[..., :256] / math.sqrt(0.90)) * math.sqrt(float(SPEC_FREQ_BANDS))
    bands = bands.reshape(*lead, len(STFT_SCALES), SPEC_TIME_REGIONS, SPEC_FREQ_BANDS, SPEC_PER_BAND_DIMS)

    if coh_t_override is not None:
        bands[..., 8:11] = coh_t_override.to(dtype=torch.float32, device=bands.device) * math.sqrt(0.25)
    if coh_f_override is not None:
        bands[..., 11:14] = coh_f_override.to(dtype=torch.float32, device=bands.device) * math.sqrt(0.25)

    sf_sr[..., :256] = (bands.reshape(*lead, len(STFT_SCALES), SPEC_TIME_REGIONS, 256) / math.sqrt(float(SPEC_FREQ_BANDS))) * math.sqrt(0.90)
    for sc in zero_scales:
        sf_sr[..., int(sc), :, :] = 0.0
    return sf_sr.reshape(*lead, NUM_SPEC_TOKENS, SPEC_TOKEN_IN_DIM)


def zero_train_hann_time_lag_estimate(
    decoded: Mapping[str, torch.Tensor],
    *,
    scale_idx: int = 0,
    band_select: str = "blind_L64_power",
    weight_mode: str = "power_valid",
    true_nus: np.ndarray | None = None,
) -> tuple[np.ndarray, np.ndarray]:
    """Zero-train time-lag estimator ``nu_hat = c_b + Arg(g_time * exp(-i 2pi H c_b)) / (2pi H)``.

    Separates ``oracle_band_upper_bound`` from blind band selection and all 3 scales.
    Returns ``(nu_hat [B], band_idx [B])``.
    """
    rel_lp = decoded["rel_lp"].cpu().numpy()   # [B, 3, 8, 16]
    valid_b = decoded["valid_b"].cpu().numpy() # [B, 3, 8, 16]
    gt = decoded["gt"].cpu().numpy()           # [B, 3, 8, 16] complex
    bsz = int(rel_lp.shape[0])
    n_fft = int(STFT_SCALES[int(scale_idx)])
    hop = n_fft // 4

    rel_pow = np.power(10.0, np.clip(rel_lp, -10.0, 2.0))
    if band_select == "oracle_band_upper_bound":
        if true_nus is None:
            raise ValueError("oracle_band_upper_bound requires true_nus")
        b_idx = np.clip(np.floor((np.asarray(true_nus, dtype=np.float64) + 0.5) * float(SPEC_FREQ_BANDS)).astype(np.int64), 0, SPEC_FREQ_BANDS - 1)
    elif band_select == "blind_L64_power":
        b_idx = np.argmax(np.mean(rel_pow[:, 0, :, :] * valid_b[:, 0, :, :], axis=1), axis=-1)
    elif band_select == "blind_L1024_power":
        b_idx = np.argmax(np.mean(rel_pow[:, 2, :, :] * valid_b[:, 2, :, :], axis=1), axis=-1)
    elif band_select == "blind_all_scales":
        b_idx = np.argmax(np.mean(rel_pow * valid_b, axis=(1, 2)), axis=-1)
    else:
        raise ValueError(f"Unknown band_select={band_select!r}")

    batch_ar = np.arange(bsz)
    gt_sel = gt[batch_ar, int(scale_idx), :, b_idx]       # [B, 8]
    vb_sel = valid_b[batch_ar, int(scale_idx), :, b_idx]  # [B, 8]
    rp_sel = rel_pow[batch_ar, int(scale_idx), :, b_idx]  # [B, 8]

    if weight_mode == "uniform_valid":
        w = vb_sel
    elif weight_mode == "power_valid":
        w = rp_sel * vb_sel
    else:
        raise ValueError(f"Unknown weight_mode={weight_mode!r}")

    w_sum = np.sum(w, axis=1, keepdims=True)
    w = np.where(w_sum > 1e-12, w / np.maximum(w_sum, 1e-12), np.full_like(w, 1.0 / float(SPEC_TIME_REGIONS)))
    g_time = np.sum(w * gt_sel, axis=1)  # [B] complex
    c_b = BAND_CENTERS_16[b_idx]
    arg_val = np.angle(g_time * np.exp(-1j * 2.0 * math.pi * float(hop) * c_b))
    nu_hat = c_b + arg_val / (2.0 * math.pi * float(hop))
    return nu_hat.astype(np.float64), b_idx


def verify_96_tone_hann_l64_h16(projector: CachedOrthoProjector) -> dict[str, Any]:
    """Verify ``< 1e-12`` raw STFT error and ``< 1e-3`` BF16 token-inverted error on 96 pure tones."""
    offsets = np.array([-3.0, -2.0, -1.0, 1.0, 2.0, 3.0], dtype=np.float64) / 128.0
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    win = torch.hann_window(ZERO_TRAIN_L64_NFFT, periodic=True, dtype=torch.float64)

    raw_errs: list[float] = []
    tones_c64: list[np.ndarray] = []
    true_nus: list[float] = []
    for b in range(SPEC_FREQ_BANDS):
        c_b = float(BAND_CENTERS_16[b])
        for off in offsets:
            nu = c_b + float(off)
            true_nus.append(nu)
            sig_64 = np.exp(1j * (2.0 * math.pi * nu * t + 0.37))
            tones_c64.append(sig_64.astype(np.complex64))

            # Raw FP64 STFT check
            z = torch.stft(
                torch.from_numpy(sig_64).unsqueeze(0),
                n_fft=ZERO_TRAIN_L64_NFFT, hop_length=ZERO_TRAIN_L64_HOP, win_length=ZERO_TRAIN_L64_NFFT,
                window=win, center=False, return_complex=True, onesided=False,
            )
            z = torch.fft.fftshift(z, dim=1).squeeze(0)  # [64, T_frames]
            f0, f1 = b * 4, (b + 1) * 4
            gt_raw = (z[f0:f1, 1:] * torch.conj(z[f0:f1, :-1])).sum()
            nu_raw = c_b + float(torch.angle(gt_raw * np.exp(-1j * 2.0 * math.pi * ZERO_TRAIN_L64_HOP * c_b)).item()) / (
                2.0 * math.pi * float(ZERO_TRAIN_L64_HOP)
            )
            raw_errs.append(abs(nu_raw - nu))

    iq_t = torch.from_numpy(np.stack(tones_c64, axis=0))
    val_s = torch.full((len(tones_c64),), n, dtype=torch.long)
    sf = build_spectral_coherence_features(iq_t, val_s, power_only=False)
    spec_bf16 = projector.project_spec(sf).to(dtype=torch.bfloat16)
    sf_inv = projector.invert_spec(spec_bf16)
    dec = extract_spec_subfeatures(sf_inv)

    nu_arr = np.asarray(true_nus, dtype=np.float64)
    nu_oracle, _ = zero_train_hann_time_lag_estimate(dec, scale_idx=0, band_select="oracle_band_upper_bound", weight_mode="power_valid", true_nus=nu_arr)
    nu_blind_l64, _ = zero_train_hann_time_lag_estimate(dec, scale_idx=0, band_select="blind_L64_power", weight_mode="power_valid")
    nu_blind_l1024, _ = zero_train_hann_time_lag_estimate(dec, scale_idx=0, band_select="blind_L1024_power", weight_mode="power_valid")

    return {
        "n_tones": len(tones_c64),
        "raw_fp64_stft_max_abs_err": float(max(raw_errs)),
        "bf16_token_inv_oracle_max_abs_err": float(np.max(np.abs(nu_oracle - nu_arr))),
        "bf16_token_inv_blind_L64_max_abs_err": float(np.max(np.abs(nu_blind_l64 - nu_arr))),
        "bf16_token_inv_blind_L1024_max_abs_err": float(np.max(np.abs(nu_blind_l1024 - nu_arr))),
    }


def _score_frequency_predictions(
    pairs: Sequence[Phase1TwinPair],
    nu_hat_0: np.ndarray,
    nu_hat_1: np.ndarray,
    *,
    tag_nus_for_strata: np.ndarray | None = None,
) -> dict[str, Any]:
    n_pairs = len(pairs)
    errs: list[float] = []
    signed_errs: list[float] = []
    res_bias: list[float] = []
    true_nus: list[float] = []
    snrs: list[float] = []
    sign_both: list[int] = []
    val_both: list[int] = []

    for i, pr in enumerate(pairs):
        t0 = float(pr.member_0.target_value)
        t1 = float(pr.member_1.target_value)
        p0 = float(nu_hat_0[i])
        p1 = float(nu_hat_1[i])
        true_nus.extend([t0, t1])
        errs.extend([abs(p0 - t0), abs(p1 - t1)])
        signed_errs.extend([p0 - t0, p1 - t1])
        b0 = int(np.clip(np.floor((t0 + 0.5) * SPEC_FREQ_BANDS), 0, SPEC_FREQ_BANDS - 1))
        b1 = int(np.clip(np.floor((t1 + 0.5) * SPEC_FREQ_BANDS), 0, SPEC_FREQ_BANDS - 1))
        c0 = float(BAND_CENTERS_16[b0])
        c1 = float(BAND_CENTERS_16[b1])
        res_bias.extend([(p0 - c0) - (t0 - c0), (p1 - c1) - (t1 - c1)])
        sign_both.append(int((p0 * t0 > 0.0) and (p1 * t1 > 0.0)))
        val_both.append(int(score_endpoint_prediction("open_signed_frequency", p0, t0) and score_endpoint_prediction("open_signed_frequency", p1, t1)))
        is_hi = 1.0 if "high" in pr.stratum_id else 0.0
        snrs.extend([is_hi, is_hi])

    err_arr = np.asarray(errs, dtype=np.float64)
    tn_arr = np.asarray(true_nus, dtype=np.float64) if tag_nus_for_strata is None else np.asarray(tag_nus_for_strata, dtype=np.float64)
    w_ci = wilson_ci(int(sum(val_both)), n_pairs, alpha=0.10, one_sided=True)

    # Band-center distance strata
    dists = np.array([float(np.min(np.abs(float(nu) - BAND_CENTERS_16))) for nu in tn_arr], dtype=np.float64)
    edges = [0.0, 1.0 / 128.0, 1.0 / 64.0, 3.0 / 128.0, 1.0 / 32.0 + 1e-9]
    labels = ["[0, 1/128)", "[1/128, 1/64)", "[1/64, 3/128)", "[3/128, 1/32]"]
    se_arr = np.asarray(signed_errs, dtype=np.float64)
    bins_out: list[dict[str, Any]] = []
    for lo, hi, lbl in zip(edges[:-1], edges[1:], labels):
        mk = (dists >= lo) & (dists < hi)
        cnt = int(np.sum(mk))
        bins_out.append({
            "dist_bin": lbl,
            "count": cnt,
            "mae": float(np.mean(err_arr[mk])) if cnt > 0 else 0.0,
            "median": float(np.median(err_arr[mk])) if cnt > 0 else 0.0,
            "within_1_64_frac": float(np.mean(err_arr[mk] <= (1.0 / 64.0))) if cnt > 0 else 0.0,
            "bias": float(np.mean(se_arr[mk])) if cnt > 0 else 0.0,
        })

    # Edge-band & alias-boundary & sign strata
    alias_dist = np.abs(((tn_arr + 0.5) * SPEC_FREQ_BANDS) - np.round((tn_arr + 0.5) * SPEC_FREQ_BANDS)) / SPEC_FREQ_BANDS
    edge_band = (np.abs(tn_arr) < (1.0 / 16.0)) | (np.abs(tn_arr) > 0.40)

    def _m_stats(mk: np.ndarray) -> dict[str, Any]:
        cnt = int(np.sum(mk))
        return {
            "count": cnt,
            "mae": float(np.mean(err_arr[mk])) if cnt > 0 else 0.0,
            "within_1_64_frac": float(np.mean(err_arr[mk] <= (1.0 / 64.0))) if cnt > 0 else 0.0,
            "bias": float(np.mean(se_arr[mk])) if cnt > 0 else 0.0,
        }

    snr_arr = np.asarray(snrs, dtype=np.float64)
    return {
        "delta_nu_mae": float(np.mean(err_arr)),
        "abs_err_median": float(np.median(err_arr)),
        "abs_err_p90": float(np.quantile(err_arr, 0.90)),
        "signed_bias": float(np.mean(se_arr)),
        "within_band_residual_bias": float(np.mean(res_bias)),
        "sign_both": float(np.mean(sign_both)),
        "value_both": float(np.mean(val_both)),
        "lcb90": float(w_ci["lcb"]),
        "bin_frequency_residual_by_band_center": bins_out,
        "sign_strata": {
            "nu_gt_0": _m_stats(tn_arr > 0.0),
            "nu_lt_0": _m_stats(tn_arr < 0.0),
        },
        "snr_strata": {
            "medium_14_20db": _m_stats(snr_arr < 0.5),
            "high_22_30db": _m_stats(snr_arr >= 0.5),
        },
        "edge_band_strata": {
            "near_0_or_nyquist": _m_stats(edge_band),
            "interior": _m_stats(~edge_band),
            "alias_boundary_lt_1_128": _m_stats(alias_dist < (1.0 / 128.0)),
        },
    }


def build_locked_band_matched_power_swap_suite(
    num_pairs: int = 64,
    seed: int = 1699300,
) -> tuple[list[Phase1Example], list[Phase1Example], list[float], list[float]]:
    """Build dedicated locked-band matched-power pairs with opposite within-band residual sign."""
    rng = np.random.default_rng(int(seed))
    n = PAGE_SAMPLES
    t = np.arange(n, dtype=np.float64)
    exs_a: list[Phase1Example] = []
    exs_b: list[Phase1Example] = []
    cb_list: list[float] = []
    delta_list: list[float] = []

    # Use interior bands away from 0 so sign never flips across c_b +- delta
    valid_bands = [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14]
    for i in range(int(num_pairs)):
        b_id = valid_bands[i % len(valid_bands)]
        c_b = float(BAND_CENTERS_16[b_id])
        delta = float(rng.uniform(1.0 / 128.0, 3.0 / 128.0))
        nu_a = c_b + delta
        nu_b = c_b - delta
        n_val = 4608
        amp = 1.0
        snr_db = 24.0
        phi0 = float(rng.uniform(-math.pi, math.pi))
        noise_std = amp * (10.0 ** (-snr_db / 20.0)) / math.sqrt(2.0)
        noise = noise_std * (rng.standard_normal(n_val) + 1j * rng.standard_normal(n_val))
        xa = np.zeros(n, dtype=np.complex64); xb = np.zeros(n, dtype=np.complex64)
        xa[:n_val] = (amp * np.exp(1j * (2.0 * math.pi * nu_a * t[:n_val] + phi0)) + noise).astype(np.complex64)
        xb[:n_val] = (amp * np.exp(1j * (2.0 * math.pi * nu_b * t[:n_val] + phi0)) + noise).astype(np.complex64)
        meta = AcquisitionMetadata(sample_rate_hz=1_900_000.0, center_freq_hz=978_500_000.0, valid_samples=n_val, is_calibrated=False)
        exs_a.append(Phase1Example(f"lband_{i}_a", "locked_band_swap", "open_signed_frequency", f"lband_{i}", "locked", "locked", xa, meta, f"lband_{i}", 0, 1 if c_b > 0 else -1, (), nu_a, (i,)))
        exs_b.append(Phase1Example(f"lband_{i}_b", "locked_band_swap", "open_signed_frequency", f"lband_{i}", "locked", "locked", xb, meta, f"lband_{i}", 1, 1 if c_b > 0 else -1, (), nu_b, (i,)))
        cb_list.append(c_b)
        delta_list.append(delta)
    return exs_a, exs_b, cb_list, delta_list


def _pow_feats_np(sf: torch.Tensor) -> np.ndarray:
    dec = extract_spec_subfeatures(sf)
    rel = dec["rel_lp"].cpu().numpy().reshape(int(sf.shape[0]), -1)
    val = dec["valid_b"].cpu().numpy().reshape(int(sf.shape[0]), -1)
    return np.concatenate([rel, val], axis=1).astype(np.float64)


def _fit_signed_power_baseline_model(
    tr_spec_feats: torch.Tensor,
    tr_nus: np.ndarray,
) -> dict[str, Any]:
    """Fit same-train-set ``signed_power`` Ridge and RBF template model."""
    x_tr = _pow_feats_np(tr_spec_feats)
    mu = np.mean(x_tr, axis=0, keepdims=True)
    sd = np.maximum(np.std(x_tr, axis=0, keepdims=True), 1e-6)
    x_tr_z = (x_tr - mu) / sd

    best_lam = 10.0
    best_cv_mae = float("inf")
    n_tr = x_tr_z.shape[0]
    fold_sz = max(1, n_tr // 5)
    for lam in (0.1, 1.0, 10.0, 100.0):
        cv_errs: list[float] = []
        for f_i in range(5):
            va_sl = slice(f_i * fold_sz, min(n_tr, (f_i + 1) * fold_sz))
            va_mk = np.zeros(n_tr, dtype=bool); va_mk[va_sl] = True
            xa, ya = x_tr_z[~va_mk], tr_nus[~va_mk]
            xv, yv = x_tr_z[va_mk], tr_nus[va_mk]
            w = np.linalg.solve(xa.T @ xa + lam * np.eye(xa.shape[1]), xa.T @ ya)
            b_0 = float(np.mean(ya - xa @ w))
            cv_errs.extend(np.abs((xv @ w + b_0) - yv).tolist())
        mae_c = float(np.mean(cv_errs))
        if mae_c < best_cv_mae:
            best_cv_mae = mae_c
            best_lam = lam

    w_ridge = np.linalg.solve(x_tr_z.T @ x_tr_z + best_lam * np.eye(x_tr_z.shape[1]), x_tr_z.T @ tr_nus)
    b_ridge = float(np.mean(tr_nus - x_tr_z @ w_ridge))
    x_tr_n = x_tr_z / np.maximum(np.linalg.norm(x_tr_z, axis=1, keepdims=True), 1e-8)
    return {
        "best_lam": float(best_lam),
        "mu": mu,
        "sd": sd,
        "w_ridge": w_ridge,
        "b_ridge": float(b_ridge),
        "x_tr_n": x_tr_n,
        "tr_nus": tr_nus,
    }


def _eval_signed_power_baseline_split(
    model: Mapping[str, Any],
    spec_feats: torch.Tensor,
    pairs: Sequence[Phase1TwinPair],
) -> dict[str, Any]:
    x_z = (_pow_feats_np(spec_feats) - model["mu"]) / model["sd"]
    pred_ridge = x_z @ model["w_ridge"] + model["b_ridge"]
    x_n = x_z / np.maximum(np.linalg.norm(x_z, axis=1, keepdims=True), 1e-8)
    sim = x_n @ model["x_tr_n"].T
    sim_m = np.max(sim, axis=1, keepdims=True)
    wt = np.exp(20.0 * (sim - sim_m))
    pred_rbf = (wt @ model["tr_nus"]) / np.maximum(np.sum(wt, axis=1), 1e-12)
    return {
        "signed_power_ridge": _score_frequency_predictions(pairs, pred_ridge[0::2], pred_ridge[1::2]),
        "signed_power_rbf_template": _score_frequency_predictions(pairs, pred_rbf[0::2], pred_rbf[1::2]),
    }


def _fit_and_eval_signed_power_baselines(
    tr_spec_feats: torch.Tensor,
    tr_nus: np.ndarray,
    ev_spec_feats: torch.Tensor,
    ev_pairs: Sequence[Phase1TwinPair],
    ht_spec_feats: torch.Tensor,
    ht_pairs: Sequence[Phase1TwinPair],
) -> dict[str, Any]:
    """Same-train-set ``signed_power`` Ridge and RBF template baselines (zero coherence/raw)."""
    model = _fit_signed_power_baseline_model(tr_spec_feats, tr_nus)
    return {
        "ridge_best_lambda": model["best_lam"],
        "opt_a_eval": _eval_signed_power_baseline_split(model, ev_spec_feats, ev_pairs),
        "opt_a_heldout_tpl": _eval_signed_power_baseline_split(model, ht_spec_feats, ht_pairs),
    }


def _eval_freq_probe(
    probe: FastCalibratedShallowProbe,
    tokens: torch.Tensor,
    coords: torch.Tensor,
    mask: torch.Tensor,
    pairs: Sequence[Phase1TwinPair],
    *,
    batch_size: int = 256,
) -> dict[str, Any]:
    probe.eval()
    preds: list[np.ndarray] = []
    with torch.no_grad():
        for st in range(0, int(tokens.shape[0]), batch_size):
            en = min(st + batch_size, int(tokens.shape[0]))
            out, _ = probe.forward_with_diagnostics(tokens[st:en], coords[st:en], mask[st:en])
            preds.append(out[:, 0].cpu().numpy())
    arr = np.concatenate(preds, axis=0)
    res = _score_frequency_predictions(pairs, arr[0::2], arr[1::2])
    res["preds"] = arr
    return res


def run_frequency_cpu_controls(
    projector: CachedOrthoProjector,
    *,
    num_train_pairs: int = 2048,
    num_eval_pairs: int = 512,
    num_heldout_pairs: int = 512,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    skip_retrained_shallow: bool = False,
) -> dict[str, Any]:
    """Execute Item 4: Frequency Within-Band Coherence & Zero-Train Hann L=64, H=16 Check."""
    ep = "open_signed_frequency"
    d_model = projector.hidden_size

    # 1. Pure noiseless 96-tone verification
    verif_96 = verify_96_tone_hann_l64_h16(projector)

    tr_suite = generate_opt_a_endpoint_suite(ep, split="opt_a_train", num_pairs=int(num_train_pairs))
    tr_exs = [ex for p in tr_suite.pairs for ex in (p.member_0, p.member_1)]
    tr_coords = build_phase1_coord_features(tr_exs)
    tr_mask = build_phase1_token_valid_mask(tr_exs)
    y_tr = _build_targets_tensor(ep, tr_exs)
    tr_nus = np.array([float(ex.target_value) for ex in tr_exs], dtype=np.float64)

    tr_feats = projector.extract_preproj_features(tr_exs, batch_size=batch_size, include_spec=True, include_meta=True)
    tr_raw_feats = tr_feats["raw_feats"]
    tr_spec_feats = tr_feats["spec_feats"]
    tr_meta_feats = tr_feats["meta_feats"]
    del tr_feats, tr_exs, tr_suite
    gc.collect()

    # 2. Fit same-train signed_power Ridge + RBF template baseline model (~6 MB)
    sp_model = _fit_signed_power_baseline_model(tr_spec_feats, tr_nus)
    signed_power_baselines: dict[str, Any] = {"ridge_best_lambda": sp_model["best_lam"]}

    # 3. Fit calibrated shallow probes (full, erase_raw_only, time_lag_only, freq_lag_only)
    torch.manual_seed(OPT_A_PROBE_FIT_SEED)
    base_init = CalibratedPhase1ShallowProbe(d_model=d_model, out_dim=1, coord_scale=1.0)
    shared_sd = {k: v.detach().cpu().clone() for k, v in base_init.state_dict().items()}

    er_cal = _compute_coord_scale_from_feats(
        base_init, projector, tr_raw_feats, tr_spec_feats, tr_meta_feats, tr_coords, tr_mask,
        erase_raw=True, calib_split_id="opt_a_train_erase_raw",
    )
    alpha_er = float(er_cal["alpha"])
    full_cal = _compute_coord_scale_from_feats(
        base_init, projector, tr_raw_feats, tr_spec_feats, tr_meta_feats, tr_coords, tr_mask,
        erase_raw=False, calib_split_id="opt_a_train_full",
    )
    alpha_full = float(full_cal["alpha"])
    del base_init

    # Build time_lag_only (neutralized coh_f=(0,0,1)) and freq_lag_only (neutralized coh_t=(0,0,1))
    neutral_coh = torch.zeros((*tr_spec_feats.shape[:-2], len(STFT_SCALES), SPEC_TIME_REGIONS, SPEC_FREQ_BANDS, 3), dtype=torch.float32)
    neutral_coh[..., 2] = 1.0
    tr_sf_tl = repack_spec_feats(tr_spec_feats, coh_f_override=neutral_coh)
    tr_sf_fl = repack_spec_feats(tr_spec_feats, coh_t_override=neutral_coh)
    del neutral_coh

    probe_er = FastCalibratedShallowProbe(d_model, 1, coord_scale=alpha_er, raw_is_zero=True)
    probe_er.load_state_dict(shared_sd, strict=True); probe_er.set_coord_scale(alpha_er)
    probe_tl = FastCalibratedShallowProbe(d_model, 1, coord_scale=alpha_er, raw_is_zero=True)
    probe_tl.load_state_dict(shared_sd, strict=True); probe_tl.set_coord_scale(alpha_er)
    probe_fl = FastCalibratedShallowProbe(d_model, 1, coord_scale=alpha_er, raw_is_zero=True)
    probe_fl.load_state_dict(shared_sd, strict=True); probe_fl.set_coord_scale(alpha_er)
    probe_full = FastCalibratedShallowProbe(d_model, 1, coord_scale=alpha_full, raw_is_zero=False)
    probe_full.load_state_dict(shared_sd, strict=True); probe_full.set_coord_scale(alpha_full)

    n_tr = int(tr_raw_feats.shape[0])
    bsz = max(1, int(batch_size))
    n_epochs = max(1, int(min(6, epochs) if skip_retrained_shallow else epochs))
    steps_per_ep = max(1, (n_tr + bsz - 1) // bsz)
    gen = torch.Generator(device="cpu").manual_seed(int(OPT_A_PROBE_FIT_SEED))

    freq_probes: list[tuple[str, FastCalibratedShallowProbe, torch.optim.Optimizer, Any]] = []
    for p_name, p_mod in (("er", probe_er), ("tl", probe_tl), ("fl", probe_fl), ("full", probe_full)):
        p_mod.train()
        p_params = [p for p in p_mod.parameters() if p.requires_grad]
        opt_p = torch.optim.AdamW(p_params, lr=float(lr), weight_decay=1e-2)
        sched_p = torch.optim.lr_scheduler.CosineAnnealingLR(opt_p, T_max=n_epochs * steps_per_ep, eta_min=float(lr) * 0.05)
        freq_probes.append((p_name, p_mod, opt_p, sched_p))

    for _ in range(n_epochs):
        perm = torch.randperm(n_tr, generator=gen)
        for st in range(0, n_tr, bsz):
            idx = perm[st : st + bsz]
            cb = tr_coords[idx]
            mkb = tr_mask[idx]
            yb = y_tr[idx]
            raw_b = projector.project_raw(tr_raw_feats[idx])
            zero_raw_b = torch.zeros_like(raw_b)
            spec_full_b = projector.project_spec(tr_spec_feats[idx])
            meta_b = projector.project_meta(tr_meta_feats[idx])
            spec_tl_b = projector.project_spec(tr_sf_tl[idx])
            spec_fl_b = projector.project_spec(tr_sf_fl[idx])

            tok_map = {
                "er": torch.cat([zero_raw_b, spec_full_b, meta_b], dim=1),
                "tl": torch.cat([zero_raw_b, spec_tl_b, meta_b], dim=1),
                "fl": torch.cat([zero_raw_b, spec_fl_b, meta_b], dim=1),
                "full": torch.cat([raw_b, spec_full_b, meta_b], dim=1),
            }
            for p_name, p_mod, opt_p, sched_p in freq_probes:
                opt_p.zero_grad(set_to_none=True)
                pred, _ = p_mod.forward_with_diagnostics(tok_map[p_name], cb, mkb)
                loss = _compute_probe_loss(ep, pred, yb)
                loss.backward()
                torch.nn.utils.clip_grad_norm_([p for p in p_mod.parameters() if p.requires_grad], 1.0)
                opt_p.step()
                sched_p.step()

    for _pn, p_mod, _op, _sp in freq_probes:
        p_mod.eval()
        for p in p_mod.parameters():
            p.requires_grad_(False)

    del tr_raw_feats, tr_spec_feats, tr_sf_tl, tr_sf_fl, tr_meta_feats, tr_coords, tr_mask, y_tr
    gc.collect()

    # 4. Evaluate one split at a time on opt_a_eval and opt_a_heldout_tpl (BF16)
    splits_out: dict[str, Any] = {}
    for split_name, n_p_split in (("opt_a_eval", int(num_eval_pairs)), ("opt_a_heldout_tpl", int(num_heldout_pairs))):
        suite = generate_opt_a_endpoint_suite(ep, split=split_name, num_pairs=n_p_split)
        exs = [ex for p in suite.pairs for ex in (p.member_0, p.member_1)]
        coords = build_phase1_coord_features(exs)
        mask = build_phase1_token_valid_mask(exs)
        comp = projector.encode_components(exs, batch_size=batch_size, include_spec=True, include_meta=True, return_spec_feats=True)

        signed_power_baselines[split_name] = _eval_signed_power_baseline_split(
            sp_model, comp["spec_full_feats"], suite.pairs
        )

        true_arr = np.array([float(ex.target_value) for ex in exs], dtype=np.float64)
        spec_bf16 = comp["spec_full_emb"].to(dtype=torch.bfloat16)
        sf_inv = projector.invert_spec(spec_bf16)
        dec_bf16 = extract_spec_subfeatures(sf_inv)

        # Zero-train Hann estimator across all 3 scales & oracle vs blind band selection
        zt_res: dict[str, Any] = {}
        for bs_mode in ("oracle_band_upper_bound", "blind_L64_power", "blind_L1024_power", "blind_all_scales"):
            for sc_i, sc_len in enumerate(STFT_SCALES):
                for wt_mode in (("power_valid", "uniform_valid") if sc_i == 0 else ("power_valid",)):
                    nu_h, _ = zero_train_hann_time_lag_estimate(
                        dec_bf16, scale_idx=sc_i, band_select=bs_mode, weight_mode=wt_mode, true_nus=true_arr,
                    )
                    zt_res[f"L{sc_len}_{bs_mode}_{wt_mode}"] = _score_frequency_predictions(suite.pairs, nu_h[0::2], nu_h[1::2])
        del spec_bf16, sf_inv, dec_bf16

        sf_orig = comp["spec_full_feats"]
        raw_emb_c = comp["raw_emb"]
        spec_emb_c = comp["spec_full_emb"]
        meta_emb_c = comp["meta_emb"]
        zero_raw_c = torch.zeros_like(raw_emb_c)
        del comp

        def _drop_preds(d: dict[str, Any]) -> dict[str, Any]:
            return {k: v for k, v in d.items() if k != "preds"}

        full_bf16 = torch.cat([raw_emb_c, spec_emb_c, meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_full_ev = _drop_preds(_eval_freq_probe(probe_full, full_bf16, coords, mask, suite.pairs))
        del full_bf16

        er_bf16 = torch.cat([zero_raw_c, spec_emb_c, meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_er_ev = _drop_preds(_eval_freq_probe(probe_er, er_bf16, coords, mask, suite.pairs))
        del er_bf16, spec_emb_c

        neut_ev = torch.zeros((*sf_orig.shape[:-2], len(STFT_SCALES), SPEC_TIME_REGIONS, SPEC_FREQ_BANDS, 3), dtype=torch.float32)
        neut_ev[..., 2] = 1.0
        tl_bf16 = torch.cat([zero_raw_c, projector.project_spec(repack_spec_feats(sf_orig, coh_f_override=neut_ev)), meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_tl_re = _drop_preds(_eval_freq_probe(probe_tl, tl_bf16, coords, mask, suite.pairs))
        res_tl_ac = _drop_preds(_eval_freq_probe(probe_er, tl_bf16, coords, mask, suite.pairs))
        del tl_bf16

        fl_bf16 = torch.cat([zero_raw_c, projector.project_spec(repack_spec_feats(sf_orig, coh_t_override=neut_ev)), meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_fl_re = _drop_preds(_eval_freq_probe(probe_fl, fl_bf16, coords, mask, suite.pairs))
        res_fl_ac = _drop_preds(_eval_freq_probe(probe_er, fl_bf16, coords, mask, suite.pairs))
        del fl_bf16, neut_ev

        s64_bf16 = torch.cat([zero_raw_c, projector.project_spec(repack_spec_feats(sf_orig, zero_scales=(1, 2))), meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_s64 = _drop_preds(_eval_freq_probe(probe_er, s64_bf16, coords, mask, suite.pairs))
        del s64_bf16

        s256_bf16 = torch.cat([zero_raw_c, projector.project_spec(repack_spec_feats(sf_orig, zero_scales=(0, 2))), meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_s256 = _drop_preds(_eval_freq_probe(probe_er, s256_bf16, coords, mask, suite.pairs))
        del s256_bf16

        s1024_bf16 = torch.cat([zero_raw_c, projector.project_spec(repack_spec_feats(sf_orig, zero_scales=(0, 1))), meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_s1024 = _drop_preds(_eval_freq_probe(probe_er, s1024_bf16, coords, mask, suite.pairs))
        del s1024_bf16

        # Lag shuffle controls (preserving marginal power, mask, header, coords)
        gen_sh = torch.Generator(device="cpu").manual_seed(1548800 + (100 if split_name == "opt_a_heldout_tpl" else 0))
        perm_sh = torch.randperm(int(sf_orig.shape[0]), generator=gen_sh)
        dec_orig = extract_spec_subfeatures(sf_orig)
        sf_sh_t = repack_spec_feats(sf_orig, coh_t_override=dec_orig["coh_t_raw"][perm_sh])
        dec_sh_t = extract_spec_subfeatures(sf_sh_t)
        if not torch.equal(dec_sh_t["rel_lp"], dec_orig["rel_lp"]):
            raise RuntimeError("Lag shuffle mutated marginal rel_lp!")
        del dec_sh_t

        er_sh_t_bf16 = torch.cat([zero_raw_c, projector.project_spec(sf_sh_t), meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_er_sh_t = _drop_preds(_eval_freq_probe(probe_er, er_sh_t_bf16, coords, mask, suite.pairs))
        del er_sh_t_bf16
        nu_zt_sh_t, _ = zero_train_hann_time_lag_estimate(
            extract_spec_subfeatures(projector.invert_spec(projector.project_spec(sf_sh_t).to(dtype=torch.bfloat16))),
            scale_idx=0, band_select="blind_L64_power", weight_mode="power_valid",
        )
        del sf_sh_t

        sf_sh_f = repack_spec_feats(sf_orig, coh_f_override=dec_orig["coh_f_raw"][perm_sh])
        er_sh_f_bf16 = torch.cat([zero_raw_c, projector.project_spec(sf_sh_f), meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_er_sh_f = _drop_preds(_eval_freq_probe(probe_er, er_sh_f_bf16, coords, mask, suite.pairs))
        del sf_sh_f, er_sh_f_bf16

        sf_sh_tf = repack_spec_feats(sf_orig, coh_t_override=dec_orig["coh_t_raw"][perm_sh], coh_f_override=dec_orig["coh_f_raw"][perm_sh])
        del dec_orig
        er_sh_tf_bf16 = torch.cat([zero_raw_c, projector.project_spec(sf_sh_tf), meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_er_sh_tf = _drop_preds(_eval_freq_probe(probe_er, er_sh_tf_bf16, coords, mask, suite.pairs))
        del er_sh_tf_bf16

        full_sh_tf_bf16 = torch.cat([raw_emb_c, projector.project_spec(sf_sh_tf), meta_emb_c], dim=1).to(dtype=torch.bfloat16)
        res_full_sh_tf = _drop_preds(_eval_freq_probe(probe_full, full_sh_tf_bf16, coords, mask, suite.pairs))
        del sf_sh_tf, full_sh_tf_bf16, raw_emb_c, zero_raw_c, meta_emb_c, sf_orig

        splits_out[split_name] = {
            "zero_train_hann": zt_res,
            "zero_train_L64_shuffled_time_lag": _score_frequency_predictions(suite.pairs, nu_zt_sh_t[0::2], nu_zt_sh_t[1::2]),
            "probes_bf16": {
                "full_trained_on_full": res_full_ev,
                "full_probe_shuffle_both_lags": res_full_sh_tf,
                "erase_raw_only": res_er_ev,
                "retrained_time_lag_only": res_tl_re,
                "retrained_freq_lag_only": res_fl_re,
                "acute_time_lag_only_on_erase_raw": res_tl_ac,
                "acute_freq_lag_only_on_erase_raw": res_fl_ac,
                "acute_L64_only_on_erase_raw": res_s64,
                "acute_L256_only_on_erase_raw": res_s256,
                "acute_L1024_only_on_erase_raw": res_s1024,
                "erase_raw_shuffle_time_lag": res_er_sh_t,
                "erase_raw_shuffle_freq_lag": res_er_sh_f,
                "erase_raw_shuffle_both_lags": res_er_sh_tf,
            },
        }
        del suite, exs, coords, mask
        gc.collect()

    # 5. Within-Band Matched-Power Coherence Residual Swap (locked-band pairs)
    exs_a, exs_b, cb_list, delta_list = build_locked_band_matched_power_swap_suite(num_pairs=64)
    ca = build_phase1_coord_features(exs_a)
    mka = build_phase1_token_valid_mask(exs_a)
    comp_a = projector.encode_components(exs_a, batch_size=64, include_spec=True, include_meta=True, return_spec_feats=True)
    comp_b = projector.encode_components(exs_b, batch_size=64, include_spec=True, include_meta=True, return_spec_feats=True)

    dec_a = extract_spec_subfeatures(comp_a["spec_full_feats"])
    dec_b = extract_spec_subfeatures(comp_b["spec_full_feats"])
    sf_a_swap_tf = repack_spec_feats(comp_a["spec_full_feats"], coh_t_override=dec_b["coh_t_raw"], coh_f_override=dec_b["coh_f_raw"])
    sf_a_swap_t = repack_spec_feats(comp_a["spec_full_feats"], coh_t_override=dec_b["coh_t_raw"])
    sf_a_swap_f = repack_spec_feats(comp_a["spec_full_feats"], coh_f_override=dec_b["coh_f_raw"])

    # Verify c1_rel, c1_abs, c1_val, header remain bitwise identical after swap
    dec_sw_check = extract_spec_subfeatures(sf_a_swap_tf)
    if not (torch.equal(dec_sw_check["c1_rel_raw"], dec_a["c1_rel_raw"]) and torch.equal(dec_sw_check["header"], dec_a["header"])):
        raise RuntimeError("Coherence swap mutated power or header fields!")

    cb_arr = np.asarray(cb_list, dtype=np.float64)
    d_arr = np.asarray(delta_list, dtype=np.float64)

    def _run_swap_probe(p_mod: FastCalibratedShallowProbe, raw_t: torch.Tensor, sf_t: torch.Tensor) -> np.ndarray:
        tok = torch.cat([raw_t, projector.project_spec(sf_t), comp_a["meta_emb"]], dim=1).to(dtype=torch.bfloat16)
        with torch.no_grad():
            out, _ = p_mod.forward_with_diagnostics(tok, ca, mka)
        return out[:, 0].cpu().numpy()

    z_ra = torch.zeros_like(comp_a["raw_emb"])
    p_er_orig = _run_swap_probe(probe_er, z_ra, comp_a["spec_full_feats"])
    p_er_sw_tf = _run_swap_probe(probe_er, z_ra, sf_a_swap_tf)
    p_er_sw_t = _run_swap_probe(probe_er, z_ra, sf_a_swap_t)
    p_er_sw_f = _run_swap_probe(probe_er, z_ra, sf_a_swap_f)
    p_full_orig = _run_swap_probe(probe_full, comp_a["raw_emb"], comp_a["spec_full_feats"])
    p_full_sw_tf = _run_swap_probe(probe_full, comp_a["raw_emb"], sf_a_swap_tf)

    nu_zt_orig, _ = zero_train_hann_time_lag_estimate(extract_spec_subfeatures(projector.invert_spec(projector.project_spec(comp_a["spec_full_feats"]).to(dtype=torch.bfloat16))), scale_idx=0, band_select="blind_L64_power", weight_mode="power_valid")
    nu_zt_sw_tf, _ = zero_train_hann_time_lag_estimate(extract_spec_subfeatures(projector.invert_spec(projector.project_spec(sf_a_swap_tf).to(dtype=torch.bfloat16))), scale_idx=0, band_select="blind_L64_power", weight_mode="power_valid")

    def _swap_summary(p_orig: np.ndarray, p_sw: np.ndarray) -> dict[str, Any]:
        res_orig = p_orig - cb_arr
        res_sw = p_sw - cb_arr
        return {
            "orig_mean_residual_vs_cb": float(np.mean(res_orig)),
            "swapped_mean_residual_vs_cb": float(np.mean(res_sw)),
            "true_orig_delta_mean": float(np.mean(d_arr)),
            "true_donor_delta_mean": float(np.mean(-d_arr)),
            "residual_sign_flip_to_neg_frac": float(np.mean((res_orig > 0.0) & (res_sw < 0.0))),
            "mean_residual_shift": float(np.mean(res_sw - res_orig)),
        }

    coherence_swap_out = {
        "n_locked_pairs": len(exs_a),
        "power_and_header_bitwise_preserved": True,
        "erase_raw_only_swap_coh_tf": _swap_summary(p_er_orig, p_er_sw_tf),
        "erase_raw_only_swap_coh_t_only": _swap_summary(p_er_orig, p_er_sw_t),
        "erase_raw_only_swap_coh_f_only": _swap_summary(p_er_orig, p_er_sw_f),
        "full_probe_swap_coh_tf": _swap_summary(p_full_orig, p_full_sw_tf),
        "zero_train_L64_swap_coh_tf": _swap_summary(nu_zt_orig, nu_zt_sw_tf),
    }

    # 6. Optional separate low-SNR (0-8 dB) unidentifiable frequency stress slice
    rng_ls = np.random.default_rng(1699400)
    ls_pairs: list[Phase1TwinPair] = []
    t_ls = np.arange(PAGE_SAMPLES, dtype=np.float64)
    for idx_ls in range(32):
        n_v = 3072
        snr_ls = float(rng_ls.uniform(0.0, 8.0))
        f_mag = float(rng_ls.uniform(0.05, 0.40))
        nu0 = f_mag if (idx_ls % 2 == 0) else -f_mag
        nu1 = -nu0
        n_std = (10.0 ** (-snr_ls / 20.0)) / math.sqrt(2.0)
        nz = n_std * (rng_ls.standard_normal(n_v) + 1j * rng_ls.standard_normal(n_v))
        x0 = np.zeros(PAGE_SAMPLES, dtype=np.complex64); x1 = np.zeros(PAGE_SAMPLES, dtype=np.complex64)
        x0[:n_v] = (np.exp(1j * 2.0 * math.pi * nu0 * t_ls[:n_v]) + nz).astype(np.complex64)
        x1[:n_v] = (np.exp(1j * 2.0 * math.pi * nu1 * t_ls[:n_v]) + nz).astype(np.complex64)
        meta_ls = AcquisitionMetadata(sample_rate_hz=1_900_000.0, center_freq_hz=978_500_000.0, valid_samples=n_v, is_calibrated=False)
        m0 = Phase1Example(f"fls_{idx_ls}_m0", "freq_low_snr", ep, f"fls_{idx_ls}", "low_snr_0_8db", "ls", x0, meta_ls, f"fls_{idx_ls}", 0, 1 if nu0 > 0 else -1, (), nu0, (idx_ls,))
        m1 = Phase1Example(f"fls_{idx_ls}_m1", "freq_low_snr", ep, f"fls_{idx_ls}", "low_snr_0_8db", "ls", x1, meta_ls, f"fls_{idx_ls}", 1, 1 if nu1 > 0 else -1, (), nu1, (idx_ls,))
        ls_pairs.append(Phase1TwinPair(f"fls_{idx_ls}", ep, "freq_low_snr", "low_snr_0_8db", "ls", m0, m1))
    ls_exs = [ex for p in ls_pairs for ex in (p.member_0, p.member_1)]
    ls_comp = projector.encode_components(ls_exs, batch_size=64, include_spec=True, include_meta=True)
    ls_er_bf16 = torch.cat([torch.zeros_like(ls_comp["raw_emb"]), ls_comp["spec_full_emb"], ls_comp["meta_emb"]], dim=1).to(dtype=torch.bfloat16)
    ls_dec = extract_spec_subfeatures(projector.invert_spec(ls_comp["spec_full_emb"].to(dtype=torch.bfloat16)))
    nu_ls_zt, _ = zero_train_hann_time_lag_estimate(ls_dec, scale_idx=0, band_select="blind_L1024_power", weight_mode="power_valid")
    low_snr_freq_out = {
        "n_pairs": len(ls_pairs),
        "zero_train_L64_blind_L1024": _score_frequency_predictions(ls_pairs, nu_ls_zt[0::2], nu_ls_zt[1::2]),
        "erase_raw_only_probe": _drop_preds(_eval_freq_probe(probe_er, ls_er_bf16, build_phase1_coord_features(ls_exs), build_phase1_token_valid_mask(ls_exs), ls_pairs)),
    }

    return {
        "pure_96_tone_hann_l64_h16_verification": verif_96,
        "signed_power_same_train_baselines": signed_power_baselines,
        "within_band_coherence_residual_swap": coherence_swap_out,
        "low_snr_0_8db_stress_slice": low_snr_freq_out,
        "splits": splits_out,
    }


# ---------------------------------------------------------------------------
# 5. Orchestrator, Markdown Report & CLI
# ---------------------------------------------------------------------------


def format_cpu_controls_markdown_report(report: Mapping[str, Any]) -> str:
    """Format clean sanitized Markdown summary with zero local paths or broken links."""
    lines = [
        "# Phase 1 Option A `$0` CPU Diagnostic Controls Report",
        "",
        f"- **Schema**: `{report['schema']}`",
        f"- **Device**: `{report['device']}` (`$0.00` Modal / `$0.00` Colab)",
        f"- **Wall Time (s)**: `{report['wall_time_s']}`",
        f"- **Checkpoint**: `{report['checkpoint']['checkpoint_name']}` (`sha256={report['checkpoint']['sha256'][:16]}...`)",
        "",
    ]

    # Item 1 summary
    amp = report["items"]["amplitude_row_space_controls"]
    eq_ev = amp["w_rows_equivalence"]["opt_a_eval"]
    eq_ht = amp["w_rows_equivalence"]["opt_a_heldout_tpl"]
    rd = amp["amplitude_b1_matched_routing_readiness"]
    lines.extend([
        "## 1. Amplitude Factorized Row-Space + Fixed-Slot Readout (F.A1)",
        "",
        f"- `W_rows` equivalence (`opt_a_eval`): `FP32 max_abs_diff={eq_ev['fp32_max_abs_logit_diff']:.2e}`, `flips={eq_ev['fp32_threshold_flip_count']}`",
        f"- `W_rows` equivalence (`opt_a_heldout_tpl`): `FP32 max_abs_diff={eq_ht['fp32_max_abs_logit_diff']:.2e}`, `flips={eq_ht['fp32_threshold_flip_count']}`",
        f"- `template_id` invariance `max_abs_diff`: `{amp['template_id_invariance_max_diff']:.2e}`",
        f"- `ready_for_b1_secondary_control`: `{rd['ready_for_b1_secondary_control']}` (`matched_routing_required={rd['matched_routing_required']}`)",
        "",
        "| Arm | `opt_a_eval` BF16 | `opt_a_heldout_tpl` BF16 | `route_swap` Flip (eval) |",
        "|---|---:|---:|---:|",
    ])
    for arm_name, ev_e in amp["splits"]["opt_a_eval"].items():
        ht_e = amp["splits"]["opt_a_heldout_tpl"][arm_name]
        lines.append(
            f"| `{arm_name}` | {ev_e['bf16_both_correct_acc']*100.0:.2f}% | "
            f"{ht_e['bf16_both_correct_acc']*100.0:.2f}% | {ev_e['route_swap_flip_rate_bf16']*100.0:.2f}% |"
        )
    lines.append("")

    # Item 2 summary
    tim = report["items"]["timing_64block_controls"]
    meta_eq_summary = ", ".join(
        f"`{sp_n}={sp_d['meta_only_bf16_torch_equal_all']}`"
        for sp_n, sp_d in tim["splits"].items()
    )
    lines.extend([
        "## 2. Timing 64-Block Local Energy / Change-Edge Probe (F.A2)",
        "",
        f"- Trainable params: `{tim['trainable_params']}` (`<= {tim['max_reader_params_cap']}`)",
        f"- `meta_only_bf16_torch_equal_all`: {meta_eq_summary}",
        "",
        "| Split | Arm | Pair Both | Member Both | Onset MAE | Offset MAE |",
        "|---|---|---:|---:|---:|---:|",
    ])
    for sp_n, sp_d in tim["splits"].items():
        for arm_k in (
            "local_energy_plus_edge_refine_bf16",
            "coarse_block_only_bf16",
            "change_edge_only_retrained_bf16",
            "local_energy_only_retrained_bf16",
            "shuffled_64_blocks_bf16",
            "swap_bf16",
            "coords_only_bf16",
        ):
            m = sp_d[arm_k]
            lines.append(
                f"| `{sp_n}` | `{arm_k}` | {m['pair_both_acc']*100.0:.2f}% | {m['member_both_acc']*100.0:.2f}% | "
                f"{m['onset_mae']:.2f} | {m['offset_mae']:.2f} |"
            )
    lines.append("")

    # Item 3 summary
    c5 = report["items"]["directed_c5_controls"]
    lines.extend([
        "## 3. Token-Level Directed C5 (`c2 * conj(c1)`) Check (F.A3)",
        "",
        f"- Constrained probe params: `{c5['constrained_probe_trainable_params']}` (`<= {c5['max_reader_params_cap']}`)",
        "",
        "| Split | Model | Both Correct | Member Acc | Median Err (rad) |",
        "|---|---|---:|---:|---:|",
    ])
    for sp_n, sp_d in c5["splits"].items():
        for mk in (
            "token_linear_uncompanded",
            "token_linear_uncompanded_no_cross_block",
            "token_linear_gain_scaled",
            "constrained_learned_probe",
            "constrained_learned_probe_no_cross_block",
        ):
            m = sp_d[mk]
            lines.append(
                f"| `{sp_n}` | `{mk}` | {m['both_correct_acc']*100.0:.2f}% | {m['member_acc']*100.0:.2f}% | "
                f"{m['wrapped_err_median_rad']:.4f} |"
            )
    lines.append("")

    # Item 4 summary
    fr = report["items"]["frequency_coherence_controls"]
    v96 = fr["pure_96_tone_hann_l64_h16_verification"]
    sw = fr["within_band_coherence_residual_swap"]
    lines.extend([
        "## 4. Frequency Within-Band Coherence & Zero-Train Hann `L=64, H=16` (F.A4)",
        "",
        f"- 96-tone raw FP64 STFT max abs error: `{v96['raw_fp64_stft_max_abs_err']:.3e}`",
        f"- 96-tone BF16 token-inverted blind L64 max abs error: `{v96['bf16_token_inv_blind_L64_max_abs_err']:.3e}`",
        f"- Coherence swap (`erase_raw_only` coh_t+coh_f): orig residual `{sw['erase_raw_only_swap_coh_tf']['orig_mean_residual_vs_cb']:+.5f}` -> swapped `{sw['erase_raw_only_swap_coh_tf']['swapped_mean_residual_vs_cb']:+.5f}` (flip rate `{sw['erase_raw_only_swap_coh_tf']['residual_sign_flip_to_neg_frac']*100.0:.1f}%`)",
        "",
        "| Split | Method | Value Both | Sign Both | MAE | Bias |",
        "|---|---|---:|---:|---:|---:|",
    ])
    for sp_n in ("opt_a_eval", "opt_a_heldout_tpl"):
        zt = fr["splits"][sp_n]["zero_train_hann"]
        pr = fr["splits"][sp_n]["probes_bf16"]
        spb = fr["signed_power_same_train_baselines"][sp_n]
        for label, d in (
            ("L64_oracle_band_upper_bound", zt["L64_oracle_band_upper_bound_power_valid"]),
            ("L64_blind_L64_power", zt["L64_blind_L64_power_power_valid"]),
            ("L64_blind_L1024_power", zt["L64_blind_L1024_power_power_valid"]),
            ("L256_blind_L1024_power", zt["L256_blind_L1024_power_power_valid"]),
            ("L1024_blind_L1024_power", zt["L1024_blind_L1024_power_power_valid"]),
            ("signed_power_ridge", spb["signed_power_ridge"]),
            ("signed_power_rbf_template", spb["signed_power_rbf_template"]),
            ("erase_raw_only", pr["erase_raw_only"]),
            ("retrained_time_lag_only", pr["retrained_time_lag_only"]),
            ("retrained_freq_lag_only", pr["retrained_freq_lag_only"]),
            ("erase_raw_shuffle_time_lag", pr["erase_raw_shuffle_time_lag"]),
            ("erase_raw_shuffle_freq_lag", pr["erase_raw_shuffle_freq_lag"]),
            ("erase_raw_shuffle_both_lags", pr["erase_raw_shuffle_both_lags"]),
            ("full_trained_on_full", pr["full_trained_on_full"]),
        ):
            lines.append(
                f"| `{sp_n}` | `{label}` | {d['value_both']*100.0:.2f}% | {d['sign_both']*100.0:.2f}% | "
                f"{d['delta_nu_mae']:.5f} | {d['signed_bias']:+.5f} |"
            )
    lines.append("")
    return "\n".join(lines) + "\n"


def run_all_cpu_controls(
    *,
    checkpoint_path: Path | str | None = None,
    expected_sha256: str | None = STAGE14B_EXPECTED_SHA256,
    hidden_size: int = 2560,
    num_train_pairs: int = 2048,
    num_eval_pairs: int = 512,
    num_heldout_pairs: int = 512,
    num_stress_pairs: int = 128,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    out_dir: Path | str = "research/stage14_open_signal/results_phase1_option_a_cpu",
    repo_root: Path | str | None = None,
    skip_learned_pool: bool = False,
    skip_retrained_shallow: bool = False,
) -> dict[str, Any]:
    """Run all 4 Astra `$0` CPU diagnostic controls and write sanitized JSON + Markdown."""
    t0 = time.perf_counter()
    rr = Path(repo_root).resolve() if repo_root is not None else Path(__file__).resolve().parents[2]
    if checkpoint_path is not None and str(checkpoint_path).strip() == "__SYNTHETIC_SMOKE__":
        fe_full = ReversibleIQFrontend(hidden_size=int(hidden_size), beta_init=0.655775, learn_beta=True, ablation_mode="full", seed=14001).eval()
        for p in fe_full.parameters():
            p.requires_grad_(False)
        ckpt_info = {
            "schema": "synthetic_cpu_smoke_frontend",
            "checkpoint_name": "synthetic_cpu_smoke",
            "sha256": "none",
            "hidden_size": int(hidden_size),
            "beta_init": 0.655775,
            "isometry_max_error": float(fe_full.max_isometry_error()["max"]),
        }
    else:
        resolved_ckpt = resolve_stage14b_checkpoint(checkpoint_path, repo_root=rr)
        fe_full, ckpt_info = load_phase1_frontend_checkpoint(
            resolved_ckpt, expected_sha256=expected_sha256, device="cpu",
        )

    projector = CachedOrthoProjector(fe_full)

    t_item = time.perf_counter()
    amp_res = run_amplitude_cpu_controls(
        projector, num_train_pairs=num_train_pairs, num_eval_pairs=num_eval_pairs,
        num_heldout_pairs=num_heldout_pairs, epochs=epochs, batch_size=batch_size, lr=lr,
        skip_learned_pool=skip_learned_pool,
    )
    print(f"[CPU-CTRL] F.A1 amplitude_row_space_controls done in {time.perf_counter() - t_item:.1f}s", flush=True)
    gc.collect()

    t_item = time.perf_counter()
    timing_res = run_timing_cpu_controls(
        projector, fe_full, num_train_pairs=num_train_pairs, num_eval_pairs=num_eval_pairs,
        num_heldout_pairs=num_heldout_pairs, num_stress_pairs=num_stress_pairs,
        epochs=epochs, batch_size=batch_size, lr=lr,
    )
    print(f"[CPU-CTRL] F.A2 timing_64block_controls done in {time.perf_counter() - t_item:.1f}s", flush=True)
    gc.collect()

    t_item = time.perf_counter()
    c5_res = run_c5_cpu_controls(
        projector, fe_full, num_train_pairs=num_train_pairs, num_eval_pairs=num_eval_pairs,
        num_heldout_pairs=num_heldout_pairs, epochs=epochs, batch_size=batch_size, lr=lr,
    )
    print(f"[CPU-CTRL] F.A3 directed_c5_controls done in {time.perf_counter() - t_item:.1f}s", flush=True)
    gc.collect()

    t_item = time.perf_counter()
    freq_res = run_frequency_cpu_controls(
        projector, num_train_pairs=num_train_pairs, num_eval_pairs=num_eval_pairs,
        num_heldout_pairs=num_heldout_pairs, epochs=epochs, batch_size=batch_size, lr=lr,
        skip_retrained_shallow=skip_retrained_shallow,
    )
    print(f"[CPU-CTRL] F.A4 frequency_coherence_controls done in {time.perf_counter() - t_item:.1f}s", flush=True)
    gc.collect()

    out_p = Path(out_dir)
    if not out_p.is_absolute():
        out_p = rr / out_p
    out_p.mkdir(parents=True, exist_ok=True)

    report: dict[str, Any] = {
        "schema": "phase1_option_a_cpu_controls_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "device": "cpu",
        "gpu_spend_usd": 0.0,
        "wall_time_s": round(time.perf_counter() - t0, 3),
        "checkpoint": ckpt_info,
        "hyperparameters": {
            "num_train_pairs": int(num_train_pairs),
            "num_eval_pairs": int(num_eval_pairs),
            "num_heldout_pairs": int(num_heldout_pairs),
            "epochs": int(epochs),
            "batch_size": int(batch_size),
            "lr": float(lr),
            "fit_seed": OPT_A_PROBE_FIT_SEED,
        },
        "items": {
            "amplitude_row_space_controls": amp_res,
            "timing_64block_controls": timing_res,
            "directed_c5_controls": c5_res,
            "frequency_coherence_controls": freq_res,
        },
        "out_dir_rel": repo_rel_posix(out_p, rr),
    }

    json_path = out_p / "phase1_option_a_cpu_controls_report.json"
    md_path = out_p / "phase1_option_a_cpu_controls_report.md"
    write_phase1_sanitized_json(json_path, report)
    if int(json_path.stat().st_size) > MAX_REPORT_BYTES:
        raise RuntimeError(f"JSON report exceeded {MAX_REPORT_BYTES} bytes: {json_path.stat().st_size}")
    md_path.write_text(_sanitize_text_full(format_cpu_controls_markdown_report(report)), encoding="utf-8")
    return report


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Astra $0 Option A CPU Diagnostic Controls (F.A1-F.A4)")
    ap.add_argument("--checkpoint", type=str, default="")
    ap.add_argument("--expected-sha256", type=str, default=STAGE14B_EXPECTED_SHA256)
    ap.add_argument("--hidden-size", type=int, default=2560)
    ap.add_argument("--num-train-pairs", type=int, default=2048)
    ap.add_argument("--num-eval-pairs", type=int, default=512)
    ap.add_argument("--num-heldout-pairs", type=int, default=512)
    ap.add_argument("--num-stress-pairs", type=int, default=128)
    ap.add_argument("--epochs", type=int, default=40)
    ap.add_argument("--batch-size", type=int, default=128)
    ap.add_argument("--lr", type=float, default=1e-3)
    ap.add_argument("--out-dir", type=str, default="research/stage14_open_signal/results_phase1_option_a_cpu")
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--skip-learned-pool", action="store_true")
    ap.add_argument("--skip-retrained-shallow", action="store_true")
    ap.add_argument("--dry-run", action="store_true", help="Print plan JSON and exit 0 without creating out_dir")
    ap.add_argument("--cpu-smoke", action="store_true", help="Fast D=320 CPU smoke execution")
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    rr = Path(args.repo_root).resolve()
    out_p = Path(args.out_dir)
    if not out_p.is_absolute():
        out_p = rr / out_p

    if args.dry_run:
        plan = {
            "schema": "phase1_option_a_cpu_controls_dry_run_v1",
            "device": "cpu",
            "gpu_spend_usd": 0.0,
            "hidden_size": int(args.hidden_size),
            "num_train_pairs": int(args.num_train_pairs),
            "num_eval_pairs": int(args.num_eval_pairs),
            "num_heldout_pairs": int(args.num_heldout_pairs),
            "epochs": int(args.epochs),
            "batch_size": int(args.batch_size),
            "items": [
                "amplitude_row_space_controls",
                "timing_64block_controls",
                "directed_c5_controls",
                "frequency_coherence_controls",
            ],
            "out_dir_rel": repo_rel_posix(out_p, rr),
        }
        print(_sanitize_text_full(json.dumps(plan, indent=2)), flush=True)
        return 0

    is_smoke = bool(args.cpu_smoke)
    ckpt_arg = str(args.checkpoint).strip()
    if is_smoke and not ckpt_arg:
        ckpt_arg = "__SYNTHETIC_SMOKE__"
    hidden_size = 320 if (is_smoke and int(args.hidden_size) == 2560 and ckpt_arg == "__SYNTHETIC_SMOKE__") else int(args.hidden_size)
    num_train_pairs = min(int(args.num_train_pairs), 16) if is_smoke else int(args.num_train_pairs)
    num_eval_pairs = min(int(args.num_eval_pairs), 16) if is_smoke else int(args.num_eval_pairs)
    num_heldout_pairs = min(int(args.num_heldout_pairs), 16) if is_smoke else int(args.num_heldout_pairs)
    num_stress_pairs = min(int(args.num_stress_pairs), 16) if is_smoke else int(args.num_stress_pairs)
    epochs = min(int(args.epochs), 4) if is_smoke else int(args.epochs)

    report = run_all_cpu_controls(
        checkpoint_path=(ckpt_arg or None),
        expected_sha256=(None if ckpt_arg == "__SYNTHETIC_SMOKE__" else str(args.expected_sha256).strip()),
        hidden_size=hidden_size,
        num_train_pairs=num_train_pairs,
        num_eval_pairs=num_eval_pairs,
        num_heldout_pairs=num_heldout_pairs,
        num_stress_pairs=num_stress_pairs,
        epochs=epochs,
        batch_size=int(args.batch_size),
        lr=float(args.lr),
        out_dir=args.out_dir,
        repo_root=args.repo_root,
        skip_learned_pool=bool(args.skip_learned_pool),
        skip_retrained_shallow=bool(args.skip_retrained_shallow),
    )
    print(
        f"[PHASE1-OPT-A-CPU] done wall_time_s={report['wall_time_s']} out_dir={report['out_dir_rel']}",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
