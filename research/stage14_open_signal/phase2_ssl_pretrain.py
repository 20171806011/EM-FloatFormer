"""Phase 2 Self-Supervised Pretraining, U(1)-Consistent EM-MAE, HW/XWin Consistency & 4-Step Screen.

CPU-import-safe (zero modal / transformers / peft / fla / scripts imports).
Fixes the TaskA.md:25 U(1) gauge mismatch by pairing U(1)-invariant summaries ``h``
with strictly U(1)-invariant masked physical targets across all 3 STFT scales (64, 256, 1024):
  - Masked STFT log-power in (8 time x 16 signed freq) bands
  - U(1)-invariant directed time-lag coherence Z_{t+1} conj(Z_t)
  - U(1)-invariant directed freq-lag coherence Z_{f+1} conj(Z_f)
  - Masked patch time-domain log-RMS envelope
Plus:
  - Strict pre-norm parent masking BEFORE any RMS/AGC/peak/STFT/metadata computation
  - Differentiable encoder-level Heisenberg-Weyl (g1 o g2 == g12 via 3-mask intersection
    V(n) and pre-forward common-support crop) + cross-window directed edge coherence
    with explicit incoherent-negative skipping (is_coherent=False)
  - Training-only calibration of loss scales, std(h) collapse monitoring, and
    coordinate-shuffled diagnostics
  - 4-Step incremental SSL screen (65,536 exposures/arm, single AdamW warmup+cosine
    schedule, native BF16 autocast with FP32 numerical islands, TF32=False)
  - Zero task head & stripped-decoder checkpoint export audit (power_only BF16 equal).
"""
from __future__ import annotations

import argparse
import contextlib
import copy
import datetime as dt
import hashlib
import json
import math
import time
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .analytic_sim import generate_c5_phase_collision_pairs
from .colab_utils import repo_rel_posix, sanitize_for_hygiene
from .iq_frontend import (
    AcquisitionMetadata,
    MULTIPAGE_HOP_SAMPLES,
    NUM_META_TOKENS,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    SAMPLES_PER_RAW_TOKEN,
    SPEC_FREQ_BANDS,
    SPEC_TIME_REGIONS,
    STFT_SCALES,
    TOTAL_PAGE_TOKENS,
)
from .phase2_relational_encoder import (
    ComplexRelationalEncoder,
    DEFAULT_D_REL,
    DEFAULT_RHO,
    DEFAULT_R_LOC,
    EncoderMode,
    LaneMode,
    OrthMode,
    Phase2ProtectedRelationalFrontend,
    STAGE14B_FULL_SHA256,
    _global_complex_rms,
    apply_pre_norm_parent_mask,
    compute_directed_complex_edges,
    crop_views_to_common_support,
    heisenberg_weyl_3mask_intersection,
    heisenberg_weyl_apply,
    heisenberg_weyl_compose,
    heisenberg_weyl_consistency_loss,
    shift_bool_mask,
    slice_masked_parent_pages,
)
from .phase2_ssl_data import (
    CleanRealRFTrainMixer,
    HeisenbergWeylTransformTuple,
    PHASE2_SSL_CALIB_SEED_BASE,
    PHASE2_SSL_TRAIN_SEED_BASE,
    generate_phase2_ssl_parent_batch,
    get_clean_phase2_train_real_rf_asset_ids,
    sample_heisenberg_weyl_transform_tuples,
    sample_signal_independent_parent_mask,
)
from .public_datasets import assert_allowlist_clean, default_external_cache_dir

FORBIDDEN_EXPORT_KEY_SEGMENTS: frozenset[str] = frozenset(
    {
        "mae_decoder",
        "decoder",
        "head",
        "task_head",
        "cfo_head",
        "cfo_pred",
        "mod_head",
        "modulation_head",
        "pulse_lag",
        "classifier",
        "regressor",
        "patch_queries",
        "summary_proj",
    }
)


# ---------------------------------------------------------------------------
# Numerical Islands & Hygiene Helpers
# ---------------------------------------------------------------------------


def _configure_bf16_determinism(device: torch.device) -> None:
    if device.type == "cuda":
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False


@contextlib.contextmanager
def bf16_autocast_context(device: torch.device, *, enabled: bool = True):
    """Native BF16 autocast on CUDA; no-op on CPU."""
    if enabled and device.type == "cuda":
        with torch.amp.autocast("cuda", dtype=torch.bfloat16):
            yield
    else:
        yield


@contextlib.contextmanager
def fp32_numerical_island(device: torch.device):
    """Explicit FP32 numerical island for QR, FFT/STFT, RMS/radial gates, softmax, and losses."""
    if device.type == "cuda":
        with torch.amp.autocast("cuda", enabled=False):
            yield
    else:
        yield


def _wrap_method_in_fp32_island(obj: Any, attr_name: str, device: torch.device) -> bool:
    fn = getattr(obj, attr_name, None)
    if fn is None or getattr(fn, "_phase2_fp32_island_wrapped", False):
        return False

    def _wrapped(*args: Any, **kwargs: Any) -> Any:
        with fp32_numerical_island(device):
            return fn(*args, **kwargs)

    setattr(_wrapped, "_phase2_fp32_island_wrapped", True)
    setattr(obj, attr_name, _wrapped)
    return True


def install_phase2_fp32_numerical_islands(
    frontend: Phase2ProtectedRelationalFrontend,
    device: torch.device,
) -> list[str]:
    """Idempotently wrap radial gates, norms/readouts & orthogonal QR modules in FP32 islands.

    Preserves 100% of ``state_dict()`` keys without modifying ``phase2_relational_encoder.py``.
    """
    wrapped: list[str] = []
    rel = frontend.relational_encoder
    targets: list[tuple[str, Any, tuple[str, ...]]] = [
        ("rel.stem_gate", rel.stem_gate, ("forward",)),
        ("rel.read_norm", rel.read_norm, ("forward",)),
        ("rel.read_k", rel.read_k, ("forward",)),
        ("rel.read_v", rel.read_v, ("forward",)),
        ("rel.read_out", rel.read_out, ("forward",)),
        ("rel.region_bias_proj", rel.region_bias_proj, ("forward",)),
        ("orth_proj", frontend.orth_proj, ("forward", "orthogonal_u")),
        ("legacy.raw_proj", frontend.legacy_frontend.raw_proj, ("forward", "orthogonal_weight")),
        ("legacy.spec_proj", frontend.legacy_frontend.spec_proj, ("forward", "orthogonal_weight")),
        ("legacy.meta_proj", frontend.legacy_frontend.meta_proj, ("forward", "orthogonal_weight")),
    ]
    for idx, blk in enumerate(rel.blocks):
        targets.extend(
            [
                (f"rel.blocks.{idx}.c_gate_attn", blk.c_gate_attn, ("forward",)),
                (f"rel.blocks.{idx}.c_gate_ffn1", blk.c_gate_ffn1, ("forward",)),
                (f"rel.blocks.{idx}.c_gate_ffn2", blk.c_gate_ffn2, ("forward",)),
                (f"rel.blocks.{idx}.r_norm1", blk.r_norm1, ("forward",)),
                (f"rel.blocks.{idx}.r_norm2", blk.r_norm2, ("forward",)),
                (f"rel.blocks.{idx}.r_edge_fuse", blk.r_edge_fuse, ("forward",)),
            ]
        )
    for label, mod, methods in targets:
        for m_name in methods:
            if _wrap_method_in_fp32_island(mod, m_name, device):
                wrapped.append(f"{label}.{m_name}")
    return wrapped


def readout_summaries_from_backbone(
    encoder: ComplexRelationalEncoder,
    bb: Mapping[str, torch.Tensor],
) -> torch.Tensor:
    """Compute unit-norm (B, 24 * P, d_rel) summaries from ``encode_backbone`` output.

    Bitwise identical to ``encoder(...)`` while avoiding redundant backbone passes.
    """
    r_inv = bb["r_inv"]
    patch_valid = bb["patch_valid"]
    page_rms = bb["page_rms"]
    local_norm = bb["local_norm"]
    dev = r_inv.device
    with fp32_numerical_island(dev):
        bsz, num_pages = page_rms.shape
        n_pos = num_pages * NUM_RAW_TOKENS

        r_n = encoder.read_norm(r_inv)
        k_r = encoder.read_k(r_n)
        v_r = encoder.read_v(r_n)

        q_all = encoder.q0.expand(bsz, -1, -1)
        q_pages = q_all.unsqueeze(1).expand(bsz, num_pages, NUM_SPEC_TOKENS, encoder.c_real).reshape(
            bsz, num_pages * NUM_SPEC_TOKENS, encoder.c_real
        )

        q_centers = encoder.query_region_centers.view(1, NUM_SPEC_TOKENS).expand(num_pages, NUM_SPEC_TOKENS).reshape(-1)
        q_scales = (
            (encoder.query_scale_idx / float(max(1, len(STFT_SCALES) - 1)))
            .view(1, NUM_SPEC_TOKENS)
            .expand(num_pages, NUM_SPEC_TOKENS)
            .reshape(-1)
        )
        q_page_id = (
            torch.arange(num_pages, device=dev, dtype=torch.float32)
            .unsqueeze(1)
            .expand(num_pages, NUM_SPEC_TOKENS)
            .reshape(-1)
        )
        j_page_id = (
            torch.arange(num_pages, device=dev, dtype=torch.float32)
            .unsqueeze(1)
            .expand(num_pages, NUM_RAW_TOKENS)
            .reshape(-1)
        )

        same_page = (q_page_id.unsqueeze(1) == j_page_id.unsqueeze(0)).float()
        j_local = local_norm.reshape(bsz, n_pos)
        dp_local = q_centers.view(1, -1, 1) - j_local.unsqueeze(1)
        q_sc_b = q_scales.view(1, -1, 1).expand(bsz, num_pages * NUM_SPEC_TOKENS, n_pos)
        sp_b = same_page.unsqueeze(0).expand(bsz, -1, -1)
        bias_feats = torch.stack([dp_local, dp_local.abs(), sp_b, q_sc_b], dim=-1)
        region_bias = encoder.region_bias_proj(bias_feats).squeeze(-1)

        logits = torch.matmul(q_pages, k_r.transpose(-1, -2)) / math.sqrt(float(encoder.c_real)) + region_bias
        k_mask = patch_valid.unsqueeze(1).expand(bsz, num_pages * NUM_SPEC_TOKENS, n_pos)
        has_any_valid = k_mask.any(dim=-1, keepdim=True)
        safe_logits = torch.where(k_mask, logits, torch.full_like(logits, -1e9))
        attn = torch.where(
            has_any_valid,
            torch.softmax(safe_logits, dim=-1),
            torch.zeros_like(safe_logits),
        )
        pooled = torch.matmul(attn, v_r)
        raw_h = encoder.read_out(pooled)

        page_has_valid = patch_valid.reshape(bsz, num_pages, NUM_RAW_TOKENS).any(dim=-1)
        page_active = page_has_valid & (page_rms > 1e-20)
        obs_active = page_active.any(dim=-1, keepdim=True).unsqueeze(-1)

        norms = raw_h.norm(dim=-1, keepdim=True)
        valid_norm = obs_active & (norms > 1e-12)
        safe_norms = norms.clamp(min=1e-12)
        h_unit = raw_h / safe_norms
        sentinel = encoder.unit_sentinel.view(1, 1, encoder.d_rel).expand_as(h_unit)
        return torch.where(valid_norm, h_unit, sentinel)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as rf:
        while True:
            chunk = rf.read(8 * 1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _sanitize_json_tree(obj: Any) -> Any:
    if isinstance(obj, str):
        return sanitize_for_hygiene(obj, preserve_json_escapes=False)
    if isinstance(obj, list):
        return [_sanitize_json_tree(v) for v in obj]
    if isinstance(obj, tuple):
        return [_sanitize_json_tree(v) for v in obj]
    if isinstance(obj, Mapping):
        return {sanitize_for_hygiene(str(k), preserve_json_escapes=False): _sanitize_json_tree(v) for k, v in obj.items()}
    if isinstance(obj, float) and not math.isfinite(obj):
        raise ValueError(f"Non-finite float in JSON: {obj!r}")
    return obj


def write_phase2_sanitized_json(path: Path, payload: Any) -> None:
    p = Path(path)
    p.parent.mkdir(parents=True, exist_ok=True)
    clean = _sanitize_json_tree(payload)
    txt = json.dumps(clean, indent=2, allow_nan=False)
    tmp = p.with_name(f"{p.name}.tmp")
    tmp.write_text(txt + "\n", encoding="utf-8")
    tmp.replace(p)


def load_phase2_ssl_config(config_path: Path | str | None = None) -> dict[str, Any]:
    if config_path is None:
        p = Path(__file__).resolve().parent / "configs" / "phase2_ssl_screen.json"
    else:
        p = Path(config_path)
    return json.loads(p.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# Pre-Norm Parent Masking & Page Slicing (Batched Per-Item Metadata Safe)
# ---------------------------------------------------------------------------


def prepare_masked_parent_batch(
    x_parent: torch.Tensor,
    parent_keep_mask: torch.Tensor,
    *,
    metadata_list: Sequence[AcquisitionMetadata] | None = None,
    valid_samples: torch.Tensor | None = None,
) -> dict[str, Any]:
    """Apply pre-norm parent mask BEFORE any RMS/AGC/STFT/metadata, then slice into pages."""
    if x_parent.ndim != 2:
        raise ValueError(f"Expected 2D x_parent (B, L), got {tuple(x_parent.shape)}")
    bsz, total_len = x_parent.shape
    dev = x_parent.device

    # Step 1: Sanitize hidden samples BEFORE any derived statistic or metadata
    x_vis_parent, keep_parent = apply_pre_norm_parent_mask(x_parent, parent_keep_mask)

    if valid_samples is None:
        if metadata_list is not None:
            vs = torch.tensor([max(0, min(total_len, int(m.valid_samples))) for m in metadata_list], device=dev, dtype=torch.long)
        else:
            vs = torch.full((bsz,), total_len, device=dev, dtype=torch.long)
    else:
        vs = valid_samples.to(device=dev, dtype=torch.long).clamp(0, total_len)

    # Enforce tail zeroing past valid_samples on both visible input and detached target
    s_idx = torch.arange(total_len, device=dev).unsqueeze(0)
    rec_valid = s_idx < vs.unsqueeze(1)
    x_vis_parent = torch.where(rec_valid, x_vis_parent, torch.zeros_like(x_vis_parent)).detach().clone()
    keep_parent = keep_parent & rec_valid

    # Determine page offsets
    starts: list[int] = [0]
    while starts[-1] + PAGE_SAMPLES < total_len:
        nxt = starts[-1] + MULTIPAGE_HOP_SAMPLES
        if nxt >= total_len:
            break
        starts.append(nxt)
    num_pages = len(starts)
    overlap_samples = PAGE_SAMPLES - MULTIPAGE_HOP_SAMPLES

    vis_pages = torch.zeros((bsz, num_pages, PAGE_SAMPLES), dtype=torch.complex64, device=dev)
    keep_pages = torch.zeros((bsz, num_pages, PAGE_SAMPLES), dtype=torch.bool, device=dev)
    target_pages = torch.zeros((bsz, num_pages, PAGE_SAMPLES), dtype=torch.complex64, device=dev)
    target_mask_pages = torch.zeros((bsz, num_pages, PAGE_SAMPLES), dtype=torch.bool, device=dev)
    valid_mask_pages = torch.zeros((bsz, num_pages, PAGE_SAMPLES), dtype=torch.bool, device=dev)
    metadata_pages: list[list[AcquisitionMetadata]] = []

    xp_c = torch.where(rec_valid, x_parent.to(dtype=torch.complex64), torch.zeros_like(x_vis_parent)).detach()
    x_vis_c = x_vis_parent.to(dtype=torch.complex64)

    for b_idx in range(bsz):
        base_meta = metadata_list[b_idx] if metadata_list is not None else AcquisitionMetadata(valid_samples=int(vs[b_idx].item()))
        v_rec = int(vs[b_idx].item())
        row_meta: list[AcquisitionMetadata] = []
        for p_idx, s0 in enumerate(starts):
            s1 = min(total_len, s0 + PAGE_SAMPLES)
            seg_len = s1 - s0
            seg_valid = max(0, min(seg_len, v_rec - s0))

            vis_pages[b_idx, p_idx, :seg_valid] = x_vis_c[b_idx, s0 : s0 + seg_valid]
            keep_pages[b_idx, p_idx, :seg_valid] = keep_parent[b_idx, s0 : s0 + seg_valid]
            target_pages[b_idx, p_idx, :seg_valid] = xp_c[b_idx, s0 : s0 + seg_valid]
            valid_mask_pages[b_idx, p_idx, :seg_valid] = True
            target_mask_pages[b_idx, p_idx, :seg_valid] = ~keep_parent[b_idx, s0 : s0 + seg_valid]

            adc_fs = base_meta.adc_fullscale
            if adc_fs is not None and float(adc_fs) > 0.0 and seg_valid > 0:
                vis_seg = vis_pages[b_idx, p_idx, :seg_valid]
                k_seg = keep_pages[b_idx, p_idx, :seg_valid]
                vis_cnt = max(1, int(k_seg.sum().item()))
                clipped = (
                    (torch.abs(vis_seg.real) >= 0.999 * float(adc_fs))
                    | (torch.abs(vis_seg.imag) >= 0.999 * float(adc_fs))
                ) & k_seg
                clip_frac: float | None = float(clipped.sum().item()) / float(vis_cnt)
            else:
                clip_frac = None

            m_p = AcquisitionMetadata(
                sample_rate_hz=base_meta.sample_rate_hz,
                center_freq_hz=base_meta.center_freq_hz,
                valid_samples=seg_valid,
                page_index=p_idx,
                total_pages=num_pages,
                start_sample_offset=s0,
                overlap_samples=overlap_samples if p_idx > 0 else 0,
                is_calibrated=base_meta.is_calibrated,
                cal_scale_dbm_offset=base_meta.cal_scale_dbm_offset,
                adc_fullscale=base_meta.adc_fullscale,
                iq_convention=base_meta.iq_convention,
                has_gap=False,
                is_last_page=(p_idx == num_pages - 1),
                clip_fraction=clip_frac,
            )
            assert_allowlist_clean(m_p.to_allowlist_dict())
            row_meta.append(m_p)
        metadata_pages.append(row_meta)

    return {
        "x_vis_pages": vis_pages,
        "keep_pages": keep_pages,
        "valid_mask_pages": valid_mask_pages,
        "target_pages": target_pages,
        "target_mask_pages": target_mask_pages,
        "metadata_pages": metadata_pages,
        "starts": starts,
        "num_pages": num_pages,
    }


# ---------------------------------------------------------------------------
# U(1)-Consistent EM-MAE Auxiliary Decoder (All 3 STFT Scales + Envelope)
# ---------------------------------------------------------------------------


def extract_u1_invariant_masked_targets(
    target_pages: torch.Tensor,
    target_mask_pages: torch.Tensor,
    valid_mask_pages: torch.Tensor,
    *,
    stft_scales: Sequence[int] = STFT_SCALES,
) -> dict[str, Any]:
    """Compute U(1)-invariant masked STFT log-power, time/freq lag-coherence & envelope targets.

    Strictly computed inside an FP32 numerical island and strictly weighted by masked regions.
    """
    dev = target_pages.device
    with fp32_numerical_island(dev):
        bsz, num_pages, page_len = target_pages.shape
        n_bp = bsz * num_pages
        targ_flat = target_pages.detach().to(dtype=torch.complex64).reshape(n_bp, page_len)
        tmask_flat = (target_mask_pages & valid_mask_pages).reshape(n_bp, page_len).to(dtype=torch.float32)
        vmask_flat = valid_mask_pages.reshape(n_bp, page_len).to(dtype=torch.float32)

        # 1. Masked patch time-domain log-RMS envelope (64 patches/page)
        p_targ = targ_flat.reshape(n_bp, NUM_RAW_TOKENS, SAMPLES_PER_RAW_TOKEN)
        p_tmask = tmask_flat.reshape(n_bp, NUM_RAW_TOKENS, SAMPLES_PER_RAW_TOKEN)
        p_pow = (p_targ.real.pow(2) + p_targ.imag.pow(2)) * p_tmask
        p_cnt = p_tmask.sum(dim=-1)  # (BP, 64)
        env_patch_mask = p_cnt > 0.0
        env_rms_sq = p_pow.sum(dim=-1) / p_cnt.clamp(min=1.0)
        env_target = (0.5 * torch.log(env_rms_sq.clamp(min=1e-12))).clamp(-14.0, 10.0)  # (BP, 64)

        # 2. Multi-scale STFT U(1)-invariant targets across ALL 3 STFT_SCALES=(64, 256, 1024)
        scale_log_pow_targets: list[torch.Tensor] = []
        scale_tcoh_targets: list[torch.Tensor] = []
        scale_fcoh_targets: list[torch.Tensor] = []
        scale_region_masks: list[torch.Tensor] = []

        for n_fft_raw in stft_scales:
            n_fft = int(n_fft_raw)
            hop = n_fft // 4
            win = torch.hann_window(n_fft, periodic=True, dtype=torch.float32, device=dev)
            z = torch.stft(
                targ_flat,
                n_fft=n_fft,
                hop_length=hop,
                window=win,
                center=False,
                return_complex=True,
                onesided=False,
            )
            z = torch.fft.fftshift(z, dim=1)  # (BP, n_fft, T_f)
            t_frames = int(z.shape[-1])

            # Frame masked & valid fractions
            tmask_frames = tmask_flat.unfold(dimension=-1, size=n_fft, step=hop).mean(dim=-1)  # (BP, T_f)
            vmask_frames = vmask_flat.unfold(dimension=-1, size=n_fft, step=hop).mean(dim=-1)  # (BP, T_f)
            frame_w = ((tmask_frames > 0.0) & (vmask_frames > 0.0)).to(dtype=torch.float32) * tmask_frames  # (BP, T_f)

            # Frame center sample indices mapped to SPEC_TIME_REGIONS = 8 regions
            centers = torch.arange(t_frames, device=dev, dtype=torch.float32) * float(hop) + 0.5 * float(n_fft)
            reg_ids = torch.clamp((centers / (float(page_len) / float(SPEC_TIME_REGIONS))).long(), 0, SPEC_TIME_REGIONS - 1)
            reg_onehot = F.one_hot(reg_ids, num_classes=SPEC_TIME_REGIONS).to(dtype=torch.float32)  # (T_f, 8)

            # Band grouping: n_fft -> 16 signed freq bands
            band_bins = n_fft // SPEC_FREQ_BANDS
            z_bands = z.reshape(n_bp, SPEC_FREQ_BANDS, band_bins, t_frames)
            p_bins = z_bands.real.pow(2) + z_bands.imag.pow(2)  # (BP, 16, band_bins, T_f)
            p_band_frame = p_bins.mean(dim=2)  # (BP, 16, T_f)

            # Weighted average over masked frames in each time region -> (BP, 8, 16)
            w_reg = frame_w.unsqueeze(-1) * reg_onehot.unsqueeze(0)  # (BP, T_f, 8)
            w_reg_sum = w_reg.sum(dim=1)  # (BP, 8)
            reg_valid = w_reg_sum > 1e-8  # (BP, 8)
            p_reg = torch.einsum("bft,btr->brf", p_band_frame, w_reg) / w_reg_sum.clamp(min=1e-8).unsqueeze(-1)
            log_pow_reg = torch.log(p_reg.clamp(min=1e-12)).clamp(-28.0, 20.0)  # (BP, 8, 16)

            # U(1)-invariant normalized time-lag coherence Z_{t+1} conj(Z_t)
            z_t1 = z_bands[..., 1:]
            z_t0 = z_bands[..., :-1]
            ct_num = z_t1 * torch.conj(z_t0)
            ct_den = torch.sqrt((z_t1.real.pow(2) + z_t1.imag.pow(2)) * (z_t0.real.pow(2) + z_t0.imag.pow(2))).clamp(min=1e-12)
            ct_norm = ct_num / ct_den  # (BP, 16, band_bins, T_f - 1)
            ct_re = ct_norm.real.mean(dim=2)  # (BP, 16, T_f - 1)
            ct_im = ct_norm.imag.mean(dim=2)
            wt_pair = torch.minimum(frame_w[:, 1:], frame_w[:, :-1]).unsqueeze(-1) * reg_onehot[1:].unsqueeze(0)  # (BP, T_f-1, 8)
            wt_sum = wt_pair.sum(dim=1).clamp(min=1e-8).unsqueeze(-1)
            tcoh_re = torch.einsum("bft,btr->brf", ct_re, wt_pair) / wt_sum
            tcoh_im = torch.einsum("bft,btr->brf", ct_im, wt_pair) / wt_sum
            tcoh_reg = torch.stack([tcoh_re, tcoh_im], dim=-1)  # (BP, 8, 16, 2)

            # U(1)-invariant normalized freq-lag coherence Z_{f+1} conj(Z_f)
            z_f1 = z[:, 1:, :]
            z_f0 = z[:, :-1, :]
            cf_num = z_f1 * torch.conj(z_f0)
            cf_den = torch.sqrt((z_f1.real.pow(2) + z_f1.imag.pow(2)) * (z_f0.real.pow(2) + z_f0.imag.pow(2))).clamp(min=1e-12)
            cf_norm = cf_num / cf_den  # (BP, n_fft-1, T_f)
            # Pad last freq bin so shape aligns cleanly to (16, band_bins)
            cf_pad = torch.cat([cf_norm, torch.zeros((n_bp, 1, t_frames), dtype=cf_norm.dtype, device=dev)], dim=1)
            cf_bands = cf_pad.reshape(n_bp, SPEC_FREQ_BANDS, band_bins, t_frames)
            cf_re = cf_bands.real.mean(dim=2)  # (BP, 16, T_f)
            cf_im = cf_bands.imag.mean(dim=2)
            fcoh_re = torch.einsum("bft,btr->brf", cf_re, w_reg) / w_reg_sum.clamp(min=1e-8).unsqueeze(-1)
            fcoh_im = torch.einsum("bft,btr->brf", cf_im, w_reg) / w_reg_sum.clamp(min=1e-8).unsqueeze(-1)
            fcoh_reg = torch.stack([fcoh_re, fcoh_im], dim=-1)  # (BP, 8, 16, 2)

            scale_log_pow_targets.append(log_pow_reg)
            scale_tcoh_targets.append(tcoh_reg)
            scale_fcoh_targets.append(fcoh_reg)
            scale_region_masks.append(reg_valid)

        return {
            "log_pow": torch.stack(scale_log_pow_targets, dim=1),      # (BP, 3, 8, 16)
            "tcoh": torch.stack(scale_tcoh_targets, dim=1),            # (BP, 3, 8, 16, 2)
            "fcoh": torch.stack(scale_fcoh_targets, dim=1),            # (BP, 3, 8, 16, 2)
            "region_mask": torch.stack(scale_region_masks, dim=1),     # (BP, 3, 8)
            "env_log_rms": env_target,                                 # (BP, 64)
            "env_mask": env_patch_mask,                                # (BP, 64)
        }


class Phase2U1ConsistentMAEDecoder(nn.Module):
    """Training-only auxiliary EM-MAE decoder reading ONLY ``h`` (discarded before checkpoint export).

    Predicts strictly U(1)-invariant masked physical targets across all 3 STFT scales (64, 256, 1024)
    plus masked time-domain patch log-RMS envelope, avoiding TaskA.md:25 Cartesian phase collapse.
    """

    def __init__(self, d_rel: int = DEFAULT_D_REL, *, decoder_hidden: int = 256) -> None:
        super().__init__()
        self.d_rel = int(d_rel)
        self.decoder_hidden = int(decoder_hidden)

        self.summary_proj = nn.Linear(self.d_rel, self.decoder_hidden)
        self.spec_queries = nn.Parameter(torch.randn(1, NUM_SPEC_TOKENS, self.decoder_hidden) * 0.02)
        self.env_queries = nn.Parameter(torch.randn(1, NUM_RAW_TOKENS, self.decoder_hidden) * 0.02)
        self.cross_attn = nn.MultiheadAttention(self.decoder_hidden, num_heads=4, batch_first=True)
        self.dec_norm = nn.LayerNorm(self.decoder_hidden)

        # Each of the 24 scale-time slots predicts:
        # 16 band log-power + 16*2 time-lag coherence + 16*2 freq-lag coherence = 80 dims
        self.spec_out_dim = SPEC_FREQ_BANDS * 5
        self.spec_head = nn.Sequential(
            nn.Linear(self.decoder_hidden, self.decoder_hidden),
            nn.GELU(),
            nn.Linear(self.decoder_hidden, self.spec_out_dim),
        )
        self.env_head = nn.Sequential(
            nn.Linear(self.decoder_hidden, self.decoder_hidden // 2),
            nn.GELU(),
            nn.Linear(self.decoder_hidden // 2, 1),
        )

    def forward_predictions(self, h: torch.Tensor, *, num_pages: int) -> dict[str, torch.Tensor]:
        """Decode U(1)-invariant physical predictions strictly from (B, 24*P, d_rel) summaries."""
        bsz = int(h.shape[0])
        h_pages = h.reshape(bsz * num_pages, NUM_SPEC_TOKENS, self.d_rel).to(dtype=torch.float32)
        kv = self.summary_proj(h_pages)

        q_spec = self.spec_queries.expand(bsz * num_pages, -1, -1)
        q_env = self.env_queries.expand(bsz * num_pages, -1, -1)
        q_all = torch.cat([q_spec, q_env], dim=1)  # (BP, 88, H)
        attn_out, _ = self.cross_attn(q_all, kv, kv, need_weights=False)
        dec = self.dec_norm(q_all + attn_out)

        dec_spec = dec[:, :NUM_SPEC_TOKENS, :]
        dec_env = dec[:, NUM_SPEC_TOKENS:, :]

        spec_pred = self.spec_head(dec_spec).reshape(bsz * num_pages, len(STFT_SCALES), SPEC_TIME_REGIONS, SPEC_FREQ_BANDS, 5)
        log_pow_pred = spec_pred[..., 0]  # (BP, 3, 8, 16)
        tcoh_pred = torch.tanh(spec_pred[..., 1:3])  # bounded in (-1, 1)
        fcoh_pred = torch.tanh(spec_pred[..., 3:5])  # bounded in (-1, 1)
        env_pred = self.env_head(dec_env).squeeze(-1)  # (BP, 64)
        return {
            "log_pow_pred": log_pow_pred,
            "tcoh_pred": tcoh_pred,
            "fcoh_pred": fcoh_pred,
            "env_pred": env_pred,
        }

    def compute_masked_loss(
        self,
        h: torch.Tensor,
        target_pages: torch.Tensor,
        target_mask_pages: torch.Tensor,
        valid_mask_pages: torch.Tensor,
        *,
        is_noise_only: torch.Tensor | None = None,
    ) -> dict[str, Any]:
        """Compute U(1)-invariant masked MAE loss across all 3 STFT scales + noise-floor telemetry."""
        bsz, num_pages, _ = target_pages.shape
        dev = h.device

        with fp32_numerical_island(dev):
            preds = self.forward_predictions(h, num_pages=num_pages)
            targets = extract_u1_invariant_masked_targets(
                target_pages,
                target_mask_pages,
                valid_mask_pages,
                stft_scales=STFT_SCALES,
            )
            reg_mask = targets["region_mask"].to(dtype=torch.float32)  # (BP, 3, 8)
            env_mask = targets["env_mask"].to(dtype=torch.float32)     # (BP, 64)

            pow_err = F.smooth_l1_loss(preds["log_pow_pred"], targets["log_pow"], reduction="none", beta=1.0).mean(dim=-1)
            tcoh_err = F.mse_loss(preds["tcoh_pred"], targets["tcoh"], reduction="none").mean(dim=(-1, -2))
            fcoh_err = F.mse_loss(preds["fcoh_pred"], targets["fcoh"], reduction="none").mean(dim=(-1, -2))
            env_err = F.smooth_l1_loss(preds["env_pred"], targets["env_log_rms"], reduction="none", beta=1.0)

            reg_denom = reg_mask.sum().clamp(min=1.0)
            has_reg = bool((reg_mask.sum() > 0.0).item())
            env_denom = env_mask.sum().clamp(min=1.0)
            has_env = bool((env_mask.sum() > 0.0).item())

            loss_pow = (pow_err * reg_mask).sum() / reg_denom if has_reg else torch.zeros((), dtype=torch.float32, device=dev)
            loss_tcoh = (tcoh_err * reg_mask).sum() / reg_denom if has_reg else torch.zeros((), dtype=torch.float32, device=dev)
            loss_fcoh = (fcoh_err * reg_mask).sum() / reg_denom if has_reg else torch.zeros((), dtype=torch.float32, device=dev)
            loss_env = (env_err * env_mask).sum() / env_denom if has_env else torch.zeros((), dtype=torch.float32, device=dev)

            total_loss = 0.25 * loss_pow + 1.0 * loss_tcoh + 1.0 * loss_fcoh + 0.5 * loss_env

            # Per-example loss for thermal-noise conditional error floor logging
            per_bp_spec = (0.25 * pow_err + tcoh_err + fcoh_err) * reg_mask
            per_bp_spec_avg = per_bp_spec.sum(dim=(1, 2)) / reg_mask.sum(dim=(1, 2)).clamp(min=1.0)
            per_bp_env_avg = (0.5 * env_err * env_mask).sum(dim=1) / env_mask.sum(dim=1).clamp(min=1.0)
            per_ex_loss = (per_bp_spec_avg + per_bp_env_avg).reshape(bsz, num_pages).mean(dim=1)

            noise_floor_loss = 0.0
            signal_loss = float(total_loss.detach().item())
            n_noise_items = 0
            if is_noise_only is not None:
                nm = is_noise_only.to(device=dev, dtype=torch.bool)
                n_noise_items = int(nm.sum().item())
                if n_noise_items > 0:
                    noise_floor_loss = float(per_ex_loss[nm].mean().detach().item())
                if int((~nm).sum().item()) > 0:
                    signal_loss = float(per_ex_loss[~nm].mean().detach().item())

            # Per-scale breakdown across (64, 256, 1024)
            per_scale_pow: dict[str, float] = {}
            for s_idx, n_fft in enumerate(STFT_SCALES):
                sm = reg_mask[:, s_idx, :]
                sd = sm.sum().clamp(min=1.0)
                per_scale_pow[str(n_fft)] = float(((pow_err[:, s_idx, :] * sm).sum() / sd).detach().item())

            return {
                "loss": total_loss,
                "loss_log_pow": loss_pow,
                "loss_tcoh": loss_tcoh,
                "loss_fcoh": loss_fcoh,
                "loss_env": loss_env,
                "noise_floor_mae_loss": noise_floor_loss,
                "signal_mae_loss": signal_loss,
                "n_noise_items": n_noise_items,
                "per_scale_pow_loss": per_scale_pow,
                "pred_std": float(preds["log_pow_pred"].detach().std().item()),
                "masked_region_count": int((reg_mask > 0).sum().item()),
            }


# ---------------------------------------------------------------------------
# Heisenberg-Weyl Operator & Cross-Window Coherence Consistency Losses
# ---------------------------------------------------------------------------


def _pack_1d_to_pages(
    x_1d: torch.Tensor,
    mask_1d: torch.Tensor,
    *,
    start_offset: int = 0,
    metadata_base: Sequence[AcquisitionMetadata] | None = None,
) -> tuple[torch.Tensor, torch.Tensor, list[list[AcquisitionMetadata]]]:
    """Pack 1D (B, L) signals & masks into overlapping (B, P, 8192) pages with aligned offsets."""
    bsz, total_len = x_1d.shape
    dev = x_1d.device
    starts: list[int] = [0]
    while starts[-1] + PAGE_SAMPLES < total_len:
        nxt = starts[-1] + MULTIPAGE_HOP_SAMPLES
        if nxt >= total_len:
            break
        starts.append(nxt)
    num_pages = len(starts)
    overlap = PAGE_SAMPLES - MULTIPAGE_HOP_SAMPLES

    x_pages = torch.zeros((bsz, num_pages, PAGE_SAMPLES), dtype=torch.complex64, device=dev)
    m_pages = torch.zeros((bsz, num_pages, PAGE_SAMPLES), dtype=torch.bool, device=dev)
    metas: list[list[AcquisitionMetadata]] = []
    for b_idx in range(bsz):
        bm = metadata_base[b_idx] if metadata_base is not None else AcquisitionMetadata()
        row: list[AcquisitionMetadata] = []
        for p_idx, s0 in enumerate(starts):
            s1 = min(total_len, s0 + PAGE_SAMPLES)
            seg_len = s1 - s0
            x_pages[b_idx, p_idx, :seg_len] = x_1d[b_idx, s0:s1]
            m_pages[b_idx, p_idx, :seg_len] = mask_1d[b_idx, s0:s1]
            row.append(
                AcquisitionMetadata(
                    sample_rate_hz=bm.sample_rate_hz,
                    center_freq_hz=bm.center_freq_hz,
                    valid_samples=seg_len,
                    page_index=p_idx,
                    total_pages=num_pages,
                    start_sample_offset=int(start_offset) + s0,
                    overlap_samples=overlap if p_idx > 0 else 0,
                    is_calibrated=bm.is_calibrated,
                    cal_scale_dbm_offset=bm.cal_scale_dbm_offset,
                    adc_fullscale=bm.adc_fullscale,
                    iq_convention=bm.iq_convention,
                    has_gap=False,
                    is_last_page=(p_idx == num_pages - 1),
                )
            )
        metas.append(row)
    return x_pages, m_pages, metas


def compute_pair_hw_encoder_consistency(
    encoder: ComplexRelationalEncoder,
    x_a: torch.Tensor,
    mask_a: torch.Tensor,
    x_b: torch.Tensor,
    mask_b: torch.Tensor,
    *,
    metadata_list: Sequence[AcquisitionMetadata] | None = None,
) -> dict[str, Any]:
    """Compute differentiable (Z, R, h) consistency between two pre-forward cropped HW views."""
    dev = x_a.device
    with fp32_numerical_island(dev):
        va, vb, common, empty = crop_views_to_common_support(x_a, mask_a, x_b, mask_b)
        if empty:
            z0 = torch.zeros((), dtype=torch.float32, device=dev)
            return {
                "loss": z0,
                "loss_z": z0,
                "loss_r": z0,
                "loss_h": z0,
                "empty_support": True,
                "valid_samples_count": 0,
            }

        va_p, ma_p, metas_a = _pack_1d_to_pages(va, common, metadata_base=metadata_list)
        vb_p, mb_p, metas_b = _pack_1d_to_pages(vb, common, metadata_base=metadata_list)

        bb_a = encoder.encode_backbone(va_p, metadata_pages=metas_a, sample_valid_mask=ma_p)
        bb_b = encoder.encode_backbone(vb_p, metadata_pages=metas_b, sample_valid_mask=mb_p)

        h_a = readout_summaries_from_backbone(encoder, bb_a)
        h_b = readout_summaries_from_backbone(encoder, bb_b)

        pvalid = bb_a["patch_valid"] & bb_b["patch_valid"]
        pv_f = pvalid.to(dtype=torch.float32)
        pv_den = pv_f.sum().clamp(min=1.0)

        # Normalize charged Z by global complex RMS so wide-dynamic scale doesn't distort MSE
        rms_a = _global_complex_rms(bb_a["z_re"], bb_a["z_im"], pvalid).detach().clamp(min=1e-6)
        rms_b = _global_complex_rms(bb_b["z_re"], bb_b["z_im"], pvalid).detach().clamp(min=1e-6)
        za_re_n = bb_a["z_re"] / rms_a
        za_im_n = bb_a["z_im"] / rms_a
        zb_re_n = bb_b["z_re"] / rms_b
        zb_im_n = bb_b["z_im"] / rms_b

        z_sq = ((za_re_n - zb_re_n).pow(2) + (za_im_n - zb_im_n).pow(2)).mean(dim=-1)
        loss_z = (z_sq * pv_f).sum() / pv_den

        r_sq = (bb_a["r_inv"] - bb_b["r_inv"]).pow(2).mean(dim=-1)
        loss_r = (r_sq * pv_f).sum() / pv_den

        # Active pages only for h consistency
        page_has_valid = pvalid.reshape(pvalid.shape[0], -1, NUM_RAW_TOKENS).any(dim=-1)  # (B, P)
        h_valid = page_has_valid.unsqueeze(-1).expand(-1, -1, NUM_SPEC_TOKENS).reshape(pvalid.shape[0], -1).to(dtype=torch.float32)
        h_den = h_valid.sum().clamp(min=1.0)
        h_sq = (h_a - h_b).pow(2).sum(dim=-1)
        loss_h = (h_sq * h_valid).sum() / h_den

        total = loss_z + loss_r + loss_h
        return {
            "loss": total,
            "loss_z": loss_z,
            "loss_r": loss_r,
            "loss_h": loss_h,
            "empty_support": False,
            "valid_samples_count": int(common.sum().item()),
        }


def compute_encoder_hw_and_xwin_losses(
    encoder: ComplexRelationalEncoder,
    x_parent: torch.Tensor,
    valid_samples: torch.Tensor,
    hw_tuples: Sequence[HeisenbergWeylTransformTuple],
    *,
    metadata_list: Sequence[AcquisitionMetadata] | None = None,
    win_shift: int | None = None,
) -> dict[str, Any]:
    """Differentiable Heisenberg-Weyl operator-law + Cross-Window Coherence consistency losses.

    - Retains exact ``g1 o g2 == g12`` waveform identity telemetry via ``heisenberg_weyl_consistency_loss``
      on 3-mask intersection ``V(n) = M_out(n) & M_mid(n - d1) & M_src(n - d1 - d2)``.
    - Enforces genuine encoder operator law ``E(G(phi1, 0, d_op, 1) x)`` vs ``T_G(E(x))`` over
      matched physical patches ``(p, p + k_d)`` with U(1) covariance on ``Z`` and shift-equivariant
      invariance on ``R`` (never blanket ``nu``-invariance).
    - Enforces RMS-normalized ``gain_scales`` separation margin ``ReLU(0.25 - d_{R,gain})^2`` when
      ``|log10(gain_scale)| > 0.2``, and chiral ``±nu`` CFO anti-collapse margin ``ReLU(0.25 - d_{R,cfo})^2``
      when ``|nu1| > 1/64``.
    - Cross-window loss compares genuinely shifted overlapping windows ``v1=[0, 8192)``
      (``start_sample_offset=0``) vs ``v2=[shift, min(L, shift + 8192))`` (``shift in {1024, 2048}``,
      ``start_sample_offset=shift``) over directed imaginary edges ``Im(z_i conj(z_j))``, cosine
      distance on ``R``, and time-region-aligned ``h``, skipping ``is_coherent=False`` negatives.
    """
    dev = x_parent.device
    bsz, total_len = x_parent.shape
    if len(hw_tuples) != bsz:
        raise ValueError(f"Expected {bsz} hw_tuples, got {len(hw_tuples)}")

    with fp32_numerical_island(dev):
        s_idx = torch.arange(total_len, device=dev).unsqueeze(0)
        rec_valid = s_idx < valid_samples.to(device=dev, dtype=torch.long).unsqueeze(1)
        xp_c = torch.where(rec_valid, x_parent.to(dtype=torch.complex64), torch.zeros_like(x_parent, dtype=torch.complex64))

        # 1. Exact HW waveform composition telemetry + genuine E(G x) vs T_G(E(x)) operator laws
        hw_wf_comp_max_err = 0.0
        x_src_list: list[torch.Tensor] = []
        y_op_list: list[torch.Tensor] = []
        v_src_list: list[torch.Tensor] = []
        v_out_list: list[torch.Tensor] = []
        act_metas: list[AcquisitionMetadata] = []
        act_phis: list[float] = []
        act_kds: list[int] = []

        x_gain_list: list[torch.Tensor] = []
        v_gain_list: list[torch.Tensor] = []
        gain_metas: list[AcquisitionMetadata] = []
        gain_act_indices: list[int] = []

        y_cpos_list: list[torch.Tensor] = []
        y_cneg_list: list[torch.Tensor] = []
        v_cfo_list: list[torch.Tensor] = []
        cfo_metas: list[AcquisitionMetadata] = []

        for b in range(bsz):
            tup = hw_tuples[b]
            m_src = tup.m_src.to(device=dev, dtype=torch.bool)[:total_len]
            m_mid = tup.m_mid.to(device=dev, dtype=torch.bool)[:total_len]
            m_out = tup.m_out.to(device=dev, dtype=torch.bool)[:total_len]
            if m_src.shape[0] < total_len:
                pad_n = total_len - m_src.shape[0]
                m_src = F.pad(m_src, (0, pad_n), value=True)
                m_mid = F.pad(m_mid, (0, pad_n), value=True)
                m_out = F.pad(m_out, (0, pad_n), value=True)

            # Detached waveform composition identity telemetry
            with torch.no_grad():
                src_full = rec_valid[b] & m_src
                x_mid = heisenberg_weyl_apply(xp_c[b], tup.phi2, tup.nu2, tup.d2, src_mask=src_full, out_mask=m_mid)
                x_comp = heisenberg_weyl_apply(x_mid, tup.phi1, tup.nu1, tup.d1, src_mask=m_mid, out_mask=m_out)
                phi12, nu12, d12 = heisenberg_weyl_compose(tup.phi1, tup.nu1, tup.d1, tup.phi2, tup.nu2, tup.d2)
                x_dir = heisenberg_weyl_apply(xp_c[b], phi12, nu12, d12, src_mask=src_full, out_mask=m_out)
                v_comp = heisenberg_weyl_3mask_intersection(src_full, m_mid, m_out, tup.d1, tup.d2)
                wf_res = heisenberg_weyl_consistency_loss(x_comp, x_dir, v_comp)
                if not wf_res["empty_support"]:
                    hw_wf_comp_max_err = max(hw_wf_comp_max_err, float(wf_res["max_abs_err"]))

            # Single-page window selection (alternating 0 / MULTIPAGE_HOP_SAMPLES for L=15360)
            p_off = 0 if (total_len <= PAGE_SAMPLES or (b % 2 == 0)) else min(MULTIPAGE_HOP_SAMPLES, total_len - PAGE_SAMPLES)
            x_win = xp_c[b, p_off : p_off + PAGE_SAMPLES]
            rv_win = rec_valid[b, p_off : p_off + PAGE_SAMPLES]
            m_src_w = m_src[p_off : p_off + PAGE_SAMPLES]
            m_mid_w = m_mid[p_off : p_off + PAGE_SAMPLES]
            m_out_w = m_out[p_off : p_off + PAGE_SAMPLES]
            src_valid_w = rv_win & m_src_w

            raw_k = max(-4, min(4, int(round(float(tup.d1) / float(SAMPLES_PER_RAW_TOKEN)))))
            if raw_k == 0:
                raw_k = 1 if (b % 2 == 0) else -1
            d_op = raw_k * SAMPLES_PER_RAW_TOKEN

            v_out = heisenberg_weyl_3mask_intersection(src_valid_w, m_mid_w, m_out_w, d_op, tup.d2) & shift_bool_mask(src_valid_w, d_op)
            v_src = shift_bool_mask(v_out, -d_op)
            if not bool(v_out.any().item()) and bool(rv_win.any().item()):
                v_out = rv_win & shift_bool_mask(rv_win, d_op)
                v_src = shift_bool_mask(v_out, -d_op)
            if not bool(v_out.any().item()):
                continue

            x_src_b = torch.where(v_src, x_win, torch.zeros_like(x_win))
            y_op_b = heisenberg_weyl_apply(x_src_b, tup.phi1, 0.0, d_op, src_mask=v_src, out_mask=v_out)

            bm = metadata_list[b] if metadata_list is not None else AcquisitionMetadata(valid_samples=PAGE_SAMPLES)
            m_single = AcquisitionMetadata(
                sample_rate_hz=bm.sample_rate_hz,
                center_freq_hz=bm.center_freq_hz,
                valid_samples=PAGE_SAMPLES,
                page_index=0,
                total_pages=1,
                start_sample_offset=0,
                overlap_samples=0,
                is_calibrated=bm.is_calibrated,
                cal_scale_dbm_offset=bm.cal_scale_dbm_offset,
                adc_fullscale=bm.adc_fullscale,
                iq_convention=bm.iq_convention,
                has_gap=False,
                is_last_page=True,
            )

            act_i = len(x_src_list)
            x_src_list.append(x_src_b)
            y_op_list.append(y_op_b)
            v_src_list.append(v_src)
            v_out_list.append(v_out)
            act_metas.append(m_single)
            act_phis.append(float(tup.phi1))
            act_kds.append(int(raw_k))

            gain_val = float(tup.gain_scale)
            if abs(math.log10(max(gain_val, 1e-8))) > 0.2:
                x_gain_list.append(x_src_b * gain_val)
                v_gain_list.append(v_src)
                gain_metas.append(m_single)
                gain_act_indices.append(act_i)

            nu_abs = abs(float(tup.nu1))
            if nu_abs > (1.0 / 64.0):
                y_cpos_b = heisenberg_weyl_apply(x_src_b, tup.phi1, nu_abs, 0, src_mask=v_src, out_mask=v_src)
                y_cneg_b = heisenberg_weyl_apply(x_src_b, tup.phi1, -nu_abs, 0, src_mask=v_src, out_mask=v_src)
                y_cpos_list.append(y_cpos_b)
                y_cneg_list.append(y_cneg_b)
                v_cfo_list.append(v_src)
                cfo_metas.append(m_single)

        z0 = torch.zeros((), dtype=torch.float32, device=dev)
        n_act = len(x_src_list)
        n_gain = len(x_gain_list)
        n_cfo = len(y_cpos_list)

        if n_act > 0:
            all_x = x_src_list + y_op_list + x_gain_list + y_cpos_list + y_cneg_list
            all_m = v_src_list + v_out_list + v_gain_list + v_cfo_list + v_cfo_list
            all_metas = [[m] for m in (act_metas + act_metas + gain_metas + cfo_metas + cfo_metas)]
            bb_all = encoder.encode_backbone(
                torch.stack(all_x, dim=0).unsqueeze(1),
                metadata_pages=all_metas,
                sample_valid_mask=torch.stack(all_m, dim=0).unsqueeze(1),
            )

            s0 = 0
            s1 = n_act
            s2 = 2 * n_act
            s3 = s2 + n_gain
            s4 = s3 + n_cfo

            z_re_src, z_im_src, r_src, pv_src = bb_all["z_re"][s0:s1], bb_all["z_im"][s0:s1], bb_all["r_inv"][s0:s1], bb_all["patch_valid"][s0:s1]
            z_re_op, z_im_op, r_op, pv_op = bb_all["z_re"][s1:s2], bb_all["z_im"][s1:s2], bb_all["r_inv"][s1:s2], bb_all["patch_valid"][s1:s2]

            loss_z_items: list[torch.Tensor] = []
            loss_r_items: list[torch.Tensor] = []
            for i in range(n_act):
                k_d = act_kds[i]
                n_p = NUM_RAW_TOKENS - abs(k_d)
                if k_d >= 0:
                    src_sl = slice(0, n_p)
                    out_sl = slice(k_d, NUM_RAW_TOKENS)
                else:
                    ak = -k_d
                    src_sl = slice(ak, NUM_RAW_TOKENS)
                    out_sl = slice(0, n_p)

                pv_al = (pv_src[i, src_sl] & pv_op[i, out_sl]).unsqueeze(0)  # (1, n_p)
                if not bool(pv_al.any().item()):
                    continue
                pv_al_f = pv_al.squeeze(0).to(dtype=torch.float32)
                pv_den = pv_al_f.sum().clamp(min=1.0)

                zr_s = z_re_src[i : i + 1, src_sl]
                zi_s = z_im_src[i : i + 1, src_sl]
                zr_o = z_re_op[i : i + 1, out_sl]
                zi_o = z_im_op[i : i + 1, out_sl]

                rms_s = _global_complex_rms(zr_s, zi_s, pv_al).detach().clamp(min=1e-6)
                rms_o = _global_complex_rms(zr_o, zi_o, pv_al).detach().clamp(min=1e-6)
                zr_sn = zr_s / rms_s
                zi_sn = zi_s / rms_s
                zr_on = zr_o / rms_o
                zi_on = zi_o / rms_o

                c_phi = math.cos(act_phis[i])
                s_phi = math.sin(act_phis[i])
                zr_tgt = c_phi * zr_sn - s_phi * zi_sn
                zi_tgt = s_phi * zr_sn + c_phi * zi_sn

                z_sq_i = ((zr_on - zr_tgt).pow(2) + (zi_on - zi_tgt).pow(2)).mean(dim=-1).squeeze(0)
                loss_z_items.append((z_sq_i * pv_al_f).sum() / pv_den)

                r_sq_i = (r_op[i, out_sl] - r_src[i, src_sl]).pow(2).mean(dim=-1)
                loss_r_items.append((r_sq_i * pv_al_f).sum() / pv_den)

            hw_loss_z = torch.stack(loss_z_items).mean() if loss_z_items else z0
            hw_loss_r = torch.stack(loss_r_items).mean() if loss_r_items else z0

            if n_gain > 0:
                r_gain = bb_all["r_inv"][s2:s3]
                pv_gain = bb_all["patch_valid"][s2:s3]
                gain_losses: list[torch.Tensor] = []
                for g_i, act_i in enumerate(gain_act_indices):
                    pv_g = (pv_src[act_i] & pv_gain[g_i]).to(dtype=torch.float32)
                    pv_g_den = pv_g.sum().clamp(min=1.0)
                    diff_sq = (r_gain[g_i] - r_src[act_i]).pow(2).mean(dim=-1)
                    sc_sq = 0.5 * (r_src[act_i].pow(2).mean(dim=-1) + r_gain[g_i].pow(2).mean(dim=-1))
                    d_rg = torch.sqrt((diff_sq * pv_g).sum() / pv_g_den + 1e-8) / torch.sqrt((sc_sq * pv_g).sum() / pv_g_den + 1e-6)
                    gain_losses.append(F.relu(0.25 - d_rg).pow(2))
                hw_loss_gain = torch.stack(gain_losses).mean()
            else:
                hw_loss_gain = z0

            if n_cfo > 0:
                r_cpos, pv_cpos = bb_all["r_inv"][s3:s4], bb_all["patch_valid"][s3:s4]
                r_cneg, pv_cneg = bb_all["r_inv"][s4 : s4 + n_cfo], bb_all["patch_valid"][s4 : s4 + n_cfo]
                cfo_losses: list[torch.Tensor] = []
                for c_i in range(n_cfo):
                    pv_c = (pv_cpos[c_i] & pv_cneg[c_i]).to(dtype=torch.float32)
                    pv_c_den = pv_c.sum().clamp(min=1.0)
                    diff_sq = (r_cpos[c_i] - r_cneg[c_i]).pow(2).mean(dim=-1)
                    sc_sq = 0.5 * (r_cpos[c_i].pow(2).mean(dim=-1) + r_cneg[c_i].pow(2).mean(dim=-1))
                    d_rc = torch.sqrt((diff_sq * pv_c).sum() / pv_c_den + 1e-8) / torch.sqrt((sc_sq * pv_c).sum() / pv_c_den + 1e-6)
                    cfo_losses.append(F.relu(0.25 - d_rc).pow(2))
                hw_loss_cfo = torch.stack(cfo_losses).mean()
            else:
                hw_loss_cfo = z0

            hw_loss_h = z0
            hw_loss = hw_loss_z + hw_loss_r + hw_loss_gain + hw_loss_cfo
            hw_empty_support = False
        else:
            hw_loss_z = z0
            hw_loss_r = z0
            hw_loss_h = z0
            hw_loss_gain = z0
            hw_loss_cfo = z0
            hw_loss = z0
            hw_empty_support = True

        # 2. Cross-window consistency across genuinely shifted overlapping windows v1=[0, 8192) vs v2=[shift, shift+8192)
        if win_shift is not None:
            shift = int(win_shift)
            if shift < 512 or shift > 2048 or (shift % SAMPLES_PER_RAW_TOKEN) != 0:
                raise ValueError(f"win_shift must be a multiple of {SAMPLES_PER_RAW_TOKEN} in [512, 2048], got {win_shift}")
        else:
            shift = 1024 if total_len < PAGE_SAMPLES + 2048 else (2048 if (int(hw_tuples[0].d1) % 2 == 0) else 1024)

        k_sh = shift // SAMPLES_PER_RAW_TOKEN
        n_ov = NUM_RAW_TOKENS - k_sh
        ov_len_v2 = min(PAGE_SAMPLES, max(0, total_len - shift))
        ov_common = max(0, PAGE_SAMPLES - shift)

        v1_x = torch.zeros((bsz, PAGE_SAMPLES), dtype=torch.complex64, device=dev)
        v2_x = torch.zeros((bsz, PAGE_SAMPLES), dtype=torch.complex64, device=dev)
        v1_m = torch.zeros((bsz, PAGE_SAMPLES), dtype=torch.bool, device=dev)
        v2_m = torch.zeros((bsz, PAGE_SAMPLES), dtype=torch.bool, device=dev)
        coh_flags = torch.tensor([bool(tup.is_coherent) for tup in hw_tuples], dtype=torch.bool, device=dev)

        metas_v1: list[list[AcquisitionMetadata]] = []
        metas_v2: list[list[AcquisitionMetadata]] = []

        for b in range(bsz):
            tup = hw_tuples[b]
            v1_seg = xp_c[b, :PAGE_SAMPLES]
            v1_mask = rec_valid[b, :PAGE_SAMPLES]
            rot1 = complex(math.cos(tup.phi1), math.sin(tup.phi1))
            v1_x[b] = v1_seg * rot1
            v1_m[b] = v1_mask

            v2_seg = xp_c[b, shift : shift + ov_len_v2]
            v2_mask = rec_valid[b, shift : shift + ov_len_v2]
            if tup.is_coherent:
                rot2 = complex(math.cos(tup.phi2), math.sin(tup.phi2))
                v2_x[b, :ov_len_v2] = v2_seg * rot2
            else:
                jump_pt = min(ov_len_v2, max(1, ov_common // 2))
                rot2a = complex(math.cos(tup.phi2), math.sin(tup.phi2))
                rot2b = complex(math.cos(tup.phi2 + 1.7), math.sin(tup.phi2 + 1.7))
                v2_x[b, :jump_pt] = v2_seg[:jump_pt] * rot2a
                v2_x[b, jump_pt:ov_len_v2] = v2_seg[jump_pt:] * rot2b
            v2_m[b, :ov_len_v2] = v2_mask

            bm = metadata_list[b] if metadata_list is not None else AcquisitionMetadata(valid_samples=total_len)
            v_b = int(valid_samples[b].item())
            m1 = AcquisitionMetadata(
                sample_rate_hz=bm.sample_rate_hz,
                center_freq_hz=bm.center_freq_hz,
                valid_samples=min(PAGE_SAMPLES, v_b),
                page_index=0,
                total_pages=1,
                start_sample_offset=0,
                overlap_samples=0,
                is_calibrated=bm.is_calibrated,
                cal_scale_dbm_offset=bm.cal_scale_dbm_offset,
                adc_fullscale=bm.adc_fullscale,
                iq_convention=bm.iq_convention,
                has_gap=False,
                is_last_page=True,
            )
            m2 = AcquisitionMetadata(
                sample_rate_hz=bm.sample_rate_hz,
                center_freq_hz=bm.center_freq_hz,
                valid_samples=max(0, min(total_len, v_b) - shift),
                page_index=0,
                total_pages=1,
                start_sample_offset=shift,
                overlap_samples=0,
                is_calibrated=bm.is_calibrated,
                cal_scale_dbm_offset=bm.cal_scale_dbm_offset,
                adc_fullscale=bm.adc_fullscale,
                iq_convention=bm.iq_convention,
                has_gap=False,
                is_last_page=True,
            )
            metas_v1.append([m1])
            metas_v2.append([m2])

        bb_xwin = encoder.encode_backbone(
            torch.cat([v1_x, v2_x], dim=0).unsqueeze(1),
            metadata_pages=metas_v1 + metas_v2,
            sample_valid_mask=torch.cat([v1_m, v2_m], dim=0).unsqueeze(1),
        )
        bb1 = {
            "z_re": bb_xwin["z_re"][:bsz],
            "z_im": bb_xwin["z_im"][:bsz],
            "r_inv": bb_xwin["r_inv"][:bsz],
            "patch_valid": bb_xwin["patch_valid"][:bsz],
            "page_rms": bb_xwin["page_rms"][:bsz],
            "local_norm": bb_xwin["local_norm"][:bsz],
        }
        bb2 = {
            "z_re": bb_xwin["z_re"][bsz:],
            "z_im": bb_xwin["z_im"][bsz:],
            "r_inv": bb_xwin["r_inv"][bsz:],
            "patch_valid": bb_xwin["patch_valid"][bsz:],
            "page_rms": bb_xwin["page_rms"][bsz:],
            "local_norm": bb_xwin["local_norm"][bsz:],
        }
        h1 = readout_summaries_from_backbone(encoder, bb1)
        h2 = readout_summaries_from_backbone(encoder, bb2)

        pv_ov = bb1["patch_valid"][:, k_sh:] & bb2["patch_valid"][:, :n_ov]
        z1_re_ov, z1_im_ov = bb1["z_re"][:, k_sh:], bb1["z_im"][:, k_sh:]
        z2_re_ov, z2_im_ov = bb2["z_re"][:, :n_ov], bb2["z_im"][:, :n_ov]
        rms1 = _global_complex_rms(z1_re_ov, z1_im_ov, pv_ov).clamp(min=1e-6)
        rms2 = _global_complex_rms(z2_re_ov, z2_im_ov, pv_ov).clamp(min=1e-6)

        e1_im = compute_directed_complex_edges(
            (z1_re_ov / rms1, z1_im_ov / rms1),
            pv_ov,
            num_heads=encoder.num_heads,
            return_real_and_imag=False,
        )
        e2_im = compute_directed_complex_edges(
            (z2_re_ov / rms2, z2_im_ov / rms2),
            pv_ov,
            num_heads=encoder.num_heads,
            return_real_and_imag=False,
        )
        assert torch.is_tensor(e1_im) and torch.is_tensor(e2_im)

        valid_coh = coh_flags & (pv_ov.sum(dim=1) >= 2)
        coh_cnt = int(valid_coh.sum().item())
        incoh_cnt = int((~coh_flags).sum().item())
        if coh_cnt > 0:
            pair_ov = (pv_ov.unsqueeze(2) & pv_ov.unsqueeze(1)).unsqueeze(-1).to(dtype=torch.float32)
            pair_den = pair_ov.sum(dim=(1, 2, 3)).clamp(min=1.0) * float(encoder.num_heads)
            edge_sq = ((e1_im - e2_im).pow(2) * pair_ov).sum(dim=(1, 2, 3)) / pair_den

            r1_ov = bb1["r_inv"][:, k_sh:]
            r2_ov = bb2["r_inv"][:, :n_ov]
            r_cos_dist = 1.0 - F.cosine_similarity(r1_ov, r2_ov, dim=-1, eps=1e-6)
            pv_ov_f = pv_ov.to(dtype=torch.float32)
            r_cos_b = (r_cos_dist * pv_ov_f).sum(dim=1) / pv_ov_f.sum(dim=1).clamp(min=1.0)

            if (shift % 1024) == 0 and (shift // 1024) < SPEC_TIME_REGIONS:
                k_reg = shift // 1024
                h1_r = h1.reshape(bsz, len(STFT_SCALES), SPEC_TIME_REGIONS, encoder.d_rel)[:, :, k_reg:, :]
                h2_r = h2.reshape(bsz, len(STFT_SCALES), SPEC_TIME_REGIONS, encoder.d_rel)[:, :, : SPEC_TIME_REGIONS - k_reg, :]
                h_sq = (h1_r - h2_r).pow(2).sum(dim=-1).mean(dim=(1, 2))
            else:
                h_sq = torch.zeros((bsz,), dtype=torch.float32, device=dev)

            coh_f = valid_coh.to(dtype=torch.float32)
            loss_xwin_edge = (edge_sq * coh_f).sum() / float(coh_cnt)
            loss_xwin_r = (r_cos_b * coh_f).sum() / float(coh_cnt)
            loss_xwin_h = (h_sq * coh_f).sum() / float(coh_cnt)
            xwin_loss = loss_xwin_edge + loss_xwin_r + loss_xwin_h
        else:
            loss_xwin_edge = z0
            loss_xwin_r = z0
            loss_xwin_h = z0
            xwin_loss = z0

        return {
            "hw_loss": hw_loss,
            "hw_loss_z": hw_loss_z,
            "hw_loss_r": hw_loss_r,
            "hw_loss_h": hw_loss_h,
            "hw_loss_gain": hw_loss_gain,
            "hw_loss_cfo": hw_loss_cfo,
            "hw_waveform_comp_err": hw_wf_comp_max_err,
            "hw_empty_support": hw_empty_support,
            "xwin_loss": xwin_loss,
            "xwin_edge_loss": loss_xwin_edge,
            "xwin_r_loss": loss_xwin_r,
            "xwin_h_loss": loss_xwin_h,
            "win_shift": shift,
            "coherent_count": coh_cnt,
            "incoherent_skipped_count": incoh_cnt,
        }


# ---------------------------------------------------------------------------
# Training-Only Calibration, Collapse & Coordinate-Shuffle Diagnostics
# ---------------------------------------------------------------------------


@torch.no_grad()
def calibrate_ssl_loss_scales(
    frontend: Phase2ProtectedRelationalFrontend,
    mae_decoder: Phase2U1ConsistentMAEDecoder,
    calib_batches: Sequence[Mapping[str, Any]],
    *,
    mask_seed: int = PHASE2_SSL_CALIB_SEED_BASE + 100,
    hw_seed: int = PHASE2_SSL_CALIB_SEED_BASE + 200,
    use_op_losses: bool = True,
) -> dict[str, float]:
    """Calibrate fixed loss weights strictly on training-only calibration batches."""
    frontend.eval()
    mae_decoder.eval()
    dev = frontend.legacy_frontend.raw_proj.log_beta.device

    mae_vals: list[float] = []
    hw_vals: list[float] = []
    xwin_vals: list[float] = []

    for idx, batch in enumerate(calib_batches):
        xp = batch["x_parent"].to(device=dev)
        vs = batch["valid_samples"].to(device=dev)
        metas = batch["metadata"]
        is_noise = batch["is_noise_only"].to(device=dev)
        bsz, plen = xp.shape

        keep_mask = sample_signal_independent_parent_mask(bsz, plen, int(mask_seed) + idx)
        sliced = prepare_masked_parent_batch(xp, keep_mask.to(device=dev), metadata_list=metas, valid_samples=vs)
        with fp32_numerical_island(dev):
            _, h, _ = frontend.forward_pages_with_summaries(
                sliced["x_vis_pages"],
                sliced["metadata_pages"],
                sample_valid_mask=sliced["keep_pages"],
                out_dtype=torch.float32,
            )
            assert h is not None
            mae_out = mae_decoder.compute_masked_loss(
            h,
            sliced["target_pages"],
            sliced["target_mask_pages"],
            sliced["valid_mask_pages"],
            is_noise_only=is_noise,
        )
        mae_vals.append(float(mae_out["loss"].item()))

        if use_op_losses:
            hw_tuples = sample_heisenberg_weyl_transform_tuples(idx, bsz, int(hw_seed), parent_len=plen)
            op_out = compute_encoder_hw_and_xwin_losses(
                frontend.relational_encoder,
                xp,
                vs,
                hw_tuples,
                metadata_list=metas,
            )
            hw_vals.append(float(op_out["hw_loss"].item()))
            xwin_vals.append(float(op_out["xwin_loss"].item()))

    med_mae = float(np.median(mae_vals)) if mae_vals else 1.0
    w_mae = 1.0 / max(med_mae, 1e-3)
    if use_op_losses and hw_vals and xwin_vals:
        med_hw = float(np.median(hw_vals))
        med_xwin = float(np.median(xwin_vals))
        w_hw = 0.5 / max(med_hw, 1e-2)
        w_xwin = 0.5 / max(med_xwin, 1e-2)
    else:
        med_hw = 0.0
        med_xwin = 0.0
        w_hw = 0.0
        w_xwin = 0.0

    return {
        "w_mae": float(min(10.0, max(0.05, w_mae))),
        "w_hw": float(min(10.0, max(0.0, w_hw))),
        "w_xwin": float(min(10.0, max(0.0, w_xwin))),
        "calib_median_mae": med_mae,
        "calib_median_hw": med_hw,
        "calib_median_xwin": med_xwin,
        "calib_batches_used": len(calib_batches),
    }


@torch.no_grad()
def compute_representation_diagnostics(
    encoder: ComplexRelationalEncoder,
    batch: Mapping[str, Any],
    *,
    collapse_std_min: float = 1e-3,
) -> dict[str, Any]:
    """Monitor std(h) collapse and coordinate-shuffled sensitivity."""
    encoder.eval()
    dev = encoder.unit_sentinel.device
    xp = batch["x_parent"].to(device=dev)
    vs = batch["valid_samples"].to(device=dev)
    metas = batch["metadata"]
    bsz, plen = xp.shape

    keep_all = torch.ones((bsz, plen), dtype=torch.bool, device=dev)
    sliced = prepare_masked_parent_batch(xp, keep_all, metadata_list=metas, valid_samples=vs)
    h = encoder(
        sliced["x_vis_pages"],
        metadata_pages=sliced["metadata_pages"],
        sample_valid_mask=sliced["keep_pages"],
    )  # (B, 24*P, d_rel)

    h_batch_std = float(h.std(dim=0).mean().item()) if bsz > 1 else float(h.std(dim=1).mean().item())
    h_slot_std = float(h.std(dim=1).mean().item())

    # Coordinate-shuffled diagnostic: permute patches along sequence while keeping patch content unchanged
    x_pages = sliced["x_vis_pages"]
    num_pages = int(x_pages.shape[1])
    perm_patches = torch.randperm(NUM_RAW_TOKENS, generator=torch.Generator(device="cpu").manual_seed(24999)).to(device=dev)
    x_shuf = x_pages.reshape(bsz, num_pages, NUM_RAW_TOKENS, SAMPLES_PER_RAW_TOKEN)[:, :, perm_patches, :].reshape(
        bsz, num_pages, PAGE_SAMPLES
    )
    k_shuf = sliced["keep_pages"].reshape(bsz, num_pages, NUM_RAW_TOKENS, SAMPLES_PER_RAW_TOKEN)[:, :, perm_patches, :].reshape(
        bsz, num_pages, PAGE_SAMPLES
    )
    h_shuf = encoder(x_shuf, metadata_pages=sliced["metadata_pages"], sample_valid_mask=k_shuf)
    coord_shuffle_l2 = float((h - h_shuf).norm(dim=-1).mean().item())

    return {
        "h_batch_std": h_batch_std,
        "h_slot_std": h_slot_std,
        "collapsed": bool(h_batch_std < float(collapse_std_min)),
        "coord_shuffle_delta": coord_shuffle_l2,
    }


# ---------------------------------------------------------------------------
# Optimizer Schedule, Checkpoint Export & Zero-Task-Head Audit
# ---------------------------------------------------------------------------


def build_phase2_optimizer_and_scheduler(
    params: Sequence[torch.nn.Parameter],
    cfg: Mapping[str, Any],
    *,
    total_steps: int | None = None,
) -> tuple[torch.optim.AdamW, torch.optim.lr_scheduler.LambdaLR]:
    tr = cfg["training"]
    lr = float(tr["lr"])
    wd = float(tr["weight_decay"])
    betas = (float(tr["betas"][0]), float(tr["betas"][1]))
    eps = float(tr["eps"])
    tot_steps = max(1, int(tr["total_steps"] if total_steps is None else total_steps))
    warmup_steps = min(tot_steps, max(1, int(round(float(tr["warmup_steps"]) * tot_steps / max(1, int(tr["total_steps"]))))))
    min_ratio = float(tr["min_lr_ratio"])

    opt = torch.optim.AdamW(list(params), lr=lr, betas=betas, eps=eps, weight_decay=wd)

    def _lr_lambda(step: int) -> float:
        s = min(step, tot_steps)
        if s < warmup_steps:
            return float(s + 1) / float(max(1, warmup_steps))
        prog = float(s - warmup_steps) / float(max(1, tot_steps - warmup_steps))
        cos_val = 0.5 * (1.0 + math.cos(math.pi * min(1.0, max(0.0, prog))))
        return min_ratio + (1.0 - min_ratio) * cos_val

    sched = torch.optim.lr_scheduler.LambdaLR(opt, lr_lambda=_lr_lambda)
    return opt, sched


def export_phase2_encoder_checkpoint(
    frontend: Phase2ProtectedRelationalFrontend,
    out_path: Path | str,
    *,
    arm_name: str,
    step_name: str,
    seed: int,
    exposures: int,
    stage14b_sha256: str,
    screen_metadata: Mapping[str, Any] | None = None,
) -> Path:
    """Export clean Phase 2 encoder checkpoint with auxiliary MAE decoder strictly stripped."""
    p = Path(out_path)
    p.parent.mkdir(parents=True, exist_ok=True)
    enc = frontend.relational_encoder
    rel_sd = {k: v.detach().cpu().clone() for k, v in enc.state_dict().items()}
    orth_sd = {k: v.detach().cpu().clone() for k, v in frontend.orth_proj.state_dict().items()}

    payload = {
        "schema": "phase2_relational_encoder_ckpt_v1",
        "arm_name": str(arm_name),
        "step_name": str(step_name),
        "seed": int(seed),
        "exposures": int(exposures),
        "stage14b_sha256": str(stage14b_sha256),
        "hidden_size": int(frontend.hidden_size),
        "d_rel": int(frontend.d_rel),
        "rho": float(frontend.rho),
        "orth_mode": str(frontend.orth_mode),
        "lane_mode": str(frontend.lane_mode),
        "encoder_mode": str(enc.encoder_mode),
        "r_loc": int(enc.r_loc),
        "c_complex": int(enc.c_complex),
        "c_real": int(enc.c_real),
        "num_heads": int(enc.num_heads),
        "relational_encoder_state_dict": rel_sd,
        "orth_proj_state_dict": orth_sd,
        "external_readers_included": False,
        "auxiliary_decoder_stripped": True,
        "screen_metadata": dict(screen_metadata or {}),
    }
    tmp = p.with_name(f"{p.name}.tmp")
    torch.save(payload, tmp)
    tmp.replace(p)
    return p


def load_exported_phase2_frontend(
    ckpt_path: Path | str,
    *,
    stage14b_ckpt_path: Path | str | None = None,
    expected_stage14b_sha256: str | None = STAGE14B_FULL_SHA256,
    legacy_frontend_override: ReversibleIQFrontend | None = None,
    device: torch.device | str = "cpu",
) -> tuple[Phase2ProtectedRelationalFrontend, dict[str, Any]]:
    """Load an exported Phase 2 checkpoint atop the frozen Stage 14B ReversibleIQFrontend."""
    payload = torch.load(Path(ckpt_path), map_location="cpu", weights_only=True)
    if not isinstance(payload, Mapping) or payload.get("schema") != "phase2_relational_encoder_ckpt_v1":
        raise RuntimeError(f"Invalid Phase 2 checkpoint schema: {payload.get('schema') if isinstance(payload, Mapping) else type(payload)}")

    hidden_size = int(payload["hidden_size"])
    d_rel = int(payload["d_rel"])
    rho = float(payload["rho"])
    orth_mode: OrthMode = payload["orth_mode"]
    lane_mode: LaneMode = payload.get("lane_mode", "relational")
    encoder_mode: EncoderMode = payload["encoder_mode"]
    r_loc = int(payload.get("r_loc", DEFAULT_R_LOC))
    c_complex = int(payload.get("c_complex", 64))
    c_real = int(payload.get("c_real", 64))
    num_heads = int(payload.get("num_heads", 4))
    seed = int(payload.get("seed", 24101))

    if legacy_frontend_override is not None:
        legacy = legacy_frontend_override
    else:
        resolved_14b = (
            Path(stage14b_ckpt_path)
            if stage14b_ckpt_path is not None
            else (default_external_cache_dir() / "checkpoints" / "stage14b" / "stage14b_full_final.pt")
        )
        if not resolved_14b.is_file():
            raise FileNotFoundError(f"Missing Stage 14B checkpoint: {resolved_14b.name}")
        act_sha = _sha256_file(resolved_14b)
        if expected_stage14b_sha256 and act_sha != str(expected_stage14b_sha256):
            raise RuntimeError(f"Stage 14B SHA-256 mismatch: {act_sha} != {expected_stage14b_sha256}")
        p14 = torch.load(resolved_14b, map_location="cpu", weights_only=True)
        sd14 = p14["frontend_state_dict"]
        legacy = ReversibleIQFrontend(
            hidden_size=hidden_size,
            beta_init=float(p14.get("beta_init", 1.0)),
            learn_beta=True,
            ablation_mode="full",
            seed=14001,
        )
        legacy.load_state_dict(sd14, strict=True)

    rel_enc = ComplexRelationalEncoder(
        d_rel=d_rel,
        c_complex=c_complex,
        c_real=c_real,
        num_heads=num_heads,
        r_loc=r_loc,
        encoder_mode=encoder_mode,
        seed=seed,
    )
    rel_enc.load_state_dict(payload["relational_encoder_state_dict"], strict=True)

    fe = Phase2ProtectedRelationalFrontend(
        legacy,
        relational_encoder=rel_enc,
        rho=rho,
        d_rel=d_rel,
        orth_mode=orth_mode,
        lane_mode=lane_mode,
        freeze_legacy_raw_meta=True,
        freeze_legacy_spec=True,
    )
    if "orth_proj_state_dict" in payload:
        fe.orth_proj.load_state_dict(payload["orth_proj_state_dict"], strict=True)
    fe = fe.to(device=device)
    fe.eval()
    for p in fe.parameters():
        p.requires_grad_(False)
    return fe, dict(payload)


def audit_exported_phase2_checkpoint(
    ckpt_path: Path | str,
    *,
    stage14b_ckpt_path: Path | str | None = None,
    expected_stage14b_sha256: str | None = STAGE14B_FULL_SHA256,
    legacy_frontend_override: ReversibleIQFrontend | None = None,
    device: torch.device | str = "cpu",
) -> dict[str, Any]:
    """Audit exported Phase 2 checkpoint for zero task heads, stripped MAE decoder, orthogonality, & power_only equality."""
    raw_payload = torch.load(Path(ckpt_path), map_location="cpu", weights_only=True)
    if not isinstance(raw_payload, Mapping):
        raise RuntimeError("Exported checkpoint must be a mapping")

    bad_top_keys = [
        k for k in raw_payload.keys()
        if str(k) != "auxiliary_decoder_stripped"
        and any(seg in str(k).lower() for seg in ("decoder", "task_head", "cfo", "mod_head", "probe"))
    ]
    if bad_top_keys:
        raise RuntimeError(f"Exported checkpoint contains forbidden top-level keys: {bad_top_keys}")
    if raw_payload.get("auxiliary_decoder_stripped") is not True:
        raise RuntimeError("Exported checkpoint missing auxiliary_decoder_stripped=True flag")

    rel_sd = raw_payload.get("relational_encoder_state_dict", {})
    forbidden_sd_keys: list[str] = []
    for k in rel_sd.keys():
        segs = str(k).lower().split(".")
        if any(seg in FORBIDDEN_EXPORT_KEY_SEGMENTS for seg in segs):
            forbidden_sd_keys.append(str(k))
    if forbidden_sd_keys:
        raise RuntimeError(f"Exported relational_encoder_state_dict contains forbidden task/decoder keys: {forbidden_sd_keys}")

    fe, meta = load_exported_phase2_frontend(
        ckpt_path,
        stage14b_ckpt_path=stage14b_ckpt_path,
        expected_stage14b_sha256=expected_stage14b_sha256,
        legacy_frontend_override=legacy_frontend_override,
        device=device,
    )
    orth = fe.verify_orthogonality(tol=1e-4, raise_on_fail=True)

    # Verify power_only early cutoff (relation_calls == 0, orth_mix_calls == 0, BF16 torch.equal)
    from .analytic_sim import _hann_pulse

    c5 = generate_c5_phase_collision_pairs(num_pairs=8, seed=24888)
    x_plus, x_minus, metas = c5["separated_pulse_pairs"]

    t_arr = np.arange(PAGE_SAMPLES, dtype=np.float64)
    p1 = _hann_pulse(PAGE_SAMPLES, 1536.0, 1024)
    p2 = _hann_pulse(PAGE_SAMPLES, 5632.0, 1024)
    anti_0 = np.zeros((4, PAGE_SAMPLES), dtype=np.complex64)
    anti_1 = np.zeros((4, PAGE_SAMPLES), dtype=np.complex64)
    anti_metas: list[AcquisitionMetadata] = []
    for idx_a, dphi0 in enumerate((math.pi / 2.0, -math.pi / 2.0, 0.73, -1.89)):
        carr = np.exp(1j * (2.0 * math.pi * 0.27 * t_arr + 0.3 * idx_a))
        seg1 = 2.5 * p1 * carr
        seg2 = 2.5 * p2 * carr * np.exp(1j * dphi0)
        anti_0[idx_a] = (seg1 + seg2).astype(np.complex64)
        anti_1[idx_a] = (seg1 - seg2).astype(np.complex64)
        anti_metas.append(
            AcquisitionMetadata(sample_rate_hz=1_000_000.0, center_freq_hz=2_450_000_000.0, valid_samples=PAGE_SAMPLES)
        )

    orig_mode = fe.ablation_mode
    fe.ablation_mode = "power_only"
    fe.reset_call_counters()
    with torch.inference_mode():
        p_out = fe(x_plus, metas, out_dtype=torch.bfloat16)
        m_out = fe(x_minus, metas, out_dtype=torch.bfloat16)
        p_f32 = fe(x_plus, metas, out_dtype=torch.float32)
        m_f32 = fe(x_minus, metas, out_dtype=torch.float32)

        a0_out = fe(anti_0, anti_metas, out_dtype=torch.bfloat16)
        a1_out = fe(anti_1, anti_metas, out_dtype=torch.bfloat16)

        leg_mode = fe.legacy_frontend.ablation_mode
        fe.legacy_frontend.ablation_mode = "power_only"
        leg_p = fe.legacy_frontend(x_plus, metas, out_dtype=torch.bfloat16)
        leg_m = fe.legacy_frontend(x_minus, metas, out_dtype=torch.bfloat16)
        leg_a0 = fe.legacy_frontend(anti_0, anti_metas, out_dtype=torch.bfloat16)
        fe.legacy_frontend.ablation_mode = leg_mode
    power_rel_calls = int(fe.relation_calls)
    power_orth_calls = int(fe.orth_mix_calls)
    fe.ablation_mode = orig_mode

    if power_rel_calls != 0 or power_orth_calls != 0:
        raise RuntimeError(f"power_only violated early cutoff: relation_calls={power_rel_calls}, orth_mix_calls={power_orth_calls}")
    if not (torch.equal(p_out, leg_p) and torch.equal(m_out, leg_m)):
        raise RuntimeError("power_only separated_pulse_pairs output differs from legacy_frontend")
    if float((p_f32 - m_f32).abs().max().item()) >= 5e-5:
        raise RuntimeError("power_only separated_pulse_pairs FP32 twin diff >= 5e-5")
    if not torch.equal(a0_out, a1_out) or not torch.equal(
        a0_out.contiguous().view(torch.int16), a1_out.contiguous().view(torch.int16)
    ):
        raise RuntimeError("power_only failed BF16 torch.equal on antipodal C5 twins")
    if not torch.equal(a0_out, leg_a0):
        raise RuntimeError("power_only antipodal C5 output differs from legacy_frontend")

    # Verify 64 raw + 4 meta protected bytes in full mode
    with torch.inference_mode():
        full_out = fe(x_plus, metas, out_dtype=torch.bfloat16)
        leg_full = fe.legacy_frontend(x_plus, metas, out_dtype=torch.bfloat16)
    raw_eq = bool(torch.equal(full_out[:, :NUM_RAW_TOKENS, :], leg_full[:, :NUM_RAW_TOKENS, :]))
    meta_eq = bool(torch.equal(full_out[:, NUM_RAW_TOKENS + NUM_SPEC_TOKENS :, :], leg_full[:, NUM_RAW_TOKENS + NUM_SPEC_TOKENS :, :]))
    if not (raw_eq and meta_eq):
        raise RuntimeError(f"Protected raw/meta BF16 equality failed: raw_eq={raw_eq}, meta_eq={meta_eq}")

    return {
        "passed": True,
        "schema": meta["schema"],
        "arm_name": meta["arm_name"],
        "encoder_mode": meta["encoder_mode"],
        "rho": meta["rho"],
        "zero_task_heads": True,
        "auxiliary_decoder_stripped": True,
        "orthogonality": orth,
        "power_only_relation_calls": power_rel_calls,
        "power_only_orth_mix_calls": power_orth_calls,
        "power_only_c5_bf16_equal": True,
        "protected_raw_meta_bf16_equal": True,
    }


# ---------------------------------------------------------------------------
# Arm Builder, Single-Arm Training (with Checkpoint/Resume) & 4-Step Screen
# ---------------------------------------------------------------------------


def _build_legacy_frontend(
    *,
    stage14b_ckpt_path: Path | str | None,
    expected_sha256: str | None,
    hidden_size: int,
    device: torch.device,
) -> tuple[ReversibleIQFrontend, str]:
    if stage14b_ckpt_path is not None and str(stage14b_ckpt_path).strip():
        p = Path(stage14b_ckpt_path)
        if not p.is_file():
            raise FileNotFoundError(f"Stage 14B checkpoint not found: {p.name}")
        act_sha = _sha256_file(p)
        if expected_sha256 and act_sha != str(expected_sha256):
            raise RuntimeError(f"Stage 14B SHA mismatch: {act_sha} != {expected_sha256}")
        payload = torch.load(p, map_location="cpu", weights_only=True)
        sd = payload["frontend_state_dict"]
        h_dim = int(payload.get("hidden_size", hidden_size))
        fe = ReversibleIQFrontend(
            hidden_size=h_dim,
            beta_init=float(payload.get("beta_init", 1.0)),
            learn_beta=True,
            ablation_mode="full",
            seed=14001,
        )
        fe.load_state_dict(sd, strict=True)
        sha_out = act_sha
    else:
        fe = ReversibleIQFrontend(
            hidden_size=int(hidden_size),
            beta_init=0.655775,
            learn_beta=True,
            ablation_mode="full",
            seed=14001,
        )
        sha_out = "synthetic_smoke_legacy"

    fe = fe.to(device=device)
    fe.eval()
    for p_mod in fe.parameters():
        p_mod.requires_grad_(False)
    return fe, sha_out


def train_phase2_ssl_arm(
    *,
    arm_name: str,
    step_name: str,
    encoder_mode: EncoderMode,
    lane_mode: LaneMode,
    rho: float,
    use_mae: bool,
    use_op_losses: bool,
    use_real_rf_mix: bool,
    cfg: Mapping[str, Any],
    encoder_seed: int,
    stage14b_ckpt_path: Path | str | None,
    output_dir: Path | str,
    ckpt_dir: Path | str,
    device: torch.device,
    real_rf_mixer: CleanRealRFTrainMixer | None = None,
    total_steps_override: int | None = None,
    batch_size_override: int | None = None,
    hidden_size_override: int | None = None,
    calib_batches_override: int | None = None,
    stop_after_step: int | None = None,
    save_every_steps_override: int | None = None,
    resume: bool = False,
    resolved_winner: Mapping[str, Any] | None = None,
) -> dict[str, Any]:
    """Train (or evaluate control) one Phase 2 SSL arm at fixed exposure budget with resume support."""
    _configure_bf16_determinism(device)
    arch = cfg["architecture"]
    tr = cfg["training"]
    seeds = cfg["seeds"]
    data_cfg = cfg["data"]
    cal_cfg = cfg["calibration"]

    hidden_size = int(hidden_size_override or cfg["stage14b_checkpoint"]["hidden_size"])
    expected_sha = None if hidden_size_override else cfg["stage14b_checkpoint"].get("expected_sha256")
    legacy_fe, s14b_sha = _build_legacy_frontend(
        stage14b_ckpt_path=stage14b_ckpt_path,
        expected_sha256=expected_sha,
        hidden_size=hidden_size,
        device=device,
    )

    torch.manual_seed(int(encoder_seed))
    rel_enc = ComplexRelationalEncoder(
        d_rel=int(arch["d_rel"]),
        c_complex=int(arch["c_complex"]),
        c_real=int(arch["c_real"]),
        num_heads=int(arch["num_heads"]),
        r_loc=int(arch["r_loc"]),
        encoder_mode=encoder_mode,
        seed=int(encoder_seed),
    ).to(device=device)

    frontend = Phase2ProtectedRelationalFrontend(
        legacy_fe,
        relational_encoder=rel_enc,
        rho=float(rho),
        d_rel=int(arch["d_rel"]),
        orth_mode=str(arch["orth_mode"]),  # type: ignore[arg-type]
        lane_mode=lane_mode,
        nuisance_seed=int(seeds["nuisance_seed"]),
        freeze_legacy_raw_meta=True,
        freeze_legacy_spec=True,
        learn_u=bool(arch.get("learn_u", False)),
    ).to(device=device)
    frontend.verify_orthogonality(tol=1e-4, raise_on_fail=True)
    install_phase2_fp32_numerical_islands(frontend, device)

    out_dir_p = Path(output_dir)
    ckpt_dir_p = Path(ckpt_dir)
    out_dir_p.mkdir(parents=True, exist_ok=True)
    ckpt_dir_p.mkdir(parents=True, exist_ok=True)

    export_ckpt_path = ckpt_dir_p / f"phase2_{arm_name}_s{int(encoder_seed)}_exported.pt"
    resume_ckpt_path = ckpt_dir_p / f"phase2_{arm_name}_s{int(encoder_seed)}_resume.pt"

    total_steps = int(total_steps_override if total_steps_override is not None else tr["total_steps"])
    batch_size = int(batch_size_override if batch_size_override is not None else tr["tiles_per_step"])
    exposures = total_steps * batch_size
    param_count = sum(p.numel() for p in rel_enc.parameters() if p.requires_grad)

    # Control arms (rho==0 or non-relational lane) do zero encoder updates and export immediately
    if (not use_mae and not use_op_losses) or lane_mode != "relational" or float(rho) == 0.0:
        export_phase2_encoder_checkpoint(
            frontend,
            export_ckpt_path,
            arm_name=arm_name,
            step_name=step_name,
            seed=int(encoder_seed),
            exposures=0,
            stage14b_sha256=s14b_sha,
            screen_metadata={"control_arm": True, "lane_mode": lane_mode, "rho": float(rho)},
        )
        audit = audit_exported_phase2_checkpoint(
            export_ckpt_path,
            stage14b_ckpt_path=stage14b_ckpt_path,
            expected_stage14b_sha256=expected_sha,
            legacy_frontend_override=legacy_fe if hidden_size_override else None,
            device=device,
        )
        return {
            "arm_name": arm_name,
            "step_name": step_name,
            "encoder_mode": encoder_mode,
            "lane_mode": lane_mode,
            "rho": float(rho),
            "encoder_seed": int(encoder_seed),
            "trainable_params": param_count,
            "total_steps": 0,
            "exposures": 0,
            "is_control": True,
            "exported_checkpoint": str(export_ckpt_path.name),
            "export_audit": audit,
        }

    mae_decoder = Phase2U1ConsistentMAEDecoder(
        d_rel=int(arch["d_rel"]),
        decoder_hidden=int(arch.get("mae_decoder_hidden", 256)),
    ).to(device=device)

    train_params = [p for p in rel_enc.parameters() if p.requires_grad] + [
        p for p in mae_decoder.parameters() if p.requires_grad
    ]
    if bool(arch.get("learn_u", False)):
        train_params.extend([p for p in frontend.orth_proj.parameters() if p.requires_grad])

    optimizer, scheduler = build_phase2_optimizer_and_scheduler(train_params, cfg, total_steps=total_steps)

    # Training-only calibration batches (disjoint phase2_ssl_calib namespace)
    n_calib = int(calib_batches_override if calib_batches_override is not None else cal_cfg["calib_batches"])
    calib_bsz = min(batch_size, int(cal_cfg["calib_batch_size"]))
    calib_batches = [
        generate_phase2_ssl_parent_batch(
            step_idx=c_i,
            batch_size=calib_bsz,
            seed=int(seeds["calib_seed"]),
            split="phase2_ssl_calib",
            lengths=tuple(int(x) for x in data_cfg["parent_lengths"]),
            parent_len_override=PAGE_SAMPLES if total_steps_override is not None else None,
        )
        for c_i in range(max(1, n_calib))
    ]

    start_step = 0
    history: list[dict[str, Any]] = []
    calib_scales: dict[str, float] | None = None
    real_exposures_total = 0
    synth_exposures_total = 0

    if resume and resume_ckpt_path.is_file():
        r_state = torch.load(resume_ckpt_path, map_location="cpu", weights_only=False)
        for rk, cur_val in (
            ("encoder_mode", str(encoder_mode)),
            ("use_op_losses", bool(use_op_losses)),
            ("use_real_rf_mix", bool(use_real_rf_mix)),
        ):
            if rk in r_state and r_state[rk] != cur_val:
                raise RuntimeError(
                    f"Resume checkpoint recipe mismatch for {rk}: saved={r_state[rk]!r} != current={cur_val!r}"
                )
        rel_enc.load_state_dict(r_state["relational_encoder_state_dict"], strict=True)
        mae_decoder.load_state_dict(r_state["mae_decoder_state_dict"], strict=True)
        optimizer.load_state_dict(r_state["optimizer_state_dict"])
        scheduler.load_state_dict(r_state["scheduler_state_dict"])
        start_step = int(r_state["completed_steps"])
        calib_scales = dict(r_state["calib_scales"])
        history = list(r_state.get("history", []))
        if "real_exposures_total" in r_state and "synth_exposures_total" in r_state:
            real_exposures_total = int(r_state["real_exposures_total"])
            synth_exposures_total = int(r_state["synth_exposures_total"])
        elif not use_real_rf_mix:
            synth_exposures_total = int(start_step) * int(batch_size)

    if calib_scales is None:
        calib_scales = calibrate_ssl_loss_scales(
            frontend,
            mae_decoder,
            calib_batches,
            mask_seed=int(seeds["mask_seed"]) + 9000,
            hw_seed=int(seeds["hw_transform_seed"]) + 9000,
            use_op_losses=use_op_losses,
        )

    save_every = max(1, int(save_every_steps_override if save_every_steps_override is not None else tr.get("save_every_steps", 512)))
    log_every = max(1, int(tr.get("log_every_steps", 64)))
    grad_clip = float(tr["grad_clip"])
    mask_ratio_range = (float(data_cfg["mask_ratio_range"][0]), float(data_cfg["mask_ratio_range"][1]))
    min_keep = int(data_cfg["min_keep_samples"])
    incoh_frac = float(data_cfg["incoherent_neg_frac"])

    if use_real_rf_mix and real_rf_mixer is None:
        raise ValueError("use_real_rf_mix=True requires a CleanRealRFTrainMixer instance")

    t0 = time.perf_counter()

    end_step = total_steps if stop_after_step is None else min(total_steps, int(stop_after_step))

    for step_idx in range(start_step, end_step):
        rel_enc.train()
        mae_decoder.train()

        if use_real_rf_mix and real_rf_mixer is not None:
            batch = real_rf_mixer.sample_mixed_parent_batch(
                step_idx=step_idx,
                batch_size=batch_size,
                lengths=(PAGE_SAMPLES,) if total_steps_override is not None else tuple(int(x) for x in data_cfg["parent_lengths"]),
            )
            real_exposures_total += int(batch.get("real_count", 0))
            synth_exposures_total += int(batch.get("synth_count", batch_size))
        else:
            batch = generate_phase2_ssl_parent_batch(
                step_idx=step_idx,
                batch_size=batch_size,
                seed=int(seeds["data_seed"]),
                split="phase2_ssl_train",
                lengths=(PAGE_SAMPLES,) if total_steps_override is not None else tuple(int(x) for x in data_cfg["parent_lengths"]),
            )
            synth_exposures_total += batch_size

        xp = batch["x_parent"].to(device=device)
        vs = batch["valid_samples"].to(device=device)
        metas = batch["metadata"]
        is_noise = batch["is_noise_only"].to(device=device)
        plen = int(xp.shape[1])

        keep_mask = sample_signal_independent_parent_mask(
            batch_size,
            plen,
            int(seeds["mask_seed"]) + step_idx,
            mask_ratio_range=mask_ratio_range,
            min_keep_samples=min_keep,
        ).to(device=device)

        optimizer.zero_grad(set_to_none=True)

        with bf16_autocast_context(device, enabled=True):
            sliced = prepare_masked_parent_batch(xp, keep_mask, metadata_list=metas, valid_samples=vs)
            with fp32_numerical_island(device):
                _, h, _ = frontend.forward_pages_with_summaries(
                    sliced["x_vis_pages"],
                    sliced["metadata_pages"],
                    sample_valid_mask=sliced["keep_pages"],
                    out_dtype=torch.bfloat16 if device.type == "cuda" else torch.float32,
                )
            assert h is not None

            with fp32_numerical_island(device):
                mae_out = mae_decoder.compute_masked_loss(
                    h,
                    sliced["target_pages"],
                    sliced["target_mask_pages"],
                    sliced["valid_mask_pages"],
                    is_noise_only=is_noise,
                )
                total_loss = calib_scales["w_mae"] * mae_out["loss"]

                op_out: dict[str, Any] | None = None
                if use_op_losses:
                    hw_tuples = sample_heisenberg_weyl_transform_tuples(
                        step_idx,
                        batch_size,
                        int(seeds["hw_transform_seed"]),
                        parent_len=plen,
                        incoherent_frac=incoh_frac,
                    )
                    op_out = compute_encoder_hw_and_xwin_losses(
                        rel_enc,
                        xp,
                        vs,
                        hw_tuples,
                        metadata_list=metas,
                    )
                    total_loss = (
                        total_loss
                        + calib_scales["w_hw"] * op_out["hw_loss"]
                        + calib_scales["w_xwin"] * op_out["xwin_loss"]
                    )

        total_loss.backward()
        grad_norm = float(torch.nn.utils.clip_grad_norm_(train_params, grad_clip).item())
        optimizer.step()
        scheduler.step()

        is_log = (step_idx == 0) or ((step_idx + 1) % log_every == 0) or (step_idx + 1 == total_steps)
        if is_log:
            diag = compute_representation_diagnostics(
                rel_enc,
                calib_batches[0],
                collapse_std_min=float(tr.get("collapse_std_min", 1e-3)),
            )
            rec: dict[str, Any] = {
                "step": int(step_idx + 1),
                "exposures": int((step_idx + 1) * batch_size),
                "lr": float(scheduler.get_last_lr()[0]),
                "total_loss": float(total_loss.detach().item()),
                "mae_loss": float(mae_out["loss"].detach().item()),
                "noise_floor_mae_loss": float(mae_out["noise_floor_mae_loss"]),
                "signal_mae_loss": float(mae_out["signal_mae_loss"]),
                "grad_norm": grad_norm,
                "h_batch_std": diag["h_batch_std"],
                "collapsed": diag["collapsed"],
                "coord_shuffle_delta": diag["coord_shuffle_delta"],
            }
            if op_out is not None:
                rec["hw_loss"] = float(op_out["hw_loss"].detach().item())
                rec["xwin_loss"] = float(op_out["xwin_loss"].detach().item())
                rec["incoherent_skipped"] = int(op_out["incoherent_skipped_count"])
            history.append(rec)

        if ((step_idx + 1) % save_every == 0) or (step_idx + 1 == end_step):
            tmp_res = resume_ckpt_path.with_name(f"{resume_ckpt_path.name}.tmp")
            torch.save(
                {
                    "schema": "phase2_ssl_resume_v1",
                    "arm_name": arm_name,
                    "completed_steps": int(step_idx + 1),
                    "real_exposures_total": int(real_exposures_total),
                    "synth_exposures_total": int(synth_exposures_total),
                    "encoder_mode": str(encoder_mode),
                    "use_op_losses": bool(use_op_losses),
                    "use_real_rf_mix": bool(use_real_rf_mix),
                    "relational_encoder_state_dict": {k: v.detach().cpu() for k, v in rel_enc.state_dict().items()},
                    "mae_decoder_state_dict": {k: v.detach().cpu() for k, v in mae_decoder.state_dict().items()},
                    "optimizer_state_dict": optimizer.state_dict(),
                    "scheduler_state_dict": scheduler.state_dict(),
                    "calib_scales": calib_scales,
                    "history": history,
                },
                tmp_res,
            )
            tmp_res.replace(resume_ckpt_path)

    elapsed_s = time.perf_counter() - t0
    final_diag = compute_representation_diagnostics(
        rel_enc,
        calib_batches[0],
        collapse_std_min=float(tr.get("collapse_std_min", 1e-3)),
    )

    export_phase2_encoder_checkpoint(
        frontend,
        export_ckpt_path,
        arm_name=arm_name,
        step_name=step_name,
        seed=int(encoder_seed),
        exposures=exposures,
        stage14b_sha256=s14b_sha,
        screen_metadata={
            "total_steps": total_steps,
            "batch_size": batch_size,
            "use_mae": use_mae,
            "use_op_losses": use_op_losses,
            "use_real_rf_mix": use_real_rf_mix,
            "real_exposures": real_exposures_total,
            "synth_exposures": synth_exposures_total,
            "calib_scales": calib_scales,
            "resolved_winner": dict(resolved_winner) if resolved_winner is not None else {},
        },
    )
    audit = audit_exported_phase2_checkpoint(
        export_ckpt_path,
        stage14b_ckpt_path=stage14b_ckpt_path,
        expected_stage14b_sha256=expected_sha,
        legacy_frontend_override=legacy_fe if hidden_size_override else None,
        device=device,
    )

    summary = {
        "arm_name": arm_name,
        "step_name": step_name,
        "encoder_mode": encoder_mode,
        "lane_mode": lane_mode,
        "rho": float(rho),
        "encoder_seed": int(encoder_seed),
        "trainable_params": param_count,
        "total_steps": total_steps,
        "batch_size": batch_size,
        "exposures": exposures,
        "real_exposures": real_exposures_total,
        "synth_exposures": synth_exposures_total,
        "use_mae": use_mae,
        "use_op_losses": use_op_losses,
        "use_real_rf_mix": use_real_rf_mix,
        "calib_scales": calib_scales,
        "final_diagnostics": final_diag,
        "history": history,
        "elapsed_s": float(elapsed_s),
        "is_control": False,
        "exported_checkpoint": str(export_ckpt_path.name),
        "exported_checkpoint_path": str(export_ckpt_path) if hidden_size_override else export_ckpt_path.name,
        "export_audit": audit,
    }
    write_phase2_sanitized_json(out_dir_p / f"train_summary_{arm_name}_s{int(encoder_seed)}.json", summary)
    return summary


def _extract_summary_eval_metric(summary: Mapping[str, Any] | None) -> tuple[bool, float | None]:
    if not isinstance(summary, Mapping):
        return False, None
    collapsed = bool(summary.get("final_diagnostics", {}).get("collapsed", False))
    if collapsed:
        return True, None
    hist = summary.get("history", [])
    if isinstance(hist, Sequence) and hist:
        last = hist[-1]
        if isinstance(last, Mapping):
            val = last.get("signal_mae_loss", last.get("mae_loss"))
            if val is not None and math.isfinite(float(val)):
                return False, float(val)
    return False, None


def resolve_phase2_winner(
    cfg: Mapping[str, Any],
    *,
    output_dir: Path | str,
    arm_results: Mapping[str, Mapping[str, Any]] | None = None,
    win_op_losses: bool | None = None,
    win_encoder_mode: EncoderMode | None = None,
    win_real_rf_mix: bool | None = None,
) -> dict[str, Any]:
    """Resolve Phase 2 winning recipe with precedence:
    CLI > config winner_selection.win_* > phase2_promotion_report.json > prior/in-memory summaries > config defaults.
    """
    ws = cfg.get("winner_selection", {})
    out_p = Path(output_dir)
    enc_seed_1 = int(cfg["seeds"]["enc_seed_1"])
    min_gain = float(ws.get("auto_min_rel_mae_gain", 0.01))
    prefer_simpler = bool(ws.get("prefer_simpler_on_tie", True))
    auto_summaries = bool(ws.get("auto_select_from_summaries", True))

    promo_entry: Mapping[str, Any] | None = None
    promo_path = out_p / "phase2_promotion_report.json"
    if promo_path.is_file():
        try:
            promo = json.loads(promo_path.read_text(encoding="utf-8"))
            sel_arm = promo.get("selected_arm")
            if sel_arm and isinstance(promo.get("ablation_summary"), Mapping):
                cand_entry = promo["ablation_summary"].get(sel_arm)
                if isinstance(cand_entry, Mapping):
                    promo_entry = cand_entry
        except Exception:
            promo_entry = None

    def _get_sum(name: str) -> Mapping[str, Any] | None:
        if arm_results is not None and name in arm_results:
            return arm_results[name]
        sp = out_p / f"train_summary_{name}_s{enc_seed_1}.json"
        if sp.is_file():
            try:
                loaded = json.loads(sp.read_text(encoding="utf-8"))
                if isinstance(loaded, Mapping):
                    return loaded
            except Exception:
                return None
        return None

    sources: dict[str, str] = {}

    # 1. win_op_losses
    if win_op_losses is not None:
        op_val = bool(win_op_losses)
        sources["win_op_losses"] = "cli"
    elif ws.get("win_op_losses") is not None:
        op_val = bool(ws["win_op_losses"])
        sources["win_op_losses"] = "config_override"
    elif promo_entry is not None and (
        "objective_mode" in promo_entry or "use_op_losses" in promo_entry
    ):
        if "use_op_losses" in promo_entry:
            op_val = bool(promo_entry["use_op_losses"])
        else:
            op_val = str(promo_entry["objective_mode"]) == "recon_plus_op"
        sources["win_op_losses"] = "promotion_report"
    else:
        s_plus = _get_sum("global_recon_plus_op") if auto_summaries else None
        s_only = _get_sum("global_recon_only") if auto_summaries else None
        if s_plus is not None:
            c_plus, m_plus = _extract_summary_eval_metric(s_plus)
            c_only, m_only = _extract_summary_eval_metric(s_only)
            if not c_plus and m_plus is not None:
                if s_only is None or c_only or m_only is None:
                    op_val = True
                else:
                    rel_gain = (m_only - m_plus) / max(abs(m_only), 1e-8)
                    op_val = bool(rel_gain >= (min_gain if prefer_simpler else 0.0))
            else:
                op_val = False
            sources["win_op_losses"] = "summary_auto"
        elif s_only is not None:
            op_val = False
            sources["win_op_losses"] = "summary_auto"
        else:
            op_val = bool(ws.get("default_win_op_losses", False))
            sources["win_op_losses"] = "config_default"

    # 2. win_encoder_mode
    if win_encoder_mode is not None:
        enc_val: EncoderMode = win_encoder_mode
        sources["win_encoder_mode"] = "cli"
    elif ws.get("win_encoder_mode") is not None:
        enc_val = str(ws["win_encoder_mode"])  # type: ignore[assignment]
        sources["win_encoder_mode"] = "config_override"
    elif promo_entry is not None and promo_entry.get("encoder_mode") in ("global_4layer", "local_only"):
        enc_val = str(promo_entry["encoder_mode"])  # type: ignore[assignment]
        sources["win_encoder_mode"] = "promotion_report"
    else:
        s_loc = _get_sum("local_only_winning_obj") if auto_summaries else None
        global_name = "global_recon_plus_op" if op_val else "global_recon_only"
        s_glob = _get_sum(global_name) if auto_summaries else None
        if s_loc is not None:
            c_loc, m_loc = _extract_summary_eval_metric(s_loc)
            c_glob, m_glob = _extract_summary_eval_metric(s_glob)
            if not c_loc and m_loc is not None:
                if s_glob is None or c_glob or m_glob is None:
                    enc_val = "local_only"
                else:
                    rel_gain_g = (m_loc - m_glob) / max(abs(m_loc), 1e-8)
                    enc_val = "global_4layer" if (rel_gain_g >= min_gain if prefer_simpler else rel_gain_g > 0.0) else "local_only"
            else:
                enc_val = "global_4layer"
            sources["win_encoder_mode"] = "summary_auto"
        else:
            enc_val = str(ws.get("default_win_encoder_mode", "global_4layer"))  # type: ignore[assignment]
            sources["win_encoder_mode"] = "config_default"

    if enc_val not in ("global_4layer", "local_only"):
        raise ValueError(f"Invalid resolved win_encoder_mode={enc_val!r}")

    # 3. win_real_rf_mix
    if win_real_rf_mix is not None:
        mix_val = bool(win_real_rf_mix)
        sources["win_real_rf_mix"] = "cli"
    elif ws.get("win_real_rf_mix") is not None:
        mix_val = bool(ws["win_real_rf_mix"])
        sources["win_real_rf_mix"] = "config_override"
    elif promo_entry is not None and (
        "data_regime" in promo_entry or "use_real_rf_mix" in promo_entry
    ):
        if "use_real_rf_mix" in promo_entry:
            mix_val = bool(promo_entry["use_real_rf_mix"])
        else:
            mix_val = str(promo_entry["data_regime"]) == "mixed_80_20_real"
        sources["win_real_rf_mix"] = "promotion_report"
    else:
        s_mix = _get_sum("winning_mixed_80_20_real") if auto_summaries else None
        synth_name = (
            "local_only_winning_obj"
            if enc_val == "local_only"
            else ("global_recon_plus_op" if op_val else "global_recon_only")
        )
        s_syn = _get_sum(synth_name) if auto_summaries else None
        if s_mix is not None:
            c_mix, m_mix = _extract_summary_eval_metric(s_mix)
            c_syn, m_syn = _extract_summary_eval_metric(s_syn)
            if not c_mix and m_mix is not None:
                if s_syn is None or c_syn or m_syn is None:
                    mix_val = True
                else:
                    rel_gain_m = (m_syn - m_mix) / max(abs(m_syn), 1e-8)
                    mix_val = bool(rel_gain_m >= min_gain if prefer_simpler else rel_gain_m > 0.0)
            else:
                mix_val = False
            sources["win_real_rf_mix"] = "summary_auto"
        else:
            mix_val = bool(ws.get("default_win_real_rf_mix", False))
            sources["win_real_rf_mix"] = "config_default"

    return {
        "win_op_losses": bool(op_val),
        "win_encoder_mode": enc_val,
        "win_real_rf_mix": bool(mix_val),
        "sources": sources,
    }


def run_phase2_4step_screen(
    *,
    cfg: Mapping[str, Any],
    step: str = "all",
    arm: str | None = None,
    stage14b_ckpt_path: Path | str | None = None,
    output_dir: Path | str = "research/stage14_open_signal/results_phase2",
    ckpt_dir: Path | str | None = None,
    public_cache_dir: Path | str | None = None,
    device: str | None = None,
    resume: bool = False,
    dry_run: bool = False,
    cpu_smoke: bool = False,
    win_op_losses: bool | None = None,
    win_encoder_mode: EncoderMode | None = None,
    win_real_rf_mix: bool | None = None,
) -> dict[str, Any]:
    """Execute the predeclared 4-step incremental Phase 2 SSL screen (or a selected step/arm)."""
    dev_str = device or ("cuda" if torch.cuda.is_available() else "cpu")
    dev = torch.device(dev_str)
    out_dir_p = Path(output_dir)
    out_dir_p.mkdir(parents=True, exist_ok=True)
    resolved_ckpt_dir = (
        Path(ckpt_dir)
        if ckpt_dir is not None
        else (default_external_cache_dir() / "checkpoints" / "phase2_ssl")
    )
    resolved_ckpt_dir.mkdir(parents=True, exist_ok=True)

    enc_seed_1 = int(cfg["seeds"]["enc_seed_1"])
    enc_seed_2 = int(cfg["seeds"]["enc_seed_2"])
    rho = float(cfg["architecture"]["rho"])

    def _build_arm_table(winner: Mapping[str, Any]) -> dict[str, dict[str, Any]]:
        w_op = bool(winner["win_op_losses"])
        w_enc = str(winner["win_encoder_mode"])
        w_mix = bool(winner["win_real_rf_mix"])
        return {
            "qr_rho0": {"step": "step1", "encoder_mode": "global_4layer", "lane_mode": "relational", "rho": 0.0, "use_mae": False, "use_op_losses": False, "use_real_rf_mix": False, "seed": enc_seed_1},
            "const_nuisance": {"step": "step1", "encoder_mode": "global_4layer", "lane_mode": "constant", "rho": rho, "use_mae": False, "use_op_losses": False, "use_real_rf_mix": False, "seed": enc_seed_1},
            "rand_nuisance": {"step": "step1", "encoder_mode": "global_4layer", "lane_mode": "random", "rho": rho, "use_mae": False, "use_op_losses": False, "use_real_rf_mix": False, "seed": enc_seed_1},
            "shuffled_mismatch": {"step": "step1", "encoder_mode": "global_4layer", "lane_mode": "shuffled_mismatch", "rho": rho, "use_mae": False, "use_op_losses": False, "use_real_rf_mix": False, "seed": enc_seed_1},
            "global_recon_only": {"step": "step1", "encoder_mode": "global_4layer", "lane_mode": "relational", "rho": rho, "use_mae": True, "use_op_losses": False, "use_real_rf_mix": False, "seed": enc_seed_1},
            "global_recon_plus_op": {"step": "step2", "encoder_mode": "global_4layer", "lane_mode": "relational", "rho": rho, "use_mae": True, "use_op_losses": True, "use_real_rf_mix": False, "seed": enc_seed_1},
            "local_only_winning_obj": {"step": "step3", "encoder_mode": "local_only", "lane_mode": "relational", "rho": rho, "use_mae": True, "use_op_losses": w_op, "use_real_rf_mix": False, "seed": enc_seed_1},
            "winning_mixed_80_20_real": {"step": "step4", "encoder_mode": w_enc, "lane_mode": "relational", "rho": rho, "use_mae": True, "use_op_losses": w_op, "use_real_rf_mix": True, "seed": enc_seed_1},
            "winner_seed2": {"step": "seed2", "encoder_mode": w_enc, "lane_mode": "relational", "rho": rho, "use_mae": True, "use_op_losses": w_op, "use_real_rf_mix": w_mix, "seed": enc_seed_2},
        }

    initial_winner = resolve_phase2_winner(
        cfg,
        output_dir=out_dir_p,
        arm_results=None,
        win_op_losses=win_op_losses,
        win_encoder_mode=win_encoder_mode,
        win_real_rf_mix=win_real_rf_mix,
    )
    all_arms = _build_arm_table(initial_winner)

    if arm is not None:
        if arm not in all_arms:
            raise ValueError(f"Unknown --arm={arm!r}; expected one of {sorted(all_arms.keys())}")
        selected_names = [arm]
    elif step == "all":
        selected_names = list(all_arms.keys())
    elif step == "step1":
        selected_names = [k for k, v in all_arms.items() if v["step"] == "step1"]
    elif step == "step2":
        selected_names = ["global_recon_only", "global_recon_plus_op"]
    elif step == "step3":
        win_global_arm = "global_recon_plus_op" if initial_winner["win_op_losses"] else "global_recon_only"
        selected_names = [win_global_arm, "local_only_winning_obj"]
    elif step == "step4":
        win_global_arm = "global_recon_plus_op" if initial_winner["win_op_losses"] else "global_recon_only"
        win_synth_arm = "local_only_winning_obj" if initial_winner["win_encoder_mode"] == "local_only" else win_global_arm
        selected_names = [win_synth_arm, "winning_mixed_80_20_real"]
    elif step == "seed2":
        selected_names = ["winner_seed2"]
    else:
        raise ValueError(f"Unknown --step={step!r}")

    if dry_run:
        plan = {
            "schema": "phase2_ssl_screen_dry_run_v1",
            "step": step,
            "selected_arms": selected_names,
            "resolved_winner": initial_winner,
            "exposures_per_trained_arm": int(cfg["training"]["exposures_per_arm"]),
            "device": str(dev),
            "dry_run": True,
        }
        write_phase2_sanitized_json(out_dir_p / "phase2_ssl_dry_run.json", plan)
        return plan

    total_steps_ov = 2 if cpu_smoke else None
    batch_size_ov = 2 if cpu_smoke else None
    hidden_size_ov = 1024 if cpu_smoke else None
    calib_ov = 1 if cpu_smoke else None

    mixer_holder: dict[str, CleanRealRFTrainMixer | None] = {"mixer": None}

    def _ensure_mixer() -> CleanRealRFTrainMixer:
        if mixer_holder["mixer"] is not None:
            return mixer_holder["mixer"]
        if cpu_smoke:
            from .phase2_ssl_data import build_mock_real_rf_archive_dir

            mock_dir = resolved_ckpt_dir / "_cpu_smoke_mock_rf"
            mock_info = build_mock_real_rf_archive_dir(mock_dir, pages_per_asset=2)
            mx = CleanRealRFTrainMixer(
                train_asset_ids=mock_info["train_assets"],
                dev_asset_ids=mock_info["dev_assets"],
                local_real_dir=mock_dir,
                allow_remote_fetch=False,
                total_steps=total_steps_ov or int(cfg["training"]["total_steps"]),
                tiles_per_step=batch_size_ov or int(cfg["training"]["tiles_per_step"]),
                real_rf_mix_ratio=float(cfg["data"]["real_rf_mix_ratio"]),
                seed=int(cfg["seeds"]["data_seed"]),
            )
        else:
            mx = CleanRealRFTrainMixer(
                train_asset_ids=get_clean_phase2_train_real_rf_asset_ids(),
                local_real_dir=public_cache_dir,
                cache_dir=public_cache_dir,
                max_pages_per_asset=int(cfg["data"]["real_rf_policy"]["max_pages_per_asset"]),
                allow_remote_fetch=True,
                total_steps=int(cfg["training"]["total_steps"]),
                tiles_per_step=int(cfg["training"]["tiles_per_step"]),
                real_rf_mix_ratio=float(cfg["data"]["real_rf_mix_ratio"]),
                seed=int(cfg["seeds"]["data_seed"]),
            )
        mixer_holder["mixer"] = mx
        return mx

    arm_results: dict[str, Any] = {}
    final_winner = initial_winner

    def _run_one(arm_n: str, spec: Mapping[str, Any], winner_snap: Mapping[str, Any]) -> None:
        use_mix = bool(spec["use_real_rf_mix"])
        mx = _ensure_mixer() if use_mix else None
        arm_results[arm_n] = train_phase2_ssl_arm(
            arm_name=arm_n,
            step_name=str(spec["step"]),
            encoder_mode=spec["encoder_mode"],
            lane_mode=spec["lane_mode"],
            rho=float(spec["rho"]),
            use_mae=bool(spec["use_mae"]),
            use_op_losses=bool(spec["use_op_losses"]),
            use_real_rf_mix=use_mix,
            cfg=cfg,
            encoder_seed=int(spec["seed"]),
            stage14b_ckpt_path=stage14b_ckpt_path,
            output_dir=out_dir_p,
            ckpt_dir=resolved_ckpt_dir,
            device=dev,
            real_rf_mixer=mx,
            total_steps_override=total_steps_ov,
            batch_size_override=batch_size_ov,
            hidden_size_override=hidden_size_ov,
            calib_batches_override=calib_ov,
            resume=resume,
            resolved_winner=winner_snap,
        )

    if arm is None and step == "all":
        # 4 sequential stages resolving winners cleanly between steps
        for arm_n in ("qr_rho0", "const_nuisance", "rand_nuisance", "shuffled_mismatch", "global_recon_only", "global_recon_plus_op"):
            _run_one(arm_n, all_arms[arm_n], final_winner)

        w_step2 = resolve_phase2_winner(
            cfg,
            output_dir=out_dir_p,
            arm_results=arm_results,
            win_op_losses=win_op_losses,
            win_encoder_mode=win_encoder_mode,
            win_real_rf_mix=win_real_rf_mix,
        )
        arms_s3 = _build_arm_table(w_step2)
        _run_one("local_only_winning_obj", arms_s3["local_only_winning_obj"], w_step2)

        w_step3 = resolve_phase2_winner(
            cfg,
            output_dir=out_dir_p,
            arm_results=arm_results,
            win_op_losses=win_op_losses,
            win_encoder_mode=win_encoder_mode,
            win_real_rf_mix=win_real_rf_mix,
        )
        arms_s4 = _build_arm_table(w_step3)
        _run_one("winning_mixed_80_20_real", arms_s4["winning_mixed_80_20_real"], w_step3)

        final_winner = resolve_phase2_winner(
            cfg,
            output_dir=out_dir_p,
            arm_results=arm_results,
            win_op_losses=win_op_losses,
            win_encoder_mode=win_encoder_mode,
            win_real_rf_mix=win_real_rf_mix,
        )
        arms_seed2 = _build_arm_table(final_winner)
        _run_one("winner_seed2", arms_seed2["winner_seed2"], final_winner)
    else:
        for arm_n in selected_names:
            _run_one(arm_n, all_arms[arm_n], final_winner)

    screen_report = {
        "schema": "phase2_ssl_screen_run_v1",
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "step": step,
        "cpu_smoke": bool(cpu_smoke),
        "device": str(dev),
        "resolved_winner": final_winner,
        "arms": arm_results,
    }
    write_phase2_sanitized_json(out_dir_p / f"phase2_ssl_screen_{step}.json", screen_report)
    return screen_report


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Phase 2 SSL Pretraining & 4-Step Screen")
    ap.add_argument("--config", type=str, default="research/stage14_open_signal/configs/phase2_ssl_screen.json")
    ap.add_argument("--stage14b-ckpt", type=str, default="")
    ap.add_argument("--output-dir", type=str, default="research/stage14_open_signal/results_phase2")
    ap.add_argument("--ckpt-dir", type=str, default="")
    ap.add_argument("--public-cache-dir", type=str, default="")
    ap.add_argument("--step", type=str, default="all", choices=["step1", "step2", "step3", "step4", "seed2", "all"])
    ap.add_argument("--arm", type=str, default=None)
    ap.add_argument("--device", type=str, default=None)
    ap.add_argument("--win-op-losses", action=argparse.BooleanOptionalAction, default=None)
    ap.add_argument("--win-encoder-mode", type=str, default=None, choices=("global_4layer", "local_only"))
    ap.add_argument("--win-real-rf-mix", action=argparse.BooleanOptionalAction, default=None)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--cpu-smoke", action="store_true")
    args = ap.parse_args(argv)

    cfg = load_phase2_ssl_config(args.config)
    s14b_arg = args.stage14b_ckpt.strip() or None
    if not args.cpu_smoke and not args.dry_run and s14b_arg is None:
        cand = default_external_cache_dir() / "checkpoints" / "stage14b" / "stage14b_full_final.pt"
        if cand.is_file():
            s14b_arg = str(cand)

    run_phase2_4step_screen(
        cfg=cfg,
        step=args.step,
        arm=args.arm,
        stage14b_ckpt_path=s14b_arg,
        output_dir=args.output_dir,
        ckpt_dir=args.ckpt_dir.strip() or None,
        public_cache_dir=args.public_cache_dir.strip() or None,
        device=args.device,
        resume=bool(args.resume),
        dry_run=bool(args.dry_run),
        cpu_smoke=bool(args.cpu_smoke),
        win_op_losses=args.win_op_losses,
        win_encoder_mode=args.win_encoder_mode,
        win_real_rf_mix=args.win_real_rf_mix,
    )
    return 0


__all__ = [
    "FORBIDDEN_EXPORT_KEY_SEGMENTS",
    "bf16_autocast_context",
    "fp32_numerical_island",
    "install_phase2_fp32_numerical_islands",
    "readout_summaries_from_backbone",
    "write_phase2_sanitized_json",
    "load_phase2_ssl_config",
    "prepare_masked_parent_batch",
    "extract_u1_invariant_masked_targets",
    "Phase2U1ConsistentMAEDecoder",
    "compute_pair_hw_encoder_consistency",
    "compute_encoder_hw_and_xwin_losses",
    "calibrate_ssl_loss_scales",
    "compute_representation_diagnostics",
    "build_phase2_optimizer_and_scheduler",
    "export_phase2_encoder_checkpoint",
    "load_exported_phase2_frontend",
    "audit_exported_phase2_checkpoint",
    "train_phase2_ssl_arm",
    "resolve_phase2_winner",
    "run_phase2_4step_screen",
    "main",
]

if __name__ == "__main__":
    raise SystemExit(main())
