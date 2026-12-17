"""Zero-GPU CPU Forensics for Phase 2 Step 12 Relational Encoder & Probe Anomalies.

Answers three Option B forensic questions strictly on CPU using saved Stage 14B
and Phase 2 SSL checkpoints:
  (a) Direct h_j-space readout (24 x 192 before orthogonal projection U and
      2560->64 projection) across all 4 Phase 1/2 endpoints (plus onset_and_offset
      in-distribution vs OOD promotion slice) for global_recon_only,
      global_recon_plus_op, and qr_rho0 (step-0 untrained relational_encoder h_j
      and shared e_spec_qr), alongside direct e_spec_qr vs e_spec_rel probes in
      FP32 and BF16.
  (b) Exact h_j C5 chirality, twin-diff norms, conjugation sensitivity
      (z vs conj(z)), mixing identity ||e_spec_rel(x0)-e_spec_rel(x1)||_2 ==
      beta_s * rho * ||h(x0)-h(x1)||_2, and block-by-block ComplexRelationalEncoder
      backbone intermediate trace (z_c, e_re, e_im, r_inv, h_out).
  (c) Quantitative attribution of both step12_eval anomalies:
        - Anomaly 1: amplitude_ordering (linear 86.33% -> 99.22%, shallow 0.00%)
        - Anomaly 2: open_signed_frequency (-12 pp drop at rho=0.5)
"""
from __future__ import annotations

import argparse
import datetime as dt
import gc
import math
import mmap
import tempfile
from contextlib import contextmanager
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Mapping, Sequence

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .colab_utils import repo_rel_posix
from .iq_frontend import (
    AcquisitionMetadata,
    NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS,
    PAGE_SAMPLES,
    ReversibleIQFrontend,
    SAMPLES_PER_RAW_TOKEN,
    SPEC_TIME_REGIONS,
    _as_complex_page_tensor,
)
from .phase1_legibility_probe import (
    PHASE1_COORD_DIM,
    PHASE1_ENDPOINTS,
    PHASE1_MAX_READER_PARAMS,
    Phase1EndpointSuite,
    Phase1Example,
    Phase1TwinPair,
    _build_targets_tensor,
    _compute_probe_loss,
    _decode_probe_predictions,
    _endpoint_out_dim,
    _sanitize_obj,
    build_phase1_coord_features,
    build_phase1_token_valid_mask,
    count_trainable_params,
    score_endpoint_prediction,
    wrap_pi,
    write_phase1_sanitized_json,
)
from .phase1_option_a_probe import (
    OPT_A_ALPHA_MAX,
    OPT_A_ALPHA_MIN,
    OPT_A_CALIB_EPS,
    CalibratedPhase1ShallowProbe,
    check_no_constant_pair_output,
    compute_train_only_coord_scale,
)
from .phase2_eval import (
    PHASE2_PROBE_FIT_SEED,
    PHASE2_PROBE_TRAIN_SEED_BASE,
    generate_phase2_endpoint_suite,
    load_phase2_candidate_checkpoint,
)
from .phase2_relational_encoder import (
    ASINH_KAPPA,
    COMPAND_KAPPA,
    ComplexRelationalEncoder,
    Phase2ProtectedRelationalFrontend,
    RAW_GAIN_MIN,
    STAGE14B_FULL_SHA256,
    STFT_SCALES,
    compute_directed_complex_edges,
)
from .public_datasets import default_external_cache_dir

ALL_FORENSIC_ARMS: tuple[str, ...] = (
    "qr_rho0",
    "const_nuisance",
    "rand_nuisance",
    "shuffled_mismatch",
    "global_recon_only",
    "global_recon_plus_op",
)

ARM_CKPT_FILENAMES: dict[str, str] = {
    "qr_rho0": "phase2_qr_rho0_s24101_exported.pt",
    "const_nuisance": "phase2_const_nuisance_s24101_exported.pt",
    "rand_nuisance": "phase2_rand_nuisance_s24101_exported.pt",
    "shuffled_mismatch": "phase2_shuffled_mismatch_s24101_exported.pt",
    "global_recon_only": "phase2_global_recon_only_s24101_exported.pt",
    "global_recon_plus_op": "phase2_global_recon_plus_op_s24101_exported.pt",
}


# ---------------------------------------------------------------------------
# Direct-h & Direct-Spectral Probes
# ---------------------------------------------------------------------------


class DirectFlattenedLinearProbe(nn.Module):
    """Direct linear readout on flattened (B, 24, D) tokens with zero coord usage."""

    def __init__(self, num_slots: int, d_in: int, out_dim: int) -> None:
        super().__init__()
        self.num_slots = int(num_slots)
        self.d_in = int(d_in)
        self.out_dim = int(out_dim)
        self.head = nn.Linear(self.num_slots * self.d_in, self.out_dim)

    def forward(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> torch.Tensor:
        del coord_feats
        x = tokens.to(dtype=torch.float32)
        vm = token_valid_mask.to(dtype=torch.float32, device=x.device).unsqueeze(-1)
        x = x * vm
        return self.head(x.reshape(x.shape[0], self.num_slots * self.d_in))


class DirectFlattenedMLPProbe(nn.Module):
    """Direct 2-layer MLP (4608 -> hidden_dim -> out_dim) on flattened (B, 24, D) tokens."""

    def __init__(self, num_slots: int, d_in: int, out_dim: int, *, hidden_dim: int = 128) -> None:
        super().__init__()
        self.num_slots = int(num_slots)
        self.d_in = int(d_in)
        self.hidden_dim = int(hidden_dim)
        self.out_dim = int(out_dim)
        self.net = nn.Sequential(
            nn.Linear(self.num_slots * self.d_in, self.hidden_dim),
            nn.GELU(),
            nn.Linear(self.hidden_dim, self.out_dim),
        )

    def forward(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> torch.Tensor:
        del coord_feats
        x = tokens.to(dtype=torch.float32)
        vm = token_valid_mask.to(dtype=torch.float32, device=x.device).unsqueeze(-1)
        x = x * vm
        return self.net(x.reshape(x.shape[0], self.num_slots * self.d_in))


class SpecIntervalLinearProbe(nn.Module):
    """Exact Phase1LinearProbe 5-slot spectral pooling (3 scale means + 2 ov_spec interval means)."""

    def __init__(self, d_in: int, out_dim: int) -> None:
        super().__init__()
        self.d_in = int(d_in)
        self.out_dim = int(out_dim)
        self.head = nn.Linear(5 * self.d_in, self.out_dim)

    def forward(
        self,
        tokens: torch.Tensor,
        coord_feats: torch.Tensor,
        token_valid_mask: torch.Tensor,
    ) -> torch.Tensor:
        x = tokens.to(dtype=torch.float32)
        m = token_valid_mask.to(dtype=torch.float32, device=x.device).unsqueeze(-1)
        x = x * m
        pooled: list[torch.Tensor] = []
        for s_idx in range(3):
            sl = slice(s_idx * SPEC_TIME_REGIONS, (s_idx + 1) * SPEC_TIME_REGIONS)
            den = m[:, sl, :].sum(dim=1).clamp(min=1.0)
            pooled.append(x[:, sl, :].sum(dim=1) / den)

        cf = coord_feats.to(dtype=torch.float32, device=x.device)
        for iv_i in range(2):
            ov_spec = (cf[:, :, 10 + 2 * iv_i] * m.squeeze(-1)).unsqueeze(-1)
            fl = cf[:, 0, 11 + 2 * iv_i].unsqueeze(-1)
            p_spec = (x * ov_spec).sum(dim=1) / ov_spec.sum(dim=1).clamp(min=1e-6)
            pooled.append(p_spec * fl)

        return self.head(torch.cat(pooled, dim=-1))


# ---------------------------------------------------------------------------
# Summary Statistics & Correlation Helpers
# ---------------------------------------------------------------------------


def summarize_array(values: Sequence[float] | np.ndarray) -> dict[str, float]:
    arr = np.asarray(values, dtype=np.float64)
    if arr.size == 0:
        raise ValueError("Cannot summarize empty array")
    return {
        "mean": float(np.mean(arr)),
        "median": float(np.median(arr)),
        "p10": float(np.quantile(arr, 0.10)),
        "p90": float(np.quantile(arr, 0.90)),
        "min": float(np.min(arr)),
        "max": float(np.max(arr)),
        "frac_gt_1e4": float(np.mean(arr > 1e-4)),
        "frac_gt_1e2": float(np.mean(arr > 1e-2)),
    }


def _safe_pearson_corr(x: Sequence[float] | np.ndarray, y: Sequence[float] | np.ndarray) -> float | None:
    xa = np.asarray(x, dtype=np.float64)
    ya = np.asarray(y, dtype=np.float64)
    if xa.size < 2 or ya.shape != xa.shape:
        return None
    xc = xa - np.mean(xa)
    yc = ya - np.mean(ya)
    dx = float(np.sqrt(np.sum(xc * xc)))
    dy = float(np.sqrt(np.sum(yc * yc)))
    if dx <= 1e-12 or dy <= 1e-12:
        return None
    return float(np.sum(xc * yc) / (dx * dy))


def _adjust_batch_size_for_shuffled(total_n: int, batch_size: int) -> int:
    bsz = max(2, int(batch_size))
    if total_n > 1 and (total_n % bsz) == 1:
        bsz = max(2, bsz - 1)
    return bsz


def _cosine_distance_rows(a: torch.Tensor, b: torch.Tensor) -> np.ndarray:
    af = a.detach().to(dtype=torch.float32).reshape(a.shape[0], -1)
    bf = b.detach().to(dtype=torch.float32).reshape(b.shape[0], -1)
    na = af.norm(dim=-1)
    nb = bf.norm(dim=-1)
    denom = (na * nb).clamp(min=1e-12)
    cos = (af * bf).sum(dim=-1) / denom
    both_zero = (na < 1e-12) & (nb < 1e-12)
    dist = torch.where(both_zero, torch.zeros_like(cos), 1.0 - cos.clamp(-1.0, 1.0))
    return dist.cpu().numpy().astype(np.float64)


# ---------------------------------------------------------------------------
# Feature Extraction & Parity Checks
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class SpectralRows:
    """Frozen CPU components; expand only the selected rows in reference FP32 order."""

    spec: torch.Tensor
    q: torch.Tensor
    beta: float
    h: torch.Tensor | None = None
    u: torch.Tensor | None = None
    rho: float = 0.0

    # Original extraction minibatch boundaries for Q_s (including the m0/m1 seam).
    qr_blocks: tuple[int, ...] = ()

    @property
    def shape(self) -> tuple[int, int, int]:
        return (*self.spec.shape[:2], self.q.shape[0])

    @torch.no_grad()
    def __getitem__(self, idx: slice | torch.Tensor) -> torch.Tensor:
        qr = self.beta * F.linear(self.spec[idx], self.q)
        if self.h is None:
            return qr
        # Match compute_e_spec_rel_from_components, including FP32 rounding.
        return (math.sqrt(1 - self.rho**2) * qr
                + (self.rho * self.beta) * F.linear(self.h[idx], self.u))

    def mixed(self, fe: Phase2ProtectedRelationalFrontend, h: torch.Tensor) -> SpectralRows:
        return SpectralRows(self.spec, self.q, self.beta, h,
                            fe.orth_proj.orthogonal_u().detach(), float(fe.rho), self.qr_blocks)

    @contextmanager
    def cached_probe_rows(self):
        """Project once, not once per epoch. Only shuffled minibatches are private.

        The shared file mapping is transient, outside the repository; no compressed
        weights, low-dimensional AdamW, or change in the probe's accumulation order.
        The yielded tensor must not escape this scope.
        """
        n = math.prod(self.shape)
        with tempfile.TemporaryFile() as f:
            f.truncate(n * 4)
            with mmap.mmap(f.fileno(), n * 4, access=mmap.ACCESS_WRITE) as mm:
                rows = torch.frombuffer(mm, dtype=torch.float32).reshape(self.shape)
                # Replay both reference GEMM shapes: Q_s used extraction batches,
                # U used the entire h array. Changing even a tiling heuristic can
                # flip an FP32 value across a BF16 rounding midpoint. The shared
                # out= buffer keeps that full-shape GEMM out of private memory.
                with torch.no_grad():
                    if self.h is not None:
                        torch.mm(self.h.flatten(0, 1), self.u.T, out=rows.flatten(0, 1))
                    st = 0
                    for size in self.qr_blocks or (self.shape[0],):
                        sl = slice(st, st+size)
                        base = self.beta * F.linear(self.spec[sl], self.q)
                        if self.h is None:
                            rows[sl].copy_(base)
                        else:
                            rows[sl].mul_(self.rho * self.beta).add_(math.sqrt(1-self.rho**2) * base)
                        st += size
                    assert st == self.shape[0]
                yield rows
                del rows


@dataclass
class ExtractedSuiteFeatures:
    """Cached FP32 representations for a suite's member_0 and member_1."""

    spec_feats_m0: torch.Tensor
    spec_feats_m1: torch.Tensor
    q: torch.Tensor
    beta: float
    extract_batch: int
    coords_m0: torch.Tensor
    coords_m1: torch.Tensor
    mask_m0: torch.Tensor
    mask_m1: torch.Tensor
    coords_10_14_zero_leak_ok: bool

    def rows(self, side: int) -> SpectralRows:
        spec = (self.spec_feats_m0, self.spec_feats_m1)[side]
        blocks = tuple(min(self.extract_batch, len(spec)-i) for i in range(0, len(spec), self.extract_batch))
        return SpectralRows(spec, self.q, self.beta, qr_blocks=blocks)

    # Compatibility accessors for the explicit small materialized reference tests.
    @property
    def e_spec_qr_m0(self) -> torch.Tensor:
        return self.rows(0)[:]

    @property
    def e_spec_qr_m1(self) -> torch.Tensor:
        return self.rows(1)[:]


def extract_legacy_spectral_suite(
    qr_fe: ReversibleIQFrontend,
    examples_m0: Sequence[Phase1Example],
    examples_m1: Sequence[Phase1Example],
    *,
    endpoint: str,
    batch_size: int = 64,
    verify_sample_parity: bool = True,
) -> ExtractedSuiteFeatures:
    """Extract legacy spec_feats and e_spec_qr once on CPU, verifying parity vs qr_fe(iq)."""
    qr_fe.eval()
    bsz = _adjust_batch_size_for_shuffled(len(examples_m0), batch_size)
    q_s = qr_fe.spec_proj.orthogonal_weight().detach().to(dtype=torch.float32)
    beta_s = qr_fe.spec_proj.beta.detach().to(dtype=torch.float32)

    def _extract_side(exs: Sequence[Phase1Example]) -> torch.Tensor:
        sf_chunks: list[torch.Tensor] = []
        with torch.inference_mode():
            for st in range(0, len(exs), bsz):
                sub = exs[st : st + bsz]
                bx = np.stack([ex.waveform for ex in sub], axis=0)
                bm = [ex.metadata for ex in sub]
                _, spec_feats, _ = qr_fe.encode_features(bx, bm)
                spec_f32 = spec_feats.detach().cpu().to(dtype=torch.float32)
                if verify_sample_parity and st == 0:
                    eqr = beta_s * F.linear(spec_f32, q_s)
                    full_tok = qr_fe(bx, bm, out_dtype=torch.float32)[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :].cpu()
                    if not torch.allclose(eqr, full_tok, atol=1e-5, rtol=1e-5):
                        max_diff = float((eqr - full_tok).abs().max().item())
                        raise AssertionError(f"e_spec_qr parity mismatch vs qr_fe: max_diff={max_diff:.3e}")
                sf_chunks.append(spec_f32)
        return torch.cat(sf_chunks, dim=0)

    sf0 = _extract_side(examples_m0)
    sf1 = _extract_side(examples_m1)

    c0_full = build_phase1_coord_features(examples_m0)
    c1_full = build_phase1_coord_features(examples_m1)
    mk0_full = build_phase1_token_valid_mask(examples_m0)
    mk1_full = build_phase1_token_valid_mask(examples_m1)

    leak_ok = True
    if endpoint in ("onset_and_offset", "open_signed_frequency"):
        leak_ok = bool(
            torch.equal(c0_full[:, :, 10:14], torch.zeros_like(c0_full[:, :, 10:14]))
            and torch.equal(c1_full[:, :, 10:14], torch.zeros_like(c1_full[:, :, 10:14]))
        )
        if not leak_ok:
            raise AssertionError(f"Non-zero coords[:, :, 10:14] detected on {endpoint}")

    c0 = c0_full[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :].contiguous()
    c1 = c1_full[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :].contiguous()
    mk0 = mk0_full[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS].contiguous()
    mk1 = mk1_full[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS].contiguous()

    return ExtractedSuiteFeatures(
        spec_feats_m0=sf0,
        spec_feats_m1=sf1,
        q=q_s,
        beta=float(beta_s),
        extract_batch=bsz,
        coords_m0=c0,
        coords_m1=c1,
        mask_m0=mk0,
        mask_m1=mk1,
        coords_10_14_zero_leak_ok=leak_ok,
    )


def extract_relational_h_for_examples(
    fe: Phase2ProtectedRelationalFrontend,
    examples: Sequence[Phase1Example],
    *,
    force_encoder_if_rho0: bool = True,
    batch_size: int = 64,
    verify_sample_parity: bool = True,
) -> torch.Tensor:
    """Extract (N, 24, d_rel) h summaries on CPU, supporting rho==0 untrained encoder ref."""
    fe.eval()
    n_ex = len(examples)
    bsz = _adjust_batch_size_for_shuffled(n_ex, batch_size)
    chunks: list[torch.Tensor] = []

    with torch.inference_mode():
        for st in range(0, n_ex, bsz):
            sub = examples[st : st + bsz]
            bx = np.stack([ex.waveform for ex in sub], axis=0)
            bm = [ex.metadata for ex in sub]
            if float(fe.rho) > 0.0 and verify_sample_parity and st == 0:
                tok, h, feats = fe.forward_with_summaries(bx, bm, out_dtype=torch.float32)
                assert h is not None and feats is not None
                if verify_sample_parity and st == 0:
                    _, spec_f, _ = feats
                    a = math.sqrt(1.0 - float(fe.rho) ** 2)
                    q_s = fe.legacy_frontend.spec_proj.orthogonal_weight().detach().to(dtype=torch.float32)
                    u = fe.orth_proj.orthogonal_u().detach().to(dtype=torch.float32)
                    beta_s = fe.legacy_frontend.spec_proj.beta.detach().to(dtype=torch.float32)
                    expected_rel = beta_s * (
                        a * F.linear(spec_f.to(dtype=torch.float32), q_s)
                        + float(fe.rho) * F.linear(h.to(dtype=torch.float32), u)
                    )
                    got_rel = tok[:, NUM_RAW_TOKENS : NUM_RAW_TOKENS + NUM_SPEC_TOKENS, :]
                    if not torch.allclose(got_rel, expected_rel, atol=1e-5, rtol=1e-5):
                        max_diff = float((got_rel - expected_rel).abs().max().item())
                        raise AssertionError(f"e_spec_rel mixing parity mismatch: max_diff={max_diff:.3e}")
                chunks.append(h.detach().cpu().to(dtype=torch.float32))
            else:
                if not force_encoder_if_rho0 and fe.rho == 0:
                    raise ValueError("fe.rho == 0.0 and force_encoder_if_rho0 is False")
                dev = fe.legacy_frontend.raw_proj.log_beta.device
                iq_t = _as_complex_page_tensor(bx, device=dev)
                vs = torch.tensor(
                    [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in bm],
                    device=dev,
                    dtype=torch.long,
                )
                lane = fe.relational_encoder if fe.rho == 0 else fe._compute_lane_summaries
                h = lane(
                    iq_t.unsqueeze(1),
                    valid_samples=vs.unsqueeze(1),
                    metadata_pages=[[m] for m in bm],
                )
                chunks.append(h.detach().cpu().to(dtype=torch.float32))

    return torch.cat(chunks, dim=0)


def compute_e_spec_rel_from_components(
    fe: Phase2ProtectedRelationalFrontend,
    e_spec_qr: torch.Tensor,
    h: torch.Tensor,
) -> torch.Tensor:
    """Compute exact e_spec_rel = a * e_spec_qr + rho * beta_s * F.linear(h, u) in FP32."""
    rho_f = float(fe.rho)
    a = math.sqrt(1.0 - rho_f * rho_f)
    u = fe.orth_proj.orthogonal_u().detach().cpu().to(dtype=torch.float32)
    beta_s = float(fe.legacy_frontend.spec_proj.beta.detach().cpu().item())
    rel_orth = F.linear(h.detach().cpu().to(dtype=torch.float32), u)
    return (a * e_spec_qr.detach().cpu().to(dtype=torch.float32)) + (rho_f * beta_s * rel_orth)


# ---------------------------------------------------------------------------
# Probe Fitting & Evaluation (Part a)
# ---------------------------------------------------------------------------


def _build_forensic_probe(
    probe_kind: str,
    *,
    d_in: int,
    out_dim: int,
    coord_scale: float = 1.0,
) -> nn.Module:
    if probe_kind == "h_linear":
        return DirectFlattenedLinearProbe(NUM_SPEC_TOKENS, d_in, out_dim)
    if probe_kind == "h_mlp":
        return DirectFlattenedMLPProbe(NUM_SPEC_TOKENS, d_in, out_dim, hidden_dim=128)
    if probe_kind in ("h_shallow_with_coords", "h_shallow_no_coords", "spec_shallow_with_coords"):
        return CalibratedPhase1ShallowProbe(
            d_model=d_in,
            out_dim=out_dim,
            coord_scale=coord_scale,
            coord_dim=PHASE1_COORD_DIM,
        )
    if probe_kind == "spec_linear":
        return DirectFlattenedLinearProbe(NUM_SPEC_TOKENS, d_in, out_dim)
    if probe_kind == "spec_interval_linear":
        return SpecIntervalLinearProbe(d_in, out_dim)
    raise ValueError(f"Unknown forensic probe_kind={probe_kind!r}")


def fit_forensic_probe(
    *,
    endpoint: str,
    probe_kind: str,
    train_tokens: torch.Tensor,
    train_coords: torch.Tensor,
    train_mask: torch.Tensor,
    train_examples: Sequence[Phase1Example],
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    weight_decay: float = 1e-2,
    seed: int = PHASE2_PROBE_FIT_SEED,
) -> tuple[nn.Module, dict[str, Any]]:
    """Train a forensic readout probe on FP32 CPU tensors with exact Phase 2 hyperparameters."""
    torch.manual_seed(int(seed))
    d_in = int(train_tokens.shape[-1])
    out_dim = _endpoint_out_dim(endpoint)

    use_coords = probe_kind in ("h_shallow_with_coords", "spec_shallow_with_coords")
    coords_used = train_coords if use_coords else torch.zeros_like(train_coords)

    calib_info: dict[str, Any] | None = None
    coord_scale = 1.0
    probe = _build_forensic_probe(probe_kind, d_in=d_in, out_dim=out_dim, coord_scale=1.0)
    if isinstance(probe, CalibratedPhase1ShallowProbe) and use_coords:
        calib_info = compute_train_only_coord_scale(
            probe,
            train_tokens,
            coords_used,
            train_mask,
            eps=OPT_A_CALIB_EPS,
            alpha_min=OPT_A_ALPHA_MIN,
            alpha_max=OPT_A_ALPHA_MAX,
            calib_split_id="phase2_probe_train",
        )
        coord_scale = float(calib_info["alpha"])
        probe.set_coord_scale(coord_scale)

    n_params = count_trainable_params(probe)
    if isinstance(probe, CalibratedPhase1ShallowProbe) and n_params > PHASE1_MAX_READER_PARAMS:
        raise ValueError(f"Shallow probe exceeded cap {PHASE1_MAX_READER_PARAMS}: {n_params}")

    probe.train()
    n_samples = int(train_tokens.shape[0])
    y_all = _build_targets_tensor(endpoint, train_examples)
    opt = torch.optim.AdamW(probe.parameters(), lr=float(lr), weight_decay=float(weight_decay))
    bsz = max(1, int(batch_size))
    n_epochs = max(1, int(epochs))
    steps_per_ep = max(1, (n_samples + bsz - 1) // bsz)
    total_steps = n_epochs * steps_per_ep
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=total_steps, eta_min=float(lr) * 0.05)

    gen = torch.Generator(device="cpu").manual_seed(int(seed))
    final_loss = 0.0
    step_idx = 0
    for _ in range(n_epochs):
        perm = torch.randperm(n_samples, generator=gen)
        for st in range(0, n_samples, bsz):
            step_idx += 1
            idx = perm[st : st + bsz]
            opt.zero_grad(set_to_none=True)
            pred = probe(train_tokens[idx], coords_used[idx], train_mask[idx])
            loss = _compute_probe_loss(endpoint, pred, y_all[idx])
            if not bool(torch.isfinite(loss).item()):
                raise ValueError(f"Non-finite training loss on {endpoint} ({probe_kind}) step {step_idx}")
            loss.backward()
            torch.nn.utils.clip_grad_norm_(probe.parameters(), 1.0)
            opt.step()
            sched.step()
            final_loss = float(loss.item())

    probe.eval()
    for p in probe.parameters():
        p.requires_grad_(False)

    meta: dict[str, Any] = {
        "probe_kind": probe_kind,
        "n_params": int(n_params),
        "total_steps": int(step_idx),
        "train_final_loss": float(final_loss),
        "use_coords": bool(use_coords),
        "coord_scale": float(coord_scale),
    }
    if calib_info is not None:
        meta["calib"] = calib_info
    return probe, meta


@torch.no_grad()
def evaluate_forensic_probe_on_pairs(
    *,
    endpoint: str,
    probe: nn.Module,
    use_coords: bool,
    pairs: Sequence[Phase1TwinPair],
    tokens_m0: torch.Tensor | SpectralRows,
    tokens_m1: torch.Tensor | SpectralRows,
    token_dtype: torch.dtype = torch.float32,
    coords_m0: torch.Tensor,
    coords_m1: torch.Tensor,
    mask_m0: torch.Tensor,
    mask_m1: torch.Tensor,
    batch_size: int = 256,
) -> dict[str, Any]:
    """Evaluate a forensic probe on twin pairs, returning accuracy, loss, std, corr, and LN diag."""
    probe.eval()
    n_pairs = len(pairs)
    if n_pairs == 0:
        raise ValueError("Cannot evaluate on empty pairs list")

    c0_use = coords_m0 if use_coords else torch.zeros_like(coords_m0)
    c1_use = coords_m1 if use_coords else torch.zeros_like(coords_m1)

    has_diag = isinstance(probe, CalibratedPhase1ShallowProbe)
    width = int(probe.width) if has_diag else 0
    sq_pre_centered_diff = 0.0
    sq_post_ln_diff = 0.0
    sq_post_pool_diff = 0.0
    sq_tok_centered = 0.0
    sq_coord_centered = 0.0
    tok_valid_total = 0
    tok_branch_valid_total = 0
    pool_elems_total = 0

    out0_chunks: list[torch.Tensor] = []
    out1_chunks: list[torch.Tensor] = []

    bsz = max(1, int(batch_size))
    for st in range(0, n_pairs, bsz):
        en = min(st + bsz, n_pairs)
        x0, x1 = tokens_m0[st:en].to(token_dtype), tokens_m1[st:en].to(token_dtype)
        c0, c1 = c0_use[st:en], c1_use[st:en]
        mk0, mk1 = mask_m0[st:en], mask_m1[st:en]
        if has_diag:
            out0, d0 = probe.forward_with_diagnostics(x0, c0, mk0)
            out1, d1 = probe.forward_with_diagnostics(x1, c1, mk1)
            vm_both = d0["valid_mask"] & d1["valid_mask"]
            cnt = int(vm_both.sum().item())
            if cnt > 0:
                pre_c0 = d0["pre_ln"] - d0["pre_ln"].mean(dim=-1, keepdim=True)
                pre_c1 = d1["pre_ln"] - d1["pre_ln"].mean(dim=-1, keepdim=True)
                sq_pre_centered_diff += float((pre_c0 - pre_c1)[vm_both].pow(2).sum().item())
                sq_post_ln_diff += float((d0["post_ln"] - d1["post_ln"])[vm_both].pow(2).sum().item())
                tok_valid_total += cnt
            for d_item, mk_item in ((d0, d0["valid_mask"]), (d1, d1["valid_mask"])):
                mk_cnt = int(mk_item.sum().item())
                if mk_cnt > 0:
                    pt = d_item["tok_weight_only"] - d_item["tok_weight_only"].mean(dim=-1, keepdim=True)
                    pc = d_item["coord_scaled"] - d_item["coord_scaled"].mean(dim=-1, keepdim=True)
                    sq_tok_centered += float(pt[mk_item].pow(2).sum().item())
                    sq_coord_centered += float(pc[mk_item].pow(2).sum().item())
                    tok_branch_valid_total += mk_cnt
            sq_post_pool_diff += float((d0["post_pool"] - d1["post_pool"]).pow(2).sum().item())
            pool_elems_total += int(d0["post_pool"].numel())
        else:
            out0 = probe(x0, c0, mk0)
            out1 = probe(x1, c1, mk1)
        out0_chunks.append(out0.detach().cpu().float())
        out1_chunks.append(out1.detach().cpu().float())

    out0_t = torch.cat(out0_chunks, dim=0)
    out1_t = torch.cat(out1_chunks, dim=0)
    y0_t = _build_targets_tensor(endpoint, [p.member_0 for p in pairs])
    y1_t = _build_targets_tensor(endpoint, [p.member_1 for p in pairs])
    raw_loss = float(_compute_probe_loss(endpoint, torch.cat([out0_t, out1_t], dim=0), torch.cat([y0_t, y1_t], dim=0)).item())

    raw0_arr = out0_t.numpy()
    raw1_arr = out1_t.numpy()
    const_diag = check_no_constant_pair_output(raw0_arr, raw1_arr, endpoint=endpoint)
    preds0 = _decode_probe_predictions(endpoint, out0_t)
    preds1 = _decode_probe_predictions(endpoint, out1_t)

    both_ok: list[int] = []
    m0_ok = 0
    m1_ok = 0
    for i, p in enumerate(pairs):
        ok0 = bool(score_endpoint_prediction(endpoint, preds0[i], p.member_0.target_value))
        ok1 = bool(score_endpoint_prediction(endpoint, preds1[i], p.member_1.target_value))
        if ok0:
            m0_ok += 1
        if ok1:
            m1_ok += 1
        both_ok.append(1 if (ok0 and ok1) else 0)

    res: dict[str, Any] = {
        "both_correct": float(np.mean(both_ok)),
        "marginal_acc": float(m0_ok + m1_ok) / float(2 * n_pairs),
        "both_correct_count": int(sum(both_ok)),
        "num_pairs": int(n_pairs),
        "raw_loss": float(raw_loss),
        "pred_std": float(const_diag["pred_std"]),
        "max_pair_diff": float(const_diag["max_pair_diff"]),
        "mean_abs_pair_diff": float(const_diag["mean_abs_pair_diff"]),
        "same_sign_frac": float(const_diag["same_sign_frac"]),
        "no_const_pair": bool(const_diag["no_constant_pair_output"]),
    }

    if endpoint == "amplitude_ordering":
        dlogit = raw0_arr[:, 0] - raw1_arr[:, 0]
        straddle = (raw0_arr[:, 0] >= 0.0) != (raw1_arr[:, 0] >= 0.0)
        res["delta_logit_mean_abs"] = float(np.mean(np.abs(dlogit)))
        res["delta_logit_std"] = float(np.std(dlogit))
        res["straddle_zero_frac"] = float(np.mean(straddle))
        res["median_error"] = float(1.0 - res["marginal_acc"])
    elif endpoint == "open_signed_frequency":
        t_nu = np.array([float(p.member_0.target_value) for p in pairs] + [float(p.member_1.target_value) for p in pairs], dtype=np.float64)
        p_nu = np.array([float(v) for v in preds0] + [float(v) for v in preds1], dtype=np.float64)
        errs = np.abs(p_nu - t_nu)
        sg_both = [1 if (float(preds0[i]) * float(p.member_0.target_value) > 0.0 and float(preds1[i]) * float(p.member_1.target_value) > 0.0) else 0 for i, p in enumerate(pairs)]
        res["sign_only_both_correct"] = float(np.mean(sg_both))
        res["corr"] = _safe_pearson_corr(t_nu, p_nu)
        res["median_error"] = float(np.median(errs))
        res["p90_error"] = float(np.quantile(errs, 0.90))
        res["mean_error"] = float(np.mean(errs))
    elif endpoint == "onset_and_offset":
        t_on = np.array([float(p.member_0.target_value[0]) for p in pairs] + [float(p.member_1.target_value[0]) for p in pairs], dtype=np.float64)
        t_off = np.array([float(p.member_0.target_value[1]) for p in pairs] + [float(p.member_1.target_value[1]) for p in pairs], dtype=np.float64)
        p_on = np.array([float(v[0]) for v in preds0] + [float(v[0]) for v in preds1], dtype=np.float64)
        p_off = np.array([float(v[1]) for v in preds0] + [float(v[1]) for v in preds1], dtype=np.float64)
        on_e = np.abs(p_on - t_on)
        off_e = np.abs(p_off - t_off)
        t_dur = t_off - t_on
        p_dur = p_off - p_on
        res["corr_onset"] = _safe_pearson_corr(t_on, p_on)
        res["corr_offset"] = _safe_pearson_corr(t_off, p_off)
        res["corr_dur"] = _safe_pearson_corr(t_dur, p_dur)
        res["corr"] = _safe_pearson_corr(
            np.concatenate([t_on, t_off]),
            np.concatenate([p_on, p_off]),
        )
        res["onset_median_error"] = float(np.median(on_e))
        res["offset_median_error"] = float(np.median(off_e))
        res["median_error"] = float(np.median(np.maximum(on_e, off_e)))
        res["onset_mae"] = float(np.mean(on_e))
        res["offset_mae"] = float(np.mean(off_e))
        res["true_dur_mean"] = float(np.mean(t_dur))
        res["pred_dur_mean"] = float(np.mean(p_dur))
    else:  # continuous_c5_phase
        t_dp = np.array([float(p.member_0.target_value) for p in pairs] + [float(p.member_1.target_value) for p in pairs], dtype=np.float64)
        p_dp = np.array([float(v) for v in preds0] + [float(v) for v in preds1], dtype=np.float64)
        pe = np.array([abs(float(wrap_pi(float(p_dp[i] - t_dp[i])))) for i in range(len(t_dp))], dtype=np.float64)
        res["corr_cos"] = _safe_pearson_corr(np.cos(t_dp), np.cos(p_dp))
        res["corr_sin"] = _safe_pearson_corr(np.sin(t_dp), np.sin(p_dp))
        res["corr"] = float(np.mean(np.cos(p_dp - t_dp)))
        res["median_error"] = float(np.median(pe))
        res["p90_error"] = float(np.quantile(pe, 0.90))
        res["mean_error"] = float(np.mean(pe))
        res["frac_le_pi_over_4"] = float(np.mean(pe <= (math.pi / 4.0)))

    if has_diag and (tok_valid_total > 0 or tok_branch_valid_total > 0):
        d_w = float(width)
        branch_denom = float(max(1, tok_branch_valid_total) * d_w)
        twin_denom = float(max(1, tok_valid_total) * d_w)
        rms_tok_c = math.sqrt(sq_tok_centered / branch_denom) if tok_branch_valid_total > 0 else 0.0
        rms_coord_c = math.sqrt(sq_coord_centered / branch_denom) if tok_branch_valid_total > 0 else 0.0
        res["ln_diagnostics"] = {
            "rms_centered_tok": rms_tok_c,
            "rms_centered_coord_scaled": rms_coord_c,
            "centered_branch_ratio_tok_over_coord": rms_tok_c / max(rms_coord_c, 1e-12),
            "pre_ln_centered_twin_diff_rms": math.sqrt(sq_pre_centered_diff / twin_denom) if tok_valid_total > 0 else 0.0,
            "post_ln_twin_diff_rms": math.sqrt(sq_post_ln_diff / twin_denom) if tok_valid_total > 0 else 0.0,
            "post_pool_twin_diff_rms": math.sqrt(sq_post_pool_diff / float(max(1, pool_elems_total))),
        }

    return res


def fit_and_eval_forensic_probe(
    *,
    endpoint: str,
    probe_kind: str,
    train_tokens: torch.Tensor,
    train_coords: torch.Tensor,
    train_mask: torch.Tensor,
    train_examples: Sequence[Phase1Example],
    eval_pairs: Sequence[Phase1TwinPair],
    eval_tokens_m0: torch.Tensor | SpectralRows,
    eval_tokens_m1: torch.Tensor | SpectralRows,
    eval_coords_m0: torch.Tensor,
    eval_coords_m1: torch.Tensor,
    eval_mask_m0: torch.Tensor,
    eval_mask_m1: torch.Tensor,
    extra_eval_slices: Mapping[str, tuple[Sequence[Phase1TwinPair], torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]] | None = None,
    epochs: int = 40,
    batch_size: int = 128,
    lr: float = 1e-3,
    weight_decay: float = 1e-2,
    seed: int = PHASE2_PROBE_FIT_SEED,
) -> dict[str, Any]:
    """Fit probe in FP32 and evaluate in both FP32 and BF16-cast (plus optional extra eval slices)."""
    probe, fit_meta = fit_forensic_probe(
        endpoint=endpoint,
        probe_kind=probe_kind,
        train_tokens=train_tokens,
        train_coords=train_coords,
        train_mask=train_mask,
        train_examples=train_examples,
        epochs=epochs,
        batch_size=batch_size,
        lr=lr,
        weight_decay=weight_decay,
        seed=seed,
    )
    use_coords = bool(fit_meta["use_coords"])

    eval_fp32 = evaluate_forensic_probe_on_pairs(
        endpoint=endpoint,
        probe=probe,
        use_coords=use_coords,
        pairs=eval_pairs,
        tokens_m0=eval_tokens_m0,
        tokens_m1=eval_tokens_m1,
        coords_m0=eval_coords_m0,
        coords_m1=eval_coords_m1,
        mask_m0=eval_mask_m0,
        mask_m1=eval_mask_m1,
    )
    eval_bf16 = evaluate_forensic_probe_on_pairs(
        endpoint=endpoint,
        probe=probe,
        use_coords=use_coords,
        pairs=eval_pairs,
        tokens_m0=eval_tokens_m0,
        tokens_m1=eval_tokens_m1,
        token_dtype=torch.bfloat16,
        coords_m0=eval_coords_m0,
        coords_m1=eval_coords_m1,
        mask_m0=eval_mask_m0,
        mask_m1=eval_mask_m1,
    )
    out: dict[str, Any] = {
        "fit": fit_meta,
        "fp32": eval_fp32,
        "bf16": eval_bf16,
    }
    if extra_eval_slices:
        extra_res: dict[str, Any] = {}
        for sname, (spairs, sm0, sm1, sc0, sc1, smk0, smk1) in extra_eval_slices.items():
            extra_res[sname] = {
                "fp32": evaluate_forensic_probe_on_pairs(
                    endpoint=endpoint,
                    probe=probe,
                    use_coords=use_coords,
                    pairs=spairs,
                    tokens_m0=sm0,
                    tokens_m1=sm1,
                    coords_m0=sc0,
                    coords_m1=sc1,
                    mask_m0=smk0,
                    mask_m1=smk1,
                ),
                "bf16": evaluate_forensic_probe_on_pairs(
                    endpoint=endpoint,
                    probe=probe,
                    use_coords=use_coords,
                    pairs=spairs,
                    tokens_m0=sm0.to(dtype=torch.bfloat16),
                    tokens_m1=sm1.to(dtype=torch.bfloat16),
                    coords_m0=sc0,
                    coords_m1=sc1,
                    mask_m0=smk0,
                    mask_m1=smk1,
                ),
            }
        out["extra_slices"] = extra_res
    return out


# ---------------------------------------------------------------------------
# Part (b): Twin-Diff, Conjugation & Backbone Intermediate Trace
# ---------------------------------------------------------------------------


@torch.no_grad()
def trace_relational_encoder_stages(
    encoder: ComplexRelationalEncoder,
    examples: Sequence[Phase1Example],
    *,
    batch_size: int = 64,
    verify_sample_parity: bool = True,
) -> dict[str, torch.Tensor]:
    """Trace stem, each CovariantAttentionBlock, and final q0 output h_out (exact parity)."""
    encoder.eval()
    n_ex = len(examples)
    bsz = _adjust_batch_size_for_shuffled(n_ex, batch_size)
    stage_names = ["stem", "block_0_local", "block_1_local", "block_2_global", "block_3_global"]
    acc: dict[str, dict[str, list[torch.Tensor]]] = {
        sn: {"z_re": [], "z_im": [], "e_re": [], "e_im": [], "r_inv": []} for sn in stage_names
    }
    h_chunks: list[torch.Tensor] = []

    for st in range(0, n_ex, bsz):
        sub = examples[st : st + bsz]
        bx = np.stack([ex.waveform for ex in sub], axis=0)
        bm = [ex.metadata for ex in sub]
        iq_t = _as_complex_page_tensor(bx, device=torch.device("cpu"))
        vs = torch.tensor(
            [max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in bm],
            dtype=torch.long,
        )

        x_clean, vmask, page_rms, pos_norm, local_norm, fs_info = encoder._prepare_inputs(
            iq_t.unsqueeze(1),
            valid_samples=vs.unsqueeze(1),
            metadata_pages=[[m] for m in bm],
        )
        cur_bsz, num_pages, _ = x_clean.shape
        n_pos = num_pages * NUM_RAW_TOKENS
        blocks = x_clean.reshape(cur_bsz, n_pos, SAMPLES_PER_RAW_TOKEN)
        block_vmask = vmask.reshape(cur_bsz, n_pos, SAMPLES_PER_RAW_TOKEN)
        patch_valid = block_vmask.any(dim=-1)

        mag = torch.abs(blocks)
        a_j = mag.amax(dim=-1)
        is_nonzero = (a_j > 0.0).float()
        safe_a = torch.where(a_j > 0.0, a_j, torch.ones_like(a_j)).unsqueeze(-1)
        safe_mag = torch.where(mag > 0.0, mag, torch.ones_like(mag))
        unit_phasor = torch.where(mag > 0.0, blocks / safe_mag, torch.zeros_like(blocks))
        comp_mag = torch.asinh(COMPAND_KAPPA * (mag / safe_a)) / ASINH_KAPPA
        u_phasor = unit_phasor * comp_mag

        page_rms_patch = page_rms.unsqueeze(-1).expand(cur_bsz, num_pages, NUM_RAW_TOKENS).reshape(cur_bsz, n_pos)
        safe_page_rms = page_rms_patch.clamp(min=1e-12).unsqueeze(-1)
        x_rel = blocks / safe_page_rms
        mag_rel = torch.abs(x_rel)
        safe_mag_rel = torch.where(mag_rel > 0.0, mag_rel, torch.ones_like(mag_rel))
        clamp_scale = torch.where(mag_rel > 0.0, mag_rel.clamp(max=1e3) / safe_mag_rel, torch.zeros_like(mag_rel))
        x_rel = x_rel * clamp_scale

        c_in_re = torch.cat([u_phasor.real, x_rel.real], dim=-1)
        c_in_im = torch.cat([u_phasor.imag, x_rel.imag], dim=-1)

        patch_vis_cnt = block_vmask.float().sum(dim=-1).clamp(min=1.0)
        patch_pow = (blocks.real.pow(2) + blocks.imag.pow(2)).sum(dim=-1) / patch_vis_cnt
        patch_rms = torch.sqrt(patch_pow.clamp(min=0.0))

        log_a = torch.where(a_j > 0.0, torch.log10(a_j.clamp(min=1e-30)), torch.full_like(a_j, RAW_GAIN_MIN))
        log_a_norm = (log_a + 3.0) / 9.0
        log_a_rel = torch.where(
            a_j > 0.0,
            torch.log10((a_j / page_rms_patch.clamp(min=1e-30)).clamp(min=1e-12)) / 6.0,
            torch.full_like(a_j, -2.0),
        )
        log_patch_rms = torch.where(
            patch_rms > 0.0,
            (torch.log10(patch_rms.clamp(min=1e-30)) + 3.0) / 9.0,
            torch.full_like(patch_rms, -1.0),
        )
        log_page_rms = torch.where(
            page_rms_patch > 0.0,
            (torch.log10(page_rms_patch.clamp(min=1e-30)) + 3.0) / 9.0,
            torch.full_like(page_rms_patch, -1.0),
        )
        valid_frac = block_vmask.float().mean(dim=-1)
        near_peak = (mag >= 0.999999 * safe_a) & (mag > 0.0)
        has_clip = (near_peak.sum(dim=-1) >= 3).float()
        fs_v_patch = fs_info[:, :, 0].unsqueeze(-1).expand(cur_bsz, num_pages, NUM_RAW_TOKENS).reshape(cur_bsz, n_pos)
        fs_l_patch = fs_info[:, :, 1].unsqueeze(-1).expand(cur_bsz, num_pages, NUM_RAW_TOKENS).reshape(cur_bsz, n_pos)
        page_idx_norm = torch.zeros((cur_bsz, n_pos), dtype=torch.float32)
        r_scalars = torch.stack(
            [
                log_a_norm,
                log_a_rel,
                log_patch_rms,
                log_page_rms,
                valid_frac,
                is_nonzero,
                has_clip,
                pos_norm,
                page_idx_norm,
                fs_v_patch,
                fs_l_patch,
            ],
            dim=-1,
        )
        vm_f = patch_valid.unsqueeze(-1).to(dtype=torch.float32)
        r_inv = encoder.real_stem(r_scalars) * vm_f
        z_re, z_im = encoder.complex_stem(c_in_re, c_in_im)
        z_re, z_im = encoder.stem_gate(z_re, z_im, r_inv)
        z_re = z_re * vm_f
        z_im = z_im * vm_f

        def _rec(sname: str, zr: torch.Tensor, zi: torch.Tensor, ri: torch.Tensor) -> None:
            ere, eim = compute_directed_complex_edges(
                (zr, zi),
                patch_valid,
                num_heads=encoder.num_heads,
                return_real_and_imag=True,
            )
            acc[sname]["z_re"].append(zr.detach().cpu())
            acc[sname]["z_im"].append(zi.detach().cpu())
            acc[sname]["e_re"].append(ere.detach().cpu())
            acc[sname]["e_im"].append(eim.detach().cpu())
            acc[sname]["r_inv"].append(ri.detach().cpu())

        _rec("stem", z_re, z_im, r_inv)
        for b_idx, blk in enumerate(encoder.blocks):
            z_re, z_im, r_inv = blk(z_re, z_im, r_inv, pos_norm, patch_valid)
            _rec(stage_names[1 + b_idx], z_re, z_im, r_inv)

        # Final q0 readout matching ComplexRelationalEncoder.forward exactly
        r_n = encoder.read_norm(r_inv)
        k_r = encoder.read_k(r_n)
        v_r = encoder.read_v(r_n)
        q_pages = encoder.q0.expand(cur_bsz, -1, -1)
        q_centers = encoder.query_region_centers
        q_scales = encoder.query_scale_idx / float(max(1, len(STFT_SCALES) - 1))
        sp_b = torch.ones((cur_bsz, NUM_SPEC_TOKENS, n_pos), dtype=torch.float32)
        j_local = local_norm.reshape(cur_bsz, n_pos)
        dp_local = q_centers.view(1, -1, 1) - j_local.unsqueeze(1)
        q_sc_b = q_scales.view(1, -1, 1).expand(cur_bsz, NUM_SPEC_TOKENS, n_pos)
        bias_feats = torch.stack([dp_local, dp_local.abs(), sp_b, q_sc_b], dim=-1)
        region_bias = encoder.region_bias_proj(bias_feats).squeeze(-1)
        logits = torch.matmul(q_pages, k_r.transpose(-1, -2)) / math.sqrt(float(encoder.c_real)) + region_bias
        k_mask = patch_valid.unsqueeze(1).expand(cur_bsz, NUM_SPEC_TOKENS, n_pos)
        has_any_valid = k_mask.any(dim=-1, keepdim=True)
        safe_logits = torch.where(k_mask, logits, torch.full_like(logits, -1e9))
        attn = torch.where(has_any_valid, torch.softmax(safe_logits, dim=-1), torch.zeros_like(safe_logits))
        pooled = torch.matmul(attn, v_r)
        raw_h = encoder.read_out(pooled)
        page_has_valid = patch_valid.reshape(cur_bsz, num_pages, NUM_RAW_TOKENS).any(dim=-1)
        page_active = page_has_valid & (page_rms > 1e-20)
        obs_active = page_active.any(dim=-1, keepdim=True).unsqueeze(-1)
        norms = raw_h.norm(dim=-1, keepdim=True)
        valid_norm = obs_active & (norms > 1e-12)
        h_unit = raw_h / norms.clamp(min=1e-12)
        sentinel = encoder.unit_sentinel.view(1, 1, encoder.d_rel).expand_as(h_unit)
        h_out = torch.where(valid_norm, h_unit, sentinel)

        if verify_sample_parity and st == 0:
            bb_ref = encoder.encode_backbone(iq_t.unsqueeze(1), valid_samples=vs.unsqueeze(1), metadata_pages=[[m] for m in bm])
            h_ref = encoder.forward(iq_t.unsqueeze(1), valid_samples=vs.unsqueeze(1), metadata_pages=[[m] for m in bm])
            if not (
                torch.allclose(z_re, bb_ref["z_re"], atol=1e-6, rtol=1e-6)
                and torch.allclose(z_im, bb_ref["z_im"], atol=1e-6, rtol=1e-6)
                and torch.allclose(r_inv, bb_ref["r_inv"], atol=1e-6, rtol=1e-6)
                and torch.allclose(h_out, h_ref, atol=1e-6, rtol=1e-6)
            ):
                raise AssertionError("Backbone trace deviated from ComplexRelationalEncoder reference")

        h_chunks.append(h_out.detach().cpu())

    out: dict[str, torch.Tensor] = {"h_out": torch.cat(h_chunks, dim=0)}
    for sn in stage_names:
        for k, chunks in acc[sn].items():
            out[f"{sn}.{k}"] = torch.cat(chunks, dim=0)
    return out


def _backbone_pair_rows(
    trace_a: Mapping[str, torch.Tensor],
    trace_b: Mapping[str, torch.Tensor],
) -> dict[str, Any]:
    """Compute per-stage L2 and relative-L2 differences between two traced example sets."""
    stage_names = ["stem", "block_0_local", "block_1_local", "block_2_global", "block_3_global"]
    stages: dict[str, Any] = {}
    for sn in stage_names:
        zr_a, zi_a = trace_a[f"{sn}.z_re"], trace_a[f"{sn}.z_im"]
        zr_b, zi_b = trace_b[f"{sn}.z_re"], trace_b[f"{sn}.z_im"]
        zc_diff = torch.sqrt((zr_a - zr_b).pow(2).flatten(1).sum(dim=-1) + (zi_a - zi_b).pow(2).flatten(1).sum(dim=-1))
        zc_norm = 0.5 * (
            torch.sqrt(zr_a.pow(2).flatten(1).sum(dim=-1) + zi_a.pow(2).flatten(1).sum(dim=-1))
            + torch.sqrt(zr_b.pow(2).flatten(1).sum(dim=-1) + zi_b.pow(2).flatten(1).sum(dim=-1))
        )

        ere_diff = (trace_a[f"{sn}.e_re"] - trace_b[f"{sn}.e_re"]).flatten(1).norm(dim=-1)
        ere_norm = 0.5 * (trace_a[f"{sn}.e_re"].flatten(1).norm(dim=-1) + trace_b[f"{sn}.e_re"].flatten(1).norm(dim=-1))

        eim_diff = (trace_a[f"{sn}.e_im"] - trace_b[f"{sn}.e_im"]).flatten(1).norm(dim=-1)
        eim_norm = 0.5 * (trace_a[f"{sn}.e_im"].flatten(1).norm(dim=-1) + trace_b[f"{sn}.e_im"].flatten(1).norm(dim=-1))

        rinv_diff = (trace_a[f"{sn}.r_inv"] - trace_b[f"{sn}.r_inv"]).flatten(1).norm(dim=-1)
        rinv_norm = 0.5 * (trace_a[f"{sn}.r_inv"].flatten(1).norm(dim=-1) + trace_b[f"{sn}.r_inv"].flatten(1).norm(dim=-1))

        stages[sn] = {
            "z_c_l2": zc_diff.numpy(),
            "z_c_rel": (zc_diff / zc_norm.clamp(min=1e-12)).numpy(),
            "e_re_l2": ere_diff.numpy(),
            "e_re_rel": (ere_diff / ere_norm.clamp(min=1e-12)).numpy(),
            "e_im_l2": eim_diff.numpy(),
            "e_im_rel": (eim_diff / eim_norm.clamp(min=1e-12)).numpy(),
            "r_inv_l2": rinv_diff.numpy(),
            "r_inv_rel": (rinv_diff / rinv_norm.clamp(min=1e-12)).numpy(),
        }

    h_diff = (trace_a["h_out"] - trace_b["h_out"]).flatten(1).norm(dim=-1)
    stages["h_out"] = {
        "h_l2": h_diff.numpy(),
        "h_cos_dist": _cosine_distance_rows(trace_a["h_out"], trace_b["h_out"]),
    }
    return stages


def _summarize_trace_chunks(chunks):
    return {stage: {metric: summarize_array(np.concatenate([c[stage][metric] for c in chunks]))
                    for metric in chunks[0][stage]} for stage in chunks[0]}


def summarize_backbone_pair_diffs(trace_a, trace_b):
    return _summarize_trace_chunks([_backbone_pair_rows(trace_a, trace_b)])


def _trace_c5(encoder, m0, m1, conj, batch_size):
    twins, conjugates = [], []
    step = min(16, batch_size)
    for st in range(0, len(m0), step):
        def trace(exs, verify=False):
            return trace_relational_encoder_stages(encoder, exs[st:st+step], batch_size=step,
                                                   verify_sample_parity=verify)
        base = trace(m0, st == 0)
        twins.append(_backbone_pair_rows(base, trace(m1)))
        conjugates.append(_backbone_pair_rows(base, trace(conj)))
        del base
    return _summarize_trace_chunks(twins), _summarize_trace_chunks(conjugates)


@torch.no_grad()
def compute_r_scalars_twin_diffs(examples_m0: Sequence[Phase1Example], examples_m1: Sequence[Phase1Example]) -> dict[str, Any]:
    """Compute input r_scalars twin differences (channel 0..3 amplitude stats vs spatial)."""
    enc = ComplexRelationalEncoder(d_rel=192)
    def _r_scalars(exs: Sequence[Phase1Example]) -> torch.Tensor:
        bx = np.stack([ex.waveform for ex in exs], axis=0)
        bm = [ex.metadata for ex in exs]
        iq_t = _as_complex_page_tensor(bx, device=torch.device("cpu"))
        vs = torch.tensor([max(0, min(PAGE_SAMPLES, int(m.valid_samples))) for m in bm], dtype=torch.long)
        x_clean, vmask, page_rms, pos_norm, _, fs_info = enc._prepare_inputs(
            iq_t.unsqueeze(1), valid_samples=vs.unsqueeze(1), metadata_pages=[[m] for m in bm]
        )
        bsz, num_pages, _ = x_clean.shape
        n_pos = num_pages * NUM_RAW_TOKENS
        blocks = x_clean.reshape(bsz, n_pos, SAMPLES_PER_RAW_TOKEN)
        block_vmask = vmask.reshape(bsz, n_pos, SAMPLES_PER_RAW_TOKEN)
        mag = torch.abs(blocks)
        a_j = mag.amax(dim=-1)
        is_nonzero = (a_j > 0.0).float()
        safe_a = torch.where(a_j > 0.0, a_j, torch.ones_like(a_j)).unsqueeze(-1)
        page_rms_patch = page_rms.unsqueeze(-1).expand(bsz, num_pages, NUM_RAW_TOKENS).reshape(bsz, n_pos)
        patch_vis_cnt = block_vmask.float().sum(dim=-1).clamp(min=1.0)
        patch_pow = (blocks.real.pow(2) + blocks.imag.pow(2)).sum(dim=-1) / patch_vis_cnt
        patch_rms = torch.sqrt(patch_pow.clamp(min=0.0))
        log_a = torch.where(a_j > 0.0, torch.log10(a_j.clamp(min=1e-30)), torch.full_like(a_j, RAW_GAIN_MIN))
        log_a_norm = (log_a + 3.0) / 9.0
        log_a_rel = torch.where(
            a_j > 0.0,
            torch.log10((a_j / page_rms_patch.clamp(min=1e-30)).clamp(min=1e-12)) / 6.0,
            torch.full_like(a_j, -2.0),
        )
        log_patch_rms = torch.where(
            patch_rms > 0.0,
            (torch.log10(patch_rms.clamp(min=1e-30)) + 3.0) / 9.0,
            torch.full_like(patch_rms, -1.0),
        )
        log_page_rms = torch.where(
            page_rms_patch > 0.0,
            (torch.log10(page_rms_patch.clamp(min=1e-30)) + 3.0) / 9.0,
            torch.full_like(page_rms_patch, -1.0),
        )
        valid_frac = block_vmask.float().mean(dim=-1)
        near_peak = (mag >= 0.999999 * safe_a) & (mag > 0.0)
        has_clip = (near_peak.sum(dim=-1) >= 3).float()
        fs_v_patch = fs_info[:, :, 0].unsqueeze(-1).expand(bsz, num_pages, NUM_RAW_TOKENS).reshape(bsz, n_pos)
        fs_l_patch = fs_info[:, :, 1].unsqueeze(-1).expand(bsz, num_pages, NUM_RAW_TOKENS).reshape(bsz, n_pos)
        page_idx_norm = torch.zeros((bsz, n_pos), dtype=torch.float32)
        return torch.stack(
            [
                log_a_norm, log_a_rel, log_patch_rms, log_page_rms,
                valid_frac, is_nonzero, has_clip, pos_norm, page_idx_norm, fs_v_patch, fs_l_patch,
            ],
            dim=-1,
        )

    r0, r1 = (torch.cat([_r_scalars(exs[i:i+32]) for i in range(0, len(exs), 32)])
              for exs in (examples_m0, examples_m1))
    diff = r0 - r1
    return {
        "total_l2": summarize_array(diff.flatten(1).norm(dim=-1).numpy()),
        "log_a_norm_l2": summarize_array(diff[:, :, 0].norm(dim=-1).numpy()),
        "log_a_rel_l2": summarize_array(diff[:, :, 1].norm(dim=-1).numpy()),
        "log_patch_rms_l2": summarize_array(diff[:, :, 2].norm(dim=-1).numpy()),
        "log_page_rms_l2": summarize_array(diff[:, :, 3].norm(dim=-1).numpy()),
    }


def compute_twin_diff_metrics(
    h0: torch.Tensor,
    h1: torch.Tensor,
    eqr0: torch.Tensor | SpectralRows,
    eqr1: torch.Tensor | SpectralRows,
    *,
    erel0: torch.Tensor | SpectralRows | None = None,
    erel1: torch.Tensor | SpectralRows | None = None,
    beta_s: float | None = None,
    rho: float = 0.0,
) -> dict[str, Any]:
    """Compute twin L2, per-slot max L2, cosine distance, and mixing identity verification."""
    chunks = []
    for st in range(0, len(h0), 32):
        sl = slice(st, st+32)
        hd = h0[sl] - h1[sl]
        chunk = {
            "h_l2": hd.flatten(1).norm(dim=-1).numpy(),
            "h_slot_max_l2": hd.norm(dim=-1).max(dim=-1).values.numpy(),
            "h_cos_dist": _cosine_distance_rows(h0[sl], h1[sl]),
            "e_spec_qr_l2": (eqr0[sl] - eqr1[sl]).flatten(1).norm(dim=-1).numpy(),
        }
        if erel0 is not None and erel1 is not None:
            r0, r1 = erel0[sl], erel1[sl]
            chunk["e_spec_rel_l2"] = (r0-r1).flatten(1).norm(dim=-1).numpy()
            chunk["e_spec_rel_cos_dist"] = _cosine_distance_rows(r0, r1)
        chunks.append(chunk)
    rows = {k: np.concatenate([c[k] for c in chunks]) for k in chunks[0]}
    out = {k: summarize_array(v) for k, v in rows.items()}
    if "e_spec_rel_l2" in rows:
        erel_diff = rows["e_spec_rel_l2"]
        h_diff, eqr_diff = rows["h_l2"], rows["e_spec_qr_l2"]
        if beta_s is not None and rho > 0.0 and float(np.max(eqr_diff)) < 1e-6:
            expected_erel_diff = float(beta_s) * float(rho) * h_diff
            abs_err = np.abs(erel_diff - expected_erel_diff)
            rel_err = abs_err / np.maximum(expected_erel_diff, 1e-12)
            out["mixing_identity_check"] = {
                "beta_s": float(beta_s),
                "rho": float(rho),
                "max_abs_diff": float(np.max(abs_err)),
                "max_rel_diff": float(np.max(rel_err)),
                "passed": bool(np.max(abs_err) < 1e-4),
            }
    return out


# ---------------------------------------------------------------------------
# Full CPU Forensics Runner
# ---------------------------------------------------------------------------


def _build_conj_examples(examples: Sequence[Phase1Example]) -> list[Phase1Example]:
    return [
        Phase1Example(
            example_id=f"{ex.example_id}_conj",
            split=ex.split,
            endpoint=ex.endpoint,
            parent_group_id=ex.parent_group_id,
            stratum_id=ex.stratum_id,
            template_id=ex.template_id,
            waveform=np.conj(ex.waveform).astype(np.complex64),
            metadata=ex.metadata,
            pair_id=ex.pair_id,
            member_index=ex.member_index,
            polarity=ex.polarity,
            query_intervals=ex.query_intervals,
            target_value=ex.target_value,
            param_signature=ex.param_signature,
        )
        for ex in examples
    ]


def run_phase2_cpu_forensics(
    *,
    stage14b_ckpt: Path | str | None = None,
    expected_stage14b_sha256: str | None = STAGE14B_FULL_SHA256,
    ckpt_dir: Path | str | None = None,
    output_path: Path | str = "research/stage14_open_signal/results_phase2/phase2_step12_cpu_forensics.json",
    repo_root: Path | str | None = None,
    train_split: str = "phase2_probe_train",
    eval_split: str = "phase2_promotion",
    num_train_pairs: int = 2048,
    num_eval_pairs: int = 512,
    epochs: int = 40,
    batch_size: int = 128,
    extract_batch_size: int = 64,
    lr: float = 1e-3,
    weight_decay: float = 1e-2,
    probe_fit_seed: int = PHASE2_PROBE_FIT_SEED,
    verbose: bool = True,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    torch.set_num_threads(min(4, torch.get_num_threads()))

    rr = Path(repo_root).resolve() if repo_root is not None else Path(__file__).resolve().parents[2]
    cache_root = default_external_cache_dir()
    s14b_path = Path(stage14b_ckpt) if (stage14b_ckpt is not None and str(stage14b_ckpt).strip()) else (cache_root / "checkpoints" / "stage14b" / "stage14b_full_final.pt")
    p2_dir = Path(ckpt_dir) if (ckpt_dir is not None and str(ckpt_dir).strip()) else (cache_root / "checkpoints" / "phase2_ssl")
    exp_sha = str(expected_stage14b_sha256).strip() if expected_stage14b_sha256 else None

    if verbose:
        print(f"[FORENSICS] Loading all 6 Phase 2 checkpoints on CPU...", flush=True)
    loaded_arms: dict[str, tuple[Phase2ProtectedRelationalFrontend, ReversibleIQFrontend, dict[str, Any]]] = {}
    for arm_name in ALL_FORENSIC_ARMS:
        cand_p = p2_dir / ARM_CKPT_FILENAMES[arm_name]
        fe, qr_fe, meta = load_phase2_candidate_checkpoint(
            cand_p,
            stage14b_ckpt=s14b_path,
            expected_stage14b_sha256=exp_sha,
            device="cpu",
        )
        loaded_arms[arm_name] = (fe, qr_fe, meta)

    qr_fe_ref = loaded_arms["qr_rho0"][1]
    beta_s_val = float(qr_fe_ref.spec_proj.beta.detach().cpu().item())

    # Verify qr_rho0 and shuffled_mismatch share exact relational_encoder weights
    qr_enc_sd = loaded_arms["qr_rho0"][0].relational_encoder.state_dict()
    shuf_enc_sd = loaded_arms["shuffled_mismatch"][0].relational_encoder.state_dict()
    qr_equals_shuf_enc = all(torch.equal(v, shuf_enc_sd[k]) for k, v in qr_enc_sd.items())

    probe_arms = ("qr_rho0", "global_recon_only", "global_recon_plus_op")
    direct_readout_results: dict[str, Any] = {ep: {"h_space": {}, "e_spec_space": {}} for ep in PHASE1_ENDPOINTS}
    twin_diff_results: dict[str, Any] = {}
    c5_chirality_details: dict[str, Any] = {}
    c5_backbone_traces: dict[str, Any] = {}
    freq_energy_metrics: dict[str, Any] = {}
    amp_r_scalar_metrics: dict[str, Any] = {}
    coords_leak_checks: dict[str, bool] = {}

    fe_pow_chk = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="power_only", seed=14001).eval()
    fe_meta_chk = ReversibleIQFrontend(hidden_size=320, beta_init=0.655775, ablation_mode="meta_only", seed=14001).eval()

    for ep in PHASE1_ENDPOINTS:
        ep_t0 = time.perf_counter()
        if verbose:
            print(f"[FORENSICS] === Endpoint: {ep} (train={num_train_pairs}p, eval={num_eval_pairs}p) ===", flush=True)

        tr_suite = generate_phase2_endpoint_suite(
            ep,
            split=train_split,
            num_pairs=num_train_pairs,
            fe_power_check=fe_pow_chk if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta_chk if ep == "onset_and_offset" else None,
        )
        ev_suite = generate_phase2_endpoint_suite(
            ep,
            split=eval_split,
            num_pairs=num_eval_pairs,
            fe_power_check=fe_pow_chk if ep == "continuous_c5_phase" else None,
            fe_meta_check=fe_meta_chk if ep == "onset_and_offset" else None,
        )

        tr_exs = [p.member_0 for p in tr_suite.pairs] + [p.member_1 for p in tr_suite.pairs]
        ev_m0 = [p.member_0 for p in ev_suite.pairs]
        ev_m1 = [p.member_1 for p in ev_suite.pairs]

        # Extract legacy spectral representations once per endpoint
        tr_leg = extract_legacy_spectral_suite(
            qr_fe_ref,
            [p.member_0 for p in tr_suite.pairs],
            [p.member_1 for p in tr_suite.pairs],
            endpoint=ep,
            batch_size=extract_batch_size,
            verify_sample_parity=True,
        )
        ev_leg = extract_legacy_spectral_suite(
            qr_fe_ref,
            ev_m0,
            ev_m1,
            endpoint=ep,
            batch_size=extract_batch_size,
            verify_sample_parity=True,
        )
        coords_leak_checks[ep] = bool(tr_leg.coords_10_14_zero_leak_ok and ev_leg.coords_10_14_zero_leak_ok)

        tr_eqr = SpectralRows(torch.cat([tr_leg.spec_feats_m0, tr_leg.spec_feats_m1]), tr_leg.q, tr_leg.beta,
                              qr_blocks=tr_leg.rows(0).qr_blocks + tr_leg.rows(1).qr_blocks)
        tr_coords = torch.cat([tr_leg.coords_m0, tr_leg.coords_m1], dim=0)
        tr_mask = torch.cat([tr_leg.mask_m0, tr_leg.mask_m1], dim=0)

        del tr_leg

        # Optional same-regime in-distribution slice for onset_and_offset
        indist_suite: Phase1EndpointSuite | None = None
        indist_leg: ExtractedSuiteFeatures | None = None
        if ep == "onset_and_offset":
            indist_suite = generate_phase2_endpoint_suite(
                ep,
                split=train_split,
                num_pairs=num_eval_pairs,
                seed=PHASE2_PROBE_TRAIN_SEED_BASE + 500,
                fe_meta_check=fe_meta_chk,
            )
            tr_sigs = {ex.param_signature for ex in tr_exs}
            indist_sigs = {p.member_0.param_signature for p in indist_suite.pairs} | {p.member_1.param_signature for p in indist_suite.pairs}
            if tr_sigs & indist_sigs:
                raise AssertionError("onset_and_offset in-dist slice overlapped with train param_signatures")
            indist_leg = extract_legacy_spectral_suite(
                qr_fe_ref,
                [p.member_0 for p in indist_suite.pairs],
                [p.member_1 for p in indist_suite.pairs],
                endpoint=ep,
                batch_size=extract_batch_size,
                verify_sample_parity=False,
            )

        if ep == "amplitude_ordering":
            amp_r_scalar_metrics["amplitude_ordering"] = compute_r_scalars_twin_diffs(ev_m0, ev_m1)
        elif ep == "continuous_c5_phase":
            amp_r_scalar_metrics["continuous_c5_phase"] = compute_r_scalars_twin_diffs(ev_m0, ev_m1)

        ev_q0, ev_q1 = ev_leg.rows(0), ev_leg.rows(1)

        def fit_spectral(train, eval0, eval1, kinds):
            if verbose:
                print(f"[FORENSICS]   Fitting {kinds} (rho={train.rho}) on {ep}...", flush=True)
            with (train.cached_probe_rows() as cached, eval0.cached_probe_rows() as cached0,
                  eval1.cached_probe_rows() as cached1):
                return {kind: fit_and_eval_forensic_probe(
                    endpoint=ep, probe_kind=kind, train_tokens=cached,
                    train_coords=tr_coords, train_mask=tr_mask, train_examples=tr_exs,
                    eval_pairs=ev_suite.pairs, eval_tokens_m0=cached0, eval_tokens_m1=cached1,
                    eval_coords_m0=ev_leg.coords_m0, eval_coords_m1=ev_leg.coords_m1,
                    eval_mask_m0=ev_leg.mask_m0, eval_mask_m1=ev_leg.mask_m1,
                    epochs=epochs, batch_size=batch_size, lr=lr, weight_decay=weight_decay,
                    seed=probe_fit_seed) for kind in kinds}

        spec_out = direct_readout_results[ep]["e_spec_space"]
        kinds = ["spec_linear", "spec_shallow_with_coords"]
        if ep == "amplitude_ordering":
            kinds.append("spec_interval_linear")
        if ep in ("amplitude_ordering", "open_signed_frequency"):
            spec_out["e_spec_qr"] = fit_spectral(tr_eqr, ev_q0, ev_q1, kinds)

        # Extract h across the 3 encoder arms (qr_rho0 untrained encoder, global_recon_only, global_recon_plus_op)
        ev_h_cache: dict[str, tuple[torch.Tensor, torch.Tensor]] = {}
        for arm_name in probe_arms:
            fe_arm = loaded_arms[arm_name][0]
            if verbose:
                print(f"[FORENSICS]   Extracting h for {arm_name} on {ep}...", flush=True)
            tr_h = extract_relational_h_for_examples(
                fe_arm,
                tr_exs,
                force_encoder_if_rho0=True,
                batch_size=extract_batch_size,
                verify_sample_parity=True,
            )
            ev_h0 = extract_relational_h_for_examples(
                fe_arm,
                ev_m0,
                force_encoder_if_rho0=True,
                batch_size=extract_batch_size,
                verify_sample_parity=True,
            )
            ev_h1 = extract_relational_h_for_examples(
                fe_arm,
                ev_m1,
                force_encoder_if_rho0=True,
                batch_size=extract_batch_size,
                verify_sample_parity=True,
            )
            ev_h_cache[arm_name] = (ev_h0, ev_h1)

            extra_slices = None
            if ep == "onset_and_offset" and indist_suite is not None and indist_leg is not None:
                in_m0 = [p.member_0 for p in indist_suite.pairs]
                in_m1 = [p.member_1 for p in indist_suite.pairs]
                in_h0 = extract_relational_h_for_examples(
                    fe_arm, in_m0, force_encoder_if_rho0=True, batch_size=extract_batch_size, verify_sample_parity=False
                )
                in_h1 = extract_relational_h_for_examples(
                    fe_arm, in_m1, force_encoder_if_rho0=True, batch_size=extract_batch_size, verify_sample_parity=False
                )
                extra_slices = {
                    "in_dist_same_regime": (
                        indist_suite.pairs,
                        in_h0,
                        in_h1,
                        indist_leg.coords_m0,
                        indist_leg.coords_m1,
                        indist_leg.mask_m0,
                        indist_leg.mask_m1,
                    )
                }

            arm_h_probes: dict[str, Any] = {}
            for pk in ("h_linear", "h_mlp", "h_shallow_with_coords", "h_shallow_no_coords"):
                arm_h_probes[pk] = fit_and_eval_forensic_probe(
                    endpoint=ep,
                    probe_kind=pk,
                    train_tokens=tr_h,
                    train_coords=tr_coords,
                    train_mask=tr_mask,
                    train_examples=tr_exs,
                    eval_pairs=ev_suite.pairs,
                    eval_tokens_m0=ev_h0,
                    eval_tokens_m1=ev_h1,
                    eval_coords_m0=ev_leg.coords_m0,
                    eval_coords_m1=ev_leg.coords_m1,
                    eval_mask_m0=ev_leg.mask_m0,
                    eval_mask_m1=ev_leg.mask_m1,
                    extra_eval_slices=extra_slices,
                    epochs=epochs,
                    batch_size=batch_size,
                    lr=lr,
                    weight_decay=weight_decay,
                    seed=probe_fit_seed,
                )
            direct_readout_results[ep]["h_space"][arm_name] = arm_h_probes

            # e_spec_rel probes for trained rho=0.5 arms on open_signed_frequency & amplitude_ordering
            if arm_name != "qr_rho0" and ep in ("open_signed_frequency", "amplitude_ordering"):
                if verbose:
                    print(f"[FORENSICS]   Fitting e_spec_rel probes for {arm_name} on {ep}...", flush=True)
                spec_out[f"e_spec_rel_{arm_name}"] = fit_spectral(
                    tr_eqr.mixed(fe_arm, tr_h), ev_q0.mixed(fe_arm, ev_h0),
                    ev_q1.mixed(fe_arm, ev_h1), kinds)

            del tr_h
            gc.collect()

        # Also evaluate const_nuisance e_spec_rel on open_signed_frequency to confirm -12pp nuisance drop directly on 24x2560
        if ep == "open_signed_frequency":
            fe_const = loaded_arms["const_nuisance"][0]
            h_const_tr = extract_relational_h_for_examples(fe_const, tr_exs, batch_size=extract_batch_size, verify_sample_parity=False)
            h_const_ev0 = extract_relational_h_for_examples(fe_const, ev_m0, batch_size=extract_batch_size, verify_sample_parity=False)
            h_const_ev1 = extract_relational_h_for_examples(fe_const, ev_m1, batch_size=extract_batch_size, verify_sample_parity=False)
            spec_out["e_spec_rel_const_nuisance"] = fit_spectral(
                tr_eqr.mixed(fe_const, h_const_tr), ev_q0.mixed(fe_const, h_const_ev0),
                ev_q1.mixed(fe_const, h_const_ev1), ["spec_shallow_with_coords"])
            del h_const_tr, h_const_ev0, h_const_ev1

        del tr_eqr, tr_exs, tr_suite
        # Part (b) Twin-Diff Norms across ALL 6 arms on eval_split
        ep_twins: dict[str, Any] = {}
        conj_m0 = _build_conj_examples(ev_m0) if ep == "continuous_c5_phase" else None
        conj_leg = (
            extract_legacy_spectral_suite(
                qr_fe_ref, ev_m0, conj_m0, endpoint=ep, batch_size=extract_batch_size, verify_sample_parity=False
            )
            if conj_m0 is not None
            else None
        )

        for arm_name in ALL_FORENSIC_ARMS:
            fe_arm = loaded_arms[arm_name][0]
            if arm_name in ev_h_cache:
                h0, h1 = ev_h_cache[arm_name]
            else:
                h0 = extract_relational_h_for_examples(
                    fe_arm, ev_m0, force_encoder_if_rho0=True, batch_size=extract_batch_size, verify_sample_parity=True
                )
                h1 = extract_relational_h_for_examples(
                    fe_arm, ev_m1, force_encoder_if_rho0=True, batch_size=extract_batch_size, verify_sample_parity=True
                )

            if float(fe_arm.rho) > 0.0:
                erel0 = ev_q0.mixed(fe_arm, h0)
                erel1 = ev_q1.mixed(fe_arm, h1)
            else:
                erel0 = None
                erel1 = None

            ep_twins[arm_name] = compute_twin_diff_metrics(
                h0,
                h1,
                ev_q0, ev_q1,
                erel0=erel0,
                erel1=erel1,
                beta_s=beta_s_val,
                rho=float(fe_arm.rho),
            )

            # Part (c) Anomaly 2 spectral energy & SNR breakdown on open_signed_frequency
            if ep == "open_signed_frequency" and float(fe_arm.rho) > 0.0 and erel0 is not None and erel1 is not None:
                a_coeff = math.sqrt(1.0 - float(fe_arm.rho) ** 2)
                norms = []
                for qr, rel in ((ev_q0, erel0), (ev_q1, erel1)):
                    for st in range(0, qr.shape[0], 32):
                        sl = slice(st, st+32)
                        injection = rel.rho * rel.beta * F.linear(rel.h[sl], rel.u)
                        norms.append([x.flatten(1).norm(dim=-1).numpy()
                                      for x in (qr[sl], injection, rel[sl])])
                eqr_l2, orth_inj_l2, erel_l2 = map(np.concatenate, zip(*norms))
                sig_retained_l2 = a_coeff * eqr_l2
                sig_pow = sig_retained_l2 ** 2
                orth_pow = orth_inj_l2 ** 2
                tot_pow = np.maximum(erel_l2 ** 2, 1e-12)
                freq_energy_metrics[arm_name] = {
                    "rho": float(fe_arm.rho),
                    "a_spectral_scale": float(a_coeff),
                    "a_squared_energy_retention": float(a_coeff * a_coeff),
                    "rho_squared_orth_injection": float(fe_arm.rho ** 2),
                    "beta_s": float(beta_s_val),
                    "theoretical_orth_inj_l2": float(fe_arm.rho) * beta_s_val * math.sqrt(float(NUM_SPEC_TOKENS)),
                    "e_spec_qr_l2": summarize_array(eqr_l2),
                    "a_e_spec_qr_l2": summarize_array(sig_retained_l2),
                    "orth_inj_l2": summarize_array(orth_inj_l2),
                    "e_spec_rel_l2": summarize_array(erel_l2),
                    "retained_energy_fraction": summarize_array(sig_pow / tot_pow),
                    "orth_energy_fraction": summarize_array(orth_pow / tot_pow),
                    "snr_signal_over_orth_pow": summarize_array(sig_pow / np.maximum(orth_pow, 1e-12)),
                }

            # Part (b) Continuous C5 Conjugation & Backbone Intermediates
            if ep == "continuous_c5_phase" and conj_m0 is not None and conj_leg is not None:
                hc0 = h0
                hc1 = extract_relational_h_for_examples(
                    fe_arm, conj_m0, force_encoder_if_rho0=True, batch_size=extract_batch_size, verify_sample_parity=False
                )
                erel_c0 = conj_leg.rows(0).mixed(fe_arm, hc0) if float(fe_arm.rho) > 0.0 else None
                erel_c1 = conj_leg.rows(1).mixed(fe_arm, hc1) if float(fe_arm.rho) > 0.0 else None
                c5_chirality_details[arm_name] = {
                    "twin": ep_twins[arm_name],
                    "conjugation_z_vs_conj_z": compute_twin_diff_metrics(
                        hc0,
                        hc1,
                        conj_leg.rows(0),
                        conj_leg.rows(1),
                        erel0=erel_c0,
                        erel1=erel_c1,
                        beta_s=beta_s_val,
                        rho=float(fe_arm.rho),
                    ),
                }
                if arm_name in probe_arms:
                    if verbose:
                        print(f"[FORENSICS]   Tracing C5 backbone intermediates for {arm_name}...", flush=True)
                    twins, conjugates = _trace_c5(fe_arm.relational_encoder, ev_m0, ev_m1,
                                                  conj_m0, extract_batch_size)
                    block_alphas = [
                        {
                            "block_idx": b_i,
                            "is_local": bool(blk.is_local),
                            "alpha_re": [round(float(v), 6) for v in blk.alpha_re.detach().reshape(-1).tolist()],
                            "alpha_im": [round(float(v), 6) for v in blk.alpha_im.detach().reshape(-1).tolist()],
                        }
                        for b_i, blk in enumerate(fe_arm.relational_encoder.blocks)
                    ]
                    c5_backbone_traces[arm_name] = {
                        "twin_stages": twins,
                        "conjugation_stages": conjugates,
                        "block_hermitian_alphas": block_alphas,
                    }

        twin_diff_results[ep] = ep_twins
        if verbose:
            print(f"[FORENSICS] === Completed {ep} in {time.perf_counter() - ep_t0:.1f}s ===", flush=True)
        gc.collect()

    # Synthesize Part (c) Anomaly Attributions
    anom1 = {
        "step12_observed": {
            "qr_rho0_linear_bf16": 0.86328125,
            "global_recon_only_linear_bf16": 0.9921875,
            "global_recon_plus_op_linear_bf16": 0.82421875,
            "all_arms_shallow_bf16": 0.0,
        },
        "r_scalars_twin_diff": amp_r_scalar_metrics,
        "h_twin_l2_by_arm": {a: twin_diff_results["amplitude_ordering"][a]["h_l2"] for a in ALL_FORENSIC_ARMS},
        "direct_h_readouts": direct_readout_results["amplitude_ordering"]["h_space"],
        "direct_spec_readouts": direct_readout_results["amplitude_ordering"]["e_spec_space"],
    }
    anom2 = {
        "step12_observed": {
            "qr_rho0_shallow_bf16": 0.939453125,
            "const_nuisance_shallow_bf16": 0.818359375,
            "rand_nuisance_shallow_bf16": 0.78125,
            "shuffled_mismatch_shallow_bf16": 0.798828125,
            "global_recon_only_shallow_bf16": 0.814453125,
            "global_recon_plus_op_shallow_bf16": 0.822265625,
        },
        "spectral_energy_and_snr_partition": freq_energy_metrics,
        "h_twin_l2_by_arm": {a: twin_diff_results["open_signed_frequency"][a]["h_l2"] for a in ALL_FORENSIC_ARMS},
        "direct_h_readouts": direct_readout_results["open_signed_frequency"]["h_space"],
        "direct_spec_readouts": direct_readout_results["open_signed_frequency"]["e_spec_space"],
    }

    report: dict[str, Any] = {
        "schema": "phase2_step12_cpu_forensics_v1",
        "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "wall_time_s": round(time.perf_counter() - t0, 3),
        "device": "cpu",
        "gpu_spend_usd": 0.0,
        "train_split": train_split,
        "eval_split": eval_split,
        "num_train_pairs": int(num_train_pairs),
        "num_eval_pairs": int(num_eval_pairs),
        "probe_fit_seed": int(probe_fit_seed),
        "epochs": int(epochs),
        "batch_size": int(batch_size),
        "stage14b_sha256": str(loaded_arms["qr_rho0"][2]["stage14b_info"].get("sha256", exp_sha or "")),
        "qr_rho0_equals_shuffled_mismatch_encoder": bool(qr_equals_shuf_enc),
        "coords_10_14_zero_leak_checks": coords_leak_checks,
        "checkpoints": {
            arm_name: {
                "filename": ARM_CKPT_FILENAMES[arm_name],
                "rho": float(loaded_arms[arm_name][2]["rho"]),
                "lane_mode": str(loaded_arms[arm_name][2]["lane_mode"]),
                "encoder_mode": str(loaded_arms[arm_name][2]["encoder_mode"]),
                "orth_passed": bool(loaded_arms[arm_name][2]["orthogonality"]["passed"]),
            }
            for arm_name in ALL_FORENSIC_ARMS
        },
        "part_a_direct_h_and_spec_readouts": direct_readout_results,
        "part_b_twin_diff_norms_all_endpoints": twin_diff_results,
        "part_b_c5_chirality_and_conjugation": c5_chirality_details,
        "part_b_c5_backbone_intermediate_traces": c5_backbone_traces,
        "part_c_anomaly_attributions": {
            "anomaly_1_amplitude_ordering": anom1,
            "anomaly_2_open_signed_frequency": anom2,
        },
    }

    out_p = Path(output_path)
    if not out_p.is_absolute():
        out_p = rr / out_p
    out_p.parent.mkdir(parents=True, exist_ok=True)
    report["output_path_rel"] = repo_rel_posix(out_p, rr)
    write_phase1_sanitized_json(out_p, report)
    if verbose:
        print(f"[FORENSICS] Wrote sanitized report to {report['output_path_rel']} in {report['wall_time_s']}s", flush=True)
    return _sanitize_obj(report)


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="Phase 2 Step 12 Zero-GPU CPU Forensics")
    ap.add_argument("--stage14b-ckpt", type=str, default="")
    ap.add_argument("--expected-stage14b-sha256", type=str, default=STAGE14B_FULL_SHA256)
    ap.add_argument("--ckpt-dir", type=str, default="")
    ap.add_argument(
        "--output-path",
        type=str,
        default="research/stage14_open_signal/results_phase2/phase2_step12_cpu_forensics.json",
    )
    ap.add_argument("--repo-root", type=str, default=str(Path(__file__).resolve().parents[2]))
    ap.add_argument("--num-train-pairs", type=int, default=2048)
    ap.add_argument("--num-eval-pairs", type=int, default=512)
    ap.add_argument("--epochs", type=int, default=40)
    ap.add_argument("--batch-size", type=int, default=128)
    ap.add_argument("--extract-batch-size", type=int, default=64)
    ap.add_argument("--lr", type=float, default=1e-3)
    ap.add_argument("--weight-decay", type=float, default=1e-2)
    ap.add_argument("--cpu-smoke", action="store_true", help="Run fast small-scale CPU smoke check")
    ap.add_argument("--quiet", action="store_true")
    return ap


def main(argv: Sequence[str] | None = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)
    is_smoke = bool(args.cpu_smoke)
    num_train = min(int(args.num_train_pairs), 16) if is_smoke else int(args.num_train_pairs)
    num_eval = min(int(args.num_eval_pairs), 16) if is_smoke else int(args.num_eval_pairs)
    epochs = min(int(args.epochs), 3) if is_smoke else int(args.epochs)
    bsz = min(int(args.batch_size), 16) if is_smoke else int(args.batch_size)
    ex_bsz = min(int(args.extract_batch_size), 16) if is_smoke else int(args.extract_batch_size)

    run_phase2_cpu_forensics(
        stage14b_ckpt=(str(args.stage14b_ckpt).strip() or None),
        expected_stage14b_sha256=(str(args.expected_stage14b_sha256).strip() or None),
        ckpt_dir=(str(args.ckpt_dir).strip() or None),
        output_path=args.output_path,
        repo_root=args.repo_root,
        num_train_pairs=num_train,
        num_eval_pairs=num_eval,
        epochs=epochs,
        batch_size=bsz,
        extract_batch_size=ex_bsz,
        lr=float(args.lr),
        weight_decay=float(args.weight_decay),
        verbose=(not bool(args.quiet)),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
