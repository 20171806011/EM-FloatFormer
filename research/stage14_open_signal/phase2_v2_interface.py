"""V2-A: question-blind additive routing inside the existing spectral slots.

The only new trainable parameters are the channel gates. No transcript, task,
interval, readout or target enters either the encoder or the router.
"""
from __future__ import annotations

import copy
import math
from collections.abc import Callable, Sequence
from dataclasses import dataclass, replace
from typing import Literal

import numpy as np
import torch
from torch import Tensor, nn
from torch.nn import functional as F

from .iq_frontend import (
    AcquisitionMetadata, NUM_RAW_TOKENS as R, NUM_SPEC_TOKENS as S, PAGE_SAMPLES,
    TOTAL_PAGE_TOKENS as T, _as_complex_page_tensor, _normalize_multipage_metadata,
    build_multipage_token_valid_mask,
)
from .phase2_relational_encoder import Phase2ProtectedRelationalFrontend

MODES = ('full', 'power_only', 'raw_only', 'meta_only')
SPEC = slice(R, R + S)
CenterMode = Literal['valid_slot_mean', 'none']
IQ = np.ndarray | Tensor
Meta = AcquisitionMetadata


@dataclass(frozen=True)
class RouterConfig:
    cap: float = 0.125
    center_mode: CenterMode = 'valid_slot_mean'

    def __post_init__(self):
        if not math.isfinite(self.cap) or self.cap < 0:
            raise ValueError('cap must be finite and nonnegative')
        if self.center_mode not in ('valid_slot_mean', 'none'):
            raise ValueError('unknown center_mode')


def basis_defects(q_s: Tensor, u: Tensor) -> dict[str, float]:
    """Operator (not elementwise) norms, evaluated on the actual FP32 bases."""
    q, v = q_s.detach().double(), u.detach().double()
    def iso(x):
        return torch.linalg.matrix_norm(x.T @ x - torch.eye(x.shape[1], device=x.device, dtype=x.dtype), 2)
    return dict(q_iso=float(iso(q)), u_iso=float(iso(v)), cross=float(torch.linalg.matrix_norm(q.T @ v, 2)))


class ProtectedRouter(nn.Module):
    """Receive original FP32 QR packets, not already rounded or rho-mixed tokens."""
    def __init__(self, q_s: Tensor, u: Tensor, config: RouterConfig = RouterConfig()):
        super().__init__()
        if (q_s.ndim != 2 or u.ndim != 2 or q_s.shape[0] != u.shape[0]
                or not min(q_s.shape + u.shape) or q_s.device != u.device
                or q_s.dtype != torch.float32 or u.dtype != torch.float32):
            raise ValueError('expected compatible, nonempty original FP32 bases')
        if not torch.isfinite(q_s).all() or not torch.isfinite(u).all():
            raise ValueError('nonfinite basis')
        self.defects = basis_defects(q_s, u)
        if max(self.defects.values()) >= 2e-5:
            raise ValueError('basis is not sufficiently isometric/orthogonal')
        self.register_buffer('q_s', q_s.detach().clone())
        self.register_buffer('u', u.detach().clone())
        self.gate = nn.Parameter(u.new_zeros(u.shape[1]))
        self.config = config

    @classmethod
    def from_phase2(cls, source: Phase2ProtectedRelationalFrontend, config: RouterConfig):
        # orth_proj.raw_u_weight lives in complement coordinates, NOT token space.
        with torch.no_grad(), torch.autocast(source.orth_proj.q_perp.device.type, enabled=False):
            return cls(source.legacy_frontend.spec_proj.orthogonal_weight(),
                       source.orth_proj.orthogonal_u(), config)

    def get_extra_state(self):
        return {'cap': self.config.cap, 'center_mode': self.config.center_mode}

    def set_extra_state(self, state):
        self.config = RouterConfig(**state)

    def bypass(self, mode: str, enabled: bool = True) -> bool:
        if mode not in MODES:
            raise ValueError('unknown frontend mode')
        return (mode != 'full' or not enabled or self.config.cap == 0 or
                (not self.training and not bool(torch.count_nonzero(self.gate))))

    def coefficients(self, h: Tensor, valid: Tensor) -> Tensor:
        """Page-local masked centering, before gating, projection and clipping."""
        if (h.shape[-2:] != (S, self.u.shape[1]) or valid.shape != h.shape[:-1]
                or valid.dtype != torch.bool or h.device != valid.device):
            raise ValueError('invalid summary or spectral validity mask')
        if h.dtype != torch.float32 or self.gate.dtype != torch.float32:
            raise TypeError('summaries and gate must be original FP32')
        m = valid.unsqueeze(-1)
        z = torch.where(m, h, 0.)
        if not torch.isfinite(z).all():
            raise ValueError('nonfinite valid summary')
        if self.config.center_mode == 'valid_slot_mean':
            first = valid.long().argmax(-1, keepdim=True).unsqueeze(-1).expand(*h.shape[:-2], 1, h.shape[-1])
            diff = torch.where(m, z - z.gather(-2, first), 0.)
            z = torch.where(m, diff - diff.sum(-2, keepdim=True) / m.sum(-2, keepdim=True).clamp_min(1), 0.)
        return z * self.gate.tanh()

    def bounded_write(self, q: Tensor, h: Tensor, valid: Tensor) -> tuple[Tensor, Tensor]:
        """Return (FP32 spectrum, effective U coordinates); diagnostics never enter EBQ."""
        if (q.shape != (*h.shape[:-1], self.u.shape[0]) or q.dtype != torch.float32
                or self.u.dtype != torch.float32 or self.q_s.dtype != torch.float32):
            raise ValueError('expected unrounded QR spectrum and FP32 bases')
        with torch.autocast(q.device.type, enabled=False):
            d = self.coefficients(h, valid)
            delta = F.linear(d, self.u)
            bound = self.config.cap * q.norm(dim=-1, keepdim=True)
            size = delta.norm(dim=-1, keepdim=True)
            # No division by zero (also in backward). Positive budget at zero
            # gate has scale ONE, even when the budget is arbitrarily small.
            shrink = torch.where(size > bound, bound / torch.where(size > 0, size, 1.), 1.)
            active = valid.unsqueeze(-1) & (bound > 0)
            shrink = torch.where(active, shrink, 0.)
            return torch.where(active, q + shrink * delta, q), shrink * d

    def forward(self, base: Tensor, mode: str, summary: Callable[[], Tensor] | None = None,
                valid: Tensor | None = None, *, enabled: bool = True, out_dtype=torch.bfloat16) -> Tensor:
        if (base.ndim != 3 or base.shape[1] == 0 or base.shape[1] % T
                or base.shape[-1] != self.u.shape[0] or base.dtype != torch.float32):
            raise ValueError('expected original [B, 92*P, D] FP32 legacy packet')
        if out_dtype not in (None, torch.float32, torch.bfloat16):
            raise ValueError('only FP32 or a single BF16 export is supported')
        if self.bypass(mode, enabled):
            return base.to(dtype=out_dtype or torch.float32)
        b, n, w = base.shape
        p = n // T
        if summary is None or valid is None or valid.shape != (b, p*S):
            raise ValueError('active full mode requires observation summary and spectral validity')
        with torch.autocast(base.device.type, enabled=False):
            h = summary()
            if h.shape != (b, p*S, self.u.shape[1]):
                raise ValueError('summary must preserve batch and page order')
            pages = base.reshape(b, p, T, w)
            q = pages[:, :, SPEC]
            spec, coordinates = self.bounded_write(q, h.reshape(b, p, S, -1), valid.reshape(b, p, S))
            if not self.training:
                # A numerical +0 add can flip the sign bit of an original -0.
                # Export the original lane on a null write (never cut the train gradient).
                spec = torch.where(coordinates.ne(0).any(-1, keepdim=True), spec, q)
            out = torch.cat((pages[:, :, :R], spec, pages[:, :, R+S:]), dim=2).reshape_as(base)
            return out.to(dtype=out_dtype or torch.float32)


class ProtectedIQFrontend(nn.Module):
    """Checkpoint-bound adapter. Each legacy mode has its own immutable-mode instance.

    ``forward`` follows Stage 14B's (B,L) convention; explicit (B,P,L) is
    dispatched to ``forward_pages``. Use the latter for ambiguous unbatched (P,L).
    Optional hole masks sanitize the *observation* before BOTH branches. Legacy
    equality then refers to that same sanitized observation (not the hidden IQ).
    """
    def __init__(self, source: Phase2ProtectedRelationalFrontend, config: RouterConfig = RouterConfig(),
                 *, mode: str = 'full'):
        super().__init__()
        if mode not in MODES or source.lane_mode != 'relational':
            raise ValueError('expected a relational checkpoint and a known legacy mode')
        self.legacy = copy.deepcopy(source.legacy_frontend).requires_grad_(False).eval()
        self.legacy.ablation_mode = mode
        self.encoder = copy.deepcopy(source.relational_encoder).requires_grad_(False).eval()
        self.router = ProtectedRouter.from_phase2(source, config)

    @property
    def mode(self):
        return self.legacy.ablation_mode

    def train(self, mode: bool = True):
        super().train(mode)
        self.legacy.eval()
        self.encoder.eval()
        return self

    def _device(self):
        if (any(p.dtype != torch.float32 for p in self.legacy.parameters()) or
                any(p.dtype != torch.float32 for p in self.encoder.parameters()) or
                any(t.dtype != torch.float32 for t in (self.router.u, self.router.q_s, self.router.gate))):
            raise TypeError('keep frontend in FP32; use out_dtype at export')
        return self.legacy.raw_proj.log_beta.device

    @staticmethod
    def _visible(iq: Tensor, mask: Tensor | None):
        if mask is None:
            return iq, None
        mask = torch.as_tensor(mask, device=iq.device)
        if mask.dtype != torch.bool or mask.shape != iq.shape:
            raise ValueError('sample_valid_mask must match the padded observation')
        return torch.where(mask, iq, 0.), mask

    def _write(self, base, pages, grid, pvm, mask, enabled, dtype):
        if self.router.bypass(self.mode, enabled):
            return self.router(base, self.mode, enabled=enabled, out_dtype=dtype)
        b, p, _ = pages.shape
        # All 24 spectral slots of a positive-length page are valid in the
        # acquisition contract. Neither STFT energy nor reader query intervals
        # are a token-validity mask, including on partially filled pages.
        valid = build_multipage_token_valid_mask(grid, page_valid_mask=pvm, device=pages.device)
        valid = valid.reshape(b, p, T)[:, :, SPEC]
        vs = torch.tensor([[min(PAGE_SAMPLES, max(0, int(m.valid_samples))) for m in row] for row in grid],
                          device=pages.device)
        vs = torch.where(valid[:, :, 0], vs, 0)
        # Pass the same effective lengths through both encoder arguments: a
        # future encoder need not know which argument overrides the other.
        effective_grid = [[m if m.valid_samples == n else replace(m, valid_samples=n)
                           for m, n in zip(row, counts)] for row, counts in zip(grid, vs.tolist())]
        if mask is not None:
            support = mask & (torch.arange(PAGE_SAMPLES, device=pages.device) < vs.unsqueeze(-1))
            valid = valid & support.any(-1, keepdim=True)
        return self.router(base, self.mode, lambda: self.encoder(pages, valid_samples=vs,
                           metadata_pages=effective_grid, sample_valid_mask=mask), valid.reshape(b, p*S), out_dtype=dtype)

    def forward(self, iq: IQ, metadata=None, *, sample_valid_mask=None, enabled=True, out_dtype=torch.bfloat16):
        complex_iq = iq.is_complex() if torch.is_tensor(iq) else np.iscomplexobj(iq)
        if iq.ndim - int(not complex_iq) == 3:
            return self.forward_pages(iq, metadata, sample_valid_mask=sample_valid_mask,
                                      enabled=enabled, out_dtype=out_dtype)
        dev = self._device()
        with torch.autocast(dev.type, enabled=False):
            x, mask = self._visible(_as_complex_page_tensor(iq, device=dev), sample_valid_mask)
            ms = ([metadata or Meta()] * len(x) if metadata is None or isinstance(metadata, Meta) else list(metadata))
            base = self.legacy(x, ms, out_dtype=torch.float32)
            return self._write(base, x[:, None], [[m] for m in ms], None,
                               None if mask is None else mask[:, None], enabled, out_dtype)

    def forward_pages(self, iq_pages: IQ, metadata_pages: Sequence | None = None, *, page_valid_mask=None,
                      sample_valid_mask=None, context_budget_tokens=None, prompt_tokens=0,
                      reserved_answer_tokens=0, enabled=True, out_dtype=torch.bfloat16):
        dev = self._device()
        with torch.autocast(dev.type, enabled=False):
            x, mask = self._visible(self.legacy._as_complex_multipage_tensor(iq_pages, device=dev), sample_valid_mask)
            grid = _normalize_multipage_metadata(metadata_pages, batch_size=len(x), num_pages=x.shape[1])
            base = self.legacy.forward_pages(x, grid, page_valid_mask=page_valid_mask,
                        context_budget_tokens=context_budget_tokens, prompt_tokens=prompt_tokens,
                        reserved_answer_tokens=reserved_answer_tokens, out_dtype=torch.float32)
            return self._write(base, x, grid, page_valid_mask, mask, enabled, out_dtype)

    def reconstruct_raw_from_embeddings(self, embeddings):
        with torch.autocast(self._device().type, enabled=False):
            return self.legacy.reconstruct_raw_from_embeddings(embeddings)

    def reconstruct_pages_from_embeddings(self, embeddings):
        with torch.autocast(self._device().type, enabled=False):
            return self.legacy.reconstruct_pages_from_embeddings(embeddings)
