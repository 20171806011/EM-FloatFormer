"""Append-only 3 x 8 relational slots. Neither the encoder nor the packet sees the query.

For each page the complete Stage 14B packet comes first, including its four
metadata tokens. The relational branch has its own scale, not an energy share
of the QR branch. All synthesis precedes the single optional BF16 export.
"""
from __future__ import annotations

import copy
import math
from dataclasses import replace

import torch
from torch import nn
from torch.nn import functional as F

from .iq_frontend import (
    AcquisitionMetadata, MAX_PAGES_2K_CONTEXT, MAX_PAGES_4K_CONTEXT, NUM_RAW_TOKENS,
    NUM_SPEC_TOKENS, PAGE_SAMPLES, TOTAL_PAGE_TOKENS, _as_complex_page_tensor,
    _normalize_multipage_metadata,
)
from .phase1_legibility_probe import build_phase1_coord_features, build_phase1_token_valid_mask
from .phase2_relational_encoder import Phase2ProtectedRelationalFrontend

SPEC = slice(NUM_RAW_TOKENS, NUM_RAW_TOKENS + NUM_SPEC_TOKENS)
TOTAL_V2_TOKENS = TOTAL_PAGE_TOKENS + NUM_SPEC_TOKENS
REL = slice(TOTAL_PAGE_TOKENS, TOTAL_V2_TOKENS)
COORD_DIM = 17


def build_phase2_v2_116_coord_features(examples):
    """Reader-side structural/query coordinates. New slots are NOT QR slots."""
    base = build_phase1_coord_features(examples)
    c = base.new_zeros(len(base), TOTAL_V2_TOKENS, COORD_DIM)
    c[:, :TOTAL_PAGE_TOKENS, :16] = base
    c[:, REL, 3:16] = base[:, SPEC, 3:16]
    c[:, REL, 16] = 1.
    return c


def build_phase2_v2_116_token_valid_mask(examples):
    base = build_phase1_token_valid_mask(examples)
    return torch.cat((base, base[:, SPEC]), dim=1)


def project_rel(h, u, beta_r):
    """Ambient projection first, scalar multiply second, both in FP32."""
    if u.dtype != torch.float32 or h.dtype != torch.float32:
        raise TypeError('expected original FP32 coefficients and ambient basis')
    with torch.autocast(h.device.type, enabled=False):
        return F.linear(h.contiguous(), u) * beta_r


class DedicatedRelationalFrontend(nn.Module):
    """Checkpoint-bound, frozen packet builder; explicitly supports the constant control.

    forward uses legacy (B,L) semantics. forward_pages also accepts unbatched
    (P,L). The relational encoder gets one observation, not B*P independent
    pages. The extra slot budget is charged before constructing any packet.
    """
    def __init__(self, source: Phase2ProtectedRelationalFrontend, *, mode='full', beta_r=None):
        super().__init__()
        if mode == 'metadata_only':
            mode = 'meta_only'
        if mode not in ('full', 'raw_only', 'power_only', 'meta_only'):
            raise ValueError('unknown frontend mode')
        if source.lane_mode not in ('relational', 'constant'):
            raise ValueError('expected a frozen relational or constant checkpoint')
        self.legacy = copy.deepcopy(source.legacy_frontend)
        self.legacy.ablation_mode = mode  # never change the source checkpoint
        self.encoder = copy.deepcopy(source.relational_encoder) if source.lane_mode == 'relational' else None
        self.register_buffer('template', source.const_nuisance.detach().clone() if self.encoder is None else None)
        with torch.no_grad(), torch.autocast(source.orth_proj.q_perp.device.type, enabled=False):
            self.register_buffer('u', source.orth_proj.orthogonal_u().detach().clone())
        self.beta_r = float(self.legacy.spec_proj.beta.detach()) if beta_r is None else float(beta_r)
        if not math.isfinite(self.beta_r) or self.beta_r < 0:
            raise ValueError('beta_r must be finite and nonnegative')
        self.requires_grad_(False).eval()

    def train(self, mode=True):
        return super().train(False)  # both checkpoint branches are frozen

    @property
    def mode(self):
        return self.legacy.ablation_mode

    def _prepare(self, iq, multi, sample_valid_mask):
        dev = self.u.device
        if self.u.dtype != torch.float32 or any(p.dtype != torch.float32 for p in self.parameters()):
            raise TypeError('keep checkpoint in FP32; use out_dtype to export')
        x = torch.as_tensor(iq, device=dev)
        if not x.is_complex():
            if x.shape[-1] != 2:
                raise ValueError('expected complex IQ or real/imag pairs')
            x = torch.complex(x[..., 0].float(), x[..., 1].float())
        m = None
        if sample_valid_mask is not None:
            m = torch.as_tensor(sample_valid_mask, device=dev)
            if m.shape != x.shape or m.dtype != torch.bool:
                raise ValueError('sample mask must match the observation')
            x = torch.where(m, x, 0.)  # before legacy finite checks or normalization
            if m.ndim == (2 if multi else 1):
                m = m.unsqueeze(0)
            if m.shape[-1] < PAGE_SAMPLES:
                m = F.pad(m, (0, PAGE_SAMPLES-m.shape[-1]), value=False)
        convert = self.legacy._as_complex_multipage_tensor if multi else _as_complex_page_tensor
        return convert(x, device=dev), m

    def _append(self, base, pages, grid, pvm, mask, out_dtype):
        if out_dtype not in (None, torch.float32, torch.bfloat16):
            raise ValueError('only FP32 and BF16 packets are supported')
        b, p, _ = pages.shape
        grouped = base.reshape(b, p, TOTAL_PAGE_TOKENS, -1)
        if self.mode != 'full' or self.beta_r == 0:
            # Legacy already applied its own pre-reader mode. Do NOT compute h.
            rel = base.new_zeros(b, p, NUM_SPEC_TOKENS, base.shape[-1])
        else:
            vs = torch.tensor([[min(PAGE_SAMPLES, max(0, int(m.valid_samples))) for m in row]
                               for row in grid], device=base.device)
            if pvm is not None:
                vs = torch.where(torch.as_tensor(pvm, device=vs.device, dtype=torch.bool), vs, 0)
            active = vs > 0
            if mask is not None:
                active = active & (mask & (torch.arange(PAGE_SAMPLES, device=vs.device) < vs[..., None])).any(-1)
            if self.encoder is not None:
                effective = [[replace(m, valid_samples=n) if m.valid_samples != n else m
                              for m,n in zip(row, counts)] for row,counts in zip(grid, vs.tolist())]
                h = self.encoder(pages, valid_samples=vs, metadata_pages=effective, sample_valid_mask=mask)
            else:
                h = self.template.expand(b, p, -1, -1).reshape(b, p*NUM_SPEC_TOKENS, -1)
            rel = project_rel(h, self.u, self.beta_r).reshape(b, p, NUM_SPEC_TOKENS, -1)
            rel = torch.where(active[..., None, None], rel, 0.)
        return torch.cat((grouped, rel), dim=2).flatten(1, 2).to(out_dtype or torch.float32)

    @torch.no_grad()
    def forward(self, iq, metadata=None, *, sample_valid_mask=None, out_dtype=torch.bfloat16):
        t = torch.as_tensor(iq)
        if t.ndim - int(not t.is_complex()) == 3:
            return self.forward_pages(t, metadata, sample_valid_mask=sample_valid_mask, out_dtype=out_dtype)
        with torch.autocast(self.u.device.type, enabled=False):
            x, m = self._prepare(t, False, sample_valid_mask)
            ms = ([metadata or AcquisitionMetadata()] * len(x) if metadata is None or
                  isinstance(metadata, AcquisitionMetadata) else list(metadata))
            base = self.legacy(x, ms, out_dtype=torch.float32)
            return self._append(base, x[:, None], [[v] for v in ms], None,
                                None if m is None else m[:, None], out_dtype)

    @torch.no_grad()
    def forward_pages(self, iq_pages, metadata_pages=None, *, page_valid_mask=None, sample_valid_mask=None,
                      context_budget_tokens=None, prompt_tokens=0, reserved_answer_tokens=0, out_dtype=torch.bfloat16):
        with torch.autocast(self.u.device.type, enabled=False):
            x, m = self._prepare(iq_pages, True, sample_valid_mask)
            ctx = 4096 if context_budget_tokens is None else int(context_budget_tokens)
            if ctx <= 0 or min(prompt_tokens, reserved_answer_tokens) < 0:
                raise ValueError('invalid context budget')
            cap = min(MAX_PAGES_2K_CONTEXT if ctx <= 2048 else MAX_PAGES_4K_CONTEXT,
                      max(0, ctx-prompt_tokens-reserved_answer_tokens)//TOTAL_V2_TOKENS)
            if x.shape[1] > cap:
                raise ValueError('exceeds 116-token page cap')
            grid = _normalize_multipage_metadata(metadata_pages, batch_size=len(x), num_pages=x.shape[1])
            base = self.legacy.forward_pages(x, grid, page_valid_mask=page_valid_mask, out_dtype=torch.float32)
            return self._append(base, x, grid, page_valid_mask, m, out_dtype)

    def _legacy_words(self, e):
        if e.ndim < 2 or e.shape[-1] != self.u.shape[0] or e.shape[-2] < TOTAL_V2_TOKENS or e.shape[-2] % TOTAL_V2_TOKENS:
            raise ValueError('expected one or more complete 116-token pages')
        return e.unflatten(-2, (-1, TOTAL_V2_TOKENS))[..., :TOTAL_PAGE_TOKENS, :].contiguous().flatten(-3, -2)

    def reconstruct_raw_from_embeddings(self, embeddings):
        with torch.autocast(self.u.device.type, enabled=False):
            return self.legacy.reconstruct_raw_from_embeddings(self._legacy_words(embeddings))

    def reconstruct_pages_from_embeddings(self, embeddings):
        with torch.autocast(self.u.device.type, enabled=False):
            return self.legacy.reconstruct_pages_from_embeddings(self._legacy_words(embeddings))

    def reconstruct_from_embeddings(self, embeddings):
        if embeddings.shape[-2] == TOTAL_V2_TOKENS:
            return self.reconstruct_raw_from_embeddings(embeddings)
        return self.reconstruct_pages_from_embeddings(embeddings)
