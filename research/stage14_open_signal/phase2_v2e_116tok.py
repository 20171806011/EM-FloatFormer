"""Frozen Stage 14B prefix and a disjoint V2E lane. No reader coordinates here.

The extra words reuse the checkpoint projector, not the old relational
network. The legacy scale is frozen for both the candidate and the nuisance.
"""

from __future__ import annotations

import torch
from .iq_frontend import AcquisitionMetadata, _normalize_multipage_metadata
from .phase2_v2_116tok import DedicatedRelationalFrontend, project_rel
from .phase2_v2e_encoder import V2EEncoder


def _shape(x):
    if x.is_complex():
        return x.shape
    if not x.is_floating_point() or x.shape[-1] != 2:
        raise ValueError("expected complex or trailing real I/Q")
    return x.shape[:-1]


def _visible(x, lengths, acquired, target):
    shape = _shape(x)
    keep = torch.arange(shape[-1], device=x.device) < lengths[..., None]
    for mask, invert in ((acquired, False), (target, True)):
        if mask is None:
            continue
        m = torch.as_tensor(mask, device=x.device)
        if m.dtype != torch.bool or m.shape != shape:
            raise ValueError("exact boolean sample masks required")
        keep = keep & (~m if invert else m)
    return keep.reshape(shape)


class V2E116Frontend(DedicatedRelationalFrontend):
    """All-dark selection precedes even the legacy finite-value checks.

    `sample_valid_mask` is A, `target_mask` is T. A parent target must be
    chosen before overlapping pages are sliced. Metadata lengths are an
    additional upper bound, never a substitute for gaps in A.
    """

    def __init__(self, source, *, mode="full"):
        super().__init__(source, mode=mode)
        if self.encoder is not None:
            self.encoder = V2EEncoder("v2e_unified").to(self.u.device).requires_grad_(False).eval()
        self.eval()

    def _append(self, base, pages, grid, pvm, mask, out_dtype):
        if self.mode != "full" or self.beta_r == 0 or self.encoder is None:
            return super()._append(base, pages, grid, pvm, mask, out_dtype)
        if out_dtype not in (None, torch.bfloat16, torch.float32):
            raise ValueError("expected FP32 or BF16")
        # The only call across the physical-interface boundary. No metadata,
        # page identifiers, coordinates or queries are passed through it.
        h = self.encoder(pages, mask)
        rel = project_rel(h, self.u, self.beta_r)
        rel = torch.where(mask.any(-1)[..., None, None], rel, 0.0)
        prefix = base.unflatten(1, (pages.shape[1], 92))
        return torch.cat([prefix, rel], 2).flatten(1, 2).to(out_dtype or torch.float32)

    @torch.no_grad()
    def forward(
        self, iq, metadata=None, *, sample_valid_mask=None, target_mask=None, out_dtype=torch.bfloat16
    ):
        x = torch.as_tensor(iq, device=self.u.device)
        shape = _shape(x)
        if len(shape) == 3:
            return self.forward_pages(
                x,
                metadata,
                sample_valid_mask=sample_valid_mask,
                target_mask=target_mask,
                out_dtype=out_dtype,
            )
        if len(shape) not in (1, 2):
            raise ValueError("expected page or batch")
        b = 1 if len(shape) == 1 else shape[0]
        ms = (
            [metadata or AcquisitionMetadata()] * b
            if metadata is None or isinstance(metadata, AcquisitionMetadata)
            else list(metadata)
        )
        if len(ms) != b:
            raise ValueError("metadata count does not match pages")
        lengths = torch.tensor([int(m.valid_samples) for m in ms], device=x.device)
        keep = _visible(x, lengths, sample_valid_mask, target_mask)
        return super().forward(x, ms, sample_valid_mask=keep, out_dtype=out_dtype)

    @torch.no_grad()
    def forward_pages(
        self,
        iq_pages,
        metadata_pages=None,
        *,
        page_valid_mask=None,
        sample_valid_mask=None,
        target_mask=None,
        context_budget_tokens=None,
        prompt_tokens=0,
        reserved_answer_tokens=0,
        out_dtype=torch.bfloat16,
    ):
        x = torch.as_tensor(iq_pages, device=self.u.device)
        shape = _shape(x)
        if len(shape) not in (2, 3):
            raise ValueError("expected pages or batch of pages")
        b, p = (1, shape[0]) if len(shape) == 2 else shape[:2]
        grid = _normalize_multipage_metadata(metadata_pages, batch_size=b, num_pages=p)
        lengths = torch.tensor([[int(m.valid_samples) for m in row] for row in grid], device=x.device)
        if page_valid_mask is not None:
            page_valid_mask = torch.as_tensor(page_valid_mask, device=x.device)
            if b == 1 and page_valid_mask.shape == (p,):
                page_valid_mask = page_valid_mask[None]
            if page_valid_mask.dtype != torch.bool or page_valid_mask.shape != (b, p):
                raise ValueError("invalid page validity mask")
            lengths = torch.where(page_valid_mask, lengths, 0)
        keep = _visible(x, lengths, sample_valid_mask, target_mask)
        return super().forward_pages(
            x,
            grid,
            page_valid_mask=page_valid_mask,
            sample_valid_mask=keep,
            context_budget_tokens=context_budget_tokens,
            prompt_tokens=prompt_tokens,
            reserved_answer_tokens=reserved_answer_tokens,
            out_dtype=out_dtype,
        )
