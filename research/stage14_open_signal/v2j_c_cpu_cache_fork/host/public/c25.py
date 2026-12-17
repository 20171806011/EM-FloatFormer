"""Visible I/Q -> 24 x 192. Four fixed physical variants and a separate SSL residual.

Adapted from Dot G2 rf and F1 SSL. No reader state, query intervals or labels.
Axis order is batch, page, (scale * 8 + region), channel. Complex odd columns
begin at 65. Only the final export may round the physical representation.
"""

import copy
import math

import torch
from torch import nn
from torch.nn import functional as F

from .phase2_v2e_encoder import ODD, V2EEncoder, blind, den, normalize, visible, mean, radial, pack

V2F_VARIANTS = ("v2e_unified", "v2f_ext_c_g025", "v2f_ext_c_g0125", "v2f_soft_bc")
SLOTS = (slice(8, 16), slice(64, 128), slice(144, 176), slice(176, 192, 2))


def _bands(z):
    r = z.shape[-1]
    m = (r + 31) // 32 * 32
    t = torch.arange(r, dtype=torch.double, device=z.device)
    w = 0.1 + 0.9 * torch.sin(math.pi * (t + 0.5) / r).square()
    # Reflection k -> M-1-k, including the two bins flanking DC.
    a = torch.fft.fft(z * (w * torch.exp((-1j * math.pi / m) * t)), n=m)
    p = a.abs().square().unflatten(-1, (32, -1)).sum(-1) / (m * w.square().sum())
    b = torch.log1p(32 * p) / math.log(33)
    pos, neg = b[..., :16], b[..., 16:].flip(-1)
    return 0.5 * torch.stack((pos + neg, pos - neg), -1).flatten(-2)


def extend_v2g2(base_h, x, acquired, target=None, gain=0.25):
    """Extend an already balanced FP32 sketch; reject even accidental collisions."""
    with torch.autocast(x.device.type, enabled=False):
        y, v = visible(x, acquired, target)
        if (
            base_h.shape != (*y.shape[:-1], 24, 192)
            or base_h.dtype != torch.float32
            or base_h.device != y.device
            or not math.isfinite(gain)
        ):
            raise ValueError("FP32 base or gain")
        if any(base_h[..., i].count_nonzero() for i in SLOTS) or base_h[..., 177::2].count_nonzero():
            raise ValueError("not an unoccupied balanced layout")
        h = base_h.clone()
        z = normalize(y, v)[0].unflatten(-1, (64, -1))
        b = _bands(z).unflatten(-2, (8, 8))
        u = torch.cat((b, b.mean(-2, True)), -2).unflatten(-2, (3, 3)).transpose(-4, -3)
        u = (gain * u.flatten(-2).flatten(-3, -2)).float()
        h[..., 64:128], h[..., 144:176] = u[..., :64], u[..., 64:]
        occ = v.unflatten(-1, (8, 8, -1)).float().mean(-1)
        h[..., 8:16] = gain * occ.repeat(1, 1, 3, 1)
        q = v.unflatten(-1, (64, -1)).all(-1)
        p = z.abs().square().mean(-1) * q
        p = p / den(p.amax(-1, True))
        d = F.pad(p.diff() * (q[..., 1:] & q[..., :-1]), (1, 0))
        edge = 0.5 * torch.asinh(8 * d) / math.asinh(8)
        h[..., 176::2] = edge.unflatten(-1, (8, 8)).repeat(1, 1, 3, 1).float()
        return h


def _soft(full, unified, x, acquired, target):
    """Only replace the gated terms. Replay the actual detached fit for its energy:
    _sketches returns the sketch, not its latent participation denominator.
    In particular do not try to invert the thresholded FP32 CDF.
    """
    y, v = visible(x, acquired, target)
    mask = v.flatten(0, 1)
    z = normalize(y.flatten(0, 1), mask)[0]
    energy = blind(z, mask)[-1]
    root = energy.sqrt().sqrt()
    c = (root / den(root.sum(-1, True))).square().sum(-1, True).float()[:, None, None, :]
    m = mask.unflatten(-1, (8, 8, -1))
    valid = m.all(-1)
    p = (mean(z.unflatten(-1, (8, 8, -1)).abs().square(), m) * valid).flatten(1)
    f = (
        (p.sum(1).square() / den(valid.flatten(1).sum(1) * p.square().sum(1)))
        .clamp(0, 1)
        .float()[:, None, None, None]
    )
    flat, trust = 2 * f / (1 + f), 2 * c / (1 + c)
    h = full.reshape(-1, 3, 8, 192)
    out = unified.clone().reshape_as(h)
    support = valid[:, None, :, None, :]
    cdf = h[..., 32:48].unflatten(-1, (2, 8))
    centered = (cdf - 0.5 * cdf.amax((2, 4), keepdim=True)) * support
    low = centered.sum(2, True) / support.sum(2, True).clamp_min(1)
    out[..., 32:48] = 0.5 * trust * (1 - flat) * ((7 * low + centered) / 8 * support).flatten(-2)
    for s in (slice(0, 8), slice(16, 32), 48, slice(52, 60)):
        out[..., s] = h[..., s] / 4
    out[..., 128:130] = 0.75 * flat * h[..., 128:130]
    out[..., 136:138] = 0.5 * flat * h[..., 136:138]
    return out.reshape_as(unified)


class V2FEncoder(nn.Module):
    def __init__(self, variant=V2F_VARIANTS[1]):
        super().__init__()
        if variant not in V2F_VARIANTS:
            raise ValueError("unknown V2F variant")
        self.variant = variant
        self.base = V2EEncoder("v2e_unified")

    def _sketches(self, x, acquired, target=None):
        full, h, anchor = self.base._sketches(x, acquired, target)
        with torch.autocast(x.device.type, enabled=False):
            if self.variant == V2F_VARIANTS[3]:
                h = _soft(full, h, x, acquired, target)
            if self.variant != V2F_VARIANTS[0]:
                gain = 0.125 if self.variant == V2F_VARIANTS[2] else 0.25
                h = extend_v2g2(h, x, acquired, target, gain)
        return full, h, anchor

    @torch.no_grad()
    def all_sketches(self, x, acquired, target=None):
        """Matched CPU arm cache. Scale only the new spectrum and occupancy by 1/2."""
        with torch.autocast(x.device.type, enabled=False):
            full, h, _ = self.base._sketches(x, acquired, target)
            ext = extend_v2g2(h, x, acquired, target)
            small = ext.clone()
            soft = _soft(full, h, x, acquired, target)
            for slot in SLOTS:
                soft[..., slot] = ext[..., slot]
                if slot != SLOTS[-1]:
                    small[..., slot].mul_(0.5)
            return dict(zip(V2F_VARIANTS, (h, ext, small, soft)))

    def _run(self, x, acquired, target=None):
        _, h, u = self._sketches(x, acquired, target)
        return h, u

    def forward(self, x, acquired, target=None):
        return self._run(x, acquired, target)[0]

    def export_h(self, x, acquired, target=None):
        return self(x, acquired, target).bfloat16()


