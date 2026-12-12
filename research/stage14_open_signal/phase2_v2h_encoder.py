"""V2-H1: reversible envelope + local spectrum interaction in the existing 96 slots.

The inverse targets normalized, windowed *power*, not the waveform. Its final
axis has negative frequencies first, as in the V2-F analytic RF reader.
"""
import math

import torch
from torch import nn

from .phase2_v2_116tok import DedicatedRelationalFrontend
from .phase2_v2e_116tok import V2E116Frontend
from .phase2_v2e_encoder import ODD, V2EEncoder, den, normalize, visible
from .phase2_v2f_encoder import V2FEncoder, _bands, extend_v2g2

V2H_VARIANTS = ("v2h_s1", "v2h_s2")
C25 = "v2f_ext_c_g025"


def pair(x):
    a, b = x[..., :16], x[..., 16:].flip(-1)
    return 0.5 * torch.stack((a + b, a - b), -1).flatten(-2)


def _unpair(x):
    a, b = x.unflatten(-1, (16, 2)).unbind(-1)
    return torch.cat((a + b, (a - b).flip(-1)), -1)


def power(x, acquired, target=None):
    """Undo the mirror and log in double, BEFORE the FP32 slot write."""
    y, v = visible(x, acquired, target)
    z = normalize(y, v)[0].unflatten(-1, (64, -1))
    return torch.expm1(_unpair(_bands(z)) * math.log(33)).clamp_min(0) / 32


def _write(c25, p, variant):
    e = p.sum(-1, True)
    mx = den(e.amax(-2, True))
    b = p.mean(-2, True)
    rho = b / den(b.sum(-1, True))
    if variant == V2H_VARIANTS[0]:
        local = 0.125 * pair((p - e * rho + e / math.sqrt(32)) / mx)
        gain = 0.25
    elif variant == V2H_VARIANTS[1]:
        w = torch.asinh(128 * (p - e * rho) / mx) / math.asinh(128)
        local = 0.5 * pair(w - w.mean(-1, True) + torch.sqrt(e / mx) / math.sqrt(32))
        gain = 0.5
    else:
        raise ValueError("unknown V2H variant")
    local = local.unflatten(-2, (8, 8))
    page = gain * pair(torch.log1p(32 * b) / math.log(33))
    rows = torch.cat((local, page.unsqueeze(-2).expand_as(local[..., :1, :])), -2)
    slots = rows.unflatten(-2, (3, 3)).transpose(-4, -3).flatten(-2).flatten(-3, -2).float()
    h = c25.clone()
    h[..., 64:128], h[..., 144:176] = slots[..., :64], slots[..., 64:]
    return h


def _unpack(h, s2):
    if h.shape[-2:] != (24, 192) or not h.is_floating_point():
        raise ValueError("expected real [...,24,192]")
    rows = torch.cat((h[..., 64:128], h[..., 144:176]), -1).double()
    rows = rows.reshape(*h.shape[:-2], 3, 8, 3, 32).transpose(-4, -3).flatten(-3, -2)
    page = _unpair(rows[..., 8, :].mean(-2, True) / (0.5 if s2 else 0.25))
    b = torch.expm1(page * math.log(33)).clamp_min(0) / 32
    loc = _unpair(rows[..., :8, :].flatten(-3, -2) / (0.5 if s2 else 0.125))
    dc = loc.mean(-1, True)
    e = (dc * math.sqrt(32)).clamp_min(0)
    r = loc - dc
    if s2:
        e = e.square()
        w = r * math.asinh(128)
        offset = 0.5 * (torch.logsumexp(-w, -1, True) - torch.logsumexp(w, -1, True))
        r = torch.sinh(w + offset) / 128
    # e now encodes the envelope divided by its maximum. Recover the
    # unknown scale from total page power. Restore column mass after rounding.
    e = e / den(e.sum(-2, True))
    mx = 64 * b.sum(-1, True) * e.amax(-2, True)
    y = (r * mx + 64 * e * b).clamp_min(0)
    mass = y.sum(-2, True)
    return (64 * b * torch.where(mass > 0, y / den(mass), e)).roll(16, -1)


def unpack_v2h_s1(h):
    return _unpack(h, False)


def unpack_v2h_s2(h):
    return _unpack(h, True)


UNPACK = dict(zip(V2H_VARIANTS, (unpack_v2h_s1, unpack_v2h_s2)))


class V2HEncoder(V2FEncoder):
    """Inherit forward/export_h. Both sketch views expose the selected H1 bank."""

    def __init__(self, variant=V2H_VARIANTS[0]):
        nn.Module.__init__(self)
        if variant not in V2H_VARIANTS:
            raise ValueError("unknown V2H variant")
        self.variant = variant
        self.base = V2EEncoder("v2e_unified")

    def _components(self, x, acquired, target):
        _, base, anchor = self.base._sketches(x, acquired, target)
        c25 = extend_v2g2(base, x, acquired, target, gain=0.25)
        return c25, power(x, acquired, target), anchor

    def _sketches(self, x, acquired, target=None):
        with torch.autocast(x.device.type, enabled=False):
            c25, p, anchor = self._components(x, acquired, target)
            h = _write(c25, p, self.variant)
            return h, h, anchor

    @torch.no_grad()
    def all_sketches(self, x, acquired, target=None):
        with torch.autocast(x.device.type, enabled=False):
            c25, p, _ = self._components(x, acquired, target)
            return {C25: c25, **{k: _write(c25, p, k) for k in V2H_VARIANTS}}


class V2H116Frontend(V2E116Frontend):
    def __init__(self, source, *, encoder_variant=V2H_VARIANTS[0], mode="full"):
        if mode not in ("full", "power_only", "metadata_only") or encoder_variant not in V2H_VARIANTS:
            raise ValueError("unsupported mode or encoder")
        DedicatedRelationalFrontend.__init__(self, source, mode=mode)
        self.encoder_variant = encoder_variant
        if self.encoder is not None:
            self.encoder = V2HEncoder(encoder_variant).to(self.u.device).requires_grad_(False).eval()
        self.eval()

    def _append(self, base, pages, grid, pvm, mask, out_dtype):
        if self.mode == "full" and mask is not None and not mask.any():
            if out_dtype not in (None, torch.bfloat16, torch.float32):
                raise ValueError("expected FP32 or BF16")
            prefix = base.unflatten(1, (pages.size(1), 92))
            return torch.cat((prefix, torch.zeros_like(prefix[:, :, :24])), 2).flatten(1, 2).to(
                out_dtype or torch.float32
            )
        return super()._append(base, pages, grid, pvm, mask, out_dtype)
