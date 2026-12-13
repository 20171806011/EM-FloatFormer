"""Question-blind V2-I: linear envelope DC and centered asinh spectral detail.

The 96 rewritten *columns* belong to the appended 24 rows only. As in V2-H,
the inverse returns normalized window power in negative-first frequency order,
not an IQ reconstruction. The latter still uses the unmodified Stage 14B prefix.
"""
import math

import torch

from .phase2_v2_116tok import DedicatedRelationalFrontend
from .phase2_v2e_encoder import den
from .phase2_v2h_encoder import C25, V2H116Frontend, V2HEncoder, _unpair, pair

V2I_VARIANTS = ("v2i_s3", "v2i_s4")
PARAMS = {
    "v2i_s3": (0.50, 0.25, 0.50, 32.0),
    "v2i_s4": (0.875, 0.25, 0.50, 32.0),
}
J, D = 64, 32
SQ, LM = math.sqrt(D), math.log1p(D)


def _check(h, variant):
    if variant not in PARAMS:
        raise ValueError("unknown V2-I variant")
    if h.shape[-2:] != (24, 192) or not h.is_floating_point() or not torch.isfinite(h).all():
        raise ValueError("expected finite real [...,24,192]")
    return PARAMS[variant]


def write_i(c25, p, variant):
    """Write unrolled physical powers, in double until the final slot assignment."""
    ge, gr, gp, k = _check(c25, variant)
    if (p.shape != (*c25.shape[:-2], J, D) or not p.is_floating_point()
            or not torch.isfinite(p).all() or (p < 0).any()):
        raise ValueError("expected aligned finite nonnegative power")
    p = p.double()
    e = p.sum(-1, True)
    b = p.mean(-2, True)
    rho = b / den(b.sum(-1, True))
    m = den(e.amax(-2, True))
    w = torch.asinh(k * (p - e * rho) / m)
    dc = ge * (e / m) / SQ
    local = pair(dc + gr * (w - w.mean(-1, True)) / math.asinh(k)).unflatten(-2, (8, 8))
    page = gp * pair(torch.log1p(D * b) / LM)
    rows = torch.cat((local, page.unsqueeze(-2).expand_as(local[..., :1, :])), -2)
    slots = rows.unflatten(-2, (3, 3)).transpose(-4, -3).flatten(-2).flatten(-3, -2)
    out = c25.clone()
    out[..., 64:128] = slots[..., :64].to(out.dtype)
    out[..., 144:176] = slots[..., 64:].to(out.dtype)
    return out


def unpack_i(h, variant, *, project_quantized=True):
    """Recover the missing asinh offset from the zero row sum of the residual.

    Column-mass repair is optional and is not needed for the real-arithmetic
    inverse. If all DC estimates vanish, distribute surviving mass uniformly.
    """
    ge, gr, gp, k = _check(h, variant)
    rows = torch.cat((h[..., 64:128], h[..., 144:176]), -1).double()
    rows = rows.reshape(*h.shape[:-2], 3, 8, 3, D).transpose(-4, -3).flatten(-3, -2)
    b = (torch.expm1(_unpair(rows[..., 8, :].mean(-2, True) / gp) * LM) / D).clamp_min(0)
    local = _unpair(rows[..., :8, :].flatten(-3, -2))
    dc = local.mean(-1, True)
    a = (dc * SQ / ge).clamp(0, 1)
    total = a.sum(-2, True)
    wrow = torch.where(total > 0, a / den(total), torch.full_like(a, 1.0 / J))
    m = torch.where(total > 0, J * b.sum(-1, True) / den(total), 0.0)
    z = (local - dc) * math.asinh(k) / gr
    offset = (torch.logsumexp(-z, -1, True) - torch.logsumexp(z, -1, True)) / 2
    p = (m / k) * torch.sinh(z + offset) + J * wrow * b
    if project_quantized:
        p = p.clamp_min(0)
        cols = p.sum(-2, True)
        p = J * b * torch.where(cols > 0, p / den(cols), wrow)
    return p.roll(16, -1)


def unpack_v2i_s3(h):
    return unpack_i(h, "v2i_s3")


def unpack_v2i_s4(h):
    return unpack_i(h, "v2i_s4")


UNPACK = {"v2i_s3": unpack_v2i_s3, "v2i_s4": unpack_v2i_s4}


class V2IEncoder(V2HEncoder):
    def __init__(self, variant=V2I_VARIANTS[0]):
        if variant not in PARAMS:
            raise ValueError("unknown V2-I variant")
        super().__init__()
        self.variant = variant

    def _sketches(self, x, acquired, target=None):
        with torch.autocast(x.device.type, enabled=False):
            c25, p, anchor = self._components(x, acquired, target)
            h = write_i(c25, p, self.variant)
            return h, h, anchor

    @torch.no_grad()
    def all_sketches(self, x, acquired, target=None):
        with torch.autocast(x.device.type, enabled=False):
            c25, p, _ = self._components(x, acquired, target)
            return {C25: c25, **{v: write_i(c25, p, v) for v in V2I_VARIANTS}}


class V2I116Frontend(V2H116Frontend):
    """Inherit the all-dark guard, before-encoder cuts and append-only packing."""

    def __init__(self, source, *, encoder_variant=V2I_VARIANTS[0], mode="full"):
        if mode not in ("full", "power_only", "metadata_only") or encoder_variant not in PARAMS:
            raise ValueError("unsupported mode or encoder")
        DedicatedRelationalFrontend.__init__(self, source, mode=mode)
        self.encoder_variant = encoder_variant
        if self.encoder is not None:
            self.encoder = V2IEncoder(encoder_variant).to(self.u.device).requires_grad_(False).eval()
        self.eval()
