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
from .phase2_v2e_116tok import V2E116Frontend
from .phase2_v2_116tok import DedicatedRelationalFrontend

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


class V2F116Frontend(V2E116Frontend):
    """Inherit V2E's before-finite masking, early cut and append-only synthesis."""

    def __init__(self, source, *, encoder_variant=V2F_VARIANTS[1], mode="full"):
        if mode not in ("full", "power_only", "metadata_only") or encoder_variant not in V2F_VARIANTS:
            raise ValueError("unsupported mode or encoder")
        DedicatedRelationalFrontend.__init__(self, source, mode=mode)
        self.encoder_variant = encoder_variant
        if self.encoder is not None:
            self.encoder = V2FEncoder(encoder_variant).to(self.u.device).requires_grad_(False).eval()
        self.eval()


L = 8192
EVEN = [j for j in range(192) if j not in ODD]
GROUPS = [list(range(8)) + list(range(50, 64)), list(range(16, 48))]
GROUPS += [list(range(i + p, i + 64, 2)) for i in (64, 128) for p in (0, 1)]


def cell(x):
    return x.unflatten(-1, (64, 128))


def reg(x):
    return x.unflatten(-1, (8, 8))


def bank_inputs(x, v):
    """FP64 scaling oracle; only the normalized data enter the FP32 FIRs."""
    y, m = visible(x, v)
    if y.shape[-1] != L:
        raise ValueError("expected 8192 samples")
    m = m.flatten(0, 1)
    z, level, u = normalize(y.flatten(0, 1), m)
    return z.cfloat(), m, u.cfloat(), level.float()


class Bank(nn.Module):
    def __init__(self):
        super().__init__()
        self.fir = nn.ParameterList()
        for w in (7, 15, 31):
            k = torch.arange(w) - w // 2
            f = torch.arange(4)[:, None] / 6
            h = (2 * math.pi * f * k).cos() * torch.hann_window(w, periodic=False)
            self.fir.append(nn.Parameter(F.normalize(h) + 0.01 * torch.randn_like(h)))
        self.mix = nn.ModuleList(nn.Linear(len(i), len(i), bias=False) for i in GROUPS)

    def physical(self, z, v, u, level):
        n = z.shape[0]
        iq = torch.view_as_real(z).transpose(1, 2).reshape(2 * n, 1, L)
        cells = cell(v)
        frac = cells.float().mean(-1)
        raw = mean(cell(z.abs().square()), cells)
        ok = frac >= 0.5
        link = ok[:, 1:] & ok[:, :-1] & cells[:, 1:, 0] & cells[:, :-1, -1]
        rows = []
        for w, d in zip(self.fir, (1, 4, 16)):

            def conv(y, h):
                return F.conv1d(y, h[:, None], padding=h.shape[-1] // 2)

            scale = (conv(v[:, None].float(), w.square()) + 1.0e-6).sqrt()
            a, b = conv(iq, w).reshape(n, 2, 4, L).unbind(1)
            f = (torch.complex(a, b) / scale) * v[:, None]
            p = mean(cell(f.abs().square()), cells[:, None])
            diff = p[:, :, 1:] - p[:, :, :-1]
            c = diff / den(p[:, :, 1:] + p[:, :, :-1])

            def edge(q):
                return reg(F.pad(q.relu().mean(1) * link, (1, 0)))

            pw = reg(p.mean(1))
            cover = reg(frac)
            s = torch.stack(
                (level.expand(-1, 8), cover.mean(-1), radial(pw.mean(-1)), radial(pw.amax(-1))), -1
            )
            even = torch.cat(
                (
                    radial(pw),
                    cover,
                    radial(edge(diff)),
                    radial(edge(-diff)),
                    edge(c),
                    edge(-c),
                    s,
                    radial(reg(raw)),
                    radial(reg(p).mean(-1).transpose(1, 2)),
                ),
                -1,
            )
            anchor = mean(cell(f), cells[:, None]) * u[:, None].conj()
            cross = F.pad(f[..., d:] * f[..., :-d].conj(), (d, 0))
            valid = F.pad(v[:, d:] & v[:, :-d], (d, 0))
            lag = mean(cell(cross), cell(valid)[:, None])

            def pairs(y):
                return pack(radial(reg(y).transpose(1, 2).flatten(-2)))

            row = torch.cat((even, pairs(anchor), pairs(lag)), -1)
            rows.append(torch.where(cover.sum(-1, True) > 0, row, 0))
        h = torch.cat(rows, 1)
        return h

    def forward(self, z, v, u, level, *, amp=False):
        # White-list only the six real, bias-free maps. Not conv1d or tanh.
        with torch.autocast(z.device.type, enabled=False):
            h = self.physical(z, v, u, level)
            if not torch.isfinite(h).all():
                raise FloatingPointError("FIR activation")
            out = h.clone()
            for cols, layer in zip(GROUPS, self.mix):
                with torch.autocast(
                    z.device.type, enabled=amp, dtype=torch.bfloat16, cache_enabled=False
                ):
                    mid = layer(h[..., cols])
                if not torch.isfinite(mid).all():
                    raise FloatingPointError("hidden activation")
                out[..., cols] = h[..., cols] + 0.1 * mid.float().tanh()
            return out


class V2FSSLResidualEncoder(nn.Module):
    """prior=None: F-only. Frozen reference is a copy, never a detach of the live branch."""

    def __init__(self, base_encoder=None, *, prior=None):
        super().__init__()
        if prior is not None:
            if base_encoder is not None:
                raise ValueError("supply a single prior")
            base_encoder = prior
        self.bank = Bank()
        self.base_encoder = base_encoder
        self.ref = None
        if base_encoder is not None:
            self.base_encoder.eval().requires_grad_(False)
            self.ref = copy.deepcopy(self.bank).eval().requires_grad_(False)

    def train(self, mode=True):
        super().train(mode)
        if self.ref is not None:
            self.ref.eval()
            self.base_encoder.eval()
        return self

    def amp_pairs(self):
        return ((self.bank, nn.Identity()), None if self.ref is None else (self.ref, nn.Identity()))

    def train_view(self, x, acquired, target=None, *, amp=False):
        with torch.autocast(x.device.type, enabled=False):
            y, v = visible(x, acquired, target)
            args = bank_inputs(y, v)
            h = self.bank(*args, amp=amp).reshape(*v.shape[:2], 24, 192)
            if self.ref is not None:
                with torch.no_grad():
                    b = self.base_encoder(y, v)
                    r = self.ref(*args, amp=amp).reshape_as(h)
                if b.dtype != torch.float32 or b.shape != h.shape:
                    raise ValueError("invalid frozen base")
                h = b - 0.25 * (r - h)  # subtract positive zero to preserve negative zero
            return h, args[2].reshape(*v.shape[:2], 1)

    def forward(self, x, acquired, target=None):
        return self.train_view(x, acquired, target)[0]

    def export_h(self, x, acquired, target=None):
        return self(x, acquired, target).bfloat16()


class V2FMaskedDecoder(nn.Module):
    """Training-only, neighboring regions; the phase anchor lives outside the decoder."""

    def __init__(self, length=L):
        super().__init__()
        if length != L:
            raise ValueError("expected 8192 samples")

        def net(dim, bias):
            return nn.Sequential(
                nn.Linear(dim * 9, 64, bias=bias), nn.Tanh(), nn.Linear(64, L // 8, bias=bias)
            )

        self.re, self.im = net(len(EVEN), True), net(len(ODD), False)

    def forward(self, h):
        with torch.autocast(h.device.type, enabled=False):
            r = h.float().unflatten(-2, (3, 8)).transpose(-3, -2)
            zero = torch.zeros_like(r[:, :, :1])
            a = torch.cat([zero, r, zero], 2)
            c = torch.cat([a[:, :, j : j + 8] for j in range(3)], 3)
            return torch.complex(
                self.re(c[..., EVEN].flatten(-2)), self.im(c[..., list(ODD)].flatten(-2))
            ).flatten(-2)


def boundary_test(enc, dec, data):
    """Supervise only endpoints of >=8 sample holes; pull back via visible flanks."""
    x, v, y, take = data

    def left(z):
        return F.pad(z[..., :-1], (1, 0))

    def right(z):
        return F.pad(z[..., 1:], (0, 1))

    runs = take.unfold(-1, 8, 1).all(-1)
    first = left(v) & F.pad(runs, (0, 7))
    last = right(v) & F.pad(runs, (7, 0))
    ids = first | last
    if not ids.any():
        raise ValueError("no boundary targets")
    flank = reg(cell(right(first) | left(last)).any(-1)).repeat(1, 1, 3, 1)
    h, u = enc.train_view(x, v)
    cost = ((u * dec(h))[ids] - y[ids].detach()).abs().square().mean()
    g = torch.autograd.grad(cost, h, retain_graph=True)[0]
    out = dict(targets=int(ids.sum()))
    for name, col, m in [
        ("edge", slice(16, 48), flank.repeat(1, 1, 1, 4)),
        ("lag", slice(128, 192), flank.repeat(1, 1, 1, 4).repeat_interleave(2, -1)),
    ]:
        pull = (h[..., col] * g[..., col].detach() * m).sum()
        vals = [
            float(j.abs().sum())
            for j in torch.autograd.grad(pull, tuple(enc.bank.fir), retain_graph=True)
        ]
        if not all(math.isfinite(s) and s > 0 for s in vals):
            raise RuntimeError("blocked FIR path")
        out[name] = vals
    return out
