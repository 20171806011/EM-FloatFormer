"""Visible-only E1 graph + E2 signed block variation. No external side inputs.

Adapted from the supplied Dot V2-E1/E2 CPU references (E1 02e223fb,
E2 f9dc588e, masked reconstruction ca451bea). Rows = scale * 8 + region.
The only non-gain-invariant column is 48.  Complex pairs start at 64.
All reductions are within one visible page; the graph is not online causal.
"""

import math
import torch
from torch import nn
from torch.nn import functional as F

WIDTHS = (1, 4, 16)
ODD = tuple(range(65, 192, 2))
E2 = slice(16, 48)
CUTS = (0.125, 0.1875, 0.25)
VARIANTS = ("e2_only", "e1_e2_full", "without_cdf", "without_chron", "v2e_unified")


def den(a):
    return torch.where(a > 0, a, torch.ones_like(a))


def unit(z):
    return z / den(z.abs())


def radial(z):
    return z / (1 + z.abs().square()).sqrt()


def pack(z):
    return torch.view_as_real(z.resolve_conj()).flatten(-2)


def mean(z, ok):
    return torch.where(ok, z, 0).sum(-1) / ok.sum(-1).clamp_min(1)


def visible(x, acquired, target=None):
    if not (x.is_complex() or (x.is_floating_point() and x.ndim and x.shape[-1] == 2)):
        raise TypeError("complex IQ or trailing real pair required")
    shape = x.shape if x.is_complex() else x.shape[:-1]
    if len(shape) not in (2, 3) or shape[-1] < 128 or shape[-1] % 64:
        raise ValueError("[B,L] or [B,P,L]; L >= 128, L divisible by 64")
    if acquired is None:
        raise ValueError("acquisition mask required")
    if target is None:
        target = torch.zeros_like(acquired)
    for m in (acquired, target):
        if m.shape != shape or m.dtype != torch.bool or m.device != x.device:
            raise ValueError("exact boolean masks required")
    v = acquired & ~target
    if x.is_complex():
        x = torch.where(v, x, 0).to(torch.complex128)
    else:
        y = torch.where(v[..., None], x, 0).double()
        x = torch.complex(y[..., 0], y[..., 1])
    if not bool(torch.isfinite(x).all()):
        raise ValueError("nonfinite visible sample")
    if x.ndim == 2:
        x, v = x.unsqueeze(1), v.unsqueeze(1)
    return x, v


def normalize(x, v):
    p = torch.maximum(x.real.abs(), x.imag.abs()).amax(-1, keepdim=True).detach()
    s = torch.complex(x.real / den(p), x.imag / den(p))
    r = den(s.abs().square().sum(-1, keepdim=True) / v.sum(-1, keepdim=True).clamp_min(1)).sqrt()
    z = s / r
    level = torch.where(p > 0, ((den(p).log() + r.log()) / 8).tanh(), 0)
    first = ((x.real != 0) | (x.imag != 0)).int().argmax(-1, keepdim=True)
    a = x.gather(-1, first)
    m = den(torch.maximum(a.real.abs(), a.imag.abs()))
    u = unit(torch.complex(a.real / m, a.imag / m)).detach()
    return z, level, u


def arg(z):
    # Canonical angle on (-pi, pi], including either signed zero at Nyquist.
    a = torch.atan2(z.imag, z.real)
    return torch.where(z.abs() == 0, 0.0, torch.where(a == -math.pi, math.pi, a))


def wave(w, t):
    # exp(-i*w*t), integer t. Exact alternating signs, no sin(pi*t) residue.
    flip = w.abs() > math.pi / 2
    residual = torch.where(flip, w - w.sign() * math.pi, w)
    s = torch.where(flip & (t.remainder(2) == 1), -1.0, 1.0)
    a = residual * t
    return torch.complex(s * torch.cos(a), -s * torch.sin(a))


@torch.no_grad()
def blind(z, v):
    """Detached fit on [N,L] visible, normalized complex128 pages only."""
    n, length = z.shape
    t = torch.arange(length, device=z.device, dtype=torch.float64)[None]
    a, m = z.reshape(n, -1, 64), v.reshape(n, -1, 64)
    ok = m[..., 1:] & m[..., :-1]
    p = a[..., 1:] * a[..., :-1].conj()
    c = torch.where(ok, p, 0).sum(-1)
    mass = torch.where(ok, p.abs(), 0).sum(-1)
    power = c.abs() / ok.sum(-1).clamp_min(1)
    act = (ok.sum(-1) >= 16) & (c.abs() > 0.56 * mass) & (power > 0.002 * power.amax(-1, keepdim=True))
    # Consecutive active tiles define unlabeled islands, not query intervals.
    start = act & ~F.pad(act[:, :-1], (1, 0), value=False)
    ids = (start.long().cumsum(-1) * act).repeat_interleave(64, -1)
    weight = (power.sqrt() * act).repeat_interleave(64, -1) * v
    ncols = act.shape[1] + 1

    def grouped(q):
        return q.new_zeros((n, ncols)).scatter_add(1, ids, q)

    energy = grouped(weight.square())
    center = grouped(t * weight.square()) / den(energy)
    dt = t - center.gather(1, ids)
    strong = energy > 0.01 * energy.amax(-1, keepdim=True)
    keep = strong.gather(1, ids)
    weight = weight * keep
    freq = t.new_zeros((n, 1))
    good = (weight > 0).sum(-1, keepdim=True) >= 128

    # Circular continuation. Negative residual ties abstain; negative first
    # phasor is the valid fixed point pi, not a tie.
    for h in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        if h >= length:
            break
        same = (ids[:, h:] == ids[:, :-h]) & (ids[:, h:] > 0)
        cc = z[:, h:] * z[:, :-h].conj()
        pair = torch.where(same, cc, 0) * (weight[:, h:] * weight[:, :-h])
        r = pair.sum(-1, keepdim=True)
        s = pair.abs().sum(-1, keepdim=True)
        use = (r.abs() > 0.35 * s) & ((pair.abs() > 0).sum(-1, keepdim=True) >= 16)
        if h == 1:
            good = good & use
            freq = torch.where(use, arg(r), 0)
        else:
            adj = r * wave(freq, t.new_tensor(float(h)))
            tie = (adj.real < 0) & (adj.imag.abs() <= 1e-12 * adj.abs())
            good = good & ~(use & tie)
            freq = freq + torch.where(use & ~tie, arg(adj) / h, 0)

    for _ in range(3):
        y = weight * z * wave(freq, t)
        anchors = unit(grouped(y))
        residual = y * anchors.gather(1, ids).conj()
        k = (residual.real * dt.square()).sum(-1, keepdim=True)
        dk = (residual.imag * dt).sum(-1, keepdim=True) / den(k)
        good = good & (k > 0) & (dk.abs() <= 0.012)
        freq = freq + torch.where((k > 0) & (dk.abs() <= 0.012), dk, 0)
    freq = torch.where(freq > math.pi, freq - 2 * math.pi, freq)
    freq = torch.where(freq <= -math.pi, freq + 2 * math.pi, freq)
    y = weight * z * wave(freq, t)
    fit = grouped(y)
    rho = fit.abs() / den(grouped(y.abs()))
    worst = torch.where(strong, rho, 1.0).amin(-1, keepdim=True)
    fraction = torch.where(keep, z.abs().square(), 0).sum(-1, keepdim=True) / den(
        z.abs().square().sum(-1, keepdim=True)
    )
    gamma = ((worst - 0.72) / 0.18).clamp(0, 1) * ((fraction - 0.15) / 0.18).clamp(0, 1) * good
    return torch.where(gamma > 0, freq, 0), gamma, ids, weight, energy * strong


def run_features(y, ids, w, e):
    """General directed graph on detected islands. No pulse-role labels."""
    n = y.shape[0]
    phasor = unit(y.new_zeros(e.shape).scatter_add(1, ids, y * w))
    q = e / den(e.sum(-1, keepdim=True))
    h = q * phasor

    def past(a):
        return F.pad(a[:, :-1].cumsum(-1), (1, 0))

    def others(a):
        return past(a) + past(a.flip(-1)).flip(-1)

    incident = phasor * others(h).conj() / den(others(q))
    chron = (h * past(h).conj()).sum(-1, keepdim=True) / den((q * past(q)).sum(-1, keepdim=True))
    weight = w.square().reshape(n, 8, -1)

    def local(value):
        return (value.gather(1, ids).reshape(n, 8, -1) * weight).sum(-1) / den(weight.sum(-1))

    count = torch.zeros_like(e).scatter_add(1, ids, (w > 0).double())
    amp = (e / den(count)).sqrt()
    # Symmetric relative scale on the same graph, never an early/late sign.
    valid = (e > 0).double()
    other_count = others(valid)
    neighbor = others(valid * amp) / den(other_count)
    contrast = (amp - neighbor) / den(amp + neighbor) * (other_count > 0)
    # Compress island mass before measuring participation. A weak second
    # component must still discount a globally ordered prefix map.
    root = e.sqrt().sqrt()
    concentration = (root / den(root.sum(-1, keepdim=True))).square().sum(-1, keepdim=True)
    return local(incident), chron.expand(-1, 8), local(amp), local(contrast), concentration


def filt(x, m, taps):
    w = taps.numel()
    support = m.unfold(-1, w, 1).all(-1)
    filt_x = (x.unfold(-1, w, 1) * taps).sum(-1)
    return (F.pad(torch.where(support, filt_x, 0), (w - 1, 0)), F.pad(support, (w - 1, 0), value=False))


def directed(z):
    return torch.stack([z * F.pad(z[:, :-d], (d, 0)).conj() for d in range(1, 8)], -1)


def combine(h, e):
    if h.shape[-2:] != (24, 192) or e.shape != h.shape[:-1] + (32,):
        raise ValueError("expected shared shape [...,24,192] and [...,24,32]")
    if h.dtype != torch.float32 or e.dtype != torch.float32 or e.device != h.device:
        raise ValueError("combine same-device FP32 before BF16 export")
    return torch.cat((h[..., :16], e, h[..., 48:]), -1)


def signed_maps(x, acquired, target=None):
    """[... ,2,64], signed changes of *linear* block power. Never bridge a gap."""
    y, v = visible(x, acquired, target)
    if acquired.ndim == 2:
        y, v = y[:, 0], v[:, 0]
    scale = den(torch.maximum(y.real.abs(), y.imag.abs()).amax(-1, keepdim=True))
    power = (y.real / scale).square() + (y.imag / scale).square()
    shape = power.shape[:-1] + (64, power.shape[-1] // 64)
    valid = v.reshape(shape).all(-1)
    p = torch.where(valid, power.reshape(shape).mean(-1), 0)
    p = p / den(p.amax(-1, keepdim=True))
    d = torch.where(valid[..., 1:] & valid[..., :-1], p[..., 1:] - p[..., :-1], 0)
    d = torch.cat((torch.zeros_like(p[..., :1]), d), -1)
    return torch.stack((d.relu(), (-d).relu()), -2), valid


def e2_features(x, acquired, target=None):
    """Returns [B,24,32] or [B,P,24,32]. E2 has no conjugation-odd columns."""
    raw, valid = signed_maps(x, acquired, target)

    def rows(y):
        return y.unflatten(-1, (8, 8)).transpose(-3, -2).flatten(-2)

    scales = []
    for tau in CUTS:
        # Continuous soft dead zone. Unit sum if present, all-zero otherwise.
        d = (raw - tau).relu()
        cdf = d.cumsum(-1) / den(d.sum(-1, keepdim=True))
        cdf = torch.where(valid.unsqueeze(-2), cdf, 0)
        scales.append(torch.cat((rows(raw), rows(cdf)), dim=-1))
    return torch.cat(scales, -2).float()


def control(full, variant):
    """Parameter-free masks, before export. Keep row and column indices fixed."""
    if variant == "e1_e2_full":
        return full
    if variant == "e2_only":
        out = torch.zeros_like(full)
        out[..., E2] = full[..., E2]
        return out
    out = full.clone()
    if variant == "without_cdf":
        out[..., 32:48] = 0
    elif variant == "without_chron":
        out[..., 132:134] = 0
    else:
        raise ValueError("not a full-sketch control")
    return out


def balanced(full, power, valid, contrast, concentration):
    """A single continuous, reflection-respecting transformation for every page.

    Dilated pooling mixes each prefix column only with the same subblock
    phase in the other seven regions. Keep 1/8 local detail. Suppress the
    order cue as island participation increases. No decoded edge locations,
    label, query, global dataset statistics, or per-task routing.
    """
    h = full.reshape(-1, 3, 8, 192)
    out = torch.zeros_like(h)
    # Inverse participation of linear envelope power among valid blocks.
    # Flat sustained signals retain carrier harmonics; sparse envelopes do
    # not acquire a large frequency-dependent code via boxcar side lobes.
    p = (power * valid).flatten(1)
    div = valid.flatten(1).sum(1) * p.square().sum(1)
    flat = (p.sum(1).square() / den(div)).clamp(0, 1).float()[:, None, None, None] ** 4
    trust = concentration.float()[:, None, None, :] ** 8
    support = valid[:, None, :, None, :]
    cdf = h[..., 32:48].unflatten(-1, (2, 8))
    presence = cdf.amax((2, 4), keepdim=True)
    centered = (cdf - 0.5 * presence) * support
    low = centered.sum(2, keepdim=True) / support.sum(2, keepdim=True).clamp_min(1)
    mix = ((7 * low + centered) / 8 * support).flatten(-2)
    out[..., 32:48] = 0.5 * trust * (1 - flat) * mix
    out[..., 16:32] = h[..., 16:32] / 32
    # The dim residual preserves a differentiable raw filter path. No
    # chronological phasor, anchor-relative phase or uncorrected lag bank.
    out[..., 0:8] = h[..., 0:8] / 128
    out[..., 48] = h[..., 48] / 128
    out[..., 49] = 0.75 * h[..., 49]
    out[..., 52:60] = h[..., 52:60] / 128
    out[..., 62] = 2 * contrast.float()[:, None, :] * h[..., 51].sqrt()
    out[..., 128:130] = 0.75 * flat * h[..., 128:130]
    out[..., 130:132] = h[..., 130:132] * h[..., 51:52].sqrt()
    out[..., 136:138] = 0.5 * flat * h[..., 136:138]
    return out.reshape_as(full)


class V2EEncoder(nn.Module):
    """Real raw taps and shared positive edge gains; initialized to Dot values."""

    def __init__(self, variant="v2e_unified"):
        super().__init__()
        if variant not in VARIANTS:
            raise ValueError("unknown physical variant")
        self.variant = variant
        self.edge_logit = nn.Parameter(torch.zeros(32))
        self.taps = nn.ParameterList([nn.Parameter(torch.ones(k)) for k in (4, 16)])

    def _sketches(self, x, a, t=None):
        if any(p.dtype != torch.float32 for p in self.parameters()):
            raise ValueError("export only; parameters must be FP32")
        with torch.autocast(device_type=x.device.type, enabled=False):
            vraw, mask = visible(x, a, t)
            b, p, length = vraw.shape
            n, r, k = b * p, length // 8, length // 64
            v = mask.reshape(n, length)
            z, level, u = normalize(vraw.reshape(n, length), v)
            freq, gamma, ids, wt, en = blind(z, v)
            y = z * wave(freq, torch.arange(length, device=x.device, dtype=torch.float64)[None])
            inc, chron, strength, contrast, concentration = run_features(y, ids, wt, en)
            zz, mm, yy = (s.reshape(n, 8, r) for s in (z, v, y))

            def sub(q):
                return q.reshape(n, 8, 8, k)

            raw_power = mean(sub(zz).abs().square(), sub(mm))
            level8 = level.expand(-1, 8)
            g = gamma.expand(-1, 8)
            a1 = zz[..., 1:] * zz[..., :-1].conj()
            a1 = torch.where(mm[..., 1:] & mm[..., :-1], a1, 0)
            r1 = a1.sum(-1) / den(a1.abs().sum(-1))
            p1 = a1.sum((-1, -2)) / den(a1.abs().sum((-1, -2)))
            carrier = wave(freq, freq.new_tensor(-1.0)).expand(-1, 8)
            scalars = torch.stack(
                (level8, mm.double().mean(-1), g, (wt.reshape(n, 8, r) > 0).double().mean(-1)), -1
            )
            local = torch.stack(
                (
                    mean(zz.abs().square(), mm).sqrt(),
                    raw_power.amax(-1).sqrt(),
                    strength,
                    mean(zz.abs(), mm),
                ),
                -1,
            )
            rows = []

            for j, width in enumerate(WIDTHS):
                box = z.real.new_ones(width) / width
                if j == 0:
                    taps = box
                else:
                    param = self.taps[j - 1].double()
                    taps = param / param.abs().sum().clamp_min(1)
                f, ok = filt(zz, mm, taps)
                base, _ = filt(yy, mm, box)
                power = mean(sub(f).abs().square(), sub(ok))
                rm, bm = mean(sub(f), sub(ok)), mean(sub(base), sub(ok))
                raw, mu = mean(f, ok), mean(base, ok)

                def lag(d, split):
                    if d >= r:
                        return torch.zeros_like(rm if split else raw)
                    c = F.pad(f[..., d:] * f[..., :-d].conj(), (d, 0))
                    good = F.pad(ok[..., d:] & ok[..., :-d], (d, 0), value=False)
                    return mean(sub(c), sub(good)) if split else mean(c, good)

                real = torch.cat(
                    (
                        radial(power),
                        sub(ok).double().mean(-1),
                        z.real.new_zeros(n, 8, 32),
                        scalars,
                        radial(raw_power),
                        radial(local),
                    ),
                    -1,
                )
                rest = torch.stack(
                    (
                        r1,
                        g * carrier,
                        g * inc,
                        g * chron,
                        radial(raw * u.conj()),
                        p1[:, None].expand(-1, 8),
                        *(radial(lag(d, False)) for d in (8, 16, 32)),
                    ),
                    -1,
                )
                pairs = torch.cat(
                    (
                        radial(rm * u[:, :, None].conj()),
                        g[..., None] * radial(bm * u[:, :, None].conj()),
                        (g * radial(mu * u.conj()))[..., None],
                        g[..., None] * radial(directed(mu)),
                        radial(directed(raw)),
                        rest,
                        *(radial(lag(d, True)) for d in (1, 2, 4)),
                    ),
                    -1,
                )
                row = torch.cat((real, pack(pairs)), -1)
                rows.append(torch.where(ok.any(-1, keepdim=True), row, 0))
            h = torch.stack(rows, 1).reshape(b, p, 24, 192).float()
            edge = e2_features(vraw, mask) * (1 + 0.5 * self.edge_logit.tanh())
            full = combine(h, edge)
            unified = balanced(full, raw_power, sub(mm).all(-1), contrast, concentration)
            return full, unified, u.reshape(b, p).to(torch.complex64)

    def _run(self, x, a, t=None):
        full, unified, anchor = self._sketches(x, a, t)
        h = unified if self.variant == "v2e_unified" else control(full, self.variant)
        return h, anchor

    def forward(self, x, acquired, target=None):
        return self._run(x, acquired, target)[0]

    def export_h(self, x, acquired, target=None):
        return self(x, acquired, target).bfloat16()


def masked_pages(x, a, t, length=8192, hop=None):
    """Draw T upstream on the entire parent. Return visible X,A,T,targets,first owner."""
    if x.ndim != 2 or not x.is_complex() or x.shape[1] < 1:
        raise ValueError("nonempty [B,L] complex parents")
    if any(m.dtype != torch.bool or m.shape != x.shape or m.device != x.device for m in (a, t)):
        raise ValueError("exact parent masks")
    hop = length if hop is None else hop
    if length < 128 or length % 64 or not 0 < hop <= length:
        raise ValueError("page geometry")
    n = x.shape[1]
    last = max(0, (n - length + hop - 1) // hop) * hop

    def pages(y):
        return F.pad(y, (0, last + length - n)).unfold(-1, length, hop)

    obs = pages(torch.where(a & ~t, x, 0))
    truth = pages(torch.where(a & t, x.detach(), 0))
    owner = torch.ones_like(obs, dtype=torch.bool)
    owner[:, 1:, : length - hop] = False
    return obs, pages(a), pages(t), truth, owner & pages(torch.ones_like(a))


class V2EMaskedDecoder(nn.Module):
    def __init__(self, length):
        super().__init__()
        if length < 128 or length % 64:
            raise ValueError("invalid page length")
        even = torch.ones(192, dtype=torch.bool)
        even[list(ODD)] = False
        self.register_buffer("even", even, persistent=False)
        self.re = nn.Linear(9 * int(even.sum()), length // 8)
        self.im = nn.Linear(9 * len(ODD), length // 8, bias=False)

    def forward(self, h):
        b, p = h.shape[:2]
        a = h.reshape(b, p, 3, 8, 192).transpose(2, 3)
        pad = torch.zeros_like(a[:, :, :1])
        l, r = torch.cat((pad, a[:, :, :-1]), 2), torch.cat((a[:, :, 1:], pad), 2)
        context = torch.cat((l, a, r), 3)
        re = self.re(context[..., self.even].flatten(-2))
        im = self.im(context[..., ~self.even].flatten(-2))
        return torch.complex(re, im).reshape(b, p, -1)


def objective(encoder, decoder, obs, a, t, truth, owner):
    """Use masked_pages return tuple. None => skip optimizer, including decay."""
    if (
        obs.ndim != 3
        or not obs.is_complex()
        or not truth.is_complex()
        or truth.shape != obs.shape
        or truth.device != obs.device
        or any(
            m.shape != obs.shape or m.dtype != torch.bool or m.device != obs.device for m in (a, t, owner)
        )
    ):
        raise ValueError("masked page shapes")
    take = a & t & owner
    if not bool(take.any()):
        return None
    with torch.autocast(device_type=obs.device.type, enabled=False):
        h, u = encoder._run(obs, a, t)
        pred = decoder(h) * u[..., None]
        if pred.shape != obs.shape or not bool(torch.isfinite(truth[take]).all()):
            raise ValueError("decoder mismatch or invalid targets")
        return (pred[take] - truth[take].detach()).abs().square().mean()


def masked_step(encoder, decoder, optimizer, batch):
    """Even decoupled weight decay must not run on an empty target set."""
    loss = objective(encoder, decoder, *batch)
    if loss is None:
        return None
    if not bool(loss.isfinite()):
        raise ValueError("nonfinite reconstruction error")
    optimizer.zero_grad(set_to_none=True)
    loss.backward()
    optimizer.step()
    return loss.detach()
