"""Fixed CPU G2 scenes on actual V2F encoders, F1 reconstruction, host contract and G1."""

import copy
import math
import time
from fractions import Fraction as F
from unittest.mock import patch

import torch

from .phase2_v2e_116tok_cpu_audit import bit_equal
from .phase2_v2e_interference_cpu_audit import TIME, PHASE, PROMO, tensor_hash, p
from .phase2_v2e_encoder import masked_pages
from .phase2_v2f_encoder import (
    V2F_VARIANTS,
    V2FEncoder,
    V2FMaskedDecoder,
    V2FSSLResidualEncoder,
    boundary_test,
    bank_inputs,
)
from .phase2_v2g_host_amp32 import (
    CausalToyHost,
    Qwen35HostPrefixAdapter,
    prefill_host,
    decode_next_token,
    amp32_step,
)
from . import phase2_v2g_prereg as g1
from .phase2_v2f_runtime import new_run, checkpoint

SCENES = (
    ("one", math.inf),
    ("one", 10),
    ("edge", math.inf),
    ("edge", 20),
    ("edge", 10),
    ("dual", 10),
    ("dual", 15),
    ("dual", 20),
    ("dual", 25),
    ("phase", math.inf),
    ("phase", 20),
)
PERTURBATIONS = {"Q": (0.0, 1.0), "U": (1.0, 1.0), "R": (1.0, 0.25)}

L = 8192
N = 128


def scene(kind, snr, seed):
    g = torch.Generator().manual_seed(seed)

    def u(lo=0.0, hi=1.0):
        return lo + (hi - lo) * torch.rand(N, 1, generator=g, dtype=torch.double)

    t = torch.arange(L)[None]

    def f():
        return u(0.04, 0.42) * u(-1, 1).sign()

    f1, f2 = f(), f()
    while ((f2 - f1).abs() < 0.08).any():
        f2 = torch.where((f2 - f1).abs() < 0.08, f(), f2)
    d1, d2 = u(0.12, 0.40), u(0.12, 0.40)
    s1, s2 = u() * (1 - d1), u() * (1 - d2)
    gain = u(-6, 0)
    if kind in ("edge", "phase"):
        d1 = d2 = u(0.12, 0.30)
        a, b = u(0.04, 0.15), u(0.54, 0.65)
        rev = u() < 0.5
        s1, s2 = torch.where(rev, a, b), torch.where(rev, b, a)
        gain = u(-15, -6)
        if kind == "phase":
            f2 = f1

    def sig(s, d, w, ph):
        return ((t >= s * L) & (t < (s + d) * L)) * torch.exp(1j * (2 * math.pi * w * t + ph))

    ph1, ph2 = u(-math.pi, math.pi), u(-math.pi, math.pi)
    amp = 0 if kind == "one" else 10 ** (gain / 20)
    noise = torch.randn(N, L, generator=g, dtype=torch.complex128) * 10 ** (-snr / 20)
    x = sig(s1, d1, f1, ph1) + amp * sig(s2, d2, f2, ph2) + noise
    return (
        x.cfloat(),
        torch.cat((f1, f2), 1),
        torch.cat((s1, s2, s1 + d1, s2 + d2), 1) * 64,
        (ph2 - ph1).flatten(),
    )


def unpack(h, gain=0.25):
    b = torch.cat((h[..., 64:128], h[..., 144:176]), -1)
    b = b.reshape(-1, 3, 8, 3, 32).transpose(1, 2).flatten(2, 3)[:, :, :8].reshape(-1, 64, 16, 2) / gain
    a, d = b.unbind(-1)
    z = torch.cat(((a - d).flip(-1), a + d), -1).clamp(0, 5)
    return torch.expm1(z * math.log(33)) / 32


def peak2(a, gap):
    i = a.argmax(-1, True)
    b = a.masked_fill((torch.arange(a.shape[-1]) - i).abs() < gap, -1)
    j = b.argmax(-1, True)
    ind = torch.cat((i, j), -1)
    return ind, a.gather(-1, ind)


def hit2(ind, ref, mag, tol):
    ok = lambda q: (q - ref).abs().amax(1) <= tol
    return (ok(ind) | ok(ind.flip(1))) & (mag.amin(1) > 0)


def edge_peaks(h, mode, gain):
    if mode == "smooth":
        d = h[:, :8, 176:192:2].flatten(-2)
        e = torch.stack((d, -d), 1)
    elif mode == "band":
        p = unpack(h, gain)
        idx, _ = peak2(p.sum(1), 2)
        x = p.gather(-1, idx[:, None].expand(-1, 64, -1)).sum(-1)
        d = torch.diff(x, prepend=torch.zeros_like(x[:, :1]))
        e = torch.stack((d, -d), 1)
    else:
        i = 16 if mode == "raw" else 32
        e = h[:, :8, i : i + 16].reshape(-1, 8, 2, 8).transpose(1, 2).flatten(-2)
        if mode == "cdf":
            e = torch.diff(e, prepend=torch.zeros_like(e[..., :1]))
    a, w = peak2(e, 2)
    return a, w


def draw(a, seed):
    # CPU; derive per-parent seeds upstream, never redraw per overlapping crop.
    r = torch.Generator().manual_seed(seed)
    m = torch.rand(a.shape, generator=r) < 0.03
    for row in m:
        for j in range(0, len(row), L):
            for k, i in enumerate(torch.randperm(4, generator=r).tolist()):
                w = (16, 128, 512, 1024)[i]
                l = j + 2048 * k + int(torch.randint(384, 2048 - w - 383, (), generator=r))
                row[l - 384 : l + w + 384] = False
                row[l : l + w] = True
    return m & a


def parent():
    torch.manual_seed(60413)
    n = L + L // 2
    k = torch.arange(n)
    tone = lambda f: torch.polar(torch.ones(n), 2 * math.pi * f * k)
    x = (
        tone(0.07)
        + 0.7 * (k >= 2012) * tone(-0.29)
        + 20 * ((k > 8135) & (k < 8310)) * tone(0.38)
        + 0.03 * torch.randn(n, dtype=torch.complex64)
    )[None]
    a = torch.ones_like(x, dtype=torch.bool)
    a[:, 7305:7350] = False
    mask = draw(a, 902)

    obs, acquired, target, y, owner = masked_pages(x, a, mask, length=L, hop=L // 2)
    v = acquired & ~target
    take = acquired & target & owner
    assert int(take.sum()) == int(mask.sum()) and not v[take].any()
    bit_equal(obs[:, 0, L // 2 :], obs[:, 1, : L // 2])
    return (obs, v, y, take), acquired, target


def readings(kind, h, truth, gain, extended):
    """Save predecision outputs as well as individual binary decisions."""
    f, t, ph = truth
    out, passes = {}, {}
    if kind == "one":
        z = h[:, 0, 128:130]
        out["lag"] = z.tolist()
        freq = torch.atan2(z[:, 1], z[:, 0]) / (2 * math.pi)
        passes["lag_AB"] = ((freq - f[:, 0]).abs() <= 1 / 32) & (z.abs().sum(-1) > 0)
    extra = {}
    if extended and kind in ("one", "dual"):
        i, w = peak2(unpack(h, gain).sum(1), 2)
        ff = (i + 0.5) / 32 - 0.5
        out.update(peaks=ff.tolist(), magnitude=w.tolist())
        if kind == "one":
            passes["band"] = ((ff[:, 0] - f[:, 0]).abs() <= 1 / 32) & (w[:, 0] > 0)
            passes["false2_5pct"] = w[:, 1] > 0.05 * w[:, 0]
        else:
            hit = hit2(ff, f, w, 1 / 32)
            err = torch.minimum((ff - f).abs().amax(1), (ff.flip(1) - f).abs().amax(1))
            extra["maxerr"] = float(err.max())
            passes.update(
                two=hit,
                swap=(ff.flip(1) - f).abs().amax(1) <= 1 / 32,
                two_5pct=hit & (w[:, 1] > 0.05 * w[:, 0]),
            )
    if kind == "edge":
        for mode in ["raw", "cdf"] + (["band", "smooth"] if extended else []):
            a, w = edge_peaks(h, mode, gain)
            out[mode] = dict(index=a.tolist(), magnitude=w.tolist())
            passes[mode] = hit2(a[:, 0], t[:, :2], w[:, 0], 1.1) & hit2(a[:, 1], t[:, 2:], w[:, 1], 1.1)
    if kind == "phase":
        j = ((t[:, :2] + t[:, 2:]) / 16).long()
        i = torch.arange(len(h))
        z = h[i, j[:, 1], 130:132]
        amp = h[i[:, None], j, 62]
        out.update(phase=z.tolist(), amp=amp.tolist())
        err = (torch.atan2(z[:, 1], z[:, 0]) - ph).cos()
        passes.update(phase=(err >= math.sqrt(0.5)) & (z.abs().sum(-1) > 0), order=amp[:, 0] > amp[:, 1])
    return dict(
        outputs=out,
        bits={k: a.int().tolist() for k, a in passes.items()},
        metrics={**extra, **{k: int(a.sum()) for k, a in passes.items()}},
    )


@torch.no_grad()
def invariants(enc):
    torch.manual_seed(8421)
    x = torch.randn(4, 2, L, dtype=torch.cdouble)
    a = torch.rand(x.shape) > 0.08
    t = torch.rand(x.shape) < 0.2
    a[0] = False
    a[1] = True
    t[1] = False
    v = a & ~t
    bad = x.masked_fill(~v, complex(math.nan, math.inf))
    h = enc(x, a, t)
    bit_equal(enc(bad, a, t), h)
    bit_equal(enc(torch.view_as_real(bad), a, t), h)
    assert not h[0].any() and not h[..., 177::2].any() and h.isfinite().all()
    bit_equal(h[1:2], enc(x[1:2], a[1:2], t[1:2]))
    r = enc(x * complex(0.6, 0.8), a, t)
    q = enc(x.conj(), a, t)
    q[..., 65::2].neg_()
    rotation, conjugation = [float((k - h).abs().max()) for k in (r, q)]
    assert max(rotation, conjugation) < 2e-6
    scales = []
    for n in (128, 4096, L):
        z = torch.zeros(2, n, dtype=torch.cdouble)
        z[0, 0] = 1e300
        z[1, 1] = 1e-300j
        out = enc(z, torch.ones_like(z, dtype=torch.bool))
        assert out.shape == (2, 1, 24, 192) and out.isfinite().all()
        scales.append(dict(length=n, max_abs=float(out.abs().max())))
    try:
        enc(bad.masked_fill(v, complex(math.nan, 0)), a, t)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted visible poison")
    return dict(
        seed=8421,
        extremes=scales,
        rotation=rotation,
        conjugation=conjugation,
        dark_bytes_equal=True,
        rejected_visible_nan=True,
        isolated_pages_equal=True,
    )


@torch.no_grad()
def pressure(kind, snr, seed, encoders):
    x, *truth = scene(kind, snr, seed)
    result = dict(
        kind=kind,
        db=snr if snr < 100 else "clean",
        seed=seed,
        N=N,
        L=L,
        sha256_x=tensor_hash(x),
        targets=dict(zip(("f", "t", "ph"), [v.tolist() for v in truth])),
        arms={},
    )
    for arm, enc in encoders.items():
        raw = torch.cat([enc(z, torch.ones_like(z, dtype=torch.bool))[:, 0] for z in x.split(16)])
        assert raw.shape == (N, 24, 192) and raw.isfinite().all()
        gain = 0.125 if arm == V2F_VARIANTS[2] else 0.25
        row = result["arms"][arm] = {}
        for mode, (host, factor) in PERTURBATIONS.items():
            h = ((host + factor * raw).bfloat16().float() - host) / factor
            row[mode] = readings(kind, h, truth, gain, arm != V2F_VARIANTS[0])
    return result


def _same_state(a, b):
    if torch.is_tensor(a):
        bit_equal(a.reshape(-1), b.reshape(-1))
    elif isinstance(a, (tuple, list)):
        for i, j in zip(a, b, strict=True):
            _same_state(i, j)
    elif isinstance(a, dict):
        assert a.keys() == b.keys()
        for k in a:
            _same_state(a[k], b[k])
    else:
        assert a == b


def ssl(prior):
    data, a, t = parent()
    x, v, y, take = data
    assert torch.isfinite(y[take]).all()
    enc, dec = V2FSSLResidualEncoder(prior), V2FMaskedDecoder()
    net, ref = enc.amp_pairs()
    dirty = x.masked_fill(~v, complex(math.nan, math.inf))
    h, u = enc.train_view(x, a, t, amp=True)
    bit_equal(h, enc.train_view(dirty, a, t, amp=True)[0])
    base = prior(x, v) if prior is not None else None
    flips = None
    if base is not None:
        bit_equal(h, base)
        bit_equal(enc(x, v), base)
        flips = int((base.signbit() != (base + 0.0).signbit()).sum())
        assert flips > 0
    params = [p for p in enc.parameters() if p.requires_grad]
    count = sum(p.numel() for p in params)
    assert count == 5816
    params += list(dec.parameters())
    opt = torch.optim.AdamW(params, lr=3e-4, weight_decay=0.01)

    def loss(h):
        return ((u * dec(h))[take] - y[take]).abs().square().mean()

    def step(obj):
        return amp32_step(dirty, a, t, prior, net, ref, obj, opt)

    boundary = boundary_test(enc, dec, data)
    rows = []
    seen = []
    hook = enc.bank.mix[0].register_forward_hook(lambda _, i, o: seen.append(o.dtype))
    for i in range(3):
        out, cost, grad = step(loss)
        if i == 0:
            bit_equal(out, h)
        assert float(grad) > 0
        with torch.no_grad():
            fp = enc(x, a, t)
            mixed = enc.train_view(x, a, t, amp=True)[0]
            rows.append(
                dict(
                    before=float(cost),
                    grad=float(grad),
                    after=float(loss(mixed)),
                    after_fp32=float(loss(fp)),
                    max_abs_vs_fp32=float((mixed - fp).abs().max()),
                )
            )
    hook.remove()
    assert seen == [torch.bfloat16, torch.float32, torch.bfloat16] * 3
    if ref is not None:
        assert all(p.grad is None for p in enc.ref.parameters())
    failures = {}
    for name, objective, exc in [
        ("bad_loss", lambda h: loss(h) * math.nan, FloatingPointError),
        ("bad_grad", lambda h: loss(h) + (h - h.detach()).square().sum().sqrt(), RuntimeError),
    ]:

        def snapshot():
            return copy.deepcopy([enc.state_dict(), dec.state_dict(), opt.state_dict()])

        prev = snapshot()
        try:
            step(objective)
        except exc as e:
            _same_state(snapshot(), prev)
            failures[name] = dict(exception=type(e).__name__, unchanged=True)
        else:
            raise AssertionError("accepted invalid update")
    return dict(
        encoder_params=count,
        decoder_params=sum(p.numel() for p in dec.parameters()),
        parent_samples=12288,
        seed=60413,
        mask_seed=902,
        hop=4096,
        unique_targets=int(take.sum()),
        hidden_bytes_equal=True,
        initial_matches_prior=base is not None,
        negative_zero_preserved=flips,
        hidden="bfloat16",
        boundary=boundary,
        steps=rows,
        rollback=failures,
        decreased=rows[-1]["after"] < rows[0]["before"],
    )


def kw(n):
    return dict(
        input_ids=torch.arange(n)[None],
        position_ids=torch.arange(n)[None],
        attention_mask=torch.ones(1, n, dtype=torch.long),
        use_cache=True,
        logits_to_keep=1,
    )


def same(y, z):
    assert y.cache.n == z.cache.n
    bit_equal(y.logits, z.logits)
    hashes = dict(logits=tensor_hash(y.logits.detach().view(torch.int16)), cursor=y.cache.n)
    for k in ("kv", "conv", "s"):
        bit_equal(getattr(y.cache, k), getattr(z.cache, k))
        hashes[k] = tensor_hash(getattr(y.cache, k))
    return hashes


@torch.no_grad()
def host_twins(host, mode, ep):
    adapter = Qwen35HostPrefixAdapter(mode=mode)
    key = "fe_power_check" if ep == PHASE else "fe_meta_check"
    suite = p.generate_phase2_endpoint_suite(
        ep, split=PROMO, num_pairs=16, **{key: adapter.frontend.legacy}
    )
    rows = []
    with patch.object(
        adapter.frontend.encoder, "forward", side_effect=AssertionError("cut called encoder")
    ) as spy:
        for pair in suite.pairs:
            left, right = pair.member_0, pair.member_1
            assert left.metadata == right.metadata and (left.waveform != right.waveform).any()
            a, b = [adapter(z.waveform, metadata=z.metadata) for z in (left, right)]
            assert a.shape == (1, 116, 2560) and a.dtype == torch.bfloat16
            bit_equal(a, b)
            assert not a[:, : 64 if ep == PHASE else 88].any() and not a[:, 92:].any()
            pre = [prefill_host(host, z, **kw(4)) for z in (a, b)]
            rows.append(
                dict(
                    packet_sha256=[tensor_hash(z.view(torch.int16)) for z in (a, b)],
                    pre=same(*pre),
                    nxt=same(*(decode_next_token(host, z.cache, torch.tensor([[4]])) for z in pre)),
                )
            )
        assert len(rows) == 16 and not spy.call_count
    return dict(
        endpoint=ep,
        pairs=len(rows),
        encoder_calls=spy.call_count,
        torch_equal=True,
        uint8_equal=True,
        shape=[116, 2560],
        cache_and_logits_equal=True,
        per_pair=rows,
    )


def host_smoke():
    torch.manual_seed(613)
    adapter = Qwen35HostPrefixAdapter()
    host = CausalToyHost()
    x = torch.randn(2, L, dtype=torch.cfloat)
    a = torch.ones_like(x, dtype=torch.bool)
    t = torch.zeros_like(a)
    t[0, 450:800] = True
    pv = torch.tensor([True, False])
    a[0, 3100:3555] = False
    bad = x.masked_fill(~(a & ~t & pv[:, None]), complex(math.nan, math.inf))
    prefix = adapter(x, a, t, pv)
    assert prefix.shape == (1, 116, 2560)
    with torch.autocast("cpu", dtype=torch.bfloat16):
        bit_equal(prefix, adapter(bad, a, t, pv))
    legacy = adapter.frontend(bad[:1], sample_valid_mask=a[:1], target_mask=t[:1])
    bit_equal(legacy[:, :92], prefix[:, :92])
    assert not torch.equal(prefix[:, 92:], legacy[:, 92:])
    with patch.object(
        adapter.frontend.encoder, "forward", side_effect=AssertionError("empty request")
    ) as spy:
        for absent in [adapter(None), adapter(bad, a, a, pv), adapter(bad, a, t, ~a.any(-1))]:
            assert absent is None
            text = kw(4)
            text["attention_mask"][0, 0] = 0
            text["position_ids"] = torch.tensor([[0, 0, 1, 2]])
            ref = host(**text)
            out = prefill_host(host, absent, **text)
            plain = same(out, ref)
            assert host.last[0] is text["input_ids"] and all(
                host.last[2][k] is text[k] for k in ("position_ids", "attention_mask")
            )
            more = kw(1)
            more.update(position_ids=torch.tensor([[3]]), attention_mask=torch.tensor([[0, 1, 1, 1, 1]]))
            cache = out.cache
            out = prefill_host(host, absent, cache=cache, **more)
            assert out.cache is host.last[1] is cache
            nxt = same(out, host(cache=ref.cache, **more))
        assert not spy.call_count
    padded = prefill_host(host, torch.zeros_like(prefix), **kw(4))
    direct = prefill_host(host, None, **kw(4))
    assert padded.cache.n != direct.cache.n and not torch.equal(padded.logits, direct.logits)
    active = prefill_host(host, prefix, **kw(4))
    assert active.cache.n == 120
    inc = decode_next_token(host, active.cache, torch.tensor([[4]]))
    record = same(inc, prefill_host(host, prefix, **kw(5)))
    inc.logits.float().square().sum().backward()
    grad = adapter.W.weight.grad
    assert grad.isfinite().all() and grad.abs().max() > 0
    assert all(w.grad is None for w in host.parameters())
    assert [k for k, w in adapter.named_parameters() if w.requires_grad or w.grad is not None] == [
        "W.weight"
    ]
    return dict(
        host="CausalToyHost (no language model)",
        seed=613,
        stage14b_sha256=adapter.stage14b_sha256,
        source_sha256=adapter.source_sha256,
        U_sha256=tensor_hash(adapter.frontend.u),
        orth=adapter.orth,
        beta_r=adapter.frontend.beta_r,
        params=grad.numel(),
        W_grad_norm=float(grad.norm()),
        host_grads=0,
        bypass_calls=spy.call_count,
        identity=True,
        zero116_differs=True,
        legacy92_equal=True,
        hidden_bytes_equal=True,
        plain=plain,
        plain_next=nxt,
        active_incremental_matches_full=record,
        cuts={
            mode: host_twins(host, mode, ep)
            for mode, ep in [("power_only", PHASE), ("metadata_only", TIME)]
        },
    )


GRID = (33, 40, 48, 64, 80, 149, 244, 260, 336, 368, 608)


def power_table():
    # Keep the original RNG width 640. Only 44 cells, not a simultaneous
    # scan over additional bets or alternative hard-support assumptions.
    trials = g1.regular_trials((*GRID, 640))
    a, l = g1.LEVELS["regular"]
    rows = []
    for n in GRID:
        for d in g1.DELTA:
            for m in (84, 1):
                alpha = F(1, 20 * m)
                floor = (1 - d) ** n
                ka = g1.kcut(n, F(1, 4), a, F(1), F(1), m)
                kl = g1.kcut(n, d, l, F(1), F(1), m)
                k = min(ka, kl)
                lower = max(F(0), 1 - 84 * (1 - g1.exact_cdf(n, k, g1.Q)))
                successes = sum(v <= k for v in trials[n])
                cp = g1.cp_lower(successes, g1.N, 20 * 44)
                assert (cp > 0.8) == (successes >= g1.cp_cut(g1.N, 20 * 44))
                # Same mean but a perfectly correlated catastrophic loss across gates.
                kc = g1.kcut(n, d, g1.LEVELS["catastrophe"][1], F(1), F(1), m)
                rows.append(
                    dict(
                        G=n,
                        M=m,
                        delta=float(d),
                        alpha=str(alpha),
                        p_zero=float(floor),
                        p_exact=str(floor),
                        universal_power_upper_mu0=float(min(F(1), alpha / floor)),
                        kcut_abs=ka,
                        kcut_loss=kl,
                        kcut=k,
                        joint_success=successes,
                        cp_grid_lower=cp,
                        regular_lower=float(lower),
                        regular_lower_exact_gt80=lower > F(4, 5),
                        catastrophe_joint_power=float(g1.exact_cdf(n, kc, g1.QC)),
                    )
                )
    return dict(
        rows=rows,
        seed=g1.SEED_R,
        panels=g1.N,
        grid=GRID,
        gate_count=84,
        alternative="regular: OR(shared, block of 12, private) Bernoulli(1/8), error .05/.18, one-way 0/.02",
        lower="exact binomial marginal and union bound over 84 gates, not a universal power guarantee",
    )


def main():
    start = time.perf_counter()
    report = new_run("contracts")
    encoders = {k: V2FEncoder(k).requires_grad_(False).eval() for k in V2F_VARIANTS}
    report["invariants"] = {k: invariants(enc) for k, enc in encoders.items()}
    report["mixed_rf"] = []
    for i, (kind, snr) in enumerate(SCENES):
        row = pressure(kind, snr, 28010 + i, encoders)
        report["mixed_rf"].append(row)
        print(kind, snr, "R", *[v["R"]["metrics"] for v in row["arms"].values()], flush=True)
    report["ssl"] = {
        name: ssl(base) for name, base in [("residual", encoders[V2F_VARIANTS[1]]), ("no_prior", None)]
    }
    report["host"] = host_smoke()
    report["readiness"] = g1.audit_real_rf_corpus_readiness()
    report["power"] = power_table()
    checkpoint("contracts", report, start, True)


if __name__ == "__main__":
    main()
