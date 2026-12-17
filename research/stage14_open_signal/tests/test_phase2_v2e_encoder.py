"""Checks against algebraic identities rather than fitted endpoint scores."""

import math
from unittest.mock import patch

import pytest
import torch

from research.stage14_open_signal import phase2_v2e_encoder as e


@pytest.fixture(autouse=True)
def fixed_seed():
    torch.manual_seed(6132)


def two_islands(f=0.279, phi=0.9):
    t = torch.arange(8192, dtype=torch.float64)
    carrier = torch.exp(2j * math.pi * f * t)
    first = (64 <= t) & (t < 448)
    last = (4672 <= t) & (t < 5056)
    return (
        carrier
        * (first + last * torch.tensor(complex(math.cos(phi), math.sin(phi)), dtype=carrier.dtype))
    )[None]


def all_valid(x):
    return torch.ones_like(x, dtype=torch.bool)


def bits(x):
    return x.contiguous().view(torch.int32)


@pytest.mark.parametrize("variant", e.VARIANTS)
def test_rotation_and_exact_reflection(variant):
    enc = e.V2EEncoder(variant)
    x = two_islands() + 0.02 * torch.randn_like(two_islands())
    x = torch.cat([x, torch.randn_like(x), two_islands(-0.34)])
    m = all_valid(x)
    rot = complex(math.cos(0.731), math.sin(0.731))
    h, u = enc._run(x, m)
    r, ur = enc._run(rot * x, m)
    hc, uc = enc._run(x.conj(), m)
    assert h.shape == (3, 1, 24, 192) and e.ODD == tuple(range(65, 192, 2))
    torch.testing.assert_close(h, r, rtol=0, atol=2e-6)
    torch.testing.assert_close(rot * u, ur, rtol=0, atol=2e-7)
    assert torch.equal(u.conj(), uc)
    parity = torch.ones(192)
    parity[list(e.ODD)] = -1
    assert torch.equal(h * parity, hc)
    assert torch.equal(enc.export_h(x, m), h.bfloat16())


def test_nyquist_dc_lag_cancellation_and_residual_tie():
    a = torch.tensor([complex(-1.0, -0.0), complex(-1.0, 0.0)], dtype=torch.complex128)
    assert (e.arg(a) == math.pi).all()
    t = torch.arange(8192)
    alt = (-1.0) ** t
    for s, omega in ((alt, math.pi), (alt.abs(), 0.0)):
        x = s.cdouble()[None]
        m = all_valid(x)
        w, g, *_ = e.blind(x, m)
        assert (w.item(), g.item()) == (omega, 1.0)
        for direction in [-1, 1]:
            assert torch.equal(e.wave(direction * w, t), x)
        assert not e.V2EEncoder("e1_e2_full")(x, m)[..., list(e.ODD)].any()
    x = torch.zeros_like(x)
    x[:, :2048] = 1
    x[:, 4096:6144] = alt[:2048].cdouble()
    w, g, *_ = e.blind(x, m)
    assert (w.item(), g.item()) == (0.0, 0.0)
    # Opposite phase slopes with real nonzero lag-1 and negative lag-2.
    # The nearest-lift ambiguity must not be broken by a row index.
    x[:, :2048] = torch.exp(1j * 1.1 * t[:2048].double())
    x[:, 4096:6144] = x[:, :2048].conj()
    w, g, *_ = e.blind(x, m)
    assert (w.item(), g.item()) == (0.0, 0.0)


@pytest.mark.parametrize("variant", ["e1_e2_full", "v2e_unified"])
def test_dark_bits_visible_fail_closed_and_empty(variant):
    model = e.V2EEncoder(variant)
    x = torch.randn(2, 3, 1024, dtype=torch.complex64)
    a = all_valid(x)
    a[:, :, 45:72] = False
    t = torch.zeros_like(a)
    t[:, :, 600:710] = True
    h, u = model._run(x, a, t)
    for value in (complex(float("nan"), float("inf")), complex(float("-inf"), -0.0), 1e16 + 1e16j, 0j):
        z = x.clone()
        z[~a | t] = value
        for inp in (z, torch.view_as_real(z)):
            h2, u2 = model._run(inp, a, t)
            assert torch.equal(bits(h), bits(h2)) and torch.equal(bits(u), bits(u2))
    bad = x.clone()
    bad[0, 0, 0] = complex(0.0, float("nan"))
    with pytest.raises(ValueError):
        model(bad, a, t)
    with pytest.raises(ValueError):
        model(x, a[:1], t)
    with pytest.raises(ValueError):
        model(x, a.float(), t)
    assert not model(bad, a, a).any()
    assert torch.isfinite(model(x * 0, a)).all()


@pytest.mark.parametrize("variant", ["v2e_unified", "e1_e2_full"])
def test_gain_sweep_no_batch_dependence(variant):
    enc = e.V2EEncoder(variant)
    db = torch.arange(-60.0, 21.0, 10.0, dtype=torch.float64)
    x = two_islands() * 10 ** (db[:, None] / 20)
    h = enc(x, all_valid(x))[:, 0]
    assert torch.all(h[1:, :, 48] > h[:-1, :, 48])
    k = torch.arange(192) != 48
    torch.testing.assert_close(h[:, :, k], h[:1, :, k].expand_as(h[:, :, k]), rtol=0, atol=2e-6)
    x[-1] = torch.randn_like(x[-1])
    y = enc(x[None], all_valid(x[None]))
    assert torch.equal(bits(h[:-1]), bits(y[0, :-1]))


@pytest.mark.parametrize("f", [0.25, -0.25, 0.3125, -0.359, 0.2201])
def test_incident_edge_without_modular_overlap(f):
    x = two_islands(f)
    assert not (x[0, :1024] * x[0, 4096:5120].conj()).any()
    for variant in ["e1_e2_full", "v2e_unified"]:
        h = e.V2EEncoder(variant)(x, all_valid(x))[0, 0]
        for s in (0, 8, 16):
            assert abs(torch.atan2(h[s + 4, 131], h[s + 4, 130]).item() - 0.9) < 2e-6
            assert abs(torch.atan2(h[s, 131], h[s, 130]).item() + 0.9) < 2e-6
            if variant == "e1_e2_full":
                assert abs(torch.atan2(h[s + 4, 105], h[s + 4, 104]).item() - 0.9) < 2e-6
            else:
                assert not h[:, 132:134].any()


def test_jordan_mass_across_seams_gap_and_variants():
    t = torch.arange(8192)
    on = torch.tensor([144, 831, 1023, 1024, 2245])[:, None]
    x = ((t >= on) & (t < on + 733)).cdouble()
    v = all_valid(x)
    d, _ = e.signed_maps(x, v)
    assert torch.equal((d * torch.arange(64) * 128).sum(-1), torch.cat([on, on + 733], -1))
    h = e.V2EEncoder("e1_e2_full")(x, v)
    assert torch.equal(h[:, 0, :, 16:48], e.e2_features(x, v))
    for mode in e.VARIANTS[:-1]:
        assert torch.equal(e.control(h, mode), e.V2EEncoder(mode)(x, v))
    only = e.control(h, "e2_only")
    assert not only[..., :16].any() and not only[..., 48:].any()
    assert torch.equal(h[..., 16:48], only[..., 16:48])
    step = torch.ones_like(x)
    step[:, 4096:] *= 3
    v[:, 4000:4200] = False
    assert not e.e2_features(step, v).any()


@pytest.mark.parametrize("variant", ["v2e_unified", "e1_e2_full"])
def test_overlap_first_owner_true_mse_gradient_and_empty_step(variant):
    x = torch.randn(3, 3072, dtype=torch.complex64)
    x[:, 195:725] *= 6
    x[:, 1625:1953] *= 3
    m = all_valid(x)
    t = torch.zeros_like(m)
    t[:, 400:511] = True
    t[:, 1650:1850] = True
    model = e.V2EEncoder(variant)
    dec = e.V2EMaskedDecoder(2048)
    batch = e.masked_pages(x, m, t, length=2048, hop=1024)
    obs, aa, tt, truth, owner = batch
    assert not obs[~aa | tt].any()
    assert (aa & tt & owner).sum() == t.sum() == 933
    idx = torch.arange(3072).unfold(0, 2048, 1024)
    assert torch.equal(torch.bincount(idx[owner[0]]), torch.ones(3072, dtype=torch.long))
    assert (aa & tt).sum() > 933
    h, u = model._run(obs, aa, tt)
    hc, uc = model._run(obs.conj(), aa, tt)
    pred = dec(h) * u[..., None]
    torch.testing.assert_close(pred.conj(), dec(hc) * uc[..., None])
    loss = e.objective(model, dec, *batch)
    torch.testing.assert_close(loss, (pred[tt & owner] - x[t]).abs().square().mean())
    loss.backward()
    params = [*model.parameters(), *dec.parameters()]
    for p in params:
        assert p.grad is not None and torch.isfinite(p.grad).all() and p.grad.abs().sum() > 0
    opt = torch.optim.AdamW(params, lr=0.01, weight_decay=0.1)
    before = [p.detach().clone() for p in params]
    with patch.object(opt, "step", wraps=opt.step) as spy:
        assert e.masked_step(model, dec, opt, e.masked_pages(x, m, t & False, 2048, 1024)) is None
        assert spy.call_count == 0 and not opt.state
    assert all(torch.equal(p, b) for p, b in zip(params, before))
