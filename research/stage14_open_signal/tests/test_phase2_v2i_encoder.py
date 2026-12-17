"""Small analytic witnesses plus actual frozen Stage 14B/Q-R physical paths."""
import math
from contextlib import contextmanager
from types import SimpleNamespace
from unittest.mock import patch

import pytest
import torch

from research.stage14_open_signal import phase2_v2i_screen_cpu_audit as screen
from research.stage14_open_signal.phase2_v2e_116tok_cpu_audit import RECON, load_source, bit_equal
from research.stage14_open_signal.phase2_v2f_encoder import V2FEncoder
from research.stage14_open_signal.phase2_v2f_mixed_rf_audit import invariants, PERTURBATIONS
from research.stage14_open_signal.phase2_v2h_encoder import C25, pair, power
from research.stage14_open_signal.phase2_v2i_encoder import (
    V2I_VARIANTS, PARAMS, V2I116Frontend, V2IEncoder, write_i, unpack_i, UNPACK,
)


@pytest.fixture(scope="module")
def frozen():
    source, qr, _ = load_source(RECON)
    return source, qr


@pytest.mark.parametrize("k", V2I_VARIANTS)
def test_inverse_and_slots(k):
    gen = torch.Generator().manual_seed(651008)
    p = torch.rand(2, 4, 64, 32, dtype=torch.double, generator=gen) * 0.2
    p[0, 0] = 0
    p[0, 1, 1:] = 0
    p[0, 2, :, 3:] = 0
    base = torch.randn(2, 4, 24, 192, dtype=torch.double, generator=gen)
    old = base.clone()
    h = write_i(base, p, k)
    bit_equal(base, old)
    for sl in (slice(64), slice(128, 144), slice(176, None)):
        bit_equal(h[..., sl], base[..., sl])
    assert not write_i(torch.zeros_like(base[0, 0]), p[0, 0], k).any()
    expected = p.roll(16, -1)
    torch.testing.assert_close(unpack_i(h, k, project_quantized=False), expected, rtol=2e-11, atol=2e-13)
    torch.testing.assert_close(UNPACK[k](h), expected, rtol=2e-11, atol=2e-13)
    f = write_i(base.float(), p, k)
    assert (UNPACK[k](f) - expected).abs().max() < 1e-4
    page = 0.5 * pair(torch.log1p(32 * p.mean(-2, True)) / math.log(33))
    torch.testing.assert_close(h[..., 16:24, 144:176], page.expand(-1, -1, 8, -1))
    for host, factor in PERTURBATIONS.values():
        export = ((host + factor*f).bfloat16().float() - host) / factor
        y = UNPACK[k](export)
        assert torch.isfinite(y).all() and (y >= 0).all() and not y[0, 0].any()
    sign = h.clone()
    sign[..., 65:128:2].neg_()
    sign[..., 145:176:2].neg_()
    torch.testing.assert_close(write_i(base, p.flip(-1), k), sign, rtol=2e-11, atol=2e-13)


@pytest.mark.parametrize("k", V2I_VARIANTS)
def test_dc_amplitude_and_erased_envelope(k):
    p = torch.full((64, 32), 1.0 / 32, dtype=torch.double)
    base = torch.zeros(24, 192, dtype=torch.double)
    h = write_i(base, p, k)
    ge, gr, gp, gain = PARAMS[k]
    assert ge == (0.50 if k == "v2i_s3" else 0.875) and (gr, gp, gain) == (0.25, 0.5, 32.0)
    assert not h[..., 65:128:2].any()
    torch.testing.assert_close(h[:, 64], torch.full((24,), ge / math.sqrt(32), dtype=h.dtype))
    # All local DC destroyed, page slots still identify the column sums.
    h[:, 64:128] = 0
    h[:16, 144:176] = 0
    torch.testing.assert_close(UNPACK[k](h), p)


@pytest.mark.parametrize("bad", [math.nan, math.inf, -0.01])
def test_invalid_power_and_sketch(bad):
    p = torch.zeros(64, 32)
    p[2, 1] = bad
    h = torch.zeros(24, 192)
    with pytest.raises(ValueError):
        write_i(h, p, V2I_VARIANTS[0])
    with pytest.raises(ValueError):
        unpack_i(h[:, :-1], V2I_VARIANTS[0])
    with pytest.raises(ValueError):
        unpack_i(h.long(), V2I_VARIANTS[0])
    h[0, 64] = math.nan
    with pytest.raises(ValueError):
        unpack_i(h, V2I_VARIANTS[0])


def test_invalid_dispatch():
    with pytest.raises(ValueError):
        V2IEncoder(C25)
    with pytest.raises(ValueError):
        V2I116Frontend(None, mode="raw_only")
    with pytest.raises(ValueError):
        write_i(torch.zeros(24, 192), torch.zeros(63, 32), V2I_VARIANTS[0])


@pytest.mark.parametrize("k", V2I_VARIANTS)
def test_invariant_and_blind_sketch(k):
    enc = V2IEncoder(k).eval().requires_grad_(False)
    check = invariants(enc)
    assert check["dark_bytes_equal"] and check["rejected_visible_nan"] and check["isolated_pages_equal"]
    assert max(check["rotation"], check["conjugation"]) < 2e-6
    x = torch.randn(2, 2, 8192, dtype=torch.cdouble)
    a, t = torch.rand(x.shape) > 0.15, torch.rand(x.shape) < 0.2
    a[0, 1] = False
    h = enc(x, a, t)
    bank = enc.all_sketches(x, a, t)
    assert tuple(bank) == (C25, *V2I_VARIANTS) and h.shape == (2, 2, 24, 192)
    bit_equal(bank[C25], V2FEncoder(C25)(x, a, t))
    bit_equal(h, bank[k])
    bit_equal(h.bfloat16(), enc.export_h(x, a, t))
    bit_equal(h[..., :64], bank[C25][..., :64])
    assert not h[0, 1].any()
    with torch.autocast("cpu", dtype=torch.bfloat16):
        bit_equal(enc(x, a, t), h)
    assert (UNPACK[k](h) - power(x, a, t).roll(16, -1)).abs().max() < 1e-4
    with pytest.raises(ValueError):
        enc(x, a.float())


def test_core_and_reference_swap():
    assert set(screen.check_core()) == set(V2I_VARIANTS)
    result = screen.swap_test()
    assert result["page_delta"] < 1e-12 and result["envelope_delta"] < 1e-12
    for k in V2I_VARIANTS:
        for q in "QUR":
            assert result["arms"][k][q]["peaks"] == [[19, 7], [7, 19]]


@pytest.mark.parametrize("k", V2I_VARIANTS)
def test_real_prefix_mixed_dark_and_all_masked(frozen, k):
    source, qr = frozen
    frontend = V2I116Frontend(source, encoder_variant=k)
    assert not any(p.requires_grad for p in frontend.parameters())
    x = torch.randn(2, 8192, dtype=torch.cfloat, generator=torch.Generator().manual_seed(890))
    packet = frontend(x, out_dtype=torch.float32)
    assert packet.shape == (2, 116, 2560) and packet[:, 92:].any()
    bit_equal(packet[:, :92], qr(x, out_dtype=torch.float32))
    exported = frontend(x)
    bit_equal(exported, packet.bfloat16())
    bit_equal(frontend.reconstruct_from_embeddings(exported), qr.reconstruct_raw_from_embeddings(exported[:, :92]))
    keep = torch.ones_like(x, dtype=torch.bool)
    keep[1] = False
    dirty = x.masked_fill(~keep, complex(math.nan, math.inf))
    mixed = frontend(dirty, sample_valid_mask=keep)
    assert not mixed[1, 92:].any()
    bit_equal(mixed[0], exported[0])
    bit_equal(mixed[:, :92], qr(torch.where(keep, x, 0.0), out_dtype=torch.bfloat16))
    with patch.object(frontend.encoder, "forward", side_effect=AssertionError) as spy, \
            patch.object(frontend.encoder, "export_h", side_effect=AssertionError) as exp:
        dark = frontend(dirty, target_mask=torch.ones_like(keep))
        assert not dark[:, 92:].any()
        bit_equal(dark[:, :92], qr(torch.zeros_like(x), out_dtype=torch.bfloat16))
        pages = frontend.forward_pages(dirty, sample_valid_mask=torch.zeros_like(keep))
        assert pages.shape == (1, 232, 2560) and not pages.view(2, 116, 2560)[:, 92:].any()
        with pytest.raises(ValueError):
            frontend(x, sample_valid_mask=torch.zeros_like(keep), out_dtype=torch.float16)
        assert spy.call_count == exp.call_count == 0


@pytest.mark.parametrize("k", V2I_VARIANTS)
def test_bf16_whole_packet_twins(frozen, k):
    source, qr = frozen
    results = screen.cuts(source, qr, k)
    for mode, endpoint in (("power_only", screen.P), ("metadata_only", screen.T)):
        r = results[mode]
        assert r["pairs"] == 16 and r["endpoint"] == endpoint
        assert r["torch_equal"] and r["integer_bits_equal"] and r["legacy_prefix_equal"]
        assert r["encoder_calls"] == r["export_calls"] == 0
        left, right = r["bf16_bits_sha256"]
        assert left == right


@pytest.mark.parametrize("k", V2I_VARIANTS)
def test_clean_text_zero_delta(frozen, k):
    receipt = screen.clean_bypass(frozen[0], k)
    assert receipt["clean_text_bypass"] == receipt["all_masked_bypass"] == 0.0
    assert receipt["encoder_calls"] == receipt["export_calls"] == 0 and receipt["cache_equal"]


def test_poison_closed_banks_and_materialized_packet(frozen):
    """Only replace the storage allocator. Poison it instead of dereferencing an unmapped view."""
    from research.stage14_open_signal import phase2_v2f_4ep_role_audit as au
    from research.stage14_open_signal.iq_frontend import AcquisitionMetadata
    from research.stage14_open_signal.phase2_v2i_probe_protocol import clone_sources

    source, qr = frozen
    x = torch.randn(4, 8192, dtype=torch.cfloat, generator=torch.Generator().manual_seed(7801))
    meta = [AcquisitionMetadata() for _ in x]
    xs = [SimpleNamespace(metadata=m, waveform=v.numpy()) for m, v in zip(meta, x, strict=True)]
    d = SimpleNamespace(info={}, mask=torch.ones(4, 116, dtype=torch.bool))
    arm = V2I_VARIANTS[1]
    packet = V2I116Frontend(source, encoder_variant=arm)
    expected = packet(x, meta, out_dtype=torch.float32)
    live = []

    @contextmanager
    def ephemeral(shape):
        buf = torch.empty(shape)
        if shape[-1] == 2560:
            assert not any(s[-1] == 2560 for s in live)
        live.append(shape)
        try:
            yield buf
        finally:
            buf.fill_(math.nan)
            assert live.pop() == shape

    with torch.no_grad(), patch.object(au, "mapped", ephemeral), patch.object(au.legacy, "mapped", ephemeral):
        bases = [(p.orthogonal_weight(), float(p.beta)) for p in (qr.raw_proj, qr.spec_proj, qr.meta_proj)]
        weights = (bases, {au.RECON: packet.u}, None)
        with screen.banks(xs, qr, d, (arm,)) as (raw, h):
            assert set(h) == {C25, arm} and not xs
            owned = clone_sources(raw, h[arm], d.mask)
            with au.ambient_rows(au.PACKET, [*raw, h[arm]], weights, d.mask[:, 92]) as materialized:
                au.bit_equal(materialized, expected)
        assert not live and not raw and not h
        assert torch.isnan(materialized).all() and all(torch.isfinite(v).all() for v in owned)
        au.bit_equal(au.legacy.synthesize(au.PACKET, owned, weights, d.mask[:, 92]), expected)
