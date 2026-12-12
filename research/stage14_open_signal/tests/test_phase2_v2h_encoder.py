"""Real V2E/F physical path, historical synthetic fixtures and pinned QR only."""
import math
from unittest.mock import patch

import pytest
import torch

from research.stage14_open_signal import phase2_v2h_full116_cpu_audit as audit
from research.stage14_open_signal.phase2_v2e_116tok_cpu_audit import RECON, load_source, bit_equal
from research.stage14_open_signal.phase2_v2f_mixed_rf_audit import invariants
from research.stage14_open_signal.phase2_v2h_encoder import (
    C25, V2H_VARIANTS, V2H116Frontend, V2HEncoder, UNPACK, ODD, pair, power, normalize, visible,
)


@pytest.mark.parametrize("k", V2H_VARIANTS)
def test_encoders(k):
    enc = V2HEncoder(k)
    assert ODD == tuple(range(65, 192, 2))
    assert invariants(enc)["dark_bytes_equal"]
    x = torch.randn(3, 2, 8192, dtype=torch.cdouble)
    a, t = torch.rand(x.shape) > 0.1, torch.rand(x.shape) < 0.1
    a[0] = False
    bank = enc.all_sketches(x, a, t)
    h = enc(x, a, t)
    assert h.shape == (3, 2, 24, 192) and h.dtype == torch.float32
    bit_equal(h, bank[k])
    bit_equal(h.bfloat16(), enc.export_h(x, a, t))
    with torch.autocast("cpu", dtype=torch.bfloat16):
        bit_equal(h, enc(x, a, t))
    for s in (slice(0, 64), slice(128, 144), slice(176, 192)):
        bit_equal(h[..., s], bank[C25][..., s])
    y, mask = visible(x, a, t)
    z = normalize(y, mask)[0].unflatten(-1, (64, 128))
    j = torch.arange(128, dtype=torch.double)
    w = 0.1 + 0.9 * torch.sin(math.pi * (j + 0.5) / 128).square()
    raw = torch.fft.fft(z * (w * torch.exp((-1j * math.pi / 128) * j)))
    p = raw.abs().square().unflatten(-1, (32, 4)).sum(-1) / (128 * w.square().sum())
    assert (p - power(x, a, t)).abs().max() < 1e-12
    assert (p.roll(16, -1) - UNPACK[k](h)).abs().max() < 1e-4
    assert not UNPACK[k](h[0]).any()
    b = p.mean(-2, True)
    page = (0.25 if k == "v2h_s1" else 0.5) * pair(torch.log1p(32 * b) / math.log(33))
    assert torch.allclose(h[..., 16:24, 144:176], page.float().expand(-1, -1, 8, -1))
    with pytest.raises(ValueError):
        enc(x, a.float())
    with pytest.raises(ValueError):
        UNPACK[k](h[..., :191])


def test_swap_and_schedule():
    assert audit.swap_test()["envelope_delta"] < 1e-12
    assert sum(len(list(audit.fit_matrix(ep))) for ep in audit.au.ENDPOINTS) == 14
    with pytest.raises(ValueError):
        V2HEncoder(C25)


@pytest.mark.parametrize("k", V2H_VARIANTS)
def test_full_and_cuts(k):
    src, qr, _ = load_source(RECON)
    x = torch.randn(2, 8192, dtype=torch.cfloat)
    full = V2H116Frontend(src, encoder_variant=k)
    packet = full(x, out_dtype=torch.float32)
    bit_equal(packet[:, :92], qr(x, out_dtype=torch.float32))
    assert packet[:, 92:].any()
    with patch.object(full.encoder, "forward", side_effect=AssertionError) as spy:
        assert not full(x, sample_valid_mask=torch.zeros_like(x, dtype=torch.bool))[:, 92:].any()
        assert spy.call_count == 0
    for mode in ("power_only", "metadata_only"):
        cut = V2H116Frontend(src, encoder_variant=k, mode=mode)
        with patch.object(cut.encoder, "forward", side_effect=AssertionError) as spy:
            result = cut(x)
            assert not result[:, 92:].any() and spy.call_count == 0
            bit_equal(result[:, :92], cut.legacy(x, out_dtype=torch.bfloat16))
    with pytest.raises(ValueError):
        V2H116Frontend(src, mode="raw_only")


def test_odd_bias_is_not_a_free_improvement():
    raw = dict(fwd=dict(outputs=[[3.0], [2.0]]), rev=dict(outputs=[[1.0], [4.0]]))
    r = audit.odd_bias(audit.au.AMP, raw, [1, -1], 0.4)
    assert r["min_yd"] == 1 and r["median_abs_a"] == 2.5 and r["count_abs_a_ge_yd"] == 2
    assert r["odd_only_both_correct"] == 1
