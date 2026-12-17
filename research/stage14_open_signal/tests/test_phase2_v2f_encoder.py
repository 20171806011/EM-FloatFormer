"""Physical and SSL contracts on the repository implementation and real projection."""

from unittest.mock import patch
import copy
import math
import pytest
import torch

from research.stage14_open_signal.phase2_v2e_encoder import V2EEncoder
from research.stage14_open_signal.phase2_v2e_116tok_cpu_audit import bit_equal, load_source, RECON
from research.stage14_open_signal.phase2_v2f_encoder import (
    V2FEncoder,
    V2F_VARIANTS,
    V2F116Frontend,
    SLOTS,
    extend_v2g2,
    V2FSSLResidualEncoder,
    V2FMaskedDecoder,
    boundary_test,
)
from research.stage14_open_signal.phase2_v2f_mixed_rf_audit import invariants, parent, ssl
from research.stage14_open_signal.phase2_v2f_4ep_role_audit import _Selected, packet_matrix, AMP, TIME


@pytest.mark.parametrize("k", V2F_VARIANTS)
def test_physics(k):
    enc = V2FEncoder(k).eval()
    r = invariants(enc)
    assert r["dark_bytes_equal"] and r["rejected_visible_nan"]
    x = torch.randn(2, 8192, dtype=torch.cfloat)
    a = torch.rand(x.shape) > 0.07
    h = enc(x, a)
    bit_equal(h, enc.all_sketches(x, a)[k])
    bit_equal(h, _Selected(k)._sketches(x, a)[0])
    bit_equal(h.bfloat16(), enc.export_h(x, a))
    with torch.autocast("cpu", dtype=torch.bfloat16):
        bit_equal(h, enc(x, a))
    with pytest.raises(ValueError):
        enc(x, a.float())
    with pytest.raises(ValueError):
        enc(x, a[:1])
    assert len(list(packet_matrix(AMP))) == 6 and len(list(packet_matrix(TIME))) == 2


def test_holes_and_collisions():
    with pytest.raises(ValueError):
        V2FEncoder("unregistered")
    torch.manual_seed(10)
    x = torch.randn(3, 8192, dtype=torch.cfloat)
    a = torch.ones_like(x, dtype=torch.bool)
    a[1, 128:145] = False
    b = V2EEncoder()(x, a)
    bit_equal(b, V2FEncoder("v2e_unified")(x, a))
    keep = torch.ones(192, dtype=torch.bool)
    for s in SLOTS:
        assert not b[..., s].any()
        keep[s] = False
    c = extend_v2g2(b, x, a)
    bit_equal(c[..., keep], b[..., keep])
    bit_equal(c, V2FEncoder()(x, a))
    assert not c[1, 0, 0, 178:181:2].any() and c[1, 0, 0, 9] == 0.25 * 111 / 128
    assert c[0, ..., 176::2].any() and not c[..., 177::2].any()
    with pytest.raises(ValueError):
        extend_v2g2(c, x, a)
    d = V2FEncoder(V2F_VARIANTS[2])(x, a)
    for s in SLOTS[:-1]:
        bit_equal(c[..., s] * 0.5, d[..., s])
    bit_equal(c[..., 176::2], d[..., 176::2])
    tau = torch.arange(8192, dtype=torch.double)
    wave = torch.exp(2j * math.pi * 0.13 * tau)[None]
    h = V2FEncoder()(wave, a[:1])
    assert h[0, 0, 0, 64:96].any()


@pytest.fixture(scope="module")
def real():
    return load_source(RECON)[:2]


@pytest.mark.parametrize("mode", ["power_only", "metadata_only", "full"])
def test_native_prefix(real, mode):
    src, qr = real
    old = copy.deepcopy(qr)
    fe = V2F116Frontend(src, mode=mode)
    old.ablation_mode = fe.mode
    x = torch.randn(3, 8192, dtype=torch.cfloat)
    with patch.object(fe.encoder, "forward", wraps=fe.encoder.forward) as spy:
        for dtype in (torch.float32, torch.bfloat16):
            base = old(x, out_dtype=dtype)
            y = fe(x, out_dtype=dtype)
            assert y.shape == (3, 116, 2560)
            bit_equal(y[:, :92], base)
            if mode != "full":
                assert not y[:, 92:].any()
        assert spy.call_count == (2 if mode == "full" else 0)
    m = torch.rand(x.shape) < 0.1
    dirty = x.masked_fill(m, complex(math.inf, math.nan))
    bit_equal(fe(x, target_mask=m), fe(dirty, target_mask=m))
    if mode == "full":
        with pytest.raises(ValueError):
            V2F116Frontend(src, mode="raw_only")
        with pytest.raises(ValueError):
            V2F116Frontend(src, encoder_variant="other")


def test_ssl_endpoints():
    data, a, t = parent()
    x, v, _, _ = data
    enc = V2FSSLResidualEncoder(V2FEncoder())
    dec = V2FMaskedDecoder()
    assert sum(w.numel() for w in enc.parameters() if w.requires_grad) == 5816
    b = enc.base_encoder(x, v)
    bit_equal(b, enc(x, a, t))
    assert (b.signbit() & (b == 0)).any()
    report = boundary_test(enc, dec, data)
    assert report["targets"] and min(report["lag"] + report["edge"]) > 0


@pytest.mark.parametrize("prior", [None, V2F_VARIANTS[1]])
def test_amp_ssl(prior):
    report = ssl(V2FEncoder(prior).requires_grad_(False) if prior else None)
    assert (
        len(report["steps"]) == 3 and report["decreased"] and report["rollback"]["bad_grad"]["unchanged"]
    )
