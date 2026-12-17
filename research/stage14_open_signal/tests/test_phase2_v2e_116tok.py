"""No mock checkpoints, approximate equality of packets, or skip on missing data."""

from dataclasses import replace
from unittest.mock import patch

import numpy as np
import pytest
import torch

from research.stage14_open_signal.iq_frontend import AcquisitionMetadata as Meta
from research.stage14_open_signal.phase1_legibility_probe import count_trainable_params
from research.stage14_open_signal.phase1_option_a_probe import CalibratedPhase1ShallowProbe
from research.stage14_open_signal.phase2_eval import generate_phase2_endpoint_suite
from research.stage14_open_signal.phase2_v2_116tok import REL, SPEC, build_phase2_v2_116_coord_features
from research.stage14_open_signal.phase2_v2e_116tok import V2E116Frontend
from research.stage14_open_signal.phase2_v2e_116tok_cpu_audit import (
    ARMS,
    CONST,
    RECON,
    PHASE,
    TIME,
    PROMO,
    PROJECTED,
    ambient_rows,
    bases,
    bit_equal,
    extract_block,
    sources,
    twins,
    round_trip,
)


@pytest.fixture(scope="module")
def real():
    src, qr, _, ortho = sources()
    assert all(v["passed"] and v["err_u_iso"] < 1e-4 for v in ortho.values())
    return src, qr


@pytest.mark.parametrize("ep,mode", [(PHASE, "power_only"), (TIME, "metadata_only")])
def test_real_early_cut_no_calls_and_whole_packet_integer_parity(ep, mode, real):
    src, qr = real
    stats = twins(src[RECON], qr, ep, mode)
    assert stats["pairs"] == 16 and stats["member_shape"] == [116, 2560]
    assert stats["torch_equal"] and stats["integer_bits_equal"] and stats["legacy_prefix_equal"]
    assert stats["v2e_calls"] == 0 and len(set(stats["bf16_bits_sha256"])) == 1


@pytest.mark.parametrize("ep", [TIME, "open_signed_frequency", PHASE, "amplitude_ordering"])
def test_coords(ep):
    pairs = generate_phase2_endpoint_suite(ep, split=PROMO, num_pairs=16).pairs
    c = build_phase2_v2_116_coord_features([v.member_0 for v in pairs])
    assert c.shape == (16, 116, 17) and not c[:, :92, 16].any()
    assert c[:, REL, 16].eq(1).all() and not c[:, REL, :3].any()
    bit_equal(c[:, REL, 3:16], c[:, SPEC, 3:16])
    assert bool(c[..., 10:14].count_nonzero()) == (ep in (PHASE, "amplitude_ordering"))


@pytest.mark.parametrize("dim,n", [(1, 232193), (2, 232322)])
def test_reader_cap(dim, n):
    assert count_trainable_params(CalibratedPhase1ShallowProbe(2560, dim, coord_dim=17)) == n <= 250000


@torch.no_grad()
def test_mask_before_both_frontends_and_before_finite_check(real):
    src, qr = real
    packet = V2E116Frontend(src[RECON])
    assert not any(p.requires_grad for p in packet.parameters())
    x = torch.randn(2, 3, 8192, dtype=torch.complex64, generator=torch.Generator().manual_seed(12))
    counts = torch.tensor([[8192, 1024, 0], [2345, 8192, 321]])
    grid = [
        [Meta(page_index=i, valid_samples=int(n), total_pages=3) for i, n in enumerate(row)]
        for row in counts
    ]
    page = counts > 0
    page[0, 1] = False
    a = torch.ones_like(x, dtype=torch.bool)
    a[:, :, 45:432] = False
    a[1, 2] = False
    t = torch.zeros_like(a)
    t[:, :, 1300:1412] = True
    visible = (torch.arange(8192) < counts[..., None]) & a & ~t & page[..., None]
    dirty = torch.where(visible, x, complex(float("nan"), float("inf")))
    clean = torch.where(visible, x, 0.0)
    ref = qr.forward_pages(clean, grid, page_valid_mask=page, out_dtype=torch.float32)
    kwargs = dict(metadata_pages=grid, sample_valid_mask=a, target_mask=t, page_valid_mask=page)
    with patch.object(packet.encoder, "forward", wraps=packet.encoder.forward) as spy:
        y = packet.forward_pages(dirty, **kwargs, out_dtype=torch.float32)
        assert spy.call_count == 1 and len(spy.call_args.args) == 2 and not spy.call_args.kwargs
        assert torch.equal(spy.call_args.args[1], visible)
    z = y.reshape(2, 3, 116, -1)
    bit_equal(z[:, :, :92], ref.reshape(2, 3, 92, -1))
    assert not z[0, 1:, REL].any() and not z[1, 2, REL].any() and z[1, 0, REL].any()
    bit_equal(packet.forward_pages(clean, **kwargs), y.bfloat16())
    bit_equal(
        packet.reconstruct_from_embeddings(y.bfloat16()),
        qr.reconstruct_pages_from_embeddings(ref.bfloat16()),
    )
    with pytest.raises(ValueError, match="116-token page cap"):
        packet.forward_pages(dirty, **kwargs, context_budget_tokens=350, prompt_tokens=3)
    with pytest.raises(ValueError):
        packet(dirty[0, 0], grid[0][0])
    for value in (complex(float("nan"), float("inf")), 1e16 + 3j):
        inp = torch.where(visible[1, 0], x[1, 0], value)
        kw = dict(metadata=grid[1][0], sample_valid_mask=a[1, 0], target_mask=t[1, 0])
        bit_equal(packet(torch.view_as_real(inp), **kw), packet(clean[1, 0], **kw))


@torch.no_grad()
def test_actual_streaming_packets_projection_and_inverse(real):
    src, qr = real
    fe = {k: V2E116Frontend(v) for k, v in src.items()}
    assert fe[CONST].encoder is None and fe[RECON].beta_r == float(qr.spec_proj.beta)
    pairs = generate_phase2_endpoint_suite("open_signed_frequency", split=PROMO, num_pairs=64).pairs
    xs = [v.member_0 for v in pairs]
    xs[0] = replace(xs[0], metadata=replace(xs[0].metadata, valid_samples=0))
    x = np.stack([v.waveform for v in xs])
    ms = [v.metadata for v in xs]
    active = torch.tensor([m.valid_samples > 0 for m in ms])
    weights = bases(qr, src)
    blocks = extract_block(xs, qr, fe[RECON])
    old = qr(x, ms, out_dtype=torch.float32)
    for arm in ARMS:
        f = fe[arm.source]
        with ambient_rows(arm, blocks, weights, active) as rows:
            direct = f(x, ms, out_dtype=torch.float32)
            bit_equal(direct[:, :92], old)
            with torch.autocast("cpu", dtype=torch.bfloat16):
                bit_equal(f(x, ms), direct.bfloat16())
            bit_equal(rows, direct[:, REL] if arm == PROJECTED else direct)
            bit_equal(
                f.reconstruct_from_embeddings(direct.bfloat16()),
                qr.reconstruct_raw_from_embeddings(old.bfloat16()),
            )
            if arm == PROJECTED:
                assert round_trip(rows, blocks[-1], f.u, f.beta_r)["relative_frobenius"] < 0.004
            del rows, direct
