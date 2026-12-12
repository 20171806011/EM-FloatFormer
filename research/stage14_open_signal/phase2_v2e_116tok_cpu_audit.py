"""DIAGNOSTIC_HISTORY_ONLY. Run via phase2_v2e_runtime packet after direct.

Frozen U, fixed beta_s. No task-dependent rescaling. Compact feature banks
and at most one ambient matrix are file-backed. The 24-only arm separates
an ambient projection/readout change from adding 92 other tokens.
"""

from __future__ import annotations

import copy
import gc
import json
import time
from contextlib import ExitStack, contextmanager
from dataclasses import replace
from unittest.mock import patch

import numpy as np
import torch
from torch.nn import functional as F

from .analytic_sim import generate_stress_suite_1000
from .iq_frontend import RAW_TOKEN_IN_DIM, SPEC_TOKEN_IN_DIM, META_TOKEN_IN_DIM, PAGE_SAMPLES
from .phase2_cpu_forensics import SpectralRows
from .phase2_eval import generate_phase2_endpoint_suite
from .phase2_relational_encoder import STAGE14B_FULL_SHA256
from .phase2_v2_116tok import REL, SPEC, project_rel
from .phase2_v2_116tok_cpu_ablation import (
    Arm,
    CONST,
    RECON,
    bases,
    fit_full,
    load_source,
    mapped,
    peak_private,
    sides,
    synthesize,
)
from .phase2_v2e_116tok import V2E116Frontend
from .phase2_v2e_interference_cpu_audit import (
    ENDPOINTS,
    TRAIN,
    PROMO,
    TIME,
    PHASE,
    report,
    checkpoint,
    generate,
    tensor_hash,
    fit,
    evaluate,
    isolated_coords,
    splits,
)
from .phase2_v2e_runtime import OUTPUTS, sha

PROJECTED = Arm("rel24_u_v2e", 24, RECON)
CONTROL = Arm("full116_qr_plus_const", 116, CONST)
PACKET = Arm("full116_qr_plus_v2e", 116, RECON)
ARMS = (PROJECTED, CONTROL, PACKET)
DIMS = ((64, RAW_TOKEN_IN_DIM), (24, SPEC_TOKEN_IN_DIM), (4, META_TOKEN_IN_DIM), (24, 192))


def bit_equal(x, y):
    assert x.shape == y.shape and x.dtype == y.dtype
    assert torch.equal(x, y)
    assert torch.equal(x.contiguous().view(torch.uint8), y.contiguous().view(torch.uint8))


def sources():
    zero, qr, digest = load_source("qr_rho0")
    assert zero.rho == 0
    hashes = dict(qr_rho0=digest, stage14b=STAGE14B_FULL_SHA256)
    checkpoints = {}
    orthogonality = {}
    for k in (RECON, CONST):
        src, _, hashes[k] = load_source(k)
        assert all(
            torch.equal(v, qr.state_dict()[key]) for key, v in src.legacy_frontend.state_dict().items()
        )
        orthogonality[k] = src.verify_orthogonality(raise_on_fail=True)
        checkpoints[k] = src
    return checkpoints, qr, hashes, orthogonality


@torch.no_grad()
def twins(source, qr, ep, mode):
    packet = V2E116Frontend(source, mode=mode)
    legacy = copy.deepcopy(qr)
    legacy.ablation_mode = packet.mode
    kw = {"fe_power_check": legacy} if ep == PHASE else {"fe_meta_check": legacy}
    pairs = generate_phase2_endpoint_suite(ep, split=PROMO, num_pairs=16, **kw).pairs
    assert all(
        v.member_0.metadata == v.member_1.metadata
        and not np.array_equal(v.member_0.waveform, v.member_1.waveform)
        for v in pairs
    )
    outputs = []
    with patch.object(
        packet.encoder, "forward", side_effect=AssertionError("encoder called on cut")
    ) as spy:
        for xs in sides(pairs):
            x = np.stack([v.waveform for v in xs])
            ms = [v.metadata for v in xs]
            y = packet(x, ms)
            assert y.dtype == torch.bfloat16 and y.shape == (16, 116, 2560)
            assert not y[:, REL].count_nonzero() and not y[:, : 64 if ep == PHASE else 88].count_nonzero()
            bit_equal(y[:, :92], legacy(x, ms, out_dtype=torch.bfloat16))
            outputs.append(y)
        assert spy.call_count == 0
    bit_equal(*outputs)
    return dict(
        pairs=len(pairs),
        member_shape=[116, 2560],
        torch_equal=True,
        integer_bits_equal=True,
        legacy_prefix_equal=True,
        v2e_calls=spy.call_count,
        both_members_distinct_iq=True,
        bf16_bits_sha256=[tensor_hash(y.view(torch.int16)) for y in outputs],
    )


@torch.no_grad()
def stress(packet, qr):
    pages, ms, recs = generate_stress_suite_1000(num_pages=1000, seed=14001)
    errors = []
    silence = []
    diff = []
    for i in range(0, len(ms), 16):
        sl = slice(i, i + 16)
        x = torch.from_numpy(pages[sl])
        base = qr(x, ms[sl], out_dtype=torch.float32)
        y = packet(x, ms[sl], out_dtype=torch.float32)
        bit_equal(base, y[:, :92])
        ref = qr.reconstruct_raw_from_embeddings(base.bfloat16())
        rec = packet.reconstruct_from_embeddings(y.bfloat16())
        bit_equal(rec, ref)
        diff.append(float((rec - ref).abs().max()))
        for j, r in enumerate(recs[sl]):
            if r.is_nonzero and r.in_operating_range:
                errors.append(
                    [i + j, float((rec[j].cdouble() - x[j].cdouble()).norm() / x[j].cdouble().norm())]
                )
            elif not r.is_nonzero:
                silence.append([i + j, float(rec[j].abs().max())])
    nrmse = np.array(errors)[:, 1]
    assert len(silence) == 125 and len(errors) == 875 and np.mean(nrmse < 0.02) >= 0.99
    assert max(v for _, v in silence) == max(diff) == 0.0
    return dict(
        pages=len(ms),
        seed=14001,
        fp32_prefix_bitwise_equal=True,
        bf16_inverse_equal=True,
        max_candidate_vs_legacy_inverse_error=max(diff),
        eligible=len(errors),
        strict_nrmse_lt_002=int((nrmse < 0.02).sum()),
        max_nrmse=float(nrmse.max()),
        silence_pages=len(silence),
        silence_max_abs=0.0,
        eligible_page_nrmse=errors,
        silent_page_max=silence,
    )


@torch.no_grad()
def extract_block(xs, qr, packet):
    x = torch.from_numpy(np.stack([v.waveform for v in xs]))
    ms = [v.metadata for v in xs]
    r, s, m = qr.encode_features(x, ms)
    v = torch.arange(PAGE_SAMPLES) < torch.tensor([a.valid_samples for a in ms])[:, None]
    h = torch.cat([packet.encoder(a, b)[:, 0] for a, b in zip(x.split(16), v.split(16))])
    assert torch.isfinite(h).all()
    return r, s, m, h


@contextmanager
def compact_rows(xs, qr, packet, d):
    with ExitStack() as stack:
        banks = [stack.enter_context(mapped((len(xs), *sh))) for sh in DIMS]
        for i in range(0, len(xs), 64):
            sl = slice(i, i + 64)
            for dst, src in zip(banks, extract_block(xs[sl], qr, packet)):
                dst[sl].copy_(src)
        del dst, src
        h = banks[-1]
        d.info["unified_sha256"] = tensor_hash(h)
        norms = h.norm(dim=-1)
        d.info["h_norms"] = dict(
            rms=float(norms.square().mean().sqrt()),
            mean=float(norms.mean()),
            max=float(norms.max()),
            zero_rows=int((norms == 0).sum()),
            scaled_rms=float(norms.square().mean().sqrt() * packet.beta_r),
        )
        del h
        yield banks
        del banks


@contextmanager
def ambient_rows(arm, banks, weights, active):
    r, s, m, h = banks
    ps, us, template = weights
    # SpectralRows.__getitem__ keeps the 64-row QR GEMMs, including the
    # order of scaling. Do not form an entire batch of ambient private data.
    q, beta = ps[1]
    spectral = SpectralRows(s, q, beta)
    with mapped((len(r), arm.n, 2560)) as buf:
        with torch.no_grad():
            for i in range(0, len(r), 64):
                sl = slice(i, i + 64)
                hh = template.expand(len(h[sl]), -1, -1) if arm.source == CONST else h[sl]
                u = project_rel(hh, us[arm.source], beta)
                u = torch.where(active[sl, None, None], u, 0.0)
                if arm.n == 24:
                    buf[sl].copy_(u)
                else:
                    buf[sl, :64].copy_(F.linear(r[sl], ps[0][0]) * ps[0][1])
                    buf[sl, SPEC].copy_(spectral[sl])
                    buf[sl, 88:92].copy_(F.linear(m[sl], ps[2][0]) * ps[2][1])
                    buf[sl, REL].copy_(u)
            bit_equal(buf[:64], synthesize(arm, [b[:64] for b in banks], weights, active[:64]))
        yield buf
        del buf


@torch.no_grad()
def round_trip(buf, h, u, beta):
    residuals = []
    signal = []
    for i in range(0, len(buf), 64):
        sl = slice(i, i + 64)
        back = (buf[sl].bfloat16().float() / beta) @ u
        residuals.append((back - h[sl]).norm(dim=-1))
        signal.append(h[sl].norm(dim=-1))
    err = torch.cat(residuals)
    ref = torch.cat(signal)
    assert torch.isfinite(err).all()
    return dict(
        relative_frobenius=float(err.norm() / ref.norm().clamp_min(1e-12)),
        max_absolute_row_l2=float(err.max()),
        max_relative_row_l2=float((err / ref.clamp_min(1e-12)).max()),
    )


def run_endpoint(ep, out, qr, packet, weights, reference, save):
    seen = set()
    models = {}
    out.update(arms={}, slices={})
    for key in splits(ep):
        print("packet", ep, key, "peak", peak_private(), flush=True)
        d, xs = generate(ep, key, seen)
        with compact_rows(xs, qr, packet, d) as banks:
            xs.clear()
            del xs
            gc.collect()
            # Independently regenerate each suite (not a cache loaded from
            # the direct run) and match all observation, H and coordinate bytes.
            pin = reference[ep]["slices"][key]
            for name in ("sha256_x", "coord_sha256", "unified_sha256"):
                assert d.info[name] == pin[name], (ep, key, name)
            d.info["direct_input_match"] = True
            out["slices"][key] = d.info
            for arm in ARMS:
                dst = out["arms"].setdefault(arm.name, dict(scores={}))
                view = isolated_coords(replace(d)) if arm.n == 24 else d
                with ambient_rows(arm, banks, weights, d.mask[:, 92]) as buf:
                    if arm == PROJECTED:
                        d.info["bf16_Ut_inverse"] = round_trip(buf, banks[-1], packet.u, packet.beta_r)
                    if key == TRAIN:
                        print("fit start", ep, arm.name, peak_private(), flush=True)
                        if arm.n == 24:
                            probe, stats = fit(ep, buf, view)
                        else:
                            probe, stats = fit_full(ep, buf, view.coords, view.mask, view.examples)
                            assert stats["n_params"] == (232322 if ep in (TIME, PHASE) else 232193)
                        assert stats["total_steps"] == 1280
                        models[arm.name] = probe
                        dst["fit"] = stats
                        print("fit done", ep, arm.name, stats["total_steps"], peak_private(), flush=True)
                    else:
                        scores = dst["scores"][key] = evaluate(ep, models[arm.name], buf, view)
                        print(
                            "score",
                            ep,
                            arm.name,
                            key,
                            *(scores[k]["both_correct_count"] for k in ("fp32", "bf16")),
                            flush=True,
                        )
                    del buf
                save()
            del banks
        gc.collect()


def main():
    mode = "packet"
    start = time.perf_counter()
    data = report(mode, [a.name for a in ARMS], 12)
    path = OUTPUTS["direct"]
    prior = json.loads(path.read_text("utf8"))
    assert prior["status"] == "COMPLETE" and prior["execution_audit"]["exit_code"] == 0
    assert all(data["source_sha256"][k] == v for k, v in prior["source_sha256"].items())
    data["direct_result_sha256"] = sha(path)
    checkpoints, qr, data["checkpoint_sha256"], data["orthogonality"] = sources()
    packet = V2E116Frontend(checkpoints[RECON])
    weights = bases(qr, checkpoints)
    assert packet.beta_r == float(qr.spec_proj.beta) == weights[0][1][1]
    bit_equal(packet.u, weights[1][RECON])
    data.update(
        beta_r=packet.beta_r,
        beta_policy="beta_s fixed for all arms; no fitting",
        max_transient_ambient_mapped_bytes=4096 * 116 * 2560 * 4,
        max_compact_mapped_bytes=4096 * sum(a * b for a, b in DIMS) * 4,
        U_sha256={k: tensor_hash(v) for k, v in weights[1].items()},
    )

    def save():
        checkpoint(mode, data, start)

    print("whole packet bypass and P0", flush=True)
    data["cuts"] = {
        cut: twins(checkpoints[RECON], qr, ep, cut)
        for ep, cut in [(PHASE, "power_only"), (TIME, "metadata_only")]
    }
    data["p0_stress"] = stress(packet, qr)
    save()
    for ep in ENDPOINTS:
        run_endpoint(
            ep, data["endpoints"].setdefault(ep, {}), qr, packet, weights, prior["endpoints"], save
        )
        gc.collect()
    checkpoint(mode, data, start, True)
    print("packet complete", data["wall_time_s"], peak_private(), flush=True)


if __name__ == "__main__":
    main()
