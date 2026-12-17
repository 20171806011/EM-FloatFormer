"""Frozen H1 diagnostics. Exactly 2 direct and 14 ambient fits on historical splits.

Run only via phase2_v2h_runtime audit. No Fresh loader or model selection.
"""
from contextlib import contextmanager
from dataclasses import replace
from functools import partial
import gc
import json
import math
import time
from unittest.mock import patch

import numpy as np
import torch

from . import phase2_v2f_4ep_role_audit as au
from . import phase2_v2f_mixed_rf_audit as rf
from .phase2_v2f_encoder import V2FEncoder
from .phase2_v2h_encoder import C25, UNPACK, V2H_VARIANTS, V2H116Frontend, V2HEncoder, power
from .phase2_v2h_prereg_manifest import StageBudgetFSM, power_table, seal
from .phase2_v2h_runtime import RESULTS, checkpoint, new_run, sha

ARMS = (C25, *V2H_VARIANTS)
FIT_SEEDS = (2241900, 2242900)
PRIOR = RESULTS / "phase2_v2f_4ep_role_cpu_audit.json"
RF_PRIOR = RESULTS / "phase2_v2f_mixed_rf_and_contracts_audit.json"


def encoder(k):
    return (V2FEncoder(k) if k == C25 else V2HEncoder(k)).eval().requires_grad_(False)


@torch.no_grad()
def mixed():
    prior = json.loads(RF_PRIOR.read_bytes())["mixed_rf"]
    rows = []
    for j, (kind, db) in enumerate(rf.SCENES):
        seed = 28010 + j
        x, *truth = rf.scene(kind, db, seed)
        mask = torch.ones_like(x, dtype=torch.bool)
        p = power(x, mask)[:, 0].roll(16, -1)
        banks = [V2HEncoder().all_sketches(z, m) for z, m in zip(x.split(16), mask.split(16))]
        row = dict(kind=kind, db=db if math.isfinite(db) else "clean", seed=seed, N=rf.N, L=rf.L,
                   sha256_x=au.tensor_hash(x), targets=dict(zip(("f", "t", "ph"), [t.tolist() for t in truth])),
                   arms={}, fp32_inverse={})
        assert row["sha256_x"] == prior[j]["sha256_x"] and row["targets"] == prior[j]["targets"]
        for k in ARMS:
            h = torch.cat([v[k][:, 0] for v in banks])
            au.bit_equal(h[:16], encoder(k)(x[:16], mask[:16])[:, 0])
            assert h.isfinite().all() and not h[..., 177::2].any()
            if k != C25:
                err = (UNPACK[k](h) - p).abs().amax((1, 2))
                assert err.max() < 1e-4
                row["fp32_inverse"][k] = dict(max_abs=err.max().item(), per_page=err.tolist())
            scores = row["arms"][k] = {}
            # Keep identical legacy peak-finding, matching and thresholding.
            for q, (host, factor) in rf.PERTURBATIONS.items():
                hh = ((host + factor * h).bfloat16().float() - host) / factor
                if k == C25:
                    scores[q] = rf.readings(kind, hh, truth, 0.25, True)
                    assert scores[q] == prior[j]["arms"][k][q]
                else:
                    with patch.object(rf, "unpack", lambda data, gain: UNPACK[k](data)):
                        scores[q] = rf.readings(kind, hh, truth, 0.25, True)
        print("mixed", seed, *[r["R"]["metrics"] for r in row["arms"].values()], flush=True)
        rows.append(row)
    return rows


@torch.no_grad()
def swap_test():
    n = torch.arange(8192, dtype=torch.double)

    def burst(i, f):
        return ((n >= 128 * i) & (n < 128 * (i + 8))) * torch.exp((2j * math.pi / 128) * f * n)

    x = torch.stack([burst(8, a) + burst(40, b) for a, b in ((15.5, -32.5), (-32.5, 15.5))])
    m = torch.ones_like(x, dtype=torch.bool)
    p = power(x, m)[:, 0]
    diff = [float(torch.diff(y, dim=0).abs().max()) for y in (p.sum(-1), p.mean(-2))]
    assert max(diff) < 1e-12
    result = dict(envelope_delta=diff[0], page_delta=diff[1], arms={})
    for k, read in UNPACK.items():
        h = encoder(k)(x, m)[:, 0]
        rows = result["arms"][k] = {}
        for q, (host, factor) in rf.PERTURBATIONS.items():
            z = read(((host + factor * h).bfloat16().float() - host) / factor)
            obs = torch.stack([z[:, i:i+8].sum(1) for i in (8, 40)], 1)
            peaks = obs.argmax(-1).tolist()
            assert peaks == [[19, 7], [7, 19]]
            rows[q] = dict(peaks=peaks, sums=obs.tolist())
    return result


def odd_bias(ep, record, targets, loss):
    """H1 scalar formula. For C5 only, report the sine-axis analogue separately
    from the angular diagnostic with cos-even and sin-odd projection.
    """
    f, r = (np.asarray(record[key]["outputs"], dtype=np.float64) for key in ("fwd", "rev"))
    y = np.asarray(targets)
    d, a = (f - r) / 2, (f + r) / 2
    if ep == au.AMP:
        assert set(y) == {-1, 1}
        odd, axis = d, "BCE_logit"
    else:
        y = np.sign(np.sin(y))
        odd, axis = np.stack((a[:, 0], d[:, 1]), 1), "sin_sign_diagnostic_not_angular_gate"
    d, a = d[:, -1], a[:, -1]
    yd = y * d
    hits = au.metrics(ep, torch.from_numpy(odd), targets)
    return dict(axis=axis, min_yd=float(yd.min()), median_abs_d=float(np.median(abs(d))),
                median_abs_a=float(np.median(abs(a))), count_abs_a_ge_yd=int((abs(a) >= yd).sum()),
                odd_only_both_correct=hits["both_correct_count"], odd_pair_bits=hits["pair_pass"],
                train_final_loss=loss)


def fit_matrix(ep):
    for k in V2H_VARIANTS:
        for seed in FIT_SEEDS if ep in au.ROLE else FIT_SEEDS[:1]:
            yield k, seed
    if ep in au.ROLE:
        yield C25, FIT_SEEDS[1]


def name(k, seed):
    return f"full116_qr_plus_{k}_s{seed}"


@contextmanager
def banks(xs, qr, d):
    # The V2F extractor checks the first 16 pages of each bank independently.
    # Change only constructor dispatch and the list of arms in this single worker.
    with patch.object(au, "V2F_VARIANTS", ARMS), patch.object(au, "V2FEncoder", encoder):
        with au.banks(xs, qr, V2HEncoder(), d) as blocks:
            yield blocks


def paired_seeds(ep, results, reference):
    paired = {}
    for k in ARMS:
        first = (reference["part_b"]["full116_qr_plus_" + C25 + "_A"] if k == C25
                 else results[name(k, FIT_SEEDS[0])])
        second = results[name(k, FIT_SEEDS[1])]
        summary = paired[k] = {}
        for key in (au.PROMO, au.HELD):
            summary[key] = {}
            for direction in ("fwd", "rev", "worst"):
                def get_bits(row, prec):
                    s = row["scores"][key][prec]
                    return s["worst_orientation_bits"] if direction == "worst" else s[direction]["pair_pass"]

                a, b = (np.array([get_bits(row, q) for row in (first, second)], bool) for q in au.PREC)
                summary[key][direction] = dict(B=int(b.all(0).sum()), L=int((a & ~b).any(0).sum()),
                    seed_table=np.bincount(2 * b[0] + b[1], minlength=4).tolist())
    return paired


def run_endpoint(ep, qr, packet, weights, reference, row, save):
    seen, models = set(), {}
    row.update(slices={}, direct={}, full116={})
    for key in au.splits(ep):
        print("extract", ep, key, au.peak_private(), flush=True)
        d, xs = au.generate(ep, key, seen)
        info = row["slices"][key] = d.info
        train = key == au.TRAIN
        prior = reference["slices"][key]
        assert all(info[q] == prior[q] for q in ("sha256_x", "coord_sha256"))
        if ep in au.ROLE:
            if train:
                z = au.schedule(d.examples)
                assert au.tensor_hash(z) == prior["roles"]["digest"]
                info["roles"] = dict(prior["roles"])
            else:
                info["earlier_first"] = [int(e.query_intervals[0][0] < e.query_intervals[1][0]) for e in d.examples]
        with banks(xs, qr, d) as (raw, h):
            assert info["H_sha256"][C25] == prior["H_sha256"][C25]
            if ep == au.TIME:
                isolated = au.isolated_coords(replace(d))
                for k in V2H_VARIANTS:
                    dst = row["direct"].setdefault(k, dict(scores={}, seed=au.FIT_SEED))
                    if train:
                        models[k], dst["fit"] = au.fit(ep, h[k], isolated)
                        dst["train_tokens_sha256"] = info["H_sha256"][k]
                    else:
                        scores = dst["scores"][key] = au.evaluate(ep, models[k], h[k], isolated)
                        print("direct", k, key, au.counts(scores), flush=True)
                        if key == au.ID:
                            with patch.object(au, "_Selected", encoder):
                                dst["factorial"] = au.factorial(models[k], k, isolated.coords, isolated.mask)
                save()
            for k in dict.fromkeys(v for v, _ in fit_matrix(ep)):
                with au.ambient_rows(au.PACKET, [*raw, h[k]], weights, d.mask[:, 92]) as buf:
                    inv = au.round_trip(buf[:, au.REL], h[k], packet.u, packet.beta_r)
                    info.setdefault("bf16_Ut_inverse", {})[k] = inv
                    assert 0 < inv["relative_frobenius"] < 0.01
                    for v, seed in fit_matrix(ep):
                        if v != k:
                            continue
                        tag = name(k, seed)
                        design = "A" if ep in au.ROLE else "B"
                        dst = row["full116"].setdefault(tag, dict(variant=k, seed=seed, design=design, scores={}))
                        if train:
                            print("fit start", ep, tag, au.peak_private(), flush=True)
                            if design == "A":
                                # Fixed paired role schedule, vary only initialization and minibatch order.
                                with patch.object(au, "FIT_SEED", seed):
                                    models[tag], stats = au.fit_a(ep, buf, d, z)
                            else:
                                models[tag], stats = au.fit_full(ep, buf, d.coords, d.mask, d.examples)
                            assert stats["total_steps"] == 1280 and stats["n_params"] == (
                                232322 if ep in (au.TIME, au.PHASE) else 232193)
                            dst["fit"] = stats
                            print("fit done", tag, stats["train_final_loss"], au.peak_private(), flush=True)
                            save()
                        else:
                            scores = dst["scores"][key] = au.evaluate(ep, models[tag], buf, d)
                            if design == "A":
                                for r in scores.values():
                                    r["odd_bias"] = odd_bias(ep, r, d.targets, dst["fit"]["train_final_loss"])
                            print(tag, key, au.counts(scores), flush=True)
                    del buf
        del d, xs
        gc.collect()
        save()
    if ep in au.ROLE:
        row["two_seed"] = paired_seeds(ep, row["full116"], reference)


def main():
    start = time.perf_counter()
    data = new_run("audit")
    assert au.FIT_SEED == au.ROLE_SEED == au.p.PHASE2_PROBE_FIT_SEED == FIT_SEEDS[0]
    prior = json.loads(PRIOR.read_bytes())
    assert prior["status"] == "COMPLETE" and prior["execution_audit"]["exit_code"] == 0
    assert prior["threads"] == 4 and prior["torch_version"] == data["torch_version"]
    assert au.SEEDS == prior["protocol"]["seeds"]
    data.update(reference_sha256={p.name: sha(p) for p in (PRIOR, RF_PRIOR)},
                protocol={**au.PROTOCOL, "seeds": au.SEEDS, "role_seed": au.ROLE_SEED,
                          "fit_seeds": FIT_SEEDS, "steps": 1280, "direct_fits": 2, "full116_fits": 14,
                          "independent_seeds": 0, "encoder_updates": 0, "total_updates": 20480,
                          "eval": "FP32 and once BF16 RNE, FP32 reader", "variants": V2H_VARIANTS,
                          "attribution": "both direct arms; 48 midpoints; BF16 endpoints",
                          "seed_scope": "initialization/shuffle only, no new data or independent confirmation",
                          "seed_table": "BF16 neither, second only, first only, both; C25 first from V2F",
                          "legacy_beta_s": True, "max_ambient_mapping_bytes": 4096 * 116 * 2560 * 4},
                prereg=seal(), power=power_table(), budget=StageBudgetFSM().ledger(),
                invariants={k: rf.invariants(encoder(k)) for k in ARMS}, swap=swap_test(),
                mixed_rf=mixed(), cuts={}, p0_stress={}, endpoints={})
    src, qr, data["checkpoint_sha256"], data["orthogonality"] = au.sources()
    weights = au.bases(qr, src)
    assert prior["checkpoint_sha256"] == data["checkpoint_sha256"]
    for k in V2H_VARIANTS:
        ctor = partial(V2H116Frontend, encoder_variant=k)
        packet = ctor(src[au.RECON])
        assert packet.beta_r == prior["beta_r"] == weights[0][1][1] == float(qr.spec_proj.beta)
        au.bit_equal(packet.u, weights[1][au.RECON])
        assert au.tensor_hash(packet.u) == prior["U_sha256"] and tuple(packet.u.shape) == (2560, 192)
        data.update(U_sha256=au.tensor_hash(packet.u), beta_r=packet.beta_r)
        with patch.object(au.legacy, "V2E116Frontend", ctor):
            cuts = data["cuts"][k] = {}
            for mode, ep in (("power_only", au.PHASE), ("metadata_only", au.TIME)):
                result = cuts[mode] = au.legacy.twins(src[au.RECON], qr, ep, mode)
                result["encoder_calls"] = result.pop("v2e_calls")
        stress = data["p0_stress"][k] = au.legacy.stress(packet, qr)
        assert stress["strict_nrmse_lt_002"] == 875 and stress["max_candidate_vs_legacy_inverse_error"] == 0
        print("P0", k, stress["max_nrmse"], au.peak_private(), flush=True)

    def save():
        checkpoint("audit", data, start)

    save()
    for ep in au.ENDPOINTS:
        run_endpoint(ep, qr, packet, weights, prior["endpoints"][ep], data["endpoints"].setdefault(ep, {}), save)
        gc.collect()
    assert sum(len(r["direct"]) for r in data["endpoints"].values()) == 2
    assert sum(len(r["full116"]) for r in data["endpoints"].values()) == 14
    checkpoint("audit", data, start, True)
    print("completed", data["wall_time_s"], au.peak_private(), flush=True)


if __name__ == "__main__":
    main()
