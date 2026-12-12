"""Matched physical sketches and full116 CPU readers. Diagnostic history only.

One ephemeral compact cache per split. No mini-batch models, test calibration,
weight sharing between fits, tuned thresholds, refit on intervention, or
implicit two-forward symmetrization. A and B differ only at the reader input
and matched target, not in steps, shuffle, packets, or coordinate calibration.
"""

from contextlib import ExitStack, contextmanager
from dataclasses import replace
from unittest.mock import patch
import gc
import json
import math
import time

import numpy as np
import torch

from . import phase2_v2e_interference_cpu_audit as direct
from . import phase2_v2e_116tok_cpu_audit as legacy
from .phase2_v2e_interference_cpu_audit import (
    TRAIN,
    PROMO,
    HELD,
    ID,
    AMP,
    TIME,
    FREQ,
    PHASE,
    SEEDS,
    ENDPOINTS,
    FIT_SEED,
    leg,
    p,
    tensor_hash,
    splits,
    generate,
    predict,
    metrics,
    fit,
    isolated_coords,
)
from .phase2_v2e_116tok_cpu_audit import (
    ambient_rows,
    bit_equal,
    PACKET,
    RECON,
    DIMS,
    mapped,
    peak_private,
    bases,
    sources,
    round_trip,
    REL,
)
from .phase2_v2_116tok_cpu_ablation import PROTOCOL, fit_full
from .phase2_v2f_encoder import V2F_VARIANTS, V2F116Frontend, V2FEncoder
from .phase2_v2f_runtime import RESULTS, checkpoint, new_run, sha
from .phase2_v2g_prereg import role_schedule, apply_role_permutation

PREVIOUS = RESULTS / "phase2_v2e_interference_cpu_audit.json"
ROLE = (AMP, PHASE)
PREC = ("fp32", "bf16")
BASE = V2F_VARIANTS[0]
ROLE_SEED = 2241900


def packet_matrix(ep):
    # Replicate B on V2E for the previously absent FP32 reverse and nulls.
    for variant in V2F_VARIANTS[:3]:
        if variant == BASE and ep not in ROLE:
            continue
        name = "full116_qr_plus_" + ("v2e" if variant == BASE else variant)
        for design in ("B", "A") if ep in ROLE else ("B",):
            yield variant, design, name + "_" + design


def schedule(examples):
    n = len(examples) // 2
    rows = []
    for a, b in zip(examples[:n], examples[n:], strict=True):
        assert a.stratum_id == b.stratum_id and a.parent_group_id == b.parent_group_id
        assert a.query_intervals == b.query_intervals and a.stratum_id.startswith(TRAIN + "_")
        rows.append((a.parent_group_id, a.stratum_id, "train"))
    table = []
    for epoch in range(40):
        flags = role_schedule(rows, ROLE_SEED, epoch)
        table.append([flags[r[0]] for r in rows])
    z = torch.tensor(table)
    strata = sorted({r[1] for r in rows})
    assert len(strata) == 8 and torch.equal(z[::2], ~z[1::2]) and z.sum(0).eq(20).all()
    for s in strata:
        subset = z[:, [r[1] == s for r in rows]]
        assert subset.shape == (40, 256) and subset.sum(1).eq(128).all()
    return z


def fit_a(ep, x, d, z):
    """Original fit_full with the epoch's deterministic paired swap applied once."""
    torch.manual_seed(FIT_SEED)
    model = p.CalibratedPhase1ShallowProbe(2560, leg._endpoint_out_dim(ep), coord_dim=17)
    params = leg.count_trainable_params(model)
    assert params == (232193 if ep == AMP else 232322)
    calib = p.compute_train_only_coord_scale(model, x, d.coords, d.mask, calib_split_id=TRAIN)
    model.set_coord_scale(calib["alpha"])
    y = leg._build_targets_tensor(ep, d.examples)
    opt = torch.optim.AdamW(model.parameters(), lr=0.001, weight_decay=0.01)
    steps = 0
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=1280, eta_min=0.00005)
    g = torch.Generator().manual_seed(FIT_SEED)
    for flags in z:
        c, t = apply_role_permutation(d.coords, y, flags.repeat(2), ep)
        assert torch.equal(c[~d.mask], d.coords[~d.mask])
        for idx in torch.randperm(len(x), generator=g).split(128):
            opt.zero_grad(set_to_none=True)
            loss = leg._compute_probe_loss(ep, model(x[idx], c[idx], d.mask[idx]), t[idx])
            if not torch.isfinite(loss):
                raise ValueError("nonfinite A loss")
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
            opt.step()
            sched.step()
            steps += 1
    return model.eval().requires_grad_(False), dict(
        probe_kind="shallow_with_coords",
        n_params=params,
        total_steps=steps,
        train_final_loss=float(loss.detach()),
        use_coords=True,
        coord_scale=calib["alpha"],
        calib=calib,
        role_sha256=tensor_hash(z),
    )


def anti(ep, a, b):
    if ep == AMP:
        return float((a.double().sigmoid() + b.double().sigmoid() - 1).abs().mean())
    angles = [torch.atan2(z[:, 1].double(), z[:, 0].double()) for z in (a, b)]
    return float(((sum(angles) + math.pi) % (2 * math.pi) - math.pi).abs().mean())


def joint(ep, f, r, targets):
    a = metrics(ep, f, targets)
    b = metrics(ep, r, [-t for t in targets])
    worst = [l & k for l, k in zip(a["pair_pass"], b["pair_pass"], strict=True)]
    return dict(
        fwd=a,
        rev=b,
        fwd_both_correct=a["both_correct_count"],
        rev_both_correct=b["both_correct_count"],
        worst_orientation_both_correct=sum(worst),
        worst_orientation_bits=worst,
        antisymmetry_err=anti(ep, f, r),
    )


@torch.no_grad()
def evaluate(ep, model, x, d):
    if ep not in ROLE:
        return direct.evaluate(ep, model, x, d)
    swapped, _ = apply_role_permutation(d.coords, leg._build_targets_tensor(ep, d.examples), True, ep)
    assert torch.equal(swapped[~d.mask], d.coords[~d.mask])
    early = torch.tensor([e.query_intervals[0][0] < e.query_intervals[1][0] for e in d.examples])
    result = {}
    for prec in PREC:

        def compare(buf):
            return [predict(model, buf, c, d.mask, prec == "bf16") for c in (d.coords, swapped)]

        f, r = compare(x)
        chrono = torch.where(early[:, None], f, r)
        # One zero packet expanded as a view. Never allocate another 4.86 GB.
        null = x.new_zeros((1, *x.shape[1:])).expand_as(x)
        qf, qr = compare(null)
        result[prec] = dict(
            **joint(ep, f, r, d.targets),
            chronological_baseline=joint(ep, chrono, chrono, d.targets),
            query_only_baseline=joint(ep, qf, qr, d.targets)
        )
    return result


@contextmanager
def banks(xs, qr, enc, d):
    """One extraction pass; cache four sketch arms, not four ambient matrices."""
    with ExitStack() as stack, torch.no_grad():
        raw = [stack.enter_context(mapped((len(xs), *dims))) for dims in DIMS[:3]]
        h = {k: stack.enter_context(mapped((len(xs), 24, 192))) for k in V2F_VARIANTS}
        for i in range(0, len(xs), 64):
            chunk = xs[i : i + 64]
            x = torch.from_numpy(np.stack([v.waveform for v in chunk]))
            ms = [v.metadata for v in chunk]
            for dst, src in zip(raw, qr.encode_features(x, ms), strict=True):
                dst[i : i + 64].copy_(src)
            mask = torch.arange(8192) < torch.tensor([a.valid_samples for a in ms])[:, None]
            for j in range(0, len(chunk), 16):
                block = x[j : j + 16], mask[j : j + 16]
                for k, y in enc.all_sketches(*block).items():
                    if not i and not j:
                        bit_equal(y, V2FEncoder(k)(*block))
                    assert torch.isfinite(y).all()
                    h[k][i + j : i + j + 16].copy_(y[:, 0])
        d.info["H_sha256"] = {k: tensor_hash(y) for k, y in h.items()}
        xs.clear()
        del chunk, x, y, block, src, dst
        gc.collect()
        with torch.enable_grad():
            yield raw, h
        h.clear()
        raw.clear()


class _Selected:
    """Route V2E's frozen factorial fixture to the selected physical output."""

    def __init__(self, k):
        self.enc = V2FEncoder(k).eval().requires_grad_(False)

    def _sketches(self, *args):
        _, h, u = self.enc._sketches(*args)
        return h, h, u


def factorial(model, k, coords, mask):
    # Use exactly the V2E noise/roll, BF16 endpoints and 48 midpoints. Temporarily
    # substitute only the non-overlapping column partition, restored on exit.
    groups = {n: v for n, v in direct.GROUPS.items() if v[1] <= 64 or 128 <= v[0] < 144}
    groups["coverage"] = groups.pop("support")
    groups.update(dft_a=(64, 128), dft_b=(144, 176), smooth_and_zero_odd=(176, 192))
    assert sorted(j for a, b in groups.values() for j in range(a, b)) == list(range(192))
    with patch.dict(direct.GROUPS, groups, clear=True):
        fact = direct.factorial(model, _Selected(k), coords, mask)
    fact["groups"] = groups
    for row in fact["attribution"].values():
        s = row["shares"]
        row["shifted_dft"] = s["dft_a"] + s["dft_b"]
        row["legacy_position_144_192"] = s["dft_b"] + s["smooth_and_zero_odd"]
    return fact


def run_endpoint(ep, entry, qr, packet, weights, reference, save):
    models = {}
    seen = set()
    entry.update(slices={}, part_a={}, part_b={})
    a, b = entry["part_a"], entry["part_b"]
    for key in splits(ep):
        print("extract", ep, key, "peak", peak_private(), flush=True)
        d, xs = generate(ep, key, seen)
        entry["slices"][key] = info = d.info
        isolated = isolated_coords(replace(d))
        if ep in ROLE:
            if key == TRAIN:
                z = schedule(d.examples)
                info["roles"] = dict(
                    seed=ROLE_SEED,
                    epochs=len(z),
                    parents=z.size(1),
                    swapped_per_stratum=128,
                    digest=tensor_hash(z),
                    odd_is_complement=True,
                    swapped_per_parent=20,
                )
            else:
                info["earlier_first"] = [
                    int(e.query_intervals[0][0] < e.query_intervals[1][0]) for e in d.examples
                ]
        if ep == TIME and key == ID:
            fixture = isolated.coords, isolated.mask
        with banks(xs, qr, packet.encoder, d) as (raw, h):
            pin = reference["slices"][key]
            assert all(info[q] == pin[q] for q in ("sha256_x", "coord_sha256"))
            assert pin["unified_sha256"] == info["H_sha256"][BASE]
            for k, x in h.items():
                row = a.setdefault(k, dict(scores={}))
                if key == TRAIN:
                    models[k], row["fit"] = fit(ep, x, isolated)
                    row["train_tokens_sha256"] = info["H_sha256"][k]
                    print("fit direct", k, row["fit"]["total_steps"], peak_private(), flush=True)
                else:
                    scores = row["scores"][key] = evaluate(ep, models[k], x, isolated)
                    print("direct", k, key, counts(scores), flush=True)
            del x
            if ep == TIME and key == HELD:
                for k in V2F_VARIANTS[1:]:
                    drops = [
                        a[BASE]["scores"][s][q]["both_correct_count"]
                        - a[k]["scores"][s][q]["both_correct_count"]
                        for s in (PROMO, HELD)
                        for q in PREC
                    ]
                    a[k]["max_drop"] = max(drops)
                    if max(drops) > 20:
                        print("factorial", k, drops, flush=True)
                        a[k]["factorial"] = factorial(models[k], k, *fixture)
            save()
            for k in dict.fromkeys(v for v, _, _ in packet_matrix(ep)):
                with ambient_rows(PACKET, [*raw, h[k]], weights, d.mask[:, 92]) as buf:
                    info.setdefault("bf16_Ut_inverse", {})[k] = round_trip(
                        buf[:, REL], h[k], packet.u, packet.beta_r
                    )
                    for v, design, name in packet_matrix(ep):
                        if v != k:
                            continue
                        row = b.setdefault(name, dict(variant=k, design=design, scores={}))
                        if key == TRAIN:
                            print("fit start", ep, name, peak_private(), flush=True)
                            if design == "A":
                                model, stats = fit_a(ep, buf, d, z)
                                assert b[name[:-1] + "B"]["fit"]["calib"] == stats["calib"]
                            else:
                                model, stats = fit_full(ep, buf, d.coords, d.mask, d.examples)
                            assert stats["total_steps"] == 1280 and stats["n_params"] == (
                                232322 if ep in (TIME, PHASE) else 232193
                            )
                            models[name] = model
                            row["fit"] = stats
                            print(
                                "fit done", name, stats["train_final_loss"], peak_private(), flush=True
                            )
                            save()
                        else:
                            scores = row["scores"][key] = evaluate(ep, models[name], buf, d)
                            print(name, key, counts(scores), flush=True)
                    del buf
        del d, isolated
        gc.collect()
        save()


def counts(scores):
    return [
        r.get(
            "both_correct_count",
            (
                r.get("fwd_both_correct"),
                r.get("rev_both_correct"),
                r.get("worst_orientation_both_correct"),
            ),
        )
        for r in scores.values()
    ]


def main():
    start = time.perf_counter()
    data = new_run("endpoints")
    assert FIT_SEED == p.PHASE2_PROBE_FIT_SEED == 2241900
    prior = json.loads(PREVIOUS.read_text("utf8"))
    assert prior["status"] == "COMPLETE" and prior["execution_audit"]["exit_code"] == 0
    assert SEEDS == prior["protocol"]["seeds"]
    src, qr, data["checkpoint_sha256"], data["orthogonality"] = sources()
    packet = V2F116Frontend(src[RECON])
    weights = bases(qr, src)
    assert packet.beta_r == weights[0][1][1] == float(qr.spec_proj.beta)
    bit_equal(packet.u, weights[1][RECON])
    data.update(
        reference_sha256=sha(PREVIOUS),
        U_sha256=tensor_hash(packet.u),
        beta_r=packet.beta_r,
        protocol=dict(
            **{**PROTOCOL, "eval": "FP32 and once BF16 RNE, FP32 reader"},
            seeds=SEEDS,
            variants=V2F_VARIANTS,
            steps=1280,
            part_a_fits=16,
            part_b_fits=16,
            part_b={k: list(packet_matrix(k)) for k in ENDPOINTS},
            role_seed=ROLE_SEED,
            orientation="strict intersection within parent; anti=mean |sigmoid(f)+sigmoid(r)-1| or mean |wrap(angle_f+angle_r)| rad",
            controls="chronological: always earlier role first; query only: zero packet; same frozen reader, no refitting",
            attribution="trigger any P or H timing drop >20 in either precision; BF16 endpoints; 48 midpoint gradients",
            beta_policy="fixed legacy beta_s",
            encoder_updates=0,
            max_ambient_mapping_bytes=4096 * 116 * 2560 * 4
        ),
        endpoints={},
    )

    def save():
        checkpoint("endpoints", data, start)

    print("checking cuts and P0", flush=True)
    # Reuse the original 16-pair validation verbatim with only the constructor changed.
    with patch.object(legacy, "V2E116Frontend", V2F116Frontend):
        data["cuts"] = {
            mode: legacy.twins(src[RECON], qr, ep, mode)
            for mode, ep in [("power_only", PHASE), ("metadata_only", TIME)]
        }
    for cut in data["cuts"].values():
        cut["encoder_calls"] = cut.pop("v2e_calls")
    data["p0_stress"] = legacy.stress(packet, qr)
    save()
    for ep in ENDPOINTS:
        run_endpoint(
            ep, data["endpoints"].setdefault(ep, {}), qr, packet, weights, prior["endpoints"][ep], save
        )
        gc.collect()
    checkpoint("endpoints", data, start, True)
    print("endpoints complete", data["wall_time_s"], peak_private(), flush=True)


if __name__ == "__main__":
    main()
