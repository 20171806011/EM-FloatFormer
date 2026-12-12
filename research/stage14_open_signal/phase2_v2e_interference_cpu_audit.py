"""DIAGNOSTIC_HISTORY_ONLY. Launch via phase2_v2e_runtime direct.

Fixed 5 x 4 train matrix. Two additional timing fits repeat the published
first data seed, NOT an alternative to the default split. The last three
controls are interventions on physical observations or public coordinates
with frozen weights. They neither refit nor select a representation.
"""

from __future__ import annotations

import gc
import hashlib
import json
import os
import time
from dataclasses import dataclass, replace
from pathlib import Path

import numpy as np
import torch
from torch.nn import functional as F

from . import phase2_eval as p
from . import phase1_legibility_probe as leg
from .phase2_v2_116tok import (
    SPEC,
    build_phase2_v2_116_coord_features,
    build_phase2_v2_116_token_valid_mask,
)
from .phase2_v2_116tok_cpu_ablation import FIT_SEED, PROTOCOL, mapped, peak_private, sides
from .phase2_v2e_encoder import V2EEncoder, VARIANTS, control
from .phase2_v2e_runtime import ROOT, POLICY, OUTPUTS, LIMIT, guarded_worker, sha

FREQ, AMP, TIME, PHASE = (
    "open_signed_frequency",
    "amplitude_ordering",
    "onset_and_offset",
    "continuous_c5_phase",
)
ENDPOINTS = (TIME, AMP, PHASE, FREQ)
TRAIN, PROMO, HELD, ID = (
    "phase2_probe_train",
    "phase2_promotion",
    "phase2_heldout_tpl",
    "in_dist_same_regime",
)
SEEDS = {TRAIN: 2241000, PROMO: 2341000, HELD: 2441000, ID: 2241500}
DOT_SEEDS = {TRAIN: 6100021, PROMO: 6100023, HELD: 6100024, ID: 6100022}
FULL, UNIFIED = "e1_e2_full", "v2e_unified"
# Partition, not candidate variants. All indices are zero-based, half-open.
GROUPS = dict(
    fir=(0, 8),
    support=(8, 16),
    jump=(16, 32),
    cdf=(32, 48),
    level=(48, 49),
    visible_gate=(49, 52),
    power=(52, 60),
    strength=(60, 64),
    raw_mean=(64, 80),
    baseband=(80, 112),
    raw_cross=(112, 126),
    lag1=(126, 128),
    carrier=(128, 130),
    incident=(130, 132),
    chron=(132, 134),
    raw_region=(134, 136),
    page_lag1=(136, 138),
    long_lags=(138, 144),
    short_lags=(144, 192),
)
assert [i for a, b in GROUPS.values() for i in range(a, b)] == list(range(192))


def splits(ep):
    return (TRAIN, PROMO) + ((ID,) if ep == TIME else ()) + ((HELD,) if ep != FREQ else ())


def report(mode, arms, fits):
    guarded_worker()
    assert FIT_SEED == p.PHASE2_PROBE_FIT_SEED == 2241900
    assert [p.PHASE2_SPLIT_NAMESPACES[k]["seed_base"] for k in (TRAIN, PROMO, HELD)] == list(
        SEEDS.values()
    )[:3]
    files = [
        ROOT / (name + ".py")
        for name in [
            "phase2_v2e_encoder",
            "phase2_v2e_runtime",
            "phase2_v2e_interference_cpu_audit",
            "phase2_v2_116tok_cpu_ablation",
            "phase2_eval",
            "phase1_legibility_probe",
            "phase1_option_a_probe",
        ]
    ]
    if mode == "packet":
        files += [
            ROOT / (f + ".py")
            for f in (
                "phase2_v2e_116tok",
                "phase2_v2e_116tok_cpu_audit",
                "phase2_v2_116tok",
                "iq_frontend",
                "phase2_relational_encoder",
            )
        ]
    return dict(
        **POLICY,
        schema="phase2_v2e_" + mode + "_v1",
        protocol={
            **PROTOCOL,
            "arms": list(arms),
            "seeds": SEEDS,
            "endpoints": ENDPOINTS,
            "fits": fits,
            "eval": "FP32 and single BF16 RNE token export; FP32 reader",
            "fit_seed": FIT_SEED,
            "coord_policy": "16 spectral coordinates for isolated lanes; 17 for full116",
            "encoder_updates": 0,
            "role_exchange_during_fit": False,
            "promotion_before_heldout": True,
            "member_order": "all member_0 then all member_1, pair index ascending within side",
            "raw_data": "per-slice targets + per-arm pre-decode reader outputs and pair pass bits",
            "head": "bce246e686afffb4ff794a6b4fa086ef4a509d3e",
        },
        device="cpu",
        torch_version=str(torch.__version__),
        numpy_version=np.__version__,
        threads=torch.get_num_threads(),
        source_sha256={f.name: sha(f) for f in files},
        endpoints={},
    )


def checkpoint(mode, data, start, complete=False):
    out = OUTPUTS[mode].with_suffix(".partial.json")
    data.update(
        status="COMPLETE" if complete else "INCOMPLETE",
        wall_time_s=round(time.perf_counter() - start, 3),
        peak_private_memory_bytes=peak_private(),
    )
    if complete:
        assert all(sha(ROOT / f) == value for f, value in data["source_sha256"].items())
    tmp = out.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, allow_nan=False, separators=(",", ":")) + "\n", encoding="utf8")
    os.replace(tmp, out)


def tensor_hash(t):
    return hashlib.sha256(memoryview(t.detach().contiguous().numpy()).cast("B")).hexdigest()


@dataclass
class Dataset:
    coords: torch.Tensor
    mask: torch.Tensor
    examples: list
    targets: list
    info: dict
    full: torch.Tensor | None = None
    unified: torch.Tensor | None = None

    def view(self, arm):
        if arm == UNIFIED:
            return self.unified
        return control(self.full, arm)


def generate(ep, key, seen, seeds=SEEDS):
    split = TRAIN if key == ID else key
    count = 2048 if key == TRAIN else 512
    suite = p.generate_phase2_endpoint_suite(ep, split=split, num_pairs=count, seed=seeds[key])
    left, right = sides(suite.pairs)
    xs = left + right
    assert len(xs) == 2 * count
    sig = {v.param_signature for v in xs}
    assert seen.isdisjoint(sig)
    seen.update(sig)
    if ep == TIME:
        kinematics = {tuple(x.param_signature[4:8]) for x in left}
        assert seen.isdisjoint(kinematics)
        seen.update(kinematics)
        assert suite.timing_meta_equal_count == count
    if ep == PHASE:
        assert suite.c5_bf16_power_equal_count == count
    coords = build_phase2_v2_116_coord_features(xs)
    mask = build_phase2_v2_116_token_valid_mask(xs)
    assert torch.equal(coords[:count], coords[count:]) and torch.equal(mask[:count], mask[count:])
    null = ep in (TIME, FREQ)
    if null:
        assert not coords[..., 10:14].count_nonzero()
    digest = hashlib.sha256()
    for v in xs:
        digest.update(v.waveform)
    targets = [v.target_value for v in xs]
    info = dict(
        pairs=count,
        seed=seeds[key],
        split=split,
        signature_disjoint=True,
        sha256_x=digest.hexdigest(),
        interval_columns_10_14_exact_zero=null,
        coord_sha256=tensor_hash(coords),
        timing_meta_equal=suite.timing_meta_equal_count,
        phase_power_equal=suite.c5_bf16_power_equal_count,
    )
    if key != TRAIN:
        info.update(
            targets=targets, strata=[v.stratum_id for v in left], templates=[v.template_id for v in left]
        )
    empty = np.empty(0, dtype=np.complex64)
    return Dataset(coords, mask, [replace(v, waveform=empty) for v in xs], targets, info), xs


def isolated_coords(d):
    d.coords = d.coords[:, SPEC, :16].contiguous()
    d.mask = d.mask[:, SPEC].contiguous()
    assert d.mask.all()
    return d


@torch.no_grad()
def encode(x, m, enc, dest):
    for i in range(0, len(x), 16):
        sl = slice(i, i + 16)
        f, u, _ = enc._sketches(x[sl], m[sl])
        assert torch.isfinite(f).all() and torch.isfinite(u).all()
        dest[sl, 0].copy_(f[:, 0])
        dest[sl, 1].copy_(u[:, 0])


def extract(ep, key, seeds, seen, buf, enc):
    d, xs = generate(ep, key, seen, seeds)
    for i in range(0, len(xs), 32):
        chunk = xs[i : i + 32]
        x = torch.from_numpy(np.stack([v.waveform for v in chunk]))
        m = torch.arange(x.shape[-1]) < torch.tensor([v.metadata.valid_samples for v in chunk])[:, None]
        encode(x, m, enc, buf[i : i + len(chunk)])
    d.full, d.unified = buf.unbind(1)
    d.info.update(
        full_sha256=tensor_hash(d.full),
        unified_sha256=tensor_hash(d.unified),
        gate_open_members=int((d.full[:, 0, 50] > 0).sum()),
    )
    return isolated_coords(d)


def fit(ep, x, d):
    # Same constructor, initialization, order, calibration, optimizer and
    # schedule as the frozen 16-coordinate repository reader (no wrappers).
    torch.manual_seed(FIT_SEED)
    probe = p.CalibratedPhase1ShallowProbe(x.shape[-1], leg._endpoint_out_dim(ep))
    calib = p.compute_train_only_coord_scale(probe, x, d.coords, d.mask, calib_split_id=TRAIN)
    probe, stats = p._fit_opt_a_probe_fast(
        endpoint=ep,
        probe_kind="shallow",
        train_tokens=x,
        train_coords=d.coords,
        train_mask=d.mask,
        train_examples=d.examples,
        d_model=x.shape[-1],
        coord_scale=calib["alpha"],
        initial_state_dict=probe.state_dict(),
        device="cpu",
        epochs=40,
        batch_size=128,
        seed=FIT_SEED,
    )
    assert stats["total_steps"] == 1280 and stats["n_params"] <= 250000
    return probe, dict(**stats, calib=calib)


@torch.no_grad()
def predict(model, x, c, m, bf16):
    out = []
    for i in range(0, len(x), 64):
        sl = slice(i, i + 64)
        # Cast minibatches, NOT the ambient file. Bring rounded tokens back
        # to FP32 exactly once in CalibratedPhase1ShallowProbe.forward.
        batch = x[sl].bfloat16() if bf16 else x[sl]
        out.append(model(batch, c[sl], m[sl]))
    pred = torch.cat(out)
    assert torch.isfinite(pred).all()
    return pred


def metrics(ep, pred, targets):
    decoded = leg._decode_probe_predictions(ep, pred)
    ok = np.array(
        [leg.score_endpoint_prediction(ep, y, v) for y, v in zip(decoded, targets, strict=True)]
    )
    both = np.logical_and(*np.split(ok, 2))
    stats = dict(
        both_correct_count=int(both.sum()),
        pair_count=len(both),
        member_count=int(ok.sum()),
        pair_pass=both.astype(int).tolist(),
        outputs=pred.tolist(),
    )
    err = np.asarray(decoded) - np.asarray(targets)
    if ep == TIME:
        center = err.mean(1)
        half = (err[:, 1] - err[:, 0]) * 0.5
        err = np.abs(err).max(1)
        assert np.allclose(abs(center) + abs(half), err)
        stats.update(
            mean_abs_center_samples=float(abs(center).mean()),
            mean_abs_halfwidth_samples=float(abs(half).mean()),
            mean_signed_halfwidth_samples=float(half.mean()),
        )
    elif ep == PHASE:
        err = leg.wrap_pi(err)
    if ep != AMP:
        stats.update(
            median=float(np.median(abs(err))),
            p95=float(np.quantile(abs(err), 0.95)),
            maximum=float(abs(err).max()),
        )
    return stats


def evaluate(ep, model, x, d):
    result = {}
    for prec in ("fp32", "bf16"):
        result[prec] = metrics(ep, predict(model, x, d.coords, d.mask, prec == "bf16"), d.targets)
    if ep in (AMP, PHASE):
        swapped = d.coords.clone()
        swapped[..., 10:14] = swapped[..., 10:14].roll(2, -1)
        pred = predict(model, x, swapped, d.mask, True)
        result["swap_public_roles_bf16"] = metrics(ep, pred, [-y for y in d.targets])
    return result


@torch.no_grad()
def geometry(model, x):
    """Squared group norms are not a variance decomposition: branches can interfere."""
    w = model.tok_proj.weight
    out = {}
    for name, (a, b) in GROUPS.items():
        z = x[..., a:b]
        y = F.linear(z, w[:, a:b])
        y = y - y.mean(-1, keepdim=True)
        out[name] = dict(
            input_rms=float(z.square().mean().sqrt()),
            mean=float(z.mean()),
            weight_l2=float(w[:, a:b].norm()),
            preln_centered_rms=float(y.square().mean().sqrt()),
        )
    return out


def integrated_change(model, a, b, c, m, steps=48):
    """Decompose actual output movement, not a gradient of the training loss.

    Project input path gradients onto each observed FP32 output difference.
    Sum over groups should equal 1 after division by total squared change.
    Interpolation inside the rounded endpoints is not a physical waveform.
    """
    a, b = a.bfloat16().float(), b.bfloat16().float()
    pa, pb = predict(model, a, c, m, False), predict(model, b, c, m, False)
    dy = pb - pa
    weights = dy / dy.square().sum().clamp_min(1e-18)
    grad = torch.zeros_like(a)
    for k in range(steps):
        x = torch.lerp(a, b, (k + 0.5) / steps).requires_grad_()
        grad += torch.autograd.grad(model(x, c, m), x, weights)[0] / steps
    attr = ((b - a) * grad).double().sum((0, 1))
    return dict(
        midpoints=steps,
        observations=len(c),
        mean_squared_output_change=float(dy.square().mean()),
        shares={name: float(attr[i:j].sum()) for name, (i, j) in GROUPS.items()},
        signed_closure_error=float(attr.sum() - 1),
    )


def factorial(model, enc, coords, mask):
    """Matched 2x2 physical intervention; not a replacement evaluation split.

    Common noise, gain, phase, sign, onset pair and rise. Only |carrier| and
    width change. The two members are translations; no score enters training.
    """
    n = 64
    rng = np.random.default_rng(6100026)
    t = np.arange(8192)
    noise = (rng.standard_normal((n, 8192)) + 1j * rng.standard_normal((n, 8192))) / 2**0.5
    scale = 10.0 ** rng.uniform(-3, 1.5, n)
    levels = np.r_[rng.uniform(14, 20, n // 2), rng.uniform(22, 30, n // 2)]
    noise *= 10 ** (-levels[:, None] / 20)
    phase = rng.uniform(-np.pi, 0, n)
    sign = rng.choice([-1, 1], n)
    uf, ud, ur, ua, ub = rng.random((5, n))
    rise = np.array([0, 8, 16])[(ur * 3).astype(int)]
    on = (ua * 2433).astype(int) + 128
    late = (ub * 1473).astype(int) + 3840
    ix = torch.arange(0, len(coords) // 2, 8)
    ix = torch.cat([ix, ix + len(coords) // 2])
    c, m = coords[ix], mask[ix]
    assert len(c) == 2 * n and not c[..., 10:14].count_nonzero()
    cells = {}
    sketches = {}
    for key, f, d in [("base", 0, 0), ("F", 1, 0), ("D", 0, 1), ("FD", 1, 1)]:
        carrier = sign * (uf * 0.17 + [0.05, 0.23][f])
        dur = (ud * [1025, 1089][d]).astype(int) + [576, 1728][d]
        waves = []
        for i in range(n):
            env = p._make_raised_cosine_envelope(8192, on[i], on[i] + dur[i], rise[i])
            waves.append(
                (
                    scale[i] * (env * np.exp(1j * (2 * np.pi * carrier[i] * t + phase[i])) + noise[i])
                ).astype(np.complex64)
            )
        waves.extend([np.roll(waves[i], late[i] - on[i]) for i in range(n)])
        x = torch.from_numpy(np.stack(waves))
        buf = torch.empty(2 * n, 2, 24, 192)
        encode(x, torch.ones_like(x, dtype=torch.bool), enc, buf)
        sketches[key] = buf[:, 0]
        pred = predict(model, sketches[key], c, m, True)
        targets = np.stack([np.r_[on, late], np.r_[on + dur, late + dur]], 1)
        cells[key] = dict(
            **metrics(TIME, pred, targets),
            targets=targets.tolist(),
            x_sha256=tensor_hash(x),
            mean_max_error_samples=float(abs(pred.numpy() * 8192 - targets).max(1).mean()),
        )

    def value(k):
        return cells[k]["mean_max_error_samples"]

    paths = {
        a + "_to_" + b: integrated_change(model, sketches[a], sketches[b], c, m)
        for a, b in [("base", "F"), ("base", "D"), ("D", "FD"), ("F", "FD")]
    }
    return dict(
        seed=6100026,
        pairs_per_cell=n,
        cells=cells,
        attribution=paths,
        F=value("F") - value("base"),
        D=value("D") - value("base"),
        interaction=value("FD") - value("D") - value("F") + value("base"),
    )


def run_direct(ep, out, enc, seeds, arms, save):
    seen = set()
    models = {}
    out.update(slices={}, arms={})
    # One transient mapping stores both compact sketches. Evaluate every
    # arm on promotion before generating heldout templates.
    n = 4096 + 1024 * (len(splits(ep)) - 1)
    with mapped((n, 2, 24, 192)) as store:
        for i, key in enumerate(splits(ep)):
            print("direct", ep, key, seeds[key], "peak", peak_private(), flush=True)
            buf = store[:4096] if i == 0 else store[4096 + 1024 * (i - 1) : 4096 + 1024 * i]
            d = extract(ep, key, seeds, seen, buf, enc)
            out["slices"][key] = d.info
            assert torch.equal(d.view("e2_only")[..., 16:48], d.full[..., 16:48])
            # Use contiguous compact H for the exact original reader path.
            for arm in arms:
                x = d.view(arm).contiguous()
                if key == TRAIN:
                    model, stats = fit(ep, x, d)
                    models[arm] = model
                    row = out["arms"][arm] = dict(fit=stats, scores={})
                    row["train_tokens_sha256"] = tensor_hash(x)
                    print(
                        "fit",
                        ep,
                        arm,
                        stats["total_steps"],
                        stats["final_loss"],
                        peak_private(),
                        flush=True,
                    )
                else:
                    row = out["arms"][arm]
                    model = models[arm]
                    scores = row["scores"][key] = evaluate(ep, model, x, d)
                    print(
                        "score",
                        ep,
                        arm,
                        key,
                        *(scores[k]["both_correct_count"] for k in ("fp32", "bf16")),
                        flush=True,
                    )
                if seeds is SEEDS and arm == FULL and ep in (AMP, TIME, PHASE):
                    row.setdefault("preln", {})[key] = geometry(model, x[:1024])
                    if key != TRAIN and ep in (AMP, PHASE):
                        idx = torch.arange(0, 512, 8)
                        row.setdefault("twin_attribution", {})[key] = integrated_change(
                            model, x[idx], x[idx + 512], d.coords[idx], d.mask[idx]
                        )
                    if key == ID:
                        row["factorial"] = factorial(model, enc, d.coords, d.mask)
                del x
                if key == TRAIN:
                    save()
            save()
            del d, buf
            gc.collect()
        del store


def main():
    start = time.perf_counter()
    mode = "direct"
    data = report(mode, VARIANTS, 22)
    data["protocol"].update(
        groups=GROUPS,
        extra_dot_timing_seeds=DOT_SEEDS,
        extra_dot_timing_arms=VARIANTS[:2],
        factorial_pairs=64,
        factorial_seed=6100026,
        hypotheses=[
            "signed power baseline",
            "all columns",
            "delete global prefix only",
            "delete chronological phase only",
            "symmetric graph and concentration weighting",
        ],
        timing_FD="same noise, location, gain and rise; F shifts band, D changes width",
        integration="48 midpoint gradients between BF16 endpoints, projected on observed output change",
    )
    enc = V2EEncoder().requires_grad_(False).eval()

    def save():
        checkpoint(mode, data, start)

    save()
    for ep in ENDPOINTS:
        run_direct(ep, data["endpoints"].setdefault(ep, {}), enc, SEEDS, VARIANTS, save)
        gc.collect()
    run_direct(TIME, data.setdefault("dot_timing_seed_bridge", {}), enc, DOT_SEEDS, VARIANTS[:2], save)
    checkpoint(mode, data, start, True)
    print("direct complete", data["wall_time_s"], peak_private(), flush=True)


if __name__ == "__main__":
    main()
