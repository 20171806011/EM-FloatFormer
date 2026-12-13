"""V2-I historical screen; 2 direct and 12 full116 fits, no promotion.

Pure summary functions are also used by the scalar verifier. Tensor imports
are local so reading the decision rules never starts the training stack.
"""
from __future__ import annotations

from contextlib import contextmanager
from dataclasses import replace
from functools import partial
import gc
import math
import statistics
import time
from unittest.mock import patch

from . import phase2_v2i_runtime as rt
from .phase2_v2e_verify import A, F, P, T, TRAIN, ID, PROMO, HELD

MODE = "screen"
C25, S1, S2, S3, S4 = RF_ARMS = ("v2f_ext_c_g025", "v2h_s1", "v2h_s2", "v2i_s3", "v2i_s4")
ARMS = (S3, S4)
ROLE = (A, P)
PREC = ("fp32", "bf16")
SEEDS = (2241900, 2242900, 2243900, 2244900, 2245900)
SPLITS = {T: (PROMO, ID, HELD), F: (PROMO, ID), A: (PROMO, HELD), P: (PROMO, HELD)}
DATA_SEEDS = {TRAIN: 2241000, PROMO: 2341000, HELD: 2441000, ID: 2241500}
RF_METRICS = {"edge": ("band", "smooth"), "dual": ("two", "two_5pct")}


def name(k, seed):
    return f"full116_qr_plus_{k}_s{seed}"


def frw(r):
    return [r["fwd_both_correct"], r["rev_both_correct"], r["worst_orientation_both_correct"]]


def odd_bias(ep, record, targets, loss):
    """Post-score descriptive moments only. Never decode an odd-only prediction."""
    margins, odd, bias = [], [], []
    for f, r, y in zip(record["fwd"]["outputs"], record["rev"]["outputs"], targets, strict=True):
        if ep == P:
            y = (math.sin(y) > 0) - (math.sin(y) < 0)
        signed = (f[-1] - r[-1]) * 0.5
        margins.append(y * signed)
        odd.append(abs(signed))
        bias.append(abs((f[-1] + r[-1]) * 0.5))
    return dict(axis="BCE_logit" if ep == A else "sin_sign_diagnostic_not_angular_gate",
                min_yd=min(margins), median_abs_d=statistics.median(odd),
                median_abs_a=statistics.median(bias), train_final_loss=loss,
                count_abs_a_ge_yd=sum(a >= m for a, m in zip(bias, margins, strict=True)))


def paired_bits(rows, direction):
    """B: same parent passes BF16 in every seed. L: any same-seed FP32-to-BF16 loss."""
    def bits(r):
        return r["worst_orientation_bits"] if direction == "worst" else r[direction]["pair_pass"]

    table = [0] * (1 << len(rows))
    both, lost, fp = [], [], []
    for sample in zip(*(bits(r[q]) for r in rows for q in PREC), strict=True):
        x, y = sample[::2], sample[1::2]
        assert set(sample) <= {0, 1}
        fp.append(int(all(x)))
        both.append(int(all(y)))
        lost.append(int(any(a and not b for a, b in zip(x, y, strict=True))))
        table[int("".join(map(str, y)), 2)] += 1
    return dict(B=sum(both), L=sum(lost), B_fp32=sum(fp), intersection_bits=both,
                one_way_loss_bits=lost, seed_table=table)


def summarize_seeds(full, k, seeds):
    result = {}
    for split in (PROMO, HELD):
        rows = [full[name(k, s)]["scores"][split] for s in seeds]
        per_seed = {}
        for seed, scores in zip(seeds, rows, strict=True):
            assert set(scores) == set(PREC)
            per_seed[str(seed)] = {
                q: dict(FRW=frw(r), antisymmetry_err=r["antisymmetry_err"], odd_bias=r["odd_bias"],
                        query_only_baseline=frw(r["query_only_baseline"]),
                        chronological_baseline=frw(r["chronological_baseline"]))
                for q, r in scores.items()
            }
        paired = {axis: paired_bits(rows, axis) for axis in ("fwd", "rev", "worst")}
        assert all(len(v["intersection_bits"]) == 512 for v in paired.values())
        result[split] = dict(per_seed=per_seed, paired=paired,
                             worst_seed_W={q: min(frw(r[q])[2] for r in rows) for q in PREC},
                             **{f"{m}_{len(seeds)}seed": paired["worst"][m] for m in ("B", "L")})
    return result


def screen_decision(data):
    """Strict P and H replication, not a best endpoint or a precision average."""
    deltas = {}
    for ep in (T, F):
        row = data["endpoints"][ep]
        for view in (("full116", "direct") if ep == T else ("full116",)):
            for split in SPLITS[ep]:
                for q in PREC:
                    a, b = (row[view][k if view == "direct" else name(k, SEEDS[0])]
                            ["scores"][split][q]["both_correct_count"] for k in ARMS)
                    deltas[f"{ep}/{view}/{split}/{q}"] = b - a
    for r in data["mixed_rf"]:
        for metric in RF_METRICS.get(r["kind"], ()):
            for q in "QUR":
                a, b = (r["arms"][k][q]["metrics"][metric] for k in ARMS)
                deltas[f"{r['kind']}/{r['db']}/{q}/{metric}"] = b - a
        if r["kind"] == "dual":
            # Assignment swaps are not errors; the maximum frequency error is.
            for q in "QUR":
                a, b = (r["arms"][k][q]["metrics"]["maxerr"] for k in ARMS)
                deltas[f"dual/{r['db']}/{q}/negative_maxerr"] = a - b
    for ep in ROLE:
        for split in SPLITS[ep]:
            a, b = (data["endpoints"][ep]["two_seed"][k][split] for k in ARMS)
            for seed in map(str, SEEDS[:2]):
                for q in PREC:
                    for i, axis in enumerate("FRW"):
                        deltas[f"{ep}/{split}/{seed}/{q}/{axis}"] = (
                            b["per_seed"][seed][q]["FRW"][i] - a["per_seed"][seed][q]["FRW"][i])
            for axis in ("fwd", "rev", "worst"):
                for metric, sign in (("B", 1), ("B_fp32", 1), ("L", -1)):
                    deltas[f"{ep}/{split}/{axis}/{metric}"] = sign * (
                        b["paired"][axis][metric] - a["paired"][axis][metric])
    gains = all(deltas[f"{T}/full116/{key}/{q}"] > 0 for key in (PROMO, HELD) for q in PREC)
    losses = [k for k, v in deltas.items() if v < 0]
    return dict(winner=S4 if gains and not losses else S3, timing_gain_replicated=gains,
                rule="S4 only for strict full timing gains on P,H in both precisions and no listed loss",
                signed_deltas_s4_minus_s3=deltas, regressions=losses)


def check_core():
    import torch
    from .phase2_v2i_encoder import write_i, unpack_i

    g = torch.Generator().manual_seed(651008)
    p = torch.rand((8, 64, 32), generator=g, dtype=torch.float64) * 0.2
    p[0] = 0
    p[1, 1:] = 0
    base = torch.zeros((8, 24, 192), dtype=torch.float64)
    truth = p.roll(16, -1)
    checks = {}
    for k in ARMS:
        h = write_i(base, p, k)
        exact = unpack_i(h, k, project_quantized=False)
        torch.testing.assert_close(exact, truth, rtol=2e-11, atol=2e-13)
        assert not h[0].any() and torch.equal(h[..., :64], base[..., :64])
        signs = h.clone()
        signs[..., 65:128:2].neg_()
        signs[..., 145:176:2].neg_()
        torch.testing.assert_close(signs, write_i(base, p.flip(-1), k), rtol=2e-11, atol=2e-13)
        f = write_i(base.float(), p, k)
        err = float((unpack_i(f, k) - truth).abs().max())
        assert err < 1e-4
        for q in (f.bfloat16().float(), (1 + f).bfloat16().float() - 1,
                  4 * ((1 + f / 4).bfloat16().float() - 1)):
            y = unpack_i(q, k)
            assert torch.isfinite(y).all() and (y >= 0).all()
        for value in (math.nan, -1.0):
            bad = p.clone()
            bad[0, 0, 0] = value
            try:
                write_i(base, bad, k)
            except ValueError:
                continue
            raise AssertionError("accepted invalid power")
        checks[k] = dict(seed=651008, fp64_max_abs=float((truth - exact).abs().max()),
                         fp32_max_abs=err, max_b=float(p.mean(-2).max()), dark_zero=True,
                         conjugate=True, invalid_rejected=True, qur_nonnegative=True)
    return checks


def encoder(k):
    from .phase2_v2f_encoder import V2FEncoder
    from .phase2_v2h_encoder import V2HEncoder
    from .phase2_v2i_encoder import V2IEncoder
    cls = V2FEncoder if k == C25 else V2HEncoder if k in (S1, S2) else V2IEncoder
    return cls(k).eval().requires_grad_(False)


def swap_test():
    import torch
    from .phase2_v2h_encoder import power
    from .phase2_v2i_encoder import UNPACK
    from .phase2_v2f_mixed_rf_audit import PERTURBATIONS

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
        for q, (host, factor) in PERTURBATIONS.items():
            z = read(((host + factor * h).bfloat16().float() - host) / factor)
            obs = torch.stack([z[:, i:i+8].sum(1) for i in (8, 40)], 1)
            peaks = obs.argmax(-1).tolist()
            assert peaks == [[19, 7], [7, 19]]
            rows[q] = dict(peaks=peaks, sums=obs.tolist())
    return result


def mixed_rf(prior, rows, save):
    """Regenerate all five arms, including every archived pre-decision value."""
    import torch
    from . import phase2_v2f_4ep_role_audit as au
    from . import phase2_v2f_mixed_rf_audit as rf
    from . import phase2_v2h_encoder as h
    from . import phase2_v2i_encoder as i

    read = {**h.UNPACK, **i.UNPACK}
    assert len(prior["H"]["mixed_rf"]) == len(prior["RF"]["mixed_rf"]) == len(rf.SCENES) == 11
    for j, (kind, db) in enumerate(rf.SCENES):
        pin = prior["H"]["mixed_rf"][j]
        seed = 28010 + j
        x, *truth = rf.scene(kind, db, seed)
        mask = torch.ones_like(x, dtype=torch.bool)
        raw_power = h.power(x, mask)[:, 0]
        row = dict(kind=kind, db=db if math.isfinite(db) else "clean", seed=seed, N=rf.N, L=rf.L,
                   sha256_x=au.tensor_hash(x), targets=dict(zip(("f", "t", "ph"), [t.tolist() for t in truth])),
                   arms={}, fp32_inverse={})
        assert (rf.N, rf.L) == (128, 8192)
        for old in (pin, prior["RF"]["mixed_rf"][j]):
            assert all(row[k] == old[k] for k in row if k not in ("arms", "fp32_inverse"))
        banks = []
        for chunk, m in zip(x.split(16), mask.split(16), strict=True):
            old = h.V2HEncoder().all_sketches(chunk, m)
            new = i.V2IEncoder().all_sketches(chunk, m)
            au.bit_equal(old[C25], new[C25])
            banks.append({**old, **new})
        for k in RF_ARMS:
            sketch = torch.cat([v[k][:, 0] for v in banks])
            au.bit_equal(sketch[:16], encoder(k)(x[:16], mask[:16])[:, 0])
            assert sketch.isfinite().all() and not sketch[..., 177::2].any()
            if k != C25:
                err = (read[k](sketch) - raw_power.roll(16, -1)).abs().amax((1, 2))
                assert err.max() < 1e-4
                inv = row["fp32_inverse"][k] = dict(max_abs=err.max().item(), per_page=err.tolist())
                if k in (S1, S2):
                    assert pin["fp32_inverse"][k] == inv
            values = row["arms"][k] = {}
            for q, (host, factor) in rf.PERTURBATIONS.items():
                perturbed = ((host + factor * sketch).bfloat16().float() - host) / factor
                if k == C25:
                    values[q] = rf.readings(kind, perturbed, truth, 0.25, True)
                else:
                    with patch.object(rf, "unpack", lambda x, gain: read[k](x)):
                        values[q] = rf.readings(kind, perturbed, truth, 0.25, True)
            if k not in ARMS:
                assert values == pin["arms"][k]
        assert row["arms"][C25] == prior["RF"]["mixed_rf"][j]["arms"][C25]
        row["max_b"] = float(raw_power.mean(-2).max())
        rows.append(row)
        save()


def cuts(source, qr, arm):
    """Exercise both complete BF16 member batches through the actual front end."""
    from . import phase2_v2f_4ep_role_audit as au
    from .phase2_v2i_encoder import V2I116Frontend, V2IEncoder

    results = {}
    ctor = partial(V2I116Frontend, encoder_variant=arm)
    with patch.object(au.legacy, "V2E116Frontend", ctor), patch.object(
        V2IEncoder, "export_h", side_effect=AssertionError("export on cut")
    ) as export:
        for mode, ep in (("power_only", P), ("metadata_only", T)):
            r = results[mode] = au.legacy.twins(source, qr, ep, mode)
            r.update(endpoint=ep, encoder_calls=r.pop("v2e_calls"), export_calls=export.call_count)
            assert r["torch_equal"] and r["integer_bits_equal"] and r["pairs"] == 16
            assert r["encoder_calls"] == r["export_calls"] == 0
    return results


def clean_bypass(source, arm):
    """Cache and logits on the existing causal toy sentinel, not a language model."""
    import torch
    from . import phase2_v2g_host_amp32 as host
    from .phase2_v2f_mixed_rf_audit import kw, same
    from .phase2_v2i_encoder import V2I116Frontend

    with torch.no_grad(), patch.object(host, "V2F116Frontend", V2I116Frontend):
        torch.manual_seed(613)
        adapter = host.Qwen35HostPrefixAdapter(source, encoder_variant=arm)
        sentinel = host.CausalToyHost()
        text = kw(4)
        ref = sentinel(**text)
        x = torch.zeros(1, 8192, dtype=torch.cfloat)
        with patch.object(adapter.frontend.encoder, "forward", side_effect=AssertionError) as spy, \
                patch.object(adapter.frontend.encoder, "export_h", side_effect=AssertionError) as export:
            errors = []
            for prefix in (adapter(None), adapter(x, torch.zeros_like(x, dtype=torch.bool))):
                assert prefix is None
                out = host.prefill_host(sentinel, prefix, **text)
                same(out, ref)
                errors.append(float((out.logits.float() - ref.logits.float()).abs().max()))
                assert sentinel.last[0] is text["input_ids"]
            assert spy.call_count == export.call_count == 0 and max(errors) == 0.0
    return dict(host="CausalToyHost", encoder_calls=spy.call_count, export_calls=export.call_count,
                clean_text_bypass=errors[0], all_masked_bypass=errors[1], cache_equal=True)


def core_checks(data, prior, source, qr, save):
    import torch
    from . import phase2_v2f_4ep_role_audit as au
    from .phase2_v2f_mixed_rf_audit import invariants
    from .phase2_v2i_encoder import V2I116Frontend

    with torch.no_grad():
        data.update(core_checks=check_core(), invariants={k: invariants(encoder(k)) for k in ARMS},
                    swap=swap_test(), mixed_rf=[], cuts={}, bypass={}, p0_stress={})
        save()
        mixed_rf(prior, data["mixed_rf"], save)
        for k in ARMS:
            packet = V2I116Frontend(source, encoder_variant=k)
            assert packet.beta_r == data["beta_r"] and au.tensor_hash(packet.u) == data["U_sha256"]
            data["cuts"][k] = cuts(source, qr, k)
            data["bypass"][k] = clean_bypass(source, k)
            r = data["p0_stress"][k] = au.legacy.stress(packet, qr)
            assert r["seed"] == 14001 and r["pages"] == 1000
            assert r["eligible"] == r["strict_nrmse_lt_002"] == 875 and r["max_nrmse"] < 0.02
            assert r["silence_pages"] == 125 and r["silence_max_abs"] == 0.0
            assert r["max_candidate_vs_legacy_inverse_error"] == 0.0
            save()


def plan(mode, winner=None):
    if mode == MODE and winner is None:
        return {ep: {k: SEEDS[:2] if ep in ROLE else SEEDS[:1] for k in ARMS} for ep in SPLITS}
    if mode == "confirm5" and winner in ARMS:
        return {ep: {winner: SEEDS[2:], C25: SEEDS} for ep in ROLE}
    raise ValueError("invalid fit plan")


def initialize(mode, data, winner=None):
    from . import phase2_v2f_4ep_role_audit as au
    from .phase2_v2i_encoder import V2I_VARIANTS
    from .phase2_v2i_probe_protocol import V2I_ABSORB_CFG, COMPACT_BYTES

    prior, data["reference_sha256"] = rt.archives()
    h = prior["H"]
    assert h["torch_version"] == data["torch_version"] and au.SEEDS == DATA_SEEDS == h["protocol"]["seeds"]
    assert au.FIT_SEED == au.ROLE_SEED == au.p.PHASE2_PROBE_FIT_SEED == SEEDS[0]
    assert V2I_VARIANTS == ARMS and set(au.ENDPOINTS) == set(SPLITS)
    fits = plan(mode, winner)
    full = sum(len(seeds) for arms in fits.values() for seeds in arms.values())
    direct = len(fits.get(T, {}))
    assert (full, direct) == ((12, 2) if mode == MODE else (16, 0))
    data.update(protocol={**au.PROTOCOL, "seeds": DATA_SEEDS, "fit_plan": fits, "role_seed": au.ROLE_SEED,
                          "full116_fits": full, "direct_fits": direct, "total_updates": (full + direct) * 1280,
                          "full116_config": dict(V2I_ABSORB_CFG), "encoder_updates": 0, "task_heads": 0,
                          "compact_bytes_per_arm": COMPACT_BYTES, "max_ambient_mapping_bytes": 1024*116*2560*4,
                          "eval": "materialized FP32 and BF16 RNE; one forward per input and orientation",
                          "frequency": "stock 1-output 232193-param probe per leg._endpoint_out_dim; new ID",
                          "seed_scope": "initialization and shuffle only; historical parents"}, endpoints={})
    src, qr, data["checkpoint_sha256"], data["orthogonality"] = au.sources()
    assert data["checkpoint_sha256"] == h["checkpoint_sha256"]
    weights = au.bases(qr, src)
    data.update(U_sha256=au.tensor_hash(weights[1][au.RECON]), beta_r=weights[0][1][1])
    assert data["U_sha256"] == h["U_sha256"] and data["beta_r"] == h["beta_r"] == float(qr.spec_proj.beta)
    return prior, src[au.RECON], qr, weights


@contextmanager
def banks(xs, qr, d, arms):
    """Only C25 and requested compact lanes. No ambient packet is retained."""
    from . import phase2_v2f_4ep_role_audit as au
    from .phase2_v2i_encoder import V2IEncoder

    keys = tuple(dict.fromkeys((C25, *arms)))
    assert set(keys) <= {C25, *ARMS}
    base = encoder(C25) if keys == (C25,) else V2IEncoder().eval().requires_grad_(False)

    class Selected:
        def all_sketches(self, x, m):
            if keys == (C25,):
                return {C25: base(x, m)}
            values = base.all_sketches(x, m)
            return {k: values[k] for k in keys}

    with patch.object(au, "V2F_VARIANTS", keys), patch.object(au, "V2FEncoder", encoder):
        with au.banks(xs, qr, Selected(), d) as blocks:
            yield blocks


def startup_parity(qr, weights, prior):
    from . import phase2_v2f_4ep_role_audit as au
    from .phase2_v2i_probe_protocol import factored_bases, verify_factored_parity

    d, xs = au.generate(A, TRAIN, set())
    pin = prior["endpoints"][A]["slices"][TRAIN]
    assert all(d.info[k] == pin[k] for k in ("sha256_x", "coord_sha256"))
    del xs[128:]
    with banks(xs, qr, d, (C25,)) as (raw, h):
        receipt = verify_factored_parity(A, (*raw, h[C25]), factored_bases(weights), weights, d)
        receipt.update(variant=C25, sha256_x=d.info["sha256_x"], H128_sha256=au.tensor_hash(h[C25]))
    return receipt


def _dataset(ep, key, seen, ref):
    from . import phase2_v2f_4ep_role_audit as au

    if ep not in SPLITS or key not in (TRAIN, *SPLITS[ep]):
        raise ValueError("not a historical slice")
    d, xs = au.generate(ep, key, seen)
    info = d.info
    pin = ref["slices"].get(key)
    assert pin is not None or (ep, key) == (F, ID)
    z = None
    if ep in ROLE:
        if key == TRAIN:
            z = au.schedule(d.examples)
            assert au.tensor_hash(z) == pin["roles"]["digest"]
            info["roles"] = dict(pin["roles"])
        else:
            info["earlier_first"] = [int(e.query_intervals[0][0] < e.query_intervals[1][0]) for e in d.examples]
    if pin is not None:
        assert all(v == pin[k] for k, v in info.items() if k != "targets")
        if key != TRAIN:
            # Timing targets are tuples before JSON serialization.
            targets = [list(v) for v in d.targets] if ep == T else d.targets
            assert targets == pin["targets"]
    return d, xs, z


def _record_slice(row, key, info, ref, parity=None):
    pin = ref["slices"].get(key)
    if pin is not None:
        assert info["H_sha256"][C25] == pin["H_sha256"][C25]
    if parity is not None:
        assert info["sha256_x"] == parity["sha256_x"]
    existing = row["slices"].setdefault(key, info)
    for field, value in info.items():
        if field != "H_sha256":
            assert existing[field] == value
    for k, digest in info["H_sha256"].items():
        assert existing["H_sha256"].setdefault(k, digest) == digest


def _direct(ep, k, key, d, sketch, row, models):
    from . import phase2_v2f_4ep_role_audit as au

    isolated = au.isolated_coords(replace(d))
    if key == TRAIN:
        dst = row["direct"][k] = dict(seed=SEEDS[0], scores={}, train_tokens_sha256=d.info["H_sha256"][k])
        models[k], dst["fit"] = au.fit(ep, sketch, isolated)
        assert dst["fit"]["n_params"] == 80706 and dst["fit"]["total_steps"] == 1280
    else:
        dst = row["direct"][k]
        dst["scores"][key] = au.evaluate(ep, models[k], sketch, isolated)
        if key == ID:
            with patch.object(au, "_Selected", encoder):
                dst["factorial"] = au.factorial(models[k], k, isolated.coords, isolated.mask)


def _train_arm(data, ep, k, seeds, qr, weights, ref, row, models, save):
    """Re-extract one arm and release every compact mapping BEFORE full fitting."""
    from . import phase2_v2f_4ep_role_audit as au
    from . import phase2_v2i_probe_protocol as pp

    seen = set()
    d, xs, z = _dataset(ep, TRAIN, seen, ref)
    parity = data["factored_parity"] if ep == A else None
    with banks(xs, qr, d, (k,)) as (raw, h):
        if parity is not None:
            assert au.tensor_hash(h[C25][:128]) == parity["H128_sha256"]
        _record_slice(row, TRAIN, d.info, ref, parity)
        if ep == T:
            _direct(ep, k, TRAIN, d, h[k], row, models)
            save()
        sources_full = pp.clone_sources(raw, h[k], d.mask)
    del raw, h, xs
    gc.collect()
    bases = pp.factored_bases(weights)
    try:
        for seed in seeds:
            tag = name(k, seed)
            assert tag not in models and tag not in row["full116"]
            fit = row["full116"][tag] = dict(variant=k, seed=seed, design="A" if z is not None else "B", scores={})

            def progress(point):
                data["progress"] = dict(endpoint=ep, arm=k, seed=seed, **point)
                print("fit", ep, tag, point["step"], point["last_batch_loss"], au.peak_private(), flush=True)
                save()

            if z is not None:
                models[tag], fit["fit"] = pp.fit_a_v2i(ep, sources_full, bases, d, z, seed=seed, progress=progress)
            else:
                models[tag], fit["fit"] = pp.fit_full_v2i(ep, sources_full, bases, d, seed=seed, progress=progress)
            data.pop("progress", None)
            save()
    finally:
        del sources_full
        gc.collect()
    return seen


def _evaluate(ep, key, k, seeds, d, raw, h, weights, row, models):
    from . import phase2_v2f_4ep_role_audit as au

    assert key in SPLITS[ep] and len(d.examples) == 1024
    if ep == T:
        _direct(ep, k, key, d, h[k], row, models)
    # One mapped FP32 packet, all seeds. au.evaluate rounds only the current
    # minibatch and scores native forwards; no factored or projected inference.
    with au.ambient_rows(au.PACKET, [*raw, h[k]], weights, d.mask[:, 92]) as buf:
        assert buf.shape == (1024, 116, 2560)
        inv = au.round_trip(buf[:, au.REL], h[k], weights[1][au.RECON], weights[0][1][1])
        assert 0 < inv["relative_frobenius"] < 0.01
        d.info.setdefault("bf16_Ut_inverse", {})[k] = inv
        for seed in seeds:
            tag = name(k, seed)
            run = row["full116"][tag]
            scores = run["scores"][key] = au.evaluate(ep, models[tag], buf, d)
            assert tuple(scores) == PREC
            if ep in ROLE:
                for r in scores.values():
                    assert frw(r["query_only_baseline"]) == [0, 0, 0]
                    if ep == A:
                        assert frw(r["chronological_baseline"])[2] == 0
                    r["odd_bias"] = odd_bias(ep, r, d.targets, run["fit"]["train_final_loss"])
            print("materialized", ep, tag, key, au.counts(scores), flush=True)
        del buf


def run_endpoint(data, ep, arms, qr, weights, ref, save):
    assert data["factored_parity"]["passed"] and ep not in data["endpoints"]
    row = data["endpoints"][ep] = dict(slices={}, direct={}, full116={})
    seen, models = None, {}
    for k, seeds in arms.items():
        train_ids = _train_arm(data, ep, k, seeds, qr, weights, ref, row, models, save)
        assert seen is None or seen == train_ids
        seen = train_ids
    # The entire training phase ends before the first evaluation mapping.
    gc.collect()
    for key in SPLITS[ep]:
        d, xs, _ = _dataset(ep, key, seen, ref)
        with banks(xs, qr, d, arms) as (raw, h):
            _record_slice(row, key, d.info, ref)
            for k, seeds in arms.items():
                _evaluate(ep, key, k, seeds, d, raw, h, weights, row, models)
                save()
        del xs, d, raw, h
        gc.collect()
    models.clear()
    gc.collect()
    return row


def main():
    start = time.perf_counter()
    data = rt.new_run(MODE)
    prior, source, qr, weights = initialize(MODE, data)

    def save():
        rt.checkpoint(MODE, data, start)

    core_checks(data, prior, source, qr, save)
    h = prior["H"]
    del source, prior
    gc.collect()
    data["factored_parity"] = startup_parity(qr, weights, h)
    gc.collect()
    save()
    for ep, arms in data["protocol"]["fit_plan"].items():
        row = run_endpoint(data, ep, arms, qr, weights, h["endpoints"][ep], save)
        if ep in ROLE:
            row["two_seed"] = {k: summarize_seeds(row["full116"], k, SEEDS[:2]) for k in ARMS}
        save()
    assert sum(len(r["direct"]) for r in data["endpoints"].values()) == 2
    assert sum(len(r["full116"]) for r in data["endpoints"].values()) == 12
    data["screen_decision"] = screen_decision(data)
    data["screen_winner"] = data["screen_decision"]["winner"]
    rt.checkpoint(MODE, data, start, complete=True)


if __name__ == "__main__":
    main()
