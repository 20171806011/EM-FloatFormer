"""End-to-end synthetic startup parity, not a historical admission, score or fit."""
from __future__ import annotations
from contextlib import contextmanager, ExitStack
import copy
import gc
import math
import os
from types import SimpleNamespace
from unittest.mock import patch

from coordinate_only import FLAGS, absorb_coordinate_only, no_optimizer_parity, tensor_hash, probe_hash
from materialize_a2 import need
from linux_guard import current_guards
from linux_smoke import check_torch, load_torch
from v2j_contract import A, C25, TRAIN, FULL, FIRST, SEEDS, fingerprint, canonical
import linux_compute as lc

INPUT_SEED = 501942
READOUT_SEED = 42
ALPHA = 1.25


@contextmanager
def synthetic_inputs(torch, pp, sc):
    """Only synthetic compact blocks and metadata. Never call a waveform/data generator."""
    au = pp.au
    gen = torch.Generator(device="cpu").manual_seed(INPUT_SEED)

    def normal(*shape):
        return torch.randn(*shape, generator=gen)

    # Synthetic projection matrices, *not* the checkpoint-derived QR or archived U.
    raw = [normal(128, *shape) for shape in au.DIMS[:3]]
    h = normal(128, *au.DIMS[3])
    ps = [(normal(2560, width) / math.sqrt(width), 0.7) for _, width in au.DIMS[:3]]
    weights = (ps, {au.RECON: normal(2560, 192) / math.sqrt(192)}, None)
    coords = torch.rand(128, 116, 17, generator=gen).mul_(2).sub_(1)
    coords[:, :92, 16] = 0
    mask = torch.ones(128, 116, dtype=torch.bool)
    mask[::4, 1:12:2] = False
    mask[::5, 92:] = False
    coords[~mask] = 0.
    # The pinned _dataset role schedule requires 2,048 paired IDs. Only metadata
    # is repeated to satisfy that shape; no waveform, archive or 4096-packet bank.
    coords, mask = coords.repeat(32, 1, 1), mask.repeat(32, 1)
    examples = [SimpleNamespace(parent_group_id=f"synthetic-id-{i}",
                                stratum_id=f"{TRAIN}_synthetic_{i % 8}",
                                query_intervals=((1, 3), (5, 7)),
                                target_value=(1 if i % 2 else -1) * orientation)
                for orientation in (1, -1) for i in range(2048)]
    # TRAIN and 2241000 are shape/contract tags checked by prefix_parity. The
    # actual local RNG seed is INPUT_SEED. sha256_x names the compact fixture.
    compact = fingerprint([tensor_hash(v) for v in (*raw, h)])
    info = dict(split=TRAIN, seed=2241000, sha256_x=compact, synthetic_only=True,
                coord_sha256=tensor_hash(coords), mask_sha256=tensor_hash(mask))
    reference = dict(info, roles={"digest": tensor_hash(au.schedule(examples))})
    refs = {A: {"slices": {TRAIN: reference}}}
    qr = object()
    counters = dict(synthetic_generate=0, synthetic_banks=0)

    def generate(ep, key, seen):
        need((ep, key) == (A, TRAIN) and not seen, "unexpected synthetic slice")
        counters["synthetic_generate"] += 1
        d = au.direct.Dataset(coords, mask, examples, [e.target_value for e in examples], dict(info))
        return d, list(range(len(examples)))

    @contextmanager
    def banks(rows, q, d, arms):
        need(q is qr and rows == list(range(128)) and arms == (C25,) and
             d.coords is coords and d.mask is mask, "wrong synthetic input order")
        counters["synthetic_banks"] += 1
        yield raw, {C25: h}

    def forbidden(*args, **kwargs):
        raise RuntimeError("production path forbidden in synthetic-only fixture")

    with ExitStack() as stack:
        for obj, attr in ((torch, "load"), (au, "sources"), (au, "bases"),
                          (au, "banks"), (au.direct, "generate"), (pp, "_fit"),
                          (sc.rt, "archives"), (lc, "train"), (lc, "direct_fit"),
                          (lc, "precheck_slice"), (lc, "compute"), (lc, "evaluate"),
                          (torch.optim.SGD, "step"), (torch.optim.AdamW, "step")):
            stack.enter_context(patch.object(obj, attr, forbidden))
        stack.enter_context(patch.object(au, "generate", generate))
        stack.enter_context(patch.object(sc, "banks", banks))
        yield SimpleNamespace(qr=qr, weights=weights, raw=raw, h=h, refs=refs,
                              coords=coords, mask=mask, examples=examples, counters=counters)
        need(fingerprint([tensor_hash(v) for v in (*raw, h)]) == compact and
             tensor_hash(coords) == info["coord_sha256"] and tensor_hash(mask) == info["mask_sha256"],
             "synthetic inputs changed")


def startup(sc, fx):
    return sc.startup_parity(fx.qr, fx.weights, dict(endpoints=fx.refs))


def prefix(sc, pp, fx):
    d, rows, _ = sc._dataset(A, TRAIN, set(), fx.refs[A])
    with sc.banks(rows[:128], fx.qr, d, (C25,)) as (raw, h):
        return lc.prefix_parity(pp, d, raw, h[C25], fx.weights)


def run_guarded_call(fn):
    """Use the R5 admit_only guard itself, replacing only its checkpoint/13-slice driver.

    No claim to exercise loading, 13 historical slices, archived comparisons or authorization.
    """
    def synthetic_driver(*unused):
        return fn()

    # On the success path the driver returns a test value, never an admission file.
    result = []
    def call(data, *unused):
        result.append(synthetic_driver())
        data["pre_admission"] = {"passed": True, "scope": "SYNTHETIC_FUNCTION_TEST_ONLY"}

    state = dict(endpoints={})
    with patch.object(lc, "prepare", call):
        lc.admit_only(state, None, None, None)
    need(len(result) == 1 and state["optimizer_forbidden"] is True and
         state["historical_fits"] == state["historical_updates"] == 0, "R5 guard did not complete")
    return result[0]


def denied_constructor(torch, pp, fn, view):
    """Record exactly where the unmodified setup tries to construct unused AdamW."""
    try:
        run_guarded_call(fn)
    except RuntimeError as exc:
        need(str(exc) == "optimizer or fit forbidden in admission", "unexpected legacy failure")
        chain, frames, tb = [], {}, exc.__traceback__
        while tb:
            frame = tb.tb_frame
            name = frame.f_code.co_name
            chain.append((frame.f_globals["__name__"].split(".")[-1], name))
            if name in ("forbidden", "configure_v2i_probe", "check_forward_absorb"):
                frames[name] = frame
            tb = tb.tb_next
        entries = [("phase2_v2i_screen_cpu_audit", "startup_parity"),
                   ("phase2_v2i_probe_protocol", "verify_factored_parity")] if view == FULL else [
                   ("linux_compute", "prefix_parity")]
        want = entries + [("phase2_v2i_probe_protocol", "check_forward_absorb"),
                          ("phase2_v2i_probe_protocol", "configure_v2i_probe"),
                          ("adamw", "__init__"), ("adam", "__init__"), ("linux_compute", "forbidden")]
        need([k for k in chain if k in want] == want and chain[-1] == want[-1],
             "failure did not traverse pinned parity and constructor")
        optimizer, groups, defaults = frames["forbidden"].f_locals["args"]
        cf = frames["configure_v2i_probe"].f_locals
        check = frames["check_forward_absorb"].f_locals
        alpha, model = cf["alpha"], cf["model"]
        need(type(optimizer) is torch.optim.AdamW and not hasattr(optimizer, "state") and
             not hasattr(optimizer, "param_groups"), "unexpectedly initialized optimizer")
        need(len(groups) == 1 and groups[0]["weight_decay"] == 0.01 and
             [id(p) for p in groups[0]["params"]] == [id(p) for p in model.parameters()]
             and defaults["lr"] == 0.001 and defaults["eps"] == 1e-8 and
             defaults["betas"] == (0.9, 0.999) and defaults["decoupled_weight_decay"] is True,
             "stock AdamW request changed")
        need(check["b"] is model and float(model.coord_scale) == 1.0 and
             torch.equal(model.coord_proj.weight, check["a"].coord_proj.weight * alpha)
             and check["tokens"].shape == (128, 116 if view == FULL else 92, 2560),
             "failure did not occur after the intended coordinate transform")
        return dict(status="EXPECTED_DENIAL", reason=str(exc), length=check["tokens"].shape[1],
                    stack=[".".join(x) for x in want], optimizer_type="AdamW",
                    initialized=False, state_allocated=False, steps=0, alpha=alpha,
                    already_absorbed_sha256=probe_hash(model), groups=1,
                    lr=defaults["lr"], eps=defaults["eps"], betas=list(defaults["betas"]),
                    weight_decay=groups[0]["weight_decay"], decoupled_weight_decay=True,
                    n_params=pp.leg.count_trainable_params(model))
    raise ValueError("the legacy contradiction was not reproduced")


def gradients(torch, pp, x, c, mask, examples):
    """Same physical predictor, common derivative coordinates, no optimizer update."""
    torch.manual_seed(READOUT_SEED)
    a = pp.new_probe(A).eval()
    a.set_coord_scale(ALPHA)
    b = copy.deepcopy(a)
    before_a = probe_hash(a)
    alpha = absorb_coordinate_only(pp, b, **FLAGS)
    before_b = probe_hash(b)
    changed = [k for k, v in a.state_dict().items() if tensor_hash(v) != tensor_hash(b.state_dict()[k])]
    need(set(changed) == {"coord_scale", "coord_proj.weight"} and
         torch.equal(b.coord_proj.weight, a.coord_proj.weight * alpha), "wrong absorbed state")
    y = pp._targets(A, examples, a.out_dim)
    grad, logits = [], []
    for model in (a, b):
        out, d = model.forward_with_diagnostics(x, c, mask)
        if model is a:
            old = d["coord_scaled"].detach()
        else:
            torch.testing.assert_close(old, d["coord_scaled"], rtol=2e-5, atol=1e-6)
        logits.append(out.detach())
        pp.leg._compute_probe_loss(A, out, y).backward()
        grad.append({name: p.grad.detach().double().flatten() for name, p in model.named_parameters()})
        del out, d
    torch.testing.assert_close(*logits, rtol=2e-4, atol=2e-6)
    need(before_a == probe_hash(a) and before_b == probe_hash(b), "backward changed probe state")

    def rel(u, v):
        den = u.norm()
        need(float(den) > 1e-12 and torch.isfinite(v).all(), "degenerate derivative")
        return float((u - v).norm() / den)

    ga, gb = grad
    coord = "coord_proj.weight"
    need(ga.keys() == gb.keys() and all(torch.isfinite(g).all() for g in (*ga.values(), *gb.values())),
         "incomplete gradients")
    # theta' = alpha*theta. Compare dL/dtheta to alpha*dL/dtheta', not raw gradients.
    pulled = {k: gb[k] * (alpha if k == coord else 1.) for k in ga}
    cat = lambda values: torch.cat(list(values))
    full_rel = rel(cat(ga.values()), cat(pulled.values()))
    coord_rel = rel(ga[coord], pulled[coord])
    rest_rel = rel(cat(v for k,v in ga.items() if k != coord), cat(v for k,v in gb.items() if k != coord))
    naive = rel(ga[coord], gb[coord])
    need(max(full_rel, coord_rel, rest_rel) < 1e-4 and abs(naive - 0.2) < 1e-4,
         "common-coordinate derivative test failed")
    # Illustrative derivative-only diagnostics. No .step(), assignment or in-place update:
    # SGD transformed raw gradient direction vs absorbed one (without clipping);
    # AdamW's first bias-corrected adaptive term (without clipping or decoupled decay).
    # Equal forward maps are NOT an equivalence claim for those training dynamics.
    ua, ub = ga[coord], gb[coord]
    adaptive = lambda v: v / (v.abs() + 1e-8)
    sgd_direction = rel(ub, alpha * ua)
    adam_direction = rel(adaptive(ub), alpha * adaptive(ua))
    need(abs(sgd_direction - (alpha ** 2 - 1.)) < 1e-4 and adam_direction > 0.1,
         "missing optimizer-coordinate counterexample")
    return dict(input_dtype=str(x.dtype), activation_dtype=str(logits[0].dtype),
                length=x.shape[1], batch=len(x), alpha=alpha, probe_seed=READOUT_SEED,
                trainable_parameters=pp.leg.count_trainable_params(a), tensors=len(ga),
                output_max_abs=float((logits[0] - logits[1]).abs().max()),
                output_rel_l2=rel(logits[0].double(), logits[1].double()),
                gradient_rel_l2=full_rel, coord_gradient_rel_l2=coord_rel,
                noncoord_gradient_rel_l2=rest_rel, unadjusted_coord_gradient_rel_l2=naive,
                sgd_unclipped_direction_discrepancy=sgd_direction,
                adam_first_adaptive_term_discrepancy=adam_direction,
                input_sha256=tensor_hash(x), logits_sha256=[tensor_hash(z) for z in logits],
                probe_state_unchanged_during_backward=True, gradients_checked_in_common_coordinates=True)


def precision_grid(torch, pp, fx):
    c, m = fx.coords[:128], fx.mask[:128]
    x = pp.au.legacy.synthesize(pp.au.PACKET, [*fx.raw, fx.h], fx.weights, m[:, 92])
    x92, c92, m92 = lc.prefix_inputs(x, c, m)
    need(x92.shape == (128, 92, 2560) and c92.shape == (128, 92, 17) and m92.shape == (128, 92),
         "not a true 92-token path")
    # Independently change every tail field. In both precisions the short inputs
    # must stay bit-identical; the full signal must genuinely change.
    xx, cc, mm = [v[:4].clone() for v in (x, c, m)]
    xx[:, 92:] += 3
    cc[:, 92:] += 7
    mm[:, 92:] = ~mm[:, 92:]
    altered = lc.prefix_inputs(xx, cc, mm)
    for original, changed in zip((x92, c92, m92), altered, strict=True):
        pp.au.bit_equal(original[:4], changed)
    rows = {}
    for q, dtype in (("fp32", torch.float32), ("bf16", torch.bfloat16)):
        full = x.to(dtype)
        need(not torch.equal(full[:4], xx.to(dtype)), "missing tail contrast")
        pp.au.bit_equal(full[:4, :92], altered[0].to(dtype))
        if q == "bf16":
            need(not torch.equal(full[:4].float(), x[:4]), "missing BF16 rounding effect")
        for view, signal, coords, mask in ((FULL, full, c, m), (FIRST, full[:, :92], c92, m92)):
            rows[view + "/" + q] = gradients(torch, pp, signal, coords, mask, fx.examples[:128])
        del full
    return rows


def negative_controls(torch, pp, fx):
    results = {}

    def rejected(tag, why, fn):
        try:
            fn()
        except ValueError as err:
            need(str(err) == why, f"unexpected error in {tag}")
            results[tag] = why
            return
        raise ValueError("negative accepted: " + tag)

    m = pp.new_probe(A)
    m.set_coord_scale(ALPHA)
    for key, val in (("warmup", False), ("absorb", False), ("zero_bias", True),
                     ("no_decay_1d", True), ("pool_factor", True)):
        before = probe_hash(m)
        rejected("bad_" + key, "not frozen S_absorb",
                 lambda: absorb_coordinate_only(pp, m, **{**FLAGS, key: val}))
        need(before == probe_hash(m), "bad flags changed state")
    for tag, v in (("nan", math.nan), ("zero", 0.), ("negative", -1.), ("infinite", math.inf)):
        m.coord_scale.fill_(v)
        before = probe_hash(m)
        rejected("scale_" + tag, "invalid coord_scale", lambda: absorb_coordinate_only(pp, m, **FLAGS))
        need(before == probe_hash(m), "bad scale changed state")
    m.set_coord_scale(ALPHA)
    bad = copy.deepcopy(m).double()
    rejected("dtype", "nonstandard probe state", lambda: absorb_coordinate_only(pp, bad, **FLAGS))
    c, vm = fx.coords[:128], fx.mask[:128]
    fake = torch.zeros(1, 1, 1).expand(128, 116, 2560)
    rejected("truncated_mask", "input must be a complete packet",
             lambda: lc.prefix_inputs(fake, c, vm[:, :92]))
    bad_c = c.clone()
    bad_c[0, 0, 16] = 1.
    rejected("nonzero_prefix_coord17", "17th prefix coordinate must be zero",
             lambda: lc.prefix_inputs(fake, bad_c, vm))
    with no_optimizer_parity(pp) as calls:
        rejected("aliased_probe", "aliased probe copies",
                 lambda: pp.check_forward_absorb(m, m, fake, c, vm))
        rejected("all_masked", "wrong admission tensor geometry",
                 lambda: pp.check_forward_absorb(m, copy.deepcopy(m), fake, c, torch.zeros_like(vm)))
        need(not calls, "negative probe reached transformation")
    return results


def execute(progress):
    need("STAGE14_PUBLIC_CACHE_DIR" not in os.environ, "synthetic path forbids cache")
    torch = load_torch()
    from research.stage14_open_signal import phase2_v2i_probe_protocol as pp
    from research.stage14_open_signal import phase2_v2i_screen_cpu_audit as sc
    resources = {}
    def mark(name):
        gc.collect()
        check_torch(torch)
        resources[name] = current_guards()
        progress(name, resources[name])

    mark("guarded_import")
    with synthetic_inputs(torch, pp, sc) as fx:
        legacy = {}
        for view, call in ((FULL, lambda: startup(sc, fx)), (FIRST, lambda: prefix(sc, pp, fx))):
            legacy[view] = denied_constructor(torch, pp, call, view)
            mark("legacy_denied_" + view)
        # Generate a SYNTHETIC repeat reference only, never load a real archived comparator.
        with no_optimizer_parity(pp) as calls:
            reference = run_guarded_call(lambda: startup(sc, fx))
            mark("synthetic_reference")
            record = run_guarded_call(lambda: lc.parity(sc, pp, fx.qr, fx.weights,
                                                       {"refs": fx.refs, "parity": reference}))
            need(canonical(record[FULL]) == canonical(reference), "synthetic repeat drift")
            need([x["length"] for x in calls] == [116, 116, 92], "missing guarded path")
            for view, call in zip((FULL, FIRST), calls[1:], strict=True):
                need(legacy[view]["already_absorbed_sha256"] == call["absorbed_sha256"],
                     "repair diverged from pre-optimizer state")
            mark("repaired_pair")
            grid = precision_grid(torch, pp, fx)
            mark("precision_grid")
        negatives = negative_controls(torch, pp, fx)
        mark("negative_controls")
        fixture = dict(input_seed=INPUT_SEED, shared_compact_sha256=record[FULL]["sha256_x"],
                       h128_sha256=record[FULL]["H128_sha256"], metadata_only_rows=4096,
                       compact_rows=128, comparator="SYNTHETIC_REPEAT_ONLY", **fx.counters)
    mark("cleanup")
    return dict(scope="SYNTHETIC_PARITY_ONLY", decision="NO_GO", historical_admission=False,
                historical_fits=0, optimizer_updates=0, completed_optimizers=0, checkpoint_reads=0,
                synthetic_steps=0, fixture=fixture, legacy=legacy, repaired=record,
                repaired_absorptions=calls, precision=grid, negatives=negatives, resources=resources)
