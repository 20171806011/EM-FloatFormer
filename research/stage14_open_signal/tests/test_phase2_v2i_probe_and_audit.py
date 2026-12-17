"""Fast, bounded contracts. No audit entry points, optimizer steps or data sweeps."""
import copy
import json
import math
import os
from types import SimpleNamespace
from unittest.mock import patch

import pytest
import torch

from research.stage14_open_signal import phase2_v2i_runtime as rt
from research.stage14_open_signal import phase2_v2i_screen_cpu_audit as screen
from research.stage14_open_signal import phase2_v2i_5seed_confirm_cpu_audit as confirm
from research.stage14_open_signal import phase2_v2i_probe_protocol as pp
from research.stage14_open_signal import phase2_v2i_verify as verify
from research.stage14_open_signal.phase2_v2i_screen_cpu_audit import (
    A, F, T, P, TRAIN, PROMO, HELD, ID, C25, S3, S4, SEEDS, ARMS, PREC,
)


@pytest.fixture(scope="module")
def batch():
    # Match all four physical source widths. Include a partially visible row,
    # a fully masked example and a page with lost relational activity.
    g = torch.Generator().manual_seed(4901)
    src = tuple(torch.randn(4, t, d, generator=g) * 0.1 for t, d in pp.au.DIMS)
    qs = [torch.randn(2560, d, generator=g) / math.sqrt(2560) for _, d in pp.au.DIMS]
    weights = (list(zip(qs[:3], (0.6, 0.8, 0.5))), {pp.au.RECON: qs[3]}, None)
    coords = torch.randn(4, 116, 17, generator=g) * 0.4
    vm = torch.rand(4, 116, generator=g) > 0.15
    vm[0] = True
    vm[1, 92] = False
    vm[2] = False
    vm[3, 92:] = True
    d = SimpleNamespace(coords=coords, mask=vm, info=dict(split=TRAIN),
                        examples=[SimpleNamespace(target_value=y) for y in (1, -1, -1, 1)])
    return d, src, weights


@pytest.mark.parametrize("ep", (A, P, F, T))
def test_uniform_stock_probe_and_absorption(ep):
    torch.manual_seed(2242900)
    m = pp.new_probe(ep)
    assert type(m) is pp.opt_a.CalibratedPhase1ShallowProbe
    assert pp.leg.count_trainable_params(m) == (232193 if ep in (A, F) else 232322)
    m.set_coord_scale(0.01772)
    init = copy.deepcopy(m.state_dict())
    opt, alpha = pp.configure_v2i_probe(m, **pp.V2I_ABSORB_CFG)
    assert alpha == float(init["coord_scale"]) and float(m.coord_scale) == 1.0
    for k, value in m.named_parameters():
        expected = init[k] * alpha if k == "coord_proj.weight" else init[k]
        assert torch.equal(value, expected)
    only, = opt.param_groups
    assert only["lr"] == 1e-3 and only["weight_decay"] == 0.01 and only["eps"] == 1e-8
    assert set(only["params"]) == set(m.parameters()) and not opt.state


def test_forensic_switches_are_not_the_fit_policy():
    assert pp.V2I_ABSORB_CFG == verify.CFG
    m = pp.new_probe(A)
    m.set_coord_scale(0.25)
    before = m.pool_queries.detach().clone()
    opt, _ = pp.configure_v2i_probe(m, absorb=False, zero_bias=True, no_decay_1d=True, pool_factor=2.0)
    decay, keep = opt.param_groups
    assert decay["weight_decay"] == 0.01 and keep["weight_decay"] == 0
    assert set(keep["params"]) == {p for p in m.parameters() if p.ndim == 1}
    assert set(decay["params"]) == {p for p in m.parameters() if p.ndim > 1}
    assert not m.tok_proj.bias.any() and float(m.coord_scale) == 0.25
    assert torch.equal(before * 2, m.pool_queries)
    with pytest.raises(ValueError):
        pp.configure_v2i_probe(m, pool_factor=math.nan)
    with pytest.raises(ValueError):
        pp.configure_v2i_probe(m, warmup=64)


def test_owned_compact_sources_and_activity(batch):
    d, src, _ = batch
    raw = [v.clone() for v in src]
    owned = pp.clone_sources(raw[:3], raw[3], d.mask)
    assert pp.COMPACT_BYTES == 508166144
    for a, b in zip(raw, owned, strict=True):
        assert a.data_ptr() != b.data_ptr()
        a.zero_()
    assert all(torch.equal(x, y) for x, y in zip(src[:3], owned[:3], strict=True))
    assert torch.equal(owned[3], torch.where(d.mask[:, 92, None, None], src[3], 0.0))
    assert not owned[3][1:3].any()


@pytest.mark.parametrize("ep", (A, P, T, F))
def test_real_shape_associative_parity(batch, ep):
    d, src, weights = batch
    y = {A: [1, -1, -1, 1], P: [0.4, 1.1, -0.4, -1.1],
         T: [(200, 800), (250, 950), (1400, 2000), (1450, 2150)], F: [0.1, -0.3, -0.1, 0.3]}[ep]
    view = copy.copy(d)
    view.examples = [SimpleNamespace(target_value=t) for t in y]
    r = pp.verify_factored_parity(ep, src, pp.factored_bases(weights), weights, view, batch_size=4)
    assert r["passed"] and r["materialized_shape"] == [4, 116, 2560]
    assert r["S_t_rel_diff"] < 1e-5 and r["alpha_rel_diff"] < 1e-5
    assert r["forward_max_abs"] < 1e-5 and r["grad_rel_l2"] < 1e-4 and r["tok_grad_rel_l2"] < 1e-4
    assert r["absorb_coord_max_abs"] < 1e-5 and r["absorb_logits_max_abs"] < 1e-5


def test_materialized_after_absorb_and_all_masked_fallback(batch):
    d, src, weights = batch
    bases = pp.factored_bases(weights)
    buf = pp.au.legacy.synthesize(pp.au.PACKET, src, weights, d.mask[:, 92])
    active = pp.clone_sources(src[:3], src[3], d.mask)
    ref = pp.new_probe(P)
    cal = pp.compute_train_only_coord_scale_factored(ref, active, bases, d.coords, d.mask, batch_size=2)
    ref.set_coord_scale(cal["alpha"])
    m = copy.deepcopy(ref)
    pp.check_forward_absorb(ref, m, buf, d.coords, d.mask)
    assert float(m.coord_scale) == 1.0
    with torch.no_grad():
        y = m(buf, d.coords, d.mask)
        fact = pp.factored_forward(m, active, bases, d.coords, d.mask)
        assert y.isfinite().all() and (fact - y).abs().max() < 1e-5
        # Every token inactive: a single sentinel key prevents attention NaNs.
        assert not d.mask[2].any() and fact[2].isfinite().all()
    with pytest.raises(ValueError):
        pp.check_forward_absorb(ref, ref, buf, d.coords, d.mask)


def test_train_only_no_bias_calibration(batch):
    d, src, weights = batch
    cal = pp.compute_train_only_coord_scale_factored
    model = pp.new_probe(A)
    bases = pp.factored_bases(weights)
    a = cal(model, src, bases, d.coords, d.mask)
    with torch.no_grad():
        model.tok_proj.bias.fill_(100)
    assert cal(model, src, bases, d.coords, d.mask) == a
    assert a["valid_token_count"] == int(d.mask.sum())
    r = cal(model, tuple(torch.zeros_like(x) for x in src), bases, d.coords, d.mask)
    assert r["st_zero_fallback"] and r["alpha"] == 1.0
    with pytest.raises(ValueError):
        cal(model, src, bases, d.coords, d.mask, calib_split_id=PROMO)
    with pytest.raises(ValueError):
        cal(model, src, bases, d.coords, torch.zeros_like(d.mask))
    with pytest.raises(ValueError):
        cal(model, src, bases, d.coords * math.nan, d.mask)


def test_frequency_scalar_contract_without_a_new_head():
    examples = [SimpleNamespace(target_value=y) for y in (-0.125, 0.375)]
    values = pp._targets(F, examples, 1)
    assert values.shape == (2, 1)
    assert pp.leg._decode_probe_predictions(F, values) == [-0.125, 0.375]
    assert screen.SPLITS[F] == (PROMO, ID)


def test_directional_statistics_not_projected_predictions():
    r = dict(fwd=dict(outputs=[[3.0], [2.0]]), rev=dict(outputs=[[1.0], [4.0]]))
    old = copy.deepcopy(r)
    diag = screen.odd_bias(A, r, [1, -1], 0.4)
    assert r == old and diag["min_yd"] == 1 and diag["median_abs_a"] == 2.5
    assert diag["count_abs_a_ge_yd"] == 2 and not any("correct" in k for k in diag)
    # A lost parent is counted once, even if lost in more than one seed.
    rows = [{"fp32": {"worst_orientation_bits": x}, "bf16": {"worst_orientation_bits": y}}
            for x, y in [([1, 0, 1, 1], [1, 1, 0, 0]), ([1, 1, 1, 1], [1, 0, 1, 0])]]
    pair = screen.paired_bits(rows, "worst")
    assert pair["B"] == 1 and pair["L"] == 3 and pair["seed_table"] == [1, 1, 1, 1]
    assert pair["one_way_loss_bits"] == [0, 1, 1, 1]
    assert screen.paired_bits(rows + rows + rows[:1], "worst")["L"] == 3


def test_fixed_plan_and_cross_seed_merge():
    a = screen.plan("screen")
    b = screen.plan("confirm5", S3)
    assert sum(len(z) for by_arm in a.values() for z in by_arm.values()) == 12
    assert sum(len(z) for by_arm in b.values() for z in by_arm.values()) == 16
    assert set(b) == {A, P}
    for ep in b:
        assert a[ep][S3] + b[ep][S3] == b[ep][C25] == SEEDS
    with pytest.raises(ValueError):
        screen.plan("confirm5", C25)
    assert confirm._sign_p({"won": 8, "lost": 0}) == 1/256
    assert confirm._sign_p({"won": 0, "lost": 0}) == 1.0
    assert confirm._comparison([0, 1, 1], [1, 0, 1]) == dict(n=3, candidate=2, reference=2, won=1, lost=1, delta=0)


def test_receipts_policy_and_thread_guard(monkeypatch):
    rt.guarded_worker()
    assert torch.get_num_threads() == 4 and torch.version.cuda is None
    assert rt.LIMIT == 2_999_984_128 and os.environ[rt.V2I_JOB]
    assert all(os.environ[k] == v for k, v in rt.ENV.items())
    for field in rt.ENV:
        with monkeypatch.context() as m:
            m.setenv(field, "0")
            with pytest.raises(RuntimeError):
                rt.guarded_worker()
    monkeypatch.delenv(rt.V2I_JOB)
    with pytest.raises(RuntimeError):
        rt.guarded_worker()
    rt.policy_guard(rt.POLICY)
    for k, v in dict(selected_arm=S3, phase3a_admitted=0, gpu_spend_usd=1.0, classification="other").items():
        with pytest.raises(ValueError):
            rt.policy_guard({**rt.POLICY, k: v})
    for blob in ('{"x":1,"x":1}', '[NaN]', '[1e999]'):
        with pytest.raises(ValueError):
            rt.decode(blob)


def _role_record(index):
    def scores():
        bits = [int(i != index) for i in range(512)]
        raw = dict(fwd_both_correct=511, rev_both_correct=511, worst_orientation_both_correct=511,
                   fwd=dict(pair_pass=bits), rev=dict(pair_pass=bits), worst_orientation_bits=bits,
                   antisymmetry_err=0.0, odd_bias={})
        null = dict(fwd_both_correct=0, rev_both_correct=0, worst_orientation_both_correct=0)
        return dict(**raw, query_only_baseline=null, chronological_baseline=null)
    return dict(scores={split: {q: scores() for q in PREC} for split in (PROMO, HELD)})


def test_strict_same_parent_summary_and_reuse():
    rows = {screen.name(k, seed): _role_record(i) for k in (S3, C25) for i, seed in enumerate(SEEDS)}
    reused = {screen.name(S3, seed): rows.pop(screen.name(S3, seed)) for seed in SEEDS[:2]}
    current = dict(slices={TRAIN: dict(sha256_x="x")}, full116=rows)
    original = dict(slices={TRAIN: dict(sha256_x="y")}, full116=reused)
    with pytest.raises(AssertionError):
        confirm.merge_screen(current, original, S3)
    original["slices"][TRAIN]["sha256_x"] = "x"
    confirm.merge_screen(current, original, S3)
    assert len(rows) == 10 and set(current["reused_screen"]) == set(reused)
    for arm in (S3, C25):
        for split in (PROMO, HELD):
            summary = current["five_seed"][arm][split]
            assert summary["worst_seed_W"]["bf16"] == 511 and summary["B_5seed"] == 507
            assert summary["L_5seed"] == 0
            verify._paired([rows[screen.name(arm, s)]["scores"][split] for s in SEEDS], summary)


def test_default_s3_strict_timing_gain_and_vetoes():
    endpoints = {}
    for ep in (T, F):
        def reader():
            return dict(scores={s: {q: dict(both_correct_count=200) for q in PREC} for s in screen.SPLITS[ep]})
        endpoints[ep] = dict(full116={screen.name(k, SEEDS[0]): reader() for k in ARMS},
                             direct={k: reader() for k in ARMS})
    for ep in (A, P):
        rows = {screen.name(k, s): _role_record(i) for k in ARMS for i, s in enumerate(SEEDS[:2])}
        endpoints[ep] = dict(two_seed={k: screen.summarize_seeds(rows, k, SEEDS[:2]) for k in ARMS})
    rf = dict(kind="edge", db=20, arms={k: {q: dict(metrics=dict(band=91, smooth=51)) for q in "QUR"}
                                       for k in ARMS})
    data = dict(endpoints=endpoints, mixed_rf=[rf])
    assert screen.screen_decision(data)["winner"] == S3
    scores = endpoints[T]["full116"][screen.name(S4, SEEDS[0])]["scores"]
    for key in (PROMO, HELD):
        for q in PREC:
            scores[key][q]["both_correct_count"] += 1
    assert screen.screen_decision(data)["winner"] == S4
    dual = dict(kind="dual", db=10, arms={k: {q: dict(metrics=dict(two=110, two_5pct=95, maxerr=0.02))
                                             for q in "QUR"} for k in ARMS})
    data["mixed_rf"].append(dual)
    dual["arms"][S4]["R"]["metrics"]["maxerr"] = 0.03
    assert screen.screen_decision(data)["winner"] == S3
    dual["arms"][S4]["R"]["metrics"]["maxerr"] = 0.02
    assert screen.screen_decision(data)["winner"] == S4
    rf["arms"][S4]["R"]["metrics"]["band"] -= 1
    assert screen.screen_decision(data)["winner"] == S3
    rf["arms"][S4]["R"]["metrics"]["band"] += 1
    endpoints[P]["two_seed"][S4][HELD]["paired"]["worst"]["L"] += 1
    assert screen.screen_decision(data)["winner"] == S3


def test_single_forward_and_zero_call_controls(batch):
    d, src, weights = batch
    buf = pp.au.legacy.synthesize(pp.au.PACKET, src, weights, d.mask[:, 92])
    m = pp.new_probe(F).eval().requires_grad_(False)
    view = copy.copy(d)
    view.targets = [0.11, 0.25, -0.11, -0.25]
    view.coords = d.coords.clone()
    view.coords[..., 10:14] = 0.0
    with patch.object(m, "forward", wraps=m.forward) as f, patch.object(
        pp, "factored_forward", side_effect=AssertionError
    ) as fact:
        scores = pp.au.evaluate(F, m, buf, view)
        assert f.call_count == 2 and fact.call_count == 0
        assert [call.args[0].dtype for call in f.call_args_list] == [torch.float32, torch.bfloat16]
    verify._scores(F, {"slices": {k: dict(targets=view.targets) for k in screen.SPLITS[F]}},
                   {"scores": {k: scores for k in screen.SPLITS[F]}}, verify.Counter())
    # Independent front-end dispatch, including export and forward guards.
    from research.stage14_open_signal.phase2_v2i_encoder import V2I116Frontend
    source, _, _ = pp.au.legacy.load_source(pp.au.RECON)
    for k in ARMS:
        for mode in ("power_only", "metadata_only"):
            cut = V2I116Frontend(source, mode=mode, encoder_variant=k)
            with patch.object(cut.encoder, "forward", side_effect=AssertionError) as spy, \
                    patch.object(cut.encoder, "export_h", side_effect=AssertionError) as exp:
                x = torch.ones(1, 8192, dtype=torch.cfloat)
                value = cut(x)
                pp.au.bit_equal(value, cut(x.clone()))
                assert spy.call_count == exp.call_count == 0 and not value[:, 92:].any()


def test_static_files_and_pinned_schema():
    verify.source_checks()
    assert verify.scan(rt.FILES) == (0, 0)
    assert rt.sources("screen") == rt.sources("confirm5")
    with pytest.raises(ValueError):
        rt._tests(["."])
    prior, hashes = rt.archives()
    assert set(hashes) == {name for name, _ in rt.ARCHIVES.values()}
    assert verify._cpu_build() == prior["H"]["torch_version"]
    for ep, view in ((T, "direct"), (T, "full116"), (F, "full116")):
        assert len(confirm.historical_readers(prior, ep, view)) == 4
    for ep in screen.ROLE:
        assert "full116_qr_plus_v2e_A" in prior["F"]["endpoints"][ep]["part_b"]
    assert json.loads(json.dumps(rt.POLICY)) == rt.POLICY
