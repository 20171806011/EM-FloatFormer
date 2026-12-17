"""No CLI, external meter, GPU or confirmatory generator. Simulate launch races."""
import copy
from fractions import Fraction
import json
from types import SimpleNamespace
from unittest.mock import Mock

import pytest
import torch

from research.stage14_open_signal import phase2_v2h_prereg_manifest as m
from research.stage14_open_signal import launch_colab_phase2_v2h_stage_a as a
from research.stage14_open_signal.phase2_v2h_runtime import guarded_worker


BOUNDS = dict(settled=0, pending_upper=0, max_rate=5, unit_s=2100, stop_s=300, telemetry_s=60, rounding_s=60)
AUTH = dict(balance=100, meter=True, enforced_stop=True, bounds=BOUNDS)
ZERO = "Active assignments: 0\nUsage rate: 0.00/hr\n"


def test_job_and_design(monkeypatch, tmp_path):
    guarded_worker()
    monkeypatch.chdir(tmp_path)
    result = m.seal()
    assert result["unique_counts"] == [23, 23, 21, 92, 92]
    assert len(result["registry_names"]) == 21 and result["design_seal"] == m.DESIGN_SEAL
    assert result["registry_sha"] == m.REGISTRY_SHA256 and not result["fresh_generators_opened"]
    states = [tuple(m.derive_parent_seed_sequence(k, i).entropy) for k in m.FRESH_NAMESPACES for i in range(445)]
    assert len(set(states)) == 890 and all(len(s) == 8 for s in states)
    assert m.seed_events([True, False], [False, True]) == (False, True)
    assert m.seed_events([False, False], [True, True]) == (True, False)


@pytest.mark.parametrize("field,value", [
    ("seed_base", 3141000), ("pg_prefix", "syn_m3b_train"), ("pid_prefix", "v2h_fresh1_pair"),
    ("fc_pool", (1, 2, 3, 2401300000)), ("fs_pool", (72000, 1, 2, 3)), ("fs_pool", (1, 2, 3, 4)),
])
def test_static_tamper(field, value):
    fresh = copy.deepcopy(m.FRESH_NAMESPACES)
    fresh["phase2_fresh2"][field] = value
    with pytest.raises(ValueError):
        m.seal(fresh)


def test_exact_and_mc():
    p = m.power_table()
    assert [r["success"] for r in p["rows"]] == [3960,3946,3980,3976,3974,3984,3970,3982,3972,3947]
    assert [r["G95"] for r in p["rows"]] == [445,247,469,261,502,279,606,337,259,142]
    assert p["rows"][0]["cp95_lower"] == 0.958901
    assert p["catastrophe_joint_power"]["445"] < 0.003


def test_budget_fail_closed():
    f = m.StageBudgetFSM()
    assert f.reservation(**BOUNDS) == Fraction(7, 2)
    for stage in ("B", "C", "reserve"):
        with pytest.raises(PermissionError):
            f.authorize(stage, f.caps[stage], **AUTH)
    f.authorize("A", 15, **AUTH)
    with pytest.raises(PermissionError):
        f.authorize("A", 15, **AUTH)
    f.finish(zero=True, billed=4, passed=True)
    with pytest.raises(PermissionError):
        f.authorize("B", 45, **AUTH)
    f.authorize("B", 45, execution_sealed=True, **AUTH)
    f.finish(zero=True, billed=10, passed=True)
    with pytest.raises(PermissionError):
        f.authorize("C", 40, execution_sealed=True, **AUTH)
    f.authorize("C", 40, execution_sealed=True, synthetic_pass=True, **AUTH)
    with pytest.raises(ValueError):
        f.finish(zero=False, billed=None, passed=True)
    assert f.status == "STOP_PENDING_ZERO"
    for kw in (dict(balance=3), dict(meter=None), dict(enforced_stop=False), dict(bounds={**BOUNDS, "pending_upper":12})):
        f = m.StageBudgetFSM()
        with pytest.raises(ValueError):
            f.authorize("A", 15, **{**AUTH, **kw})
        assert f.status == f.unknown_billing


def test_offline(monkeypatch, capsys):
    fail = Mock(side_effect=AssertionError("offline"))
    for key in ("run_cmd", "resolve_colab_exe", "_meter", "ColabBF16Session"):
        monkeypatch.setattr(a, key, fail)
    a.main([])
    plan = json.loads(capsys.readouterr().out)
    assert plan["dry_run"] and plan["ledger"]["status"] == "NO_SPEND_AUTHORIZED"
    assert plan["sm"] == 89 and all(x["compiled"] for x in plan["payloads"].values())
    for cap, reuse in ((None, ""), (16, ""), (15, "old")):
        with pytest.raises(PermissionError):
            a.run_live(cap, ledger=m.StageBudgetFSM(), reuse_session=reuse)
    with pytest.raises(RuntimeError):
        a._zero(ZERO.replace("0.00", "10.00"))
    fail.assert_not_called()


@pytest.mark.parametrize("failure", ["enter", "remote", "stop", "usage", "settle", None])
def test_mocked_outer_cleanup(monkeypatch, failure):
    f = m.StageBudgetFSM()
    lease = dict(**AUTH, pins={k:"a"*64 for k in a.PINS}, rate=4)
    meter = Mock(side_effect=[lease, dict(zero=True, final=True, billed=None if failure == "settle" else 1)])
    monkeypatch.setattr(a, "_meter", meter)
    monkeypatch.setattr(a, "dry_run", lambda: {"bundle_sha256":{}})
    monkeypatch.setattr(a, "bundle", lambda: [])
    monkeypatch.setattr(a, "resolve_colab_exe", lambda: "mock")
    monkeypatch.setattr(a, "assert_zero_active_before_start", lambda _: ZERO)
    active = "Active assignments: 1\nUsage rate: 4.00/hr\n"
    usage = Mock(side_effect=[ZERO] + ([] if failure == "enter" else [active]) + [active if failure == "usage" else ZERO])
    monkeypatch.setattr(a, "_usage", usage)
    monkeypatch.setattr(a, "_execute", Mock(side_effect=RuntimeError if failure == "remote" else None, return_value={}))
    stop = Mock(side_effect=RuntimeError if failure == "stop" else None)
    monkeypatch.setattr(a, "ensure_zero_active_after_stop", stop)

    class Session:
        def __init__(self, cli, session, *, reuse_session, pools, max_rounds):
            assert not reuse_session and max_rounds == 1 and pools == a.L4_ONLY_POOLS
            self.session, self.reuse_session, self.max_rounds = session, reuse_session, max_rounds
            self.gpu_tier, self.probe_log = "L4", [{"status":"PROVISIONED"}]

        def __enter__(self):
            if failure == "enter":
                raise RuntimeError("unknown assignment")
            return self

        def __exit__(self, *exc):
            return False

    monkeypatch.setattr(a, "ColabBF16Session", Session)
    if failure:
        with pytest.raises((RuntimeError, ValueError)):
            a.run_live(15, ledger=f)
        assert f.status == "STOP_PENDING_ZERO"
    else:
        a.run_live(15, ledger=f)
        assert f.status == "A_COMPLETE"
    stop.assert_called_once_with("mock", meter.call_args_list[0].args[1])
    assert usage.call_count == (2 if failure == "enter" else 3)


def test_hybrid_cache_copy_and_storage_dedup():
    layers = []
    for i in range(32):
        t = torch.ones(1, 1, 2, 4)
        if i % 4 == 3:
            layers.append(SimpleNamespace(keys=t, values=t.view_as(t)))
        else:
            layers.append(SimpleNamespace(conv_states={0:t}, recurrent_states=[t]))
    cache = SimpleNamespace(layers=layers, get_seq_length=lambda:2)
    meta, frozen = a.smoke.cache_snapshot(cache, device="cpu")
    assert len(frozen) == 64 and meta["deduped_storage_bytes"] == 32 * 32
    cache.layers[0].conv_states[0].zero_()
    assert frozen["layer_0.conv_states.0"].any()
    cache.layers[2].conv_states.clear()
    with pytest.raises(RuntimeError):
        a.smoke.cache_snapshot(cache, device="cpu")
