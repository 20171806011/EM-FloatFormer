"""Numerical islands, verified host binding and independent group contracts."""

from fractions import Fraction as F
import copy
import math
from types import SimpleNamespace

import pytest
import torch
from torch import nn

from research.stage14_open_signal import phase2_v2g_prereg as g
from research.stage14_open_signal.phase2_v2g_host_amp32 import amp32_step
from research.stage14_open_signal.phase2_v2f_mixed_rf_audit import host_smoke, _same_state
from research.stage14_open_signal.phase1_legibility_probe import _build_targets_tensor
from research.stage14_open_signal.phase2_v2e_116tok_cpu_audit import bit_equal
from research.stage14_open_signal.phase2_v2f_4ep_role_audit import PHASE, AMP


def test_host_interface():
    r = host_smoke()
    assert r["orth"] < 1e-4 and r["params"] == 43520 and r["W_grad_norm"] > 0 and not r["host_grads"]
    assert r["identity"] and r["zero116_differs"] and r["plain_next"]["cursor"] == 5
    assert r["active_incremental_matches_full"]["cursor"] == 121
    for mode in ("power_only", "metadata_only"):
        assert r["cuts"][mode]["pairs"] == 16 and not r["cuts"][mode]["encoder_calls"]


def test_amp_islands_and_guard():
    torch.manual_seed(10)
    x = torch.randn(2, 64, 2)
    a = torch.ones(2, 64, dtype=torch.bool)
    t = ~a
    t[:, 3:10] = True
    x[t] = torch.tensor([math.nan, math.inf])

    def base(x, m):
        assert x.isfinite().all() and not torch.is_autocast_enabled("cpu")
        return x.masked_fill(~m[..., None], -0.0)

    net = nn.ModuleList([nn.Linear(2, 16), nn.Linear(16, 2)])
    ref = copy.deepcopy(net).requires_grad_(False)
    seen = []
    for layer in (*net, *ref):
        layer.register_forward_hook(lambda m, i, o: seen.append(o.dtype))
    opt = torch.optim.AdamW(net.parameters(), lr=0.0003)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, 10)

    def step(fn):
        return amp32_step(x, a, t, base, net, ref, fn, opt, sched)

    with torch.autocast("cpu", dtype=torch.bfloat16):
        h, loss, norm = step(lambda h: h.square().mean())
    bit_equal(h, base(torch.where(t[..., None], 0.0, x), ~t))
    assert norm > 0 and loss.dtype == torch.float32 and seen == [torch.bfloat16, torch.float32] * 2

    def snapshot():
        return copy.deepcopy([net.state_dict(), opt.state_dict(), sched.state_dict()])

    before = snapshot()
    with pytest.raises(FloatingPointError):
        step(lambda h: h.mean() * math.nan)
    with pytest.raises(RuntimeError, match="gradient"):
        step(lambda h: (h - h.detach()).abs().sum().sqrt())
    _same_state(before, snapshot())
    opt.state[net[0].bias]["exp_avg"] = opt.state[net[0].bias]["exp_avg"].bfloat16()
    with pytest.raises(TypeError):
        step(lambda h: h.mean())


@pytest.mark.parametrize("ep,values", [(AMP, [1, -1]), (PHASE, [0.51, -1.72])])
def test_involution(ep, values):
    coords = torch.randn(2, 116, 17)
    coords[:, 0, 0] = 1
    coords[:, 0, 7] = 0
    y = _build_targets_tensor(ep, [SimpleNamespace(target_value=v) for v in values])
    swap = torch.tensor([True, False])
    c, t = g.apply_role_permutation(coords, y, swap, ep)
    bit_equal(coords[:, 0], c[:, 0])
    bit_equal(coords[..., 14:], c[..., 14:])
    bit_equal(coords[1], c[1])
    bit_equal(c[0, 1:, 10:12], coords[0, 1:, 12:14])
    bit_equal(c[0, 1:, 12:14], coords[0, 1:, 10:12])
    if ep == AMP:
        bit_equal(t[0], 1 - y[0])
    else:
        bit_equal(t[0], y[0] * torch.tensor([1.0, -1.0]))
    a, b = g.apply_role_permutation(c, t, swap, ep)
    bit_equal(a, coords)
    bit_equal(b, y)


def test_balance_and_independence():
    pairs = [(str(i), i // 8, "train") for i in range(24)]
    a, b = [g.role_schedule(pairs, 17, i) for i in [2, 3]]
    assert all(a[k] != b[k] for k in a)
    for i in range(3):
        assert sum(a[k] for k, j, _ in pairs if j == i) == 4
    assert a == g.role_schedule(pairs[::-1], 17, 2)
    for bad in (pairs[:-1], pairs + pairs, pairs + [("z", 3, "confirm")]):
        with pytest.raises(ValueError):
            g.role_schedule(bad, 17)
    with pytest.raises(ValueError):
        g.check_group_manifest(
            [dict(unit=i, root="same", split="confirm", truth=True) for i in ["a", "b"]]
        )


def test_statistics():
    assert [g.first_n(1 - d, m) for m in (84, 1) for d in g.DELTA] == [368, 244, 149, 99]
    d = g.DELTA[0]
    assert g.paired_gate([(1, 0, 0, 0)] * 368, d)["gate"] == (1 - d) ** 368
    assert g.exact_cdf(6, 1, F(1, 2)) == F(7, 64)
    assert g.family_decisions([[(1, 0, 0, 0)] * 149] * 84, d, scope="bundle")
    assert not any(g.family_decisions([[(1, 0, 0, 0)] * 149] * 84, d))
    for n, m, delta in [(608, 84, d), (336, 84, g.DELTA[1]), (260, 1, d), (149, 1, g.DELTA[1])]:
        k = g.kcut(n, delta, g.LEVELS["regular"][1], F(1), F(1), m)
        assert 1 - 84 * (1 - g.exact_cdf(n, k, g.Q)) > F(4, 5)


def test_seal_and_real_registry():
    hard = {k: True if k in g.P0 else 0 for k in g.HARD_KEYS}

    def manifest(scope):
        return dict(
            reserve="30",
            alternatives_frozen=True,
            n_mc=4096,
            joint_power_lower=".81",
            design_id=scope,
            support_certificate="",
            groups=[],
            confirmatory_pass=False,
        )

    syn, real = manifest("synthetic"), manifest("real")
    gates = [str(i) for i in range(84)]
    seal = g.design_seal(gates, ".02", syn, real)

    def audit():
        return g.evaluate_prereg_plan(
            gates=gates,
            delta=".02",
            synthetic=syn,
            real=real,
            hard=hard,
            manifest_digest=seal,
            prior_budget_cu="0",
        )

    assert audit() == ("STOP_SYNTHETIC_UNDERPOWERED", 368)
    syn["n_mc"] = 4100
    assert audit()[0] == "STOP_SEAL_MISMATCH"
    hard["c5_encoder_calls"] = 1
    assert not g.gate0(hard) and audit()[0] == "STOP_PROTOCOL"
    r = g.audit_real_rf_corpus_readiness()
    c = r["track2"]["camras"]
    assert c["confirmatory_test_utc_clusters_count"] == 29 and c["confirmatory_test_obs_ids_count"] == 30
    assert r["track2"]["status"] == "REAL_NOT_ADMITTED" and r["track2"]["loradar"]["archive_parts"] == 18
    assert (
        r["ssl"]["camras_train_count"] == 133
        and r["ssl"]["cttc_train_count"] > 0
        and not r["ssl"]["intersect_blocked_utc"]
    )


@pytest.mark.parametrize("ep", [AMP, PHASE])
def test_training_schedule_and_reader_accounting(ep):
    from research.stage14_open_signal import phase2_v2f_4ep_role_audit as audit
    from research.stage14_open_signal.phase1_legibility_probe import count_trainable_params

    ex = [
        SimpleNamespace(
            stratum_id=f"{audit.TRAIN}_{i//256}",
            parent_group_id=f"p{i}",
            query_intervals=((10, 40), (65, 99)),
            target_value=1,
        )
        for i in range(2048)
    ] * 2
    flags = audit.schedule(ex)
    assert flags.shape == (40, 2048) and flags.sum(1).eq(1024).all()
    reader = audit.p.CalibratedPhase1ShallowProbe(2560, audit.leg._endpoint_out_dim(ep), coord_dim=17)
    assert count_trainable_params(reader) == (232193 if ep == AMP else 232322)
    assert count_trainable_params(reader.requires_grad_(False)) == 0
