"""Five initialization/shuffle seeds on historical data; not five independent datasets.

Reuse the two sealed screen records exactly. Fit the other three for the
screen winner and all five for C25. No decision here authorizes deployment.
"""
from __future__ import annotations

import gc
import hashlib
import math
import time

from . import phase2_v2i_runtime as rt
from . import phase2_v2i_screen_cpu_audit as sc
from .phase2_v2i_screen_cpu_audit import (
    C25, S1, S2, SEEDS, ROLE, PREC, T, F, PROMO, HELD, SPLITS, name, frw,
)

MODE = "confirm5"
E = "v2e_unified"


def read_screen():
    path = rt.OUTPUTS["screen"]
    if path.with_suffix(".partial.json").exists():
        raise RuntimeError("unfinished screen")
    blob = path.read_bytes()
    data = rt.decode(blob)
    rt.validate_receipt("screen", data)
    assert data["screen_winner"] in sc.ARMS and data["factored_parity"]["passed"] is True
    for ep in ROLE:
        r = data["endpoints"][ep]
        for k in sc.ARMS:
            assert sc.summarize_seeds(r["full116"], k, SEEDS[:2]) == r["two_seed"][k]
    assert sc.screen_decision(data) == data["screen_decision"]
    assert data["screen_winner"] == data["screen_decision"]["winner"]
    return data, hashlib.sha256(blob).hexdigest()


def _comparison(candidate, reference):
    """Paired wins/losses, not a difference between independent proportions."""
    assert len(candidate) == len(reference) and set(candidate) | set(reference) <= {0, 1}
    won = sum(a > b for a, b in zip(candidate, reference, strict=True))
    lost = sum(a < b for a, b in zip(candidate, reference, strict=True))
    return dict(n=len(candidate), candidate=sum(candidate), reference=sum(reference),
                won=won, lost=lost, delta=won - lost)


def _sign_p(row):
    n = row["won"] + row["lost"]
    return sum(math.comb(n, i) for i in range(row["won"], n + 1)) / 2**n


def historical_readers(prior, ep, view):
    """Retrieve matched cells. V2-E full116 comes from its own packet audit."""
    h, f, e = (prior[key]["endpoints"][ep] for key in ("H", "F", "E"))
    for split in SPLITS[ep]:
        if ep == F and split != PROMO:
            continue  # no historical ID capture for frequency
        for key in ("sha256_x", "coord_sha256", "targets"):
            assert h["slices"][split][key] == f["slices"][split][key] == e["slices"][split][key]
    if view == "direct":
        return {S1: h[view][S1], S2: h[view][S2], C25: f["part_a"][C25], E: f["part_a"][E]}
    return {S1: h[view][name(S1, SEEDS[0])], S2: h[view][name(S2, SEEDS[0])],
            C25: f["part_b"]["full116_qr_plus_" + C25 + "_B"], E: e["arms"]["full116_qr_plus_v2e"]}


def _timing_frequency(screen, prior, winner):
    table = {}
    for ep, view in ((T, "direct"), (T, "full116"), (F, "full116")):
        old = historical_readers(prior, ep, view)
        tag = winner if view == "direct" else name(winner, SEEDS[0])
        candidate = screen["endpoints"][ep][view][tag]
        for split in SPLITS[ep]:
            if ep == F and split != PROMO:
                continue
            for q in PREC:
                y = candidate["scores"][split][q]["pair_pass"]
                comp = {k: _comparison(y, v["scores"][split][q]["pair_pass"]) for k, v in old.items()}
                top = sorted(comp, key=lambda k: (-comp[k]["reference"], k))[:2]
                # Integer comparison against -0.02, with zero margin for frequency.
                ok = all(100 * comp[k]["delta"] >= (-2 if ep == T else 0) * len(y) for k in top)
                table[f"{ep}/{view}/{split}/{q}"] = dict(comparisons=comp, strongest_two=top, passed=ok)
    return table


def _mixed(screen, winner):
    table = {}
    for row in screen["mixed_rf"]:
        for metric in sc.RF_METRICS.get(row["kind"], ()):
            for q in "QUR":
                def bits(k):
                    return row["arms"][k][q]["bits"][metric]
                comp = {k: _comparison(bits(winner), bits(k)) for k in (C25, S1, S2)}
                # Strong perturbation R: per-noise-cell tests, no pooling.
                gate = q == "R"
                p = _sign_p(comp[S1]) if gate and metric == "band" else None
                ok = not gate or (comp[C25]["delta"] >= 0 and (p is None or p <= 0.05 / 3))
                table[f"{row['kind']}/{row['db']}/{metric}/{q}"] = dict(
                    comparisons=comp, strong=gate, s1_one_sided_p=p, passed=ok)
    return table


def _role_history(ep, split, full, winner, prior):
    h = prior["H"]["endpoints"][ep]
    f = prior["F"]["endpoints"][ep]
    for key in ("sha256_x", "coord_sha256", "targets", "earlier_first"):
        assert f["slices"][split][key] == h["slices"][split][key]
    table = {}
    # Do not extrapolate missing seeds or label older optimization as S_absorb.
    for k, count in ((C25, 5), (S1, 2), (S2, 2), (E, 1)):
        candidate, baseline = [], []
        for seed in SEEDS[:count]:
            candidate.append(full[name(winner, seed)]["scores"][split])
            old = (full[name(C25, seed)] if k == C25 else f["part_b"]["full116_qr_plus_v2e_A"]
                   if k == E else h["full116"][name(k, seed)])
            baseline.append(old["scores"][split])
        c, b = (sc.paired_bits(rows, "worst") for rows in (candidate, baseline))
        w = {q: [min(frw(r[q])[2] for r in rows) for rows in (candidate, baseline)] for q in PREC}
        table[k] = dict(matched_seeds=list(SEEDS[:count]), protocol="S_absorb" if k == C25 else "historical",
                        worst_W_candidate_reference=w, B=_comparison(c["intersection_bits"], b["intersection_bits"]),
                        L=_comparison(c["one_way_loss_bits"], b["one_way_loss_bits"]),
                        passed=all(x >= y for x, y in w.values()) and c["B"] >= b["B"] and c["L"] <= b["L"])
    return table


def v2i_go_nogo_summary(screen, data, prior):
    """Conservative, fixed descriptive gates; no independent-parent inference."""
    winner = screen["screen_winner"]
    assert data["W_ARM"] == winner
    reading = _timing_frequency(screen, prior, winner)
    mixed = _mixed(screen, winner)
    roles = {}
    for ep in ROLE:
        row = data["endpoints"][ep]
        for split in (PROMO, HELD):
            stats = row["five_seed"][winner][split]
            comp = _role_history(ep, split, row["full116"], winner, prior)
            worst = min(stats["worst_seed_W"].values())
            bound = min(worst, stats["B_5seed"]) * 10 >= 9 * 512
            roles[f"{ep}/{split}"] = dict(worst_W=worst, B_5seed=stats["B_5seed"], L_5seed=stats["L_5seed"],
                                        comparisons=comp, absolute_floor=bound,
                                        passed=bound and all(v["passed"] for v in comp.values()))
    panels = dict(role=roles, timing_frequency=reading, mixed_rf=mixed)
    failures = [f"{p}/{k}" for p, rows in panels.items() for k, v in rows.items() if not v["passed"]]
    return dict(candidate=winner, **panels, failed_cells=failures, diagnostic_gates_passed=not failures,
                diagnostic_decision="NO_GO" if failures else "PASS_DIAGNOSTIC_ONLY",
                rules=dict(worst_W_and_B_min=0.90, timing_delta_min=-0.02, frequency_delta_min=0.0,
                           role="matched worst W and B nondecreasing; L nonincreasing",
                           strong_R="no drop vs C25; edge.band vs S1 one-sided paired sign p <= .05/3"),
                frequency_scope="P only vs historical scalar readers; no historical ID comparator",
                independent_parent_confirmation=False, decision="NO_GO",
                reason="historical diagnostic only; no independent confirmation or authorization")


def merge_screen(row, original, winner):
    """Only import records with identical parents, coordinates, roles and packet hashes."""
    for split, info in row["slices"].items():
        old = original["slices"][split]
        for key, value in info.items():
            if key in ("H_sha256", "bf16_Ut_inverse"):
                assert value[winner] == old[key][winner]
                if key == "H_sha256":
                    assert value[C25] == old[key][C25]
            else:
                assert old[key] == value
    for seed in SEEDS[:2]:
        tag = name(winner, seed)
        assert tag not in row["full116"]
        row["full116"][tag] = original["full116"][tag]
    row["reused_screen"] = [name(winner, seed) for seed in SEEDS[:2]]
    row["five_seed"] = {k: sc.summarize_seeds(row["full116"], k, SEEDS) for k in (winner, C25)}


def main():
    start = time.perf_counter()
    data = rt.new_run(MODE)
    screen, data["screen_sha256"] = read_screen()
    winner = data["W_ARM"] = screen["screen_winner"]
    prior, source, qr, weights = sc.initialize(MODE, data, winner)
    del source
    for key in ("checkpoint_sha256", "U_sha256", "beta_r", "reference_sha256", "torch_version"):
        assert data[key] == screen[key]
    data["factored_parity"] = sc.startup_parity(qr, weights, prior["H"])
    assert data["factored_parity"] == screen["factored_parity"]
    gc.collect()

    def save():
        rt.checkpoint(MODE, data, start)

    save()
    for ep, arms in data["protocol"]["fit_plan"].items():
        row = sc.run_endpoint(data, ep, arms, qr, weights, prior["H"]["endpoints"][ep], save)
        merge_screen(row, screen["endpoints"][ep], winner)
        save()
    assert sum(len(r["full116"]) - len(r["reused_screen"]) for r in data["endpoints"].values()) == 16
    data["v2i_go_nogo_summary"] = v2i_go_nogo_summary(screen, data, prior)
    assert data["screen_sha256"] == rt.sha(rt.OUTPUTS["screen"])
    rt.checkpoint(MODE, data, start, complete=True)


if __name__ == "__main__":
    main()
