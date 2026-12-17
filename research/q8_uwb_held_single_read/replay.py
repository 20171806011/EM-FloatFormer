#!/usr/bin/env python3
"""Chronologically bound one-anchor replay on two published bags; never fetch data."""
import argparse
import bisect
import collections as cc
import csv
from decimal import Decimal
import hashlib
from itertools import combinations
import json
from pathlib import Path
import string
import sys

import numpy as np

NS = 10**9
POLICY = {
    "frame_key": ["source_bag", "tag", "integer_superframe"],
    "old_frame": "same tag, superframe minus one",
    "pair_logtime_span_max_ns": 20_000_000,
    "old_to_new_logtime_gaps_ns": [10_000_000, 250_000_000],
    "truth_bracket_side_max_ns": 20_000_000,
    "grid_fit_fraction_percent": 60,
    "grid_purge_ns_from_last_fit": 1_000_000_000,
    "fixed_ridge_lambda": 0.01,
    "joint_hit_per_coordinate_m": 1,
    "truth_label": "Qualisys x and y in meters at midpoint of pair's Logtime (linear bracket)",
    "primary_outcome": "sum of x/y squared errors, meters squared",
    "pair_selection": "highest co-observed timing-valid Grid count, lexical tie break",
    "selection": "largest predicted squared-error reduction on older diagnostics, fixed arm on tie",
}
BAGS = {
    "grid": "TDOA-app-1_GRID_LOS_2023_Jul_11_10_24_20_2023-07-11-08-26-09",
    "random": "OKT23_FL2_E5CE-TDOA-app_ro_2023_Nov_22_11_38_10_2023-11-22-10-38-21",
}
PIN = {
    "grid": {
        "processed.csv": "4a8f6c32bbe35def0b4e1c9122ef06c97bd1dc13618dde9904e2021917492f63",
        "gt.csv": "24880e7bb1c3920b0c923a6c21d2345ce4c063c199c918c251411317903b7dfb",
        "info.txt": "29609322f39d09aff569d836b20a78ba94ead2b764ffe6df9e96f0a515b4dce6",
    },
    "random": {
        "processed.csv": "7db75c6a272a7876780b8eefec49ab959c3c98224c48557458cf4c68c5f99a77",
        "gt.csv": "f2a2a41af2ebe605a9f32907784605537fc96aec204af5e5c803025cf383ce7b",
        "info.txt": "f02ad5fa7ba4a4799c3789e866496abb952a3f49a46a84dc8c3234f00fe99090",
        "anchors.csv": "882eb317e46b79edade9c8fcaa74a1fa77ce514cd75f9c1c2a5e3990b07ebbbf",
    },
}


def h(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def check(p, group, name):
    path = p / group / name
    if h(path) != PIN[group][name]:
        raise ValueError(f"unrecognized {group}/{name}")
    return path


def jread(p):
    return json.loads(p.read_text())


def jwrite(p, ans):
    p.write_text(json.dumps(ans, sort_keys=True, ensure_ascii=False, allow_nan=False,
                            separators=(",", ":")) + "\n")


def nanos(s):
    return int(Decimal(s) * NS)


def rf(p, group):
    path = check(p, group, "processed.csv")
    info = check(p, group, "info.txt").read_text()
    if BAGS[group] not in info:
        raise ValueError("recording identity mismatch")
    points, counts, lengths, channels, malformed = {}, cc.Counter(), cc.Counter(), cc.Counter(), 0
    with path.open(newline="") as f:
        for r in csv.DictReader(f):
            a = r["anchor"].upper()
            tag = r["tag"]
            raw = Decimal(r["superframe"])
            if raw != int(raw) or len(tag) == 0 or not a.startswith("0X"):
                raise ValueError("invalid superframe/tag/anchor encoding")
            k = (tag, int(raw))
            rows = points.setdefault(k, {})
            if a in rows:
                raise ValueError(f"duplicate complete sender/receiver key: {k}")
            vals = tuple(float(r[c]) if r[c] else None for c in ("rx_power","fp_power"))
            vals = tuple(x if x is not None and np.isfinite(x) else None for x in vals)
            rows[a] = (nanos(r["Logtime"]), vals, r.get("channel"))
            counts[a] += 1
            if "channel" in r: channels[r["channel"]] += 1
            cir = r.get("cir", "")
            lengths[len(cir)] += 1
            if len(cir) % 8 or not set(cir).issubset(string.hexdigits):
                malformed += 1
    return points, {
        "name": BAGS[group], "rf_rows": sum(counts.values()), "sender_keys": len(points),
        "tag_keys": dict(cc.Counter(k[0] for k in points)), "anchor_rows": counts,
        "available_anchor_histogram": dict(cc.Counter(len(r) for r in points.values())),
        "cir_hex_lengths": lengths, "bad_hex_lengths_or_chars": malformed,
        "channel_rows_if_exported": channels,
        "logtime_min_max_ns": [min(x[0] for r in points.values() for x in r.values()),
                                max(x[0] for r in points.values() for x in r.values())],
    }


def valid_time(r, pair):
    if any(a not in r for a in pair):
        return False
    x, y = (r[a] for a in pair)
    if x[2] != y[2]:
        return False
    return abs(x[0]-y[0]) <= POLICY["pair_logtime_span_max_ns"]


def choose_pair(points):
    names = sorted({a for r in points.values() for a in r})
    counts = [(sum(valid_time(r, q) for r in points.values()), q)
              for q in combinations(names, 2)]
    n, pair = sorted(counts, key=lambda item: (-item[0], item[1]))[0]
    return pair, n


def gate(points, pair):
    counts = cc.Counter()
    old, arms = [], []
    for k, r in sorted(points.items()):
        counts["full_frame"] += 1
        if not all(a in r for a in pair):
            counts["no_current_pair"] += 1
            continue
        counts["current_pair"] += 1
        if not valid_time(r, pair):
            counts["bad_current_time_or_channel"] += 1
            continue
        counts["timed_current_pair"] += 1
        q = points.get((k[0], k[1]-1), {})
        if not all(a in q for a in pair):
            counts["no_previous_pair"] += 1
            continue
        if not valid_time(q, pair):
            counts["bad_previous_time_or_channel"] += 1
            continue
        prev, now = [[frame[a][0] for a in pair] for frame in (q,r)]
        minimum, maximum = POLICY["old_to_new_logtime_gaps_ns"]
        if not minimum <= min(now)-max(prev) or max(now)-min(prev) > maximum:
            counts["bad_old_to_new_logtime_gap"] += 1
            continue
        v = [x for a in pair for x in q[a][1]]
        if any(x is None for x in v):
            counts["missing_old_diagnostics"] += 1
            continue
        counts["committed_without_current_values_or_truth"] += 1
        old.append([list(k), v])
        arms.append([list(k), now, [list(r[a][1]) for a in pair]])
    return old, arms, counts


def truth(p, group):
    path = check(p, group, "gt.csv")
    rows = []
    with path.open(newline="") as f:
        for r in csv.DictReader(f):
            rows.append((nanos(r["Logtime"]), tuple(float(r[c]) for c in ("x","y","z"))))
    rows.sort()
    ticks = [j[0] for j in rows]
    if len(set(ticks)) != len(ticks) or not np.all(np.isfinite([v for _,v in rows])):
        raise ValueError("invalid GT file")
    return ticks, [r[1] for r in rows]


def join(t, xy, receive):
    mid = (receive[0]+receive[1]) // 2
    k = bisect.bisect_left(t, mid)
    if k < len(t) and t[k] == mid:
        return np.array(xy[k]), 0, 0.0
    if k == 0 or k == len(t):
        return None
    mx = max(mid-t[k-1], t[k]-mid)
    if mx > POLICY["truth_bracket_side_max_ns"]:
        return None
    a = (mid-t[k-1]) / (t[k]-t[k-1])
    lo, hi = np.array(xy[k-1]), np.array(xy[k])
    return (1-a)*lo + a*hi, mx, float(np.linalg.norm(hi-lo))


def feat(v):
    x = (np.asarray(v) + 90.0) / 10.0
    return np.array([1,*x, x[0]-x[2], x[1]-x[3]])


def armfeat(v, w, a):
    p = feat(v)
    new = (np.array(w) + 90.0)/10.0
    return np.r_[p, new, new-p[1+2*a:3+2*a]]


def fit(X, Y):
    n, d = X.shape
    ridge = np.diag([0] + [POLICY["fixed_ridge_lambda"]]* (d-1))
    return np.linalg.solve(X.T@X/n + ridge, X.T@Y/n)


def vectors(old, arms, true):
    V=[]; W=[[],[]]; Y=[]; keys=[]
    ct=cc.Counter()
    for (k,v),(j,log,w) in zip(old,arms,strict=True):
        assert k==j
        g = join(*true, log)
        if g is None:
            ct["missing_bracket"] += 1
            continue
        if any(x is None for candidate in w for x in candidate):
            ct["missing_arm_diagnostics"] += 1
            continue
        y,_,_ = g
        V.append(feat(v))
        for a in (0,1):
            W[a].append(armfeat(v,w[a],a))
        Y.append(y[:2])
        keys.append(((sum(log)//2), k))
    return np.array(V), np.array(W), np.array(Y), keys,ct


def concise(x):
    return np.round(np.asarray(x),10).tolist()


def develop(data, out):
    rf_grid, meta = rf(data,"grid")
    pair, n = choose_pair(rf_grid)
    old, arms, cnt = gate(rf_grid,pair)
    true = truth(data,"grid")
    V,W,Y,keys,drops = vectors(old, arms, true)
    order=np.argsort([i[0] for i in keys])
    fitn=len(order)*POLICY["grid_fit_fraction_percent"]//100
    fii=order[:fitn]
    last=keys[fii[-1]][0]
    cal=np.array([i for i in order[fitn:] if keys[i][0]-last > POLICY["grid_purge_ns_from_last_fit"]])
    b0=fit(V[fii],Y[fii]); b=[fit(W[a][fii],Y[fii]) for a in (0,1)]
    e0=(V[cal]@b0-Y[cal])**2; e=np.stack([(W[a][cal]@b[a]-Y[cal])**2 for a in (0,1)])
    forecast=[fit(V[cal], e0-e[a]) for a in (0,1)]
    beta=min((0,1), key=lambda a: (e[a].sum(axis=1).mean(), a))
    jwrite(out, {"program_sha256":h(Path(__file__)), "policy":POLICY, "development":meta,
                 "grid_pair_rank_count":n, "gate":cnt, "development_loss_label_drop":drops,
                 "gt_rows":len(true[0]), "selected_anchors":pair, "n_fit":len(fii),
                 "n_cal":len(cal), "n_purged":len(order)-len(fii)-len(cal),
                 "cal_2d_mse":concise([e0.sum(axis=1).mean(),*[v.sum(axis=1).mean() for v in e]]),
                 "fixed_arm":beta, "b0":concise(b0), "b":concise(b),"forecast":concise(forecast)})


def load_model(model):
    obj=jread(model)
    if obj["program_sha256"] != h(Path(__file__)) or obj["policy"] != POLICY:
        raise ValueError("policy executable or config changed after development")
    return obj


def prepare(data, model, oldfile,vaultfile):
    m=load_model(model)
    test, audit=rf(data,"random")
    old,arms,counts=gate(test,m["selected_anchors"])
    if not old:
        raise ValueError("no paired replay frames on held bag")
    jwrite(oldfile, {"model_sha256":h(model), "rows":old})
    jwrite(vaultfile,{"old_sha256":h(oldfile), "model_sha256":h(model),
                      "rows":arms,"audit":audit,"gate":counts})


def commit(model, old, commitfile):
    m=load_model(model)
    o=jread(old)
    if h(model)!=o["model_sha256"]:
        raise ValueError("different model")
    rr=[]
    for k,v in o["rows"]:
        z=feat(v)
        forecast=np.stack([z@np.array(f) for f in m["forecast"]])
        gain=forecast.sum(axis=1)
        arm=(0 if gain[0]>gain[1] else 1) if gain[0]!=gain[1] else m["fixed_arm"]
        rr.append([k,arm,concise(forecast)])
    jwrite(commitfile,{"model_sha256":h(model), "older_sha256":h(old), "rows":rr})


def outputs(a, prev, selected, m):
    """Policy terminal physically receives the selected row only."""
    assert a in (0,1) and len(selected)==2
    if any(w is None for w in selected):
        return None
    return armfeat(prev,selected,a)@np.array(m["b"][a])


def score(data, model, oldfile, commitfile, vaultfile, out):
    m=load_model(model)
    o=jread(oldfile); c=jread(commitfile); v=jread(vaultfile)
    if not (h(oldfile)==c["older_sha256"]==v["old_sha256"] and
            h(model)==o["model_sha256"]==c["model_sha256"]==v["model_sha256"]):
        raise ValueError("commitment lineage mismatch")
    gt=truth(data,"random")
    drops=cc.Counter()
    losses=[]; hits=[]; abs_errors=[]; timing=[]; awards=[]; preds=[]; keytimes=[]; stepdiff=[]
    for (k0,v0),(k1,act,f),(k2,ts,arms) in zip(o["rows"], c["rows"],v["rows"],strict=True):
        assert k0==k1==k2
        lab=join(*gt, ts)
        if lab is None:
            drops["missing_instrument_time_bracket"] += 1
            continue
        # Execution calls the terminal only with the row assigned to that policy.
        # Extra calls are offline scoring comparators on other already recorded files.
        route=outputs(act,v0,arms[act],m)
        fixed=outputs(m["fixed_arm"],v0,arms[m["fixed_arm"]],m)
        rssi=0 if v0[0]>v0[2] else 1 if v0[0]<v0[2] else m["fixed_arm"]
        strong=outputs(rssi,v0,arms[rssi],m)
        two=[outputs(a,v0,arms[a],m) for a in (0,1)]
        if any(item is None for item in [route,fixed,strong,*two]):
            drops["missing_candidate_diagnostics"] += 1
            continue
        p,delta,step=lab
        old=feat(v0)@np.array(m["b0"])
        err=np.array([old,fixed,strong,route,*two])-p[:2]
        loss=(err**2).sum(axis=1)
        timing.append([abs(ts[0]-ts[1]),delta]); stepdiff.append(step)
        losses.append(loss); abs_errors.append(abs(err))
        hits.append((abs(err)<=POLICY["joint_hit_per_coordinate_m"]).all(axis=1))
        awards.append((act, rssi)); preds.append(np.asarray(f).sum(axis=1))
        keytimes.append(sum(ts)//2)
    L=np.array(losses); A=np.array(awards); P=np.array(preds); H=np.array(hits)
    oracle=np.argmin(L[:,4:],axis=1)
    truegain=L[:,[0]]-L[:,4:]; predorder=np.sign(P[:,0]-P[:,1]); obsorder=np.sign(truegain[:,0]-truegain[:,1])
    pure=.5*(L[:,4]+L[:,5])
    pair=tuple(m["selected_anchors"])
    assert tuple(v["audit"]["logtime_min_max_ns"]) > tuple(m["development"]["logtime_min_max_ns"])
    assert v["audit"]["logtime_min_max_ns"][0] > m["development"]["logtime_min_max_ns"][1]
    ch=v["audit"]["channel_rows_if_exported"]
    if len(ch)>1:
        raise ValueError("more than one logged held channel")
    if set(pair)-set(v["audit"]["anchor_rows"]):
        raise ValueError("held anchor IDs absent")
    jwrite(out, {"commit_sha256":h(commitfile), "model_sha256":h(model), "old_only_sha256":h(oldfile),
                 "policy_rows":len(c["rows"]), "n_scored":len(L), "vault_gt_drops":drops,
                 "program_sha256":h(Path(__file__)), "test_receipt":v["audit"], "raw_gate":v["gate"],
                 "gt_rows":len(gt[0]), "n_independent_held_bags":1, "first_last_scored_epoch_ns":[min(keytimes),max(keytimes)],
                 "ambiguous_same_anchor_key":0,
                 "test_absolute_median_gate_ns":np.median(timing,axis=0).tolist(),
                 "maximum_timing_ns_pair_and_gt_bracket":np.max(timing,axis=0).tolist(),
                 "max_qualisys_bracket_displacement_m":concise(max(stepdiff)),
                 "columns":["no_read","grid_fixed","stronger_old_rx_power","route","always_A","always_B"],
                 "mse_m2":concise(L.mean(axis=0)), "joint_within_1m":H.sum(axis=0).tolist(),
                 "mae_xy_m":concise(np.mean(abs_errors,axis=0)),
                 "route_a_b":np.bincount(A[:,0],minlength=2).tolist(),
                 "power_choice_a_b":np.bincount(A[:,1],minlength=2).tolist(),
                 "route_fixed_mse_wins_ties_losses":[int(sum(op(L[:,3],L[:,1])))
                     for op in (np.less,np.equal,np.greater)],
                 "forecast_order_match_total_excluding_actual_ties":[int(sum((predorder==obsorder)&(obsorder!=0))),
                                                                      int(sum(obsorder!=0))],
                 "action_gain_sign_matches_and_scored":np.sum(np.sign(P)==np.sign(truegain),axis=0).tolist()+[len(L)],
                 "mean_true_gains_A_B":concise(truegain.mean(axis=0)),
                 "mean_forecast_gains_A_B":concise(P.mean(axis=0)),
                 "hindsight_oracle_mse_m2":concise(L[np.arange(len(L)),4+oracle].mean()),
                 "fair_coin_expected_mse_m2":concise(np.mean(pure)),
                 "numpy_version":np.__version__})


def main():
    pa=argparse.ArgumentParser(description=__doc__)
    pa.add_argument("stage",choices=["develop","prepare","commit","score"])
    pa.add_argument("paths",type=Path,nargs="+")
    a=pa.parse_args()
    expected = {"develop":2,"prepare":4,"commit":3,"score":6}
    if len(a.paths)!=expected[a.stage]:
        pa.error("wrong number of stage paths")
    globals()[a.stage](*a.paths)


if __name__ == "__main__":
    main()
