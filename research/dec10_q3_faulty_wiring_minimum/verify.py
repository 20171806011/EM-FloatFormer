#!/usr/bin/env python3
"""Exact finite reconstruction and persistent-wiring adversary, standard library."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from statistics import median
import json


def signs(x):
    return tuple((-1)**v for v in x)


def code(world, trusted):
    x, p, z = world
    word = (x, p, z, x ^ p, p ^ z)
    return word if trusted else word + (x ^ p ^ z,)


def partition_reports(worlds, trusted, groups):
    """Every bad-group value is fixed in a world before any query."""
    rows = set()
    for w in worlds:
        v = code(w, trusted)
        rows.add((w, v))
        for group in groups:
            for edits in product(range(2), repeat=len(group)):
                out = list(v)
                for i, val in zip(group, edits):
                    out[i] = val
                rows.add((w,tuple(out)))
    return tuple(sorted(rows))


def adaptive(rows, n_wire, requested):
    allrows = tuple(range(len(rows)))
    initial = tuple(range(n_wire))
    def split(h, j, v):
        return tuple(i for i in h if rows[i][1][j] == v)

    @lru_cache(None)
    def solve(h, rest):
        goals = {requested(rows[i][0]) for i in h}
        if len(goals) <= 1:
            return 0
        if not rest:
            return n_wire + 1
        vals = []
        for j in rest:
            children = [child for b in (0,1) if (child:=split(h,j,b))]
            if len(children) == 2:
                vals.append(1 + max(solve(child, tuple(k for k in rest if k!=j)) for child in children))
        return min(vals, default=n_wire+1)

    root = solve(allrows, initial)
    first = {str(j): [solve(child,tuple(k for k in initial if k!=j))
                     for b in (0,1) if (child:=split(allrows,j,b))]
             for j in initial}
    return root if root <= n_wire else None, first, solve.cache_info().currsize


def fixed(rows, nwire, requested):
    sufficient = []
    for r in range(nwire+1):
        for wires in combinations(range(nwire),r):
            bucket = {}
            for w, out in rows:
                bucket.setdefault(tuple(out[j] for j in wires), set()).add(requested(w))
            if all(len(s) == 1 for s in bucket.values()):
                sufficient.append(wires)
    return sufficient


def clean_three(worlds, rows):
    # Use distinct coefficient routes TX, P and RX with trustworthy total.
    hits, discrepancies = 0,0
    for x,p,z in worlds:
        s = (x,p,z)
        consistent = s[0]^s[1]^s[2] == 0
        assert consistent
        assert {w for w,y in rows if y[:3] == s} == {s}
        hits += 1
    for v in product(range(2),repeat=3):
        if v[0]^v[1]^v[2] != 0:
            h = [(w,y) for w,y in rows if y[:3] == v]
            assert len({w for w,_ in h}) == 3
            for j in (3,4):
                assert sorted(len({w for w,y in h if y[j]==p}) for p in (0,1)) == [1,2]
            discrepancies += 1
    return {"clean_triples_decisive":hits, "inconsistent_triples_need_both_remaining_in_worst_case":discrepancies}


def world_log(w):
    x,p,z = w
    return (x,p,z,x+p,p+z)


def receipt_ok(world, receipt, eta):
    groups = ((0,), (1,4), (2,), (3,))
    bad = [tuple(g) for g in groups if any(abs(world_log(world)[i]-receipt[i])>eta for i in g)]
    return bad


def bounded_radius():
    proposals, all_checks = 0,0
    for eta in (Fraction(0),Fraction(1,1000),Fraction(1,5),Fraction(8,3)):
        y = (0,0,2*eta,2*eta,0)
        wp=(eta,eta,-2*eta)
        wm=(-eta,-eta,2*eta)
        assert sum(wp)==sum(wm)==0
        assert receipt_ok(wp,y,eta)==([(2,)] if eta else [])
        assert receipt_ok(wm,y,eta)==([(3,)] if eta else [])
        assert abs(wp[2]-wm[2])==4*eta
        assert median((y[2],-y[3], y[4]-y[1])) == 0
        proposals += 1
        # Include adversarial joint bad group details; untouched group errors
        # may be deterministic and correlated; use only exact Fraction checks.
        groups = ((0,), (1,4), (2,), (3,))
        for x,p in product(range(-1,2), repeat=2):
            w = (Fraction(x), Fraction(p), -Fraction(x+p))
            for bad in groups:
                grids = [(-3,0,4) if i in bad else (-1,0,1) for i in range(len(y))]
                for e in product(*grids):
                    r = tuple(a + b*eta for a,b in zip(world_log(w),e))
                    assert len(receipt_ok(w,r,eta)) <= 1
                    assert abs(median((r[2],-r[3],r[4]-r[1]))-w[2]) <= 2*eta
                    all_checks += 1
    # Nonzero exact indistinguishability even with one actual shared bias.
    gap = Fraction(3,4)
    world_a=(0,0,0)
    world_b=(gap,-gap,0)
    shared_report=(gap,0,0,0,0)
    assert receipt_ok(world_a,shared_report,0)==[(0,)]
    assert receipt_ok(world_b,shared_report,0)==[(1,4)]
    e = tuple(r-s for r,s in zip(shared_report,world_log(world_b)))
    assert e[1] == e[4] == gap
    return {"radius_two_eta_world_pairs":proposals, "median_panels":all_checks,
            "alias_shared_bias":str(gap)}


def main():
    n_wire = {True:5,False:6}
    results = {}
    for trusted, n in n_wire.items():
        worlds=tuple(w for w in product(range(2),repeat=3) if not trusted or not (w[0]^w[1]^w[2]))
        rows=partition_reports(worlds,trusted,tuple((j,) for j in range(n)))
        obj=lambda x:x
        opt, prefix, panels=adaptive(rows,n,obj)
        assert opt == n
        good=fixed(rows,n,obj)
        assert good == [tuple(range(n))]
        depth=n-1
        assert len(worlds)*(depth+1)>2**depth
        label="trusted_total" if trusted else "total_can_be_faulty"
        results[label] = {"worlds":len(worlds),"legal_world_report_vectors":len(rows),
                          "fixed_sufficient_sets":good, "minimax_fresh_wirings":opt,
                          "remaining_depth_by_first_wiring_and_its_bit":prefix,
                          "adaptive_subproblems":panels}
        if trusted:
            results["conditional_three"] = clean_three(worlds,rows)
            grouped=partition_reports(worlds,True,((0,), (1,4), (2,), (3,)))
            assert not fixed(grouped,5,obj)
            opt1,_,_=adaptive(grouped,5,lambda w:w[0])
            opt2,_,_=adaptive(grouped,5,lambda w:w[1])
            opt3,_,_=adaptive(grouped,5,lambda w:w[2])
            assert (opt1,opt2,opt3)==(None,None,4)
            rx_sets=fixed(grouped,5,lambda w:w[2])
            assert rx_sets==[(0,1,2,3),(1,2,3,4),(0,1,2,3,4)]
            results["grouped_campaign"]={"all_or_tx_or_path_can_be_recovered":False,
                                         "rx_adaptive_minimax_wires":opt3,
                                         "rx_fixed_sufficient_sets":rx_sets}
    results["real_log_error"] = bounded_radius()
    print(json.dumps(results,sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
