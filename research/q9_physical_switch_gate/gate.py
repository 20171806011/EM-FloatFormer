#!/usr/bin/env python3
"""Exact utility envelope for an independently certified finite switch contract."""
from fractions import Fraction as F
import itertools as its
import json
from pathlib import Path
import sys


def parse(x):
    if isinstance(x,bool) or not isinstance(x,(str,int)):
        raise ValueError("exact rational required; use an integer or quoted fraction")
    return F(x)


def interval(xs, nonnegative=False):
    a,b=map(parse,xs)
    if b<a or (nonnegative and a<0):
        raise ValueError("invalid interval")
    return a,b


def position_row(identifier, share, a, b, box, cost=0):
    a,b=tuple(map(parse,a)),tuple(map(parse,b))
    K=tuple(interval(row) for row in box)
    c=parse(cost)
    if len(a)!=2 or len(b)!=2 or len(K)!=2 or c<0:
        raise ValueError("two coordinates and nonnegative cost required")
    v=tuple(2*(bi-ai) for ai,bi in zip(a,b,strict=True))
    midpoint=tuple((ai+bi)/2 for ai,bi in zip(a,b))
    endpoints=[sorted([vi*(lo-mi),vi*(hi-mi)]) for vi,(lo,hi),mi in zip(v,K,midpoint)]
    l,u=(sum(t[j] for t in endpoints)-c for j in (0,1))
    return {"id":identifier, "share":share, "gain":[str(l),str(u)], "trend":list(map(str,v))}


def normalize(contract):
    rows = contract["rows"]
    if not rows or len(set(x["id"] for x in rows)) != len(rows):
        raise ValueError("empty mass set or duplicate IDs")
    rx,ry=map(parse,contract["radii"])
    if min(rx,ry)<0:
        raise ValueError("negative registration radius")
    ids=[row["id"] for row in rows]
    ws=[interval(row["share"],True) for row in rows]
    bs=[interval(row["gain"]) for row in rows]
    vs=[tuple(map(parse,row["trend"])) for row in rows]
    if sum(l for l,u in ws)>1 or sum(u for l,u in ws)<1:
        raise ValueError("joint mass infeasible")
    if any(u>1 for l,u in ws) or any(len(v)!=2 for v in vs):
        raise ValueError("need probability bounds and two slopes")
    return rx,ry,ids,ws,bs,vs


def ordered_fill(weights, signed_costs):
    w=[l for l,u in weights]
    rem=1-sum(w)
    order=sorted(range(len(w)),key=lambda j:(signed_costs[j],j))
    cut=signed_costs[order[0]]
    for j in order:
        if rem==0:
            break
        extra=min(rem,weights[j][1]-w[j])
        if extra:
            w[j]+=extra
            rem-=extra
            cut=signed_costs[j]
    assert rem==0 and sum(w)==1
    assert all(l<=z<=u for (l,u),z in zip(weights,w))
    for j,g in enumerate(signed_costs):
        if g<cut: assert w[j]==weights[j][1]
        if g>cut: assert w[j]==weights[j][0]
    return w,cut


def decide(contract):
    rx,ry,ids,weights,gains,slopes=normalize(contract)
    out=[]
    for px,py in its.product([-rx,rx],[-ry,ry]):
        cs=[vx*px+vy*py for vx,vy in slopes]
        lo=[g[0]+c for g,c in zip(gains,cs)]
        hi=[g[1]+c for g,c in zip(gains,cs)]
        a,ca=ordered_fill(weights,lo)
        b,cb=ordered_fill(weights,[-h for h in hi])
        out.append({"offset":[px,py],"lower":sum(w*g for w,g in zip(a,lo)),
                    "upper":sum(w*g for w,g in zip(b,hi)),
                    "low_weights":dict(zip(ids,a)),"high_weights":dict(zip(ids,b)),
                    "low_cut":ca,"high_cut_negated":cb})
    L=min(d["lower"] for d in out)
    U=max(d["upper"] for d in out)
    policy="SWITCH_STRICT" if L>0 else "KEEP_NO_POSITIVE_WORLD" if U<=0 else "KEEP_UNCERTIFIED"
    return {"lower":L,"upper":U,"decision":policy,"corners":out}


def dump(x):
    return json.dumps(x, default=str, sort_keys=True, indent=2)


if __name__ == "__main__":
    if len(sys.argv)!=2:
        raise SystemExit("usage: python3 gate.py policy_contract.json")
    print(dump(decide(json.loads(Path(sys.argv[1]).read_text()))))
