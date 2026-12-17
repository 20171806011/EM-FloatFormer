#!/usr/bin/env python3
"""R32 replay: exhaustive integer policy and matching checks, no optimization."""
import itertools as it
import json
from pathlib import Path
from fractions import Fraction as F

P = Path(__file__).parent
c = json.loads((P / "POLICIES_SIGMA15.json").read_text())
W = c["schedules"]
assert W == [0,15,1,3,7,14,12,8]
assert len(W)==len(set(W))==8
assert all(sum((s>>i&1)!=(s>>(i+1)&1) for i in range(3))<=1 for s in W)
X = list(it.product(range(5),repeat=4))
zero = (0,)*4

def plus(x,d): return tuple((a+b)%5 for a,b in zip(x,d))
def play(tree, q, read):
    used = set()
    def take(j):
        assert j in range(4) and j not in used
        used.add(j)
        return read(j)
    while type(tree)==list:
        assert len(tree)==6
        j=tree[0]
        tree=tree[1+take(j)]
    assert tree in (0,1)
    if q not in used: take(q)
    assert q in used and len(used)<=3
    return tree,len(used)

def matching(d):
    leftover=set(X)
    pairs=[]
    while leftover:
        x=min(leftover)
        orbit=[x]
        for j in range(4): orbit.append(plus(orbit[-1],d))
        assert len(set(orbit))==5
        for z in orbit: leftover.remove(z)
        pairs.extend((orbit[:2],orbit[2:4]))
    return pairs[:113]

def main():
    cases=0
    charges=[0]*4
    all_cost=[]
    by_table=[]
    for table in c["tables"]:
        d=tuple(table["d"])
        pairs=matching(d)
        assert len(pairs)==113 and len({x for pair in pairs for x in pair})==226
        assert all(plus(x,d)==z for x,z in pairs)
        assert 625-len(pairs)==512
        # Every fixed x visits each endpoint of exactly 113 pairs across shared shifts.
        endpoints=[set(pair[b] for pair in pairs) for b in range(2)]
        for x in X:
            assert [sum(plus(x,g) in e for g in X) for e in endpoints]==[113,113]
        cost=[[0]*8 for _ in range(4)]
        for q,sidx,b,a in it.product(range(4),range(8),range(2),range(16)):
            s=W[sidx]
            z=d if b else zero
            y=tuple((z[j]+(1+(s>>j&1) if a>>j&1 else 0))%5 for j in range(4))
            guess,k=play(table["trees"][q],q,y.__getitem__)
            if z[q] != (d[q] if guess else 0): cost[q][sidx]+=1
            cases+=1
            charges[k]+=1
        # 16 latent tickets at each endpoint, including unread coordinates.
        all_cost.append(cost)
        by_table.append(max(max(r) for r in cost))
    palette=c["palette"]
    assert len(palette)==32
    aggregate=[[sum(all_cost[t][q][s] for t in palette) for s in range(8)] for q in range(4)]
    maximum=max(map(max,aggregate))
    assert maximum==16
    risk=F(113,625)*F(maximum,16*32)
    assert risk==F("0.00565")
    assert by_table[palette[0]]>maximum/32  # single-table negative control
    fixed19_factor=F(27*20000,2**19)
    # Safe rational outward upper for 3 times the Gaussian quantizer bound at sigma .15 (Mills).
    analog=F("0.000294")
    assert risk*fixed19_factor + analog < F(1,160) < F(1,128)
    print(json.dumps({"palette_count":len(palette),"unique_treesets":len(c["tables"]),
        "literal_trials":cases,"paid_read_histogram":charges,"aggregate_endpoint_ticket_errors":aggregate,
        "uniform_latent_risk":str(risk),"fixed19_analog_risk_bound":float(risk*fixed19_factor+analog),
        "single_table_max_endpoint_tickets":by_table[palette[0]],"color_labels":512}, indent=2))

if __name__=="__main__": main()

