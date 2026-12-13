"""Exact 7/4 and 9/2 Pareto tables. Coordinates and endpoints are rational.

The hardware primitive normalizes the rational command w to unit norm.
The answer pair stores a sign and squared gain, so no floating point or
irrational decimal serialization is used to generate or certify a table.
"""
from fractions import Fraction as Q
from itertools import product
import json

SCALE = 64
BUDGET = Q(1,294912)
BASE = Q(3,32)
LOW = Q(1033,1024)
HIGH = Q(1049,1024)


def entries(M):
    assert M in (7,9)
    triples = [(48,48,48),(36,32,40)]
    triples += [(60,56,64)] if M==7 else [(58,56,60),(63,62,64)]
    return [(0,0,0)] + triples + [(-a,-c,-b) for a,b,c in triples]


def direction(code):
    center = Q(abs(code),64)
    sign = -1 if code<0 else 1
    if abs(code)==60:
        return Q(1), sign*Q(5,32)
    t = (center-Q(9,16))/12
    u,v = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    return u-BASE*v, sign*(v+BASE*u)


def build(M):
    rows = entries(M)
    signed = [(-1,LOW),(1,LOW)]
    if M==7:
        signed.extend([(-1,HIGH),(1,HIGH)])
    table = []
    for center,lo,hi in rows:
        transitions = []
        for shift in (-3*SCALE,3*SCALE):
            matches = [idx for idx,(_,a,b) in enumerate(rows)
                       if 4*a<=lo+shift and hi+shift<=4*b]
            assert len(matches)==1
            transitions += matches
        a,b = direction(center)
        amp2 = a*a+b*b
        targets = [signed.index((sgn,amp2)) for sgn in (-1,1)]
        table.append({"center64":center,"range64":[lo,hi],
                      "w":[str(a),str(b)],"step":transitions,"on_receipt":targets})
    return {"pre":table,"post":[[s,str(u)] for s,u in signed],
            "initial":0,"theme":"(sign, squared length of w)"}


def physical(w, x):
    # Raw joint-law check after cancelling sqrt(A) against 1/sqrt(A).
    # summing over z first gives
    # 1 + gain^2 d^2 - 2 a·(unit-command) gain d target,
    # where d is the report coefficient before multiplication by the gain.
    a,b = w
    amp2 = a*a+b*b
    p = Q(1,2)+x/12
    risk = Q(0)
    for hidden,t1,t2,q in product((0,1),(-1,1),(-1,1),(0,1)):
        target = (t1,t2)[q]
        beta = (a+(2*hidden-1)*b)*Q(3*t1+4*t2,20)
        out = (Q(3,20),Q(1,5))[q]
        assert beta*beta < amp2
        risk += (p if hidden else 1-p)*(1+amp2*out*out-2*target*beta*out)/8
    return risk


def verify(table):
    post = table["post"]
    pre = table["pre"]
    assert pre[table["initial"]]["range64"] == [0,0]
    endpoint = {}
    reachable = {table["initial"]}
    for _ in pre:
        reachable |= {j for i in reachable for j in pre[i]["step"]}
    assert reachable == set(range(len(pre)))
    for row in pre:
        lo,hi = row["range64"]
        for j,shift in zip(row["step"],(-192,192)):
            l,r = pre[j]["range64"]
            assert 4*l<=lo+shift and hi+shift<=4*r
        a,b = map(Q,row["w"])
        for j,s in zip(row["on_receipt"],(-1,1)):
            assert post[j][0] == s and Q(post[j][1]) == a*a+b*b
        traces = []
        for end in [lo,hi]:
            x = Q(end,64)
            actual = physical((a,b),x)
            truth = 1-Q(1,32)*(1+x*x/36)
            loss = ((a-1)**2+(b-x/6)**2)/32
            assert 0 <= loss == actual-truth <= BUDGET
            traces.append(str(loss/BUDGET))
        endpoint[str(row["center64"])] = traces
    assert max(Q(r) for pair in endpoint.values() for r in pair) == 1
    return endpoint


def lower():
    groups = sorted(entries(7),key=lambda item:item[1])
    distances = [b[1]-a[2] for a,b in zip(groups,groups[1:])]
    assert min(distances)==8
    assert all(not (a[1]==a[2] and b[1]==b[2]) or b[1]-a[2]>8
               for a,b in zip(groups,groups[1:]))
    # Seven independent obligations. Enumerate all single extra-name allocations.
    # One unsplit two-endpoint cell forces both signs of its precise response.
    possibilities = []
    for extra in [None,*range(7)]:
        forced = set()
        for i,(c,l,r) in enumerate(groups):
            if i==extra or l==r:
                continue
            assert r-l==8 and Q(l+r,2)==c
            for sgn in (-1,1):
                forced.add((sgn,1+Q(c,384)**2))
        possibilities.append(len(forced))
    assert min(possibilities)==4
    return {"neighbor_gaps_in_sixty_fourths":distances,
            "forced_late_labels_with_at_most_one_split":possibilities}


def exact():
    result = {"budget":str(BUDGET),"necessity":lower()}
    for m in (7,9):
        t = build(m)
        result[str(m)] = {"tables":t,"endpoint_loss_over_budget":verify(t)}
    return result


if __name__ == "__main__":
    print(json.dumps(exact(),sort_keys=True,indent=2))
