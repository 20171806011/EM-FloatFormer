#!/usr/bin/env python3
"""Exact finite paired-forecast and flow-certificate replay."""
from fractions import Fraction as F
from itertools import combinations, product


def sums(x, m, n):
    return (tuple(sum(x[i*n+j] for j in range(n)) for i in range(m)),
            tuple(sum(x[i*n+j] for i in range(m)) for j in range(n)))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def residual(x, caps, coeff, m, n, fixed=()):
    out = []
    for k, (mass, cap, w) in enumerate(zip(x, caps, coeff)):
        if k in fixed:
            continue
        left, right = k//n, m+k % n
        if mass < cap:
            out.append((left, right, w))
        if mass > 0:
            out.append((right, left, -w))
    return out


def feasible_potential(n, arcs):
    # Initialize from a virtual source with all zero-length links.
    d = [0] * n
    for _ in range(n):
        changed = False
        for a, b, w in arcs:
            if d[b] > d[a]+w:
                d[b] = d[a]+w
                changed = True
        if not changed:
            assert all(w+d[a]-d[b] >= 0 for a, b, w in arcs)
            return tuple(d)
    return None


def examples():
    caps = (40,20,20,40)
    prior, revision = (F(9,20),F(11,20)), (F(7,20),F(13,20))
    panel = []
    for a,b,c,d in product(*(range(w+1) for w in caps)):
        if sums((a,b,c,d),2,2) == ((27,33),(21,39)):
            panel.append((a,b,c,d))
    assert len(panel) == 15
    assert {x[1] for x in panel} == set(range(6,21))

    def score(p, y, kind):
        if kind == "accuracy":
            return F(int((p >= F(1,2)) == bool(y)))
        if kind == "brier":
            return -(p-y)**2  # gain = old loss minus new loss
        raise ValueError(kind)

    def eval_gain(x, only_row, kind):
        z = 0
        den = 0
        for k, (mass, cap) in enumerate(zip(x,caps)):
            i,j = divmod(k,2)
            if only_row is not None and i != only_row:
                continue
            for y, count in ((0,cap-mass),(1,mass)):
                z += count*(score(revision[j],y,kind)-score(prior[i],y,kind))
            den += cap
        return z/den

    def bayes_accuracy_gain(x, i):
        base = max(sum(x[2*i:2*i+2]), 60-sum(x[2*i:2*i+2]))
        new = sum(max(x[k],caps[k]-x[k]) for k in (2*i,2*i+1))
        return F(new-base, 60)

    results = {}
    for x in panel:
        (rl,rh),(cl,ch) = sums(x,2,2)
        assert (F(rl,60),F(rh,60)) == prior
        assert (F(cl,60),F(ch,60)) == revision
        for i in range(2):
            assert dot(caps[2*i:2*i+2], revision)/60 == prior[i]
        assert all(max(q,1-q)>max(p,1-p) for p in prior for q in revision)
        t=x[1]
        assert t not in results
        results[t]=(eval_gain(x,0,"accuracy"), eval_gain(x,0,"brier"),
                    F(t,20)-prior[0], bayes_accuracy_gain(x,0))
        assert eval_gain(x,None,"accuracy") == F(1,10)
        assert eval_gain(x,None,"brier") == F(1,50)
        assert eval_gain(x,0,"accuracy") == F(t-10,30)
        assert eval_gain(x,0,"brier") == F(t-11,100)
        assert eval_gain(x,1,"accuracy") == F(16-t,30)
        assert eval_gain(x,1,"brier") == F(15-t,100)
    assert results[19] == (F(3,10),F(2,25),F(1,2),F(3,10))
    assert results[7] == (F(-1,10),F(-1,25),F(-1,10),F(0))
    print("120-row example: 15 exact completions, single audited cross-cell distinct in all")
    print("conditional low-score (accuracy gain, Brier gain, actual probability change, Bayes accuracy gain)")
    for t in (7,13,19):
        print(f"t={t}:", *(str(v) for v in results[t]))
    print("exact conditional ranges:", *((str(min(v[i] for v in results.values())),
                                          str(max(v[i] for v in results.values()))) for i in range(4)))
    print("same pooled gains +1/10 accuracy, +1/50 Brier; complete marginal calibration and unlabeled score martingale")


def bounded_flow_replay():
    m,n = 2,3
    coeffs = ((1,2,3,4,5,6), (0,-1,2,0,0,0), (7,-4,2,10,-6,1))
    designs = panels = scope_tests = 0
    for caps in product(range(3),repeat=m*n):
        all_by_margins={}
        designs += 1
        for x in product(*(range(k+1) for k in caps)):
            all_by_margins.setdefault(sums(x,m,n), []).append(x)
        panels += len(all_by_margins)
        for xs in all_by_margins.values():
            for coeff in coeffs:
                vals = [dot(x,coeff) for x in xs]
                lo,hi=min(vals),max(vals)
                for x,z in zip(xs,vals):
                    L=feasible_potential(m+n,residual(x,caps,coeff,m,n))
                    U=feasible_potential(m+n,residual(x,caps,tuple(-v for v in coeff),m,n))
                    assert (L is not None) == (z == lo)
                    assert (U is not None) == (z == hi)
                    assert (L is not None and U is not None) == (lo == hi)
                    scope_tests += 1

    # A support cycle need not be mobile once capacity bounds force values.
    caps=(1,1,1,1)
    tight=(1,1,0,0)
    coeff=(0,1,0,0)
    assert all(feasible_potential(4,residual(tight,caps,w,2,2)) is not None
               for w in (coeff,tuple(-v for v in coeff)))

    caps=(2,)*6
    base=(1,)*6
    xs=[x for x in product(range(3),repeat=6) if sums(x,2,3)==sums(base,2,3)]
    min_audits=None
    subsets=0
    for k in range(7):
        for ids in combinations(range(6),k):
            others=[x for x in xs if all(x[i]==1 for i in ids)]
            if len(others)==1 and min_audits is None:
                min_audits=k
            identified = all(feasible_potential(5,residual(base,caps,w,2,3,ids)) is not None
                             for e in range(6)
                             for w in (tuple(int(i==e) for i in range(6)),
                                       tuple(-int(i==e) for i in range(6))))
            assert (len(others)==1) == identified
            subsets += 1
    assert min_audits==2
    print(f"small flow atlas: {designs} capacity supports, {panels} fixed-margin panels, {scope_tests} endpoint/identification checks")
    print(f"interior exact-control test: {subsets} fixed-cell subsets, minimum audits {min_audits}")
    print("saturated 2x2 apparent cycle: forced despite nonseparable objective")


if __name__ == "__main__":
    examples()
    bounded_flow_replay()

