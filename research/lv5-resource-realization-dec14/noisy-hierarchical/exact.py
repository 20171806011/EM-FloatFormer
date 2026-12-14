"""Exact symbolic replay for the noisy latent memory frontier (stdlib only)."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
from random import Random
import json


def row(w, c, r):
    return sum(max((q for i, q in enumerate(w) if c[i]==j), default=F()) for j in range(r))


def top(w, r):
    return sum(sorted(w,reverse=True)[:r])


def layer_score(w, c, r):
    pos=[F()]+sorted(set(x for x in w if x>0))
    return sum((b-a)*len({c[i] for i,q in enumerate(w) if q>=b})
               for a,b in zip(pos,pos[1:]))


def check_interval(weights,r):
    n=len(weights[0]); code=[i%r for i in range(n)]
    for w in weights:
        assert len(w)==n and min(w)>=0
        for b in set(w)-{0}:
            z=[i for i in range(n) if w[i]>=b]
            assert z==list(range(z[0],z[-1]+1))
        assert row(w,code,r)==layer_score(w,code,r)==top(w,r)


def best(weights,r):
    allc = product(range(r),repeat=len(weights[0]))
    return max(sum(row(w,c,r) for w in weights) for c in allc)


def local_prob(n,N,seq):
    for x in range(n):
        assert sum(w[x] for w in seq) == F(1,N)


def integer_interval_tests():
    rng = Random(20261214)
    checks=0
    for n in range(2,8):
        for i in range(25):
            split=rng.randrange(n)
            w=[rng.randrange(17) for j in range(n)]
            u=sorted(w[:split])+[17]+sorted(w[split+1:],reverse=True)
            assert len(u)==n
            # Trim some interval at both ends; probability atoms now include zero.
            a=rng.randrange(split+1); b=rng.randrange(split,n)
            u=tuple(F(v,19) if a<=j<=b else F() for j,v in enumerate(u))
            for r in range(1,n+1):
                check_interval([u],r); checks+=1
    return checks


def rf(x,t):
    return product_frac(x+i for i in range(t))


def product_frac(it):
    v=F(1)
    for x in it: v*=x
    return v


def binomial(ps,t,beta=None):
    if beta is None:
        return [[F(comb(t,s),len(ps))*q**s*(1-q)**(t-s) for q in ps]
                for s in range(t+1)]
    return [[F(comb(t,s),len(ps))*rf(beta*q,s)*rf(beta*(1-q),t-s)/rf(beta,t)
             for q in ps] for s in range(t+1)]


def bernoulli_tests():
    n=5
    qs=[F(i+1,7) for i in range(n)]
    cases=0
    for beta in (None,F(9),F(11,3)):
        for t in (1,2,3,5,8):
            W=binomial(qs,t,beta)
            local_prob(n,n,W)
            for r in range(1,5):
                check_interval(W,r)
                assert best(W,r)==sum(top(w,r) for w in W)
                cases+=1
    return cases


def adaptive_tests():
    n=5
    for t in range(1,6):
        histories=[]
        def descend(pref,ww):
            if len(pref)==t:
                histories.append(ww)
                return
            b=2 if sum(pref)%2 else 3
            c=F(2,3) if pref[-1:]==(1,) else F(3,7)
            z=[c*b**(i-2) if i>=2 else c/F(b)**(2-i) for i in range(n)]
            for y in (0,1):
                descend(pref+(y,),
                        [w*(v if y else 1)/(1+v) for w,v in zip(ww,z)])
        descend((),[F(1,n)]*n)
        local_prob(n,n,histories)
        for r in (1,2,3):
            check_interval(histories,r)
            assert best(histories,r)==sum(top(w,r) for w in histories)
    return dict(contexts=5,budgets=15)


def prioritized_palette(sets,p,k):
    root=frozenset(range(len(p))); by=defaultdict(list)
    for a in sets:
        if a==root:
            continue
        par=min((b for b in sets if a<b),key=len)
        by[par].append(a)
    def order(B):
        return sorted(B,key=lambda x:(-p[x],x))
    def rec(B):
        if len(B)==1:
            return {next(iter(B)):0}
        active={x:j for j,x in enumerate(order(B)[:k])}
        out={}
        for C in by[B]:
            labels=rec(C)
            wanted={labels[x]:active[x] for x in C&active.keys()}
            assert len(wanted)==len(C&active.keys())
            wc=set(wanted.values())
            for a,b in zip((j for j in range(k) if j not in wanted),
                           (j for j in range(k) if j not in wc)):
                wanted[a]=b
            out.update({x:wanted[t] for x,t in labels.items()})
        assert set(out)==set(B)
        return out
    return [rec(root)[i] for i in range(len(p))]


def car_and_false_reports():
    n=6
    p=[F(i,29) for i in [9,2,7,1,6,4]]
    node=lambda *ids:frozenset(ids)
    blocks=[node(0,1,2),node(3,4),node(5)]
    sub=[node(0,2),node(1),node(3),node(4),node(5)]
    root=node(*range(n))
    leaves=[node(i) for i in range(n)]
    levels=[[root],blocks,sub,leaves]
    sets=set(a for level in levels for a in level)
    W=[]
    for z,lvl in zip([F(1,5),F(1,4),F(1,20),F(1,2)],levels):
        W+=[[p[x]*z*(x in B) for x in range(n)] for B in lvl]
    assert all(sum(W[j][i] for j in range(len(W)))==p[i] for i in range(n))
    for k in range(1,5):
        c=prioritized_palette(sets,p,k)
        assert all(row(w,c,k)==top(w,k) for w in W)
        assert best(W,k)==sum(top(w,k) for w in W)
    U=[]
    n=8
    for o in range(n):
        W0=[F(7,30) if x==o else F(5,30) if (x//2)==(o//2) else
            F(3,30) if (x//4)==(o//4) else F(3,30) for x in range(n)]
        assert sum(W0)==1 and min(W0)>0
        for B in [frozenset(range(n)),frozenset(range(4)),frozenset(range(4,8))]:
            U.append([w*(x in B)/16 for x,w in enumerate(W0)])
    local_prob(n,n,U)
    for k in range(1,n+1):
        check_interval(U,k)
    return dict(car_budgets=4, strictly_wrong_report_rows=len(U))


def crossed():
    base=[[(3,2,1),(1,2,3)],[(2,3,1),(2,1,3)],[(3,1,2),(1,3,2)]]
    groups=[[[F(x,12) for x in w] for w in t] for t in base]
    for g in groups:
        local_prob(3,3,g)
        assert all(sorted(w)==[F(1,12),F(1,6),F(1,4)] for w in g)
        assert best(g,2)==F(5,6)
    casesA=[groups[0]]*3
    casesB=groups
    scores=[]
    for cases in (casesA,casesB):
        rows=[]
        for c in product(range(2),repeat=3):
            rows.append([sum(row(w,c,2) for w in g) for g in cases])
        A=max(sum(r)/3 for r in rows)
        C=max(min(r) for r in rows)
        scores.append([str(A),str(C)])
    assert scores==[["5/6","5/6"],["7/9","3/4"]]
    return dict(average_and_deterministic_worst=scores)


def maxcut_reduction():
    n=4; r=2; N=n+r; a=F(1,16)
    L=[[(0,1),(1,2),(2,3)],[(0,1),(1,2),(0,2)]]
    zz=[]
    for g in L:
        groups=[]
        for e in g:
            K=[F(1,2)+a*(N-2) if x in e else F(1,2)-2*a for x in range(N)]
            w=[[p/N for p in K],[(1-p)/N for p in K]]
            local_prob(N,N,w); groups.append(w)
        cut=max(sum(c[i]!=c[j] for i,j in g) for c in product(range(r),repeat=n))
        scores=[[sum(row(w,c,r) for w in Q) for Q in groups]
                for c in product(range(r),repeat=N)]
        A=max(sum(x)/len(g) for x in scores); B=max(min(x) for x in scores)
        assert A==F(r,N)+a*(1+F(cut,len(g)))
        assert B==F(r,N)+a*(2 if cut==len(g) else 1)
        zz.append([cut,str(A),str(B)])
    return zz


def correlated_ceiling():
    # Alpha,beta = (1,3),(2,2),(3,1); all densities are quadratic.
    points=[F(),F(1,3),F(1,2),F(2,3),F(1)]
    density=(lambda u:3*(1-u)**2,lambda u:6*u*(1-u),lambda u:3*u*u)
    cdf=(lambda u:3*u-3*u*u+u**3,lambda u:3*u*u-2*u**3,lambda u:u**3)
    ceiling=[]
    for r in range(1,4):
        g=F()
        for a,b in zip(points,points[1:]):
            z=(a+b)/2
            indices=sorted(range(3),key=lambda i:-density[i](z))[:r]
            g+=sum(cdf[i](b)-cdf[i](a) for i in indices)/3
        ceiling.append(g)
    assert ceiling==[F(17,27),F(11,12),F(1)]
    ps=[F(1,4),F(1,2),F(3,4)]
    assert binomial(ps,1)==binomial(ps,1,F(4))
    values={}
    for t in (1,2,4,8,16,32,64):
        W=binomial(ps,t,F(4))
        M=binomial(ps,t)
        a=[sum(top(w,r) for w in W) for r in range(1,4)]
        b=[sum(top(w,r) for w in M) for r in range(1,4)]
        assert all(x<=y for x,y in zip(a,ceiling))
        if t<=8:
            values[str(t)]=[[str(x) for x in row] for row in (a,b)]
        if t==64:
            assert b[0]>F(19,20)>a[1]
    values["genie"]=[str(x) for x in ceiling]
    return values


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(dict(conditional_layer_checks=integer_interval_tests(),
                          noisy_bernoulli_brute=bernoulli_tests(), adaptive=adaptive_tests(),
                          hierarchy=car_and_false_reports(), crossed=crossed(),
                          graph_reduction=maxcut_reduction(), shared_noise=correlated_ceiling()),
                     indent=2,sort_keys=True))
