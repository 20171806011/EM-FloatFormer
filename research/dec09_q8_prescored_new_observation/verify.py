#!/usr/bin/env python3
"""Exact matched truth panels and discrete Bayes decisions; no field data."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations,product

SIGNS=(-1,1)
STATES=list(product(SIGNS,repeat=5))


def world(u,v):
    return {(y,a,b,c,d):32+y*(3*a+b+4*(c+d)+u*a*b*c+v*a*b*d)
            for y,a,b,c,d in STATES}


def project(W,keys,keep=lambda x:True):
    out=Counter()
    for x,n in W.items():
        if keep(x):
            out[tuple(x[i] for i in keys)]+=n
    return out


def cond(W,keep,score):
    return Q(sum(n*score(x) for x,n in W.items() if keep(x)),
             sum(n for x,n in W.items() if keep(x)))


def disputed_metrics(W,a,i):
    def in_old(x):
        return (x[1],x[2])==(a,-a)
    baseline=cond(W,in_old,lambda x:x[0]==a)
    frozen=cond(W,in_old,lambda x:x[0]==x[i])
    def group_pred(q):
        keep=lambda x:in_old(x) and x[i]==q
        prior=cond(W,keep,lambda x:x[0]==a)
        return a if prior>=Q(1,2) else -a
    guess={q:group_pred(q) for q in SIGNS}
    actual=cond(W,in_old,lambda x:x[0]==guess[x[i]])
    flip=cond(W,in_old,lambda x:guess[x[i]]!=a)
    return baseline,frozen,actual,flip


def branch_metrics(W,a):
    flag=lambda x:(x[1],x[2])==(a,-a)
    agree=lambda x:flag(x) and x[3]==x[4]
    disagree=lambda x:flag(x) and x[3]!=x[4]
    assert cond(W,flag,lambda x:x[3]==x[4])==Q(1,2)
    return cond(W,agree,lambda x:x[0]*x[3]),cond(W,disagree,lambda x:x[0]*x[3])


def main():
    X,Z,S=world(4,-4),world(12,4),world(-4,4)
    for W in (X,Z,S):
        assert sum(W.values())==1024 and min(W.values())>0
        assert all(W[x]==W[tuple(-v for v in x)] for x in STATES)
        assert all(sum(n for x,n in W.items() if x[0]==y)==512 for y in SIGNS)
        # Signal-independent parent noise vector E_i = Y R_i.
        joint=Counter()
        for x,n in W.items():
            y=x[0]
            joint[y,tuple(y*b for b in x[1:])]+=n
        assert all(joint[1,e]==joint[-1,e] for e in product(SIGNS,repeat=4))
    assert project(X,(1,2,3,4))==project(Z,(1,2,3,4))==project(S,(1,2,3,4))
    assert set(project(X,(1,2,3,4)).values())=={64}
    for a,b in combinations(range(1,5),2):
        assert project(X,(0,a,b))==project(Z,(0,a,b))==project(S,(0,a,b))
    keep_only_different=lambda x:x[3]!=x[4]
    keep_only_same=lambda x:x[3]==x[4]
    assert project(X,range(5),keep_only_different)==project(Z,range(5),keep_only_different)
    assert project(X,range(5),keep_only_same)==project(S,range(5),keep_only_same)
    print("three 1,024-count positive populations: complete unlabeled replay + all six truth/pair tables match")
    B=Q(17,32)
    expect=[((B,Q(1,2),B,Q(0)),(B,Q(5,8),Q(5,8),Q(1,2))),
            ((B,Q(3,8),Q(5,8),Q(1,2)),(B,Q(1,2),B,Q(0))),
            ((B,Q(5,8),Q(5,8),Q(1,2)),(B,Q(1,2),B,Q(0)))]
    expect_br=[(Q(1,4),-Q(1,4)),(-Q(1,4),-Q(1,4)),(Q(1,4),Q(1,4))]
    for j,W in enumerate((X,Z,S)):
        for a in SIGNS:
            r=tuple(disputed_metrics(W,a,i) for i in (3,4))
            assert r==expect[j]
            br=branch_metrics(W,a)
            assert br==expect_br[j]
            for i in (3,4):
                gain=(br[0]+(1 if i==3 else -1)*br[1])/2
                assert r[i-3][1]==(1+gain)/2
        frozen=tuple(str(c[1]) for c in expect[j])
        bayes=tuple(str(c[2]) for c in expect[j])
        flip=tuple(str(c[3]) for c in expect[j])
        print(f"world {j+1}: (agree,disagree)={tuple(map(str,expect_br[j]))}, frozen={frozen}, Bayes={bayes}, flips={flip}")
    print("W1/W2: every truth/disagreement detail agrees; W1/W3: every truth/agreement detail agrees")
    print("scope: exact synthetic stationary sign errors; reference truth evaluated only in the mathematical audit")


if __name__=="__main__":
    main()
