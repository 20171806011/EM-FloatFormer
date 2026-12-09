#!/usr/bin/env python3
"""Exact independent normalized-Bayes recursion and per-world policy replay."""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import product
from math import comb

m=Q(1,4)
p=(1+m)/2


def A(j):
    u,v=p**j,(1-p)**j
    return (u-v)/(u+v)


def repeat(j):
    return (1+m*A(j))/2


@lru_cache(None)
def best(n, pool_a, pool_b, i, j, gate=None):
    if n==0 or pool_a+pool_b==0:
        x=A(i)*A(j)
        return x if gate is None else Q(x>=gate)
    cand=[]
    if pool_a:
        q=repeat(i)
        cand.append(q*best(n-1,pool_a-1,pool_b,i+1,j,gate)
                     +(1-q)*best(n-1,pool_a-1,pool_b,abs(i-1),j,gate))
    if pool_b:
        q=repeat(j)
        cand.append(q*best(n-1,pool_a,pool_b-1,i,j+1,gate)
                     +(1-q)*best(n-1,pool_a,pool_b-1,i,abs(j-1),gate))
    return max(cand)


def majority(n):
    return sum(Q(comb(n,k))*p**k*(1-p)**(n-k)*
               (1 if 2*k>n else Q(1,2) if 2*k==n else 0)
               for k in range(n+1))


def probability(labels,sigma):
    return p**sum(z==sigma for z in labels)*(1-p)**sum(z!=sigma for z in labels)


def resolved(obs):
    return (sum(obs)>0)-(sum(obs)<0)


def actual_path(a,b):
    assert len(a)==len(b)==3
    return (a[:2],b) if a[0]==a[1] else (a,b[:2])


def replay_policy():
    gamma=Q(7,20)
    for s,t in product((-1,1),repeat=2):
        correct=Q(0)
        for z in product((-1,1),repeat=6):
            a,b=z[:3],z[3:]
            na,nb=actual_path(a,b)
            pred=resolved(na)*resolved(nb)
            if not pred:
                ok=Q(1,2)
            else:
                ok=Q(pred==s*t)
            correct+=probability(a,s)*probability(b,t)*ok
        assert correct==Q(287,512)

        # Unconditional coverage and error when the fixed 2+3
        # unanimous-only gate reports a certified route.
        issued=bad=Q(0)
        for z in product((-1,1),repeat=5):
            a,b=z[:2],z[2:]
            if (1-A(abs(sum(a)))*A(abs(sum(b))))/2>gamma:
                continue
            w=probability(a,s)*probability(b,t)
            issued+=w
            if resolved(a)*resolved(b)!=s*t:
                bad+=w
        assert issued==Q(323,2048) and bad/issued==Q(225,646)


def check_signal_model():
    r=Q(1,8)
    for alpha,beta in product((-m,m),repeat=2):
        u,v=r-(alpha+beta)/2,r-(alpha-beta)/2
        for a,b,c,d in product((-1,1),repeat=4):
            w=Q(3,32)*a+Q(1,32)*b+r*(c+d)+u*a*b*c+v*a*b*d
            assert -1<w<1
            if a==-b:
                # Q8 agreement/disagreement branch reliability is
                # read from the exact conditional posteriors.
                w2=Q(3,32)*a+Q(1,32)*b-r*(c+d)-u*a*b*c-v*a*b*d
                assert (w-w2)*c/2==(alpha if c==d else beta)


def main():
    check_signal_model()
    for n in range(2,6):
        opt=(1+best(n,n,n,0,0))/2
        fixed=max((1+(2*majority(i)-1)*(2*majority(n-i)-1))/2 for i in range(n+1))
        print(f"exact minimax route success with {n} labels: adaptive {opt}, fixed {fixed}")
    assert best(5,3,3,0,0)==Q(31,256)
    assert best(5,2,4,0,0)==Q(47,512)
    assert best(5,5,5,0,0,Q(3,10))==Q(323,2048)
    assert best(5,1,4,0,0,Q(3,10))==0
    assert max(A(i)*A(5-i) for i in range(6))==Q(98,323)
    replay_policy()
    print("five-label 35% posterior route-error gate: maximal coverage 323/2048, error 225/646 on certified paths")
    print("at most one agreeing opportunity: this gate issues no route; independent fresh labels: 5, not a raw row count")
    chance=lambda R: sum(Q(comb(R,x),2**R) for x in range(3,R-2))
    assert chance(11)<Q(19,20)<chance(12)==Q(1969,2048)
    print("12 independent disputed opportunities supply 3+3 candidates with probability 1969/2048")
    print("scope: exact synthetic independent adjudications; no captures, host trials or field conclusions")


if __name__=="__main__":
    main()
