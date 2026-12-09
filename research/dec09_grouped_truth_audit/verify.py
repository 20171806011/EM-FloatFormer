#!/usr/bin/env python3
"""Exact finite parent-audit and source-response checks."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb


def power(p,q,a):
    return sum((p if i else 1-p)*(q if j else 1-q)*a[2*i+j]
               for i,j in product(range(2),repeat=2))


def monotone2(a):
    return a[0]<=min(a[1],a[2]) and max(a[1],a[2])<=a[3]


def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0


def hyper(d,K,q):
    return tuple(F(choose(K,t)*choose(d-K,q-t),choose(d,q)) for t in range(q+1))


def critical(d,K,q,alpha):
    row=hyper(d,K,q)
    return next(t for t in range(q+2) if sum(row[t:])<=alpha)


def finite_gates():
    # Exhaust every monotone deterministic count gate, not merely conjunctions.
    checked=0
    alpha=F(1,4)
    for d,e in product(range(2,6),repeat=2):
        for q,r in product(range(1,min(2,d)+1),range(1,min(2,e)+1)):
            x0,y0=d//2,e//2
            unsafe=((hyper(d,x0,q),hyper(e,e,r)),(hyper(d,d,q),hyper(e,y0,r)))
            grid=list(product(range(q+1),range(r+1)))
            forced=[int(x>=critical(d,x0,q,alpha) and y>=critical(e,y0,r,alpha))
                    for x,y in grid]
            for bits in product((0,1),repeat=len(grid)):
                show=dict(zip(grid,bits))
                if any(show[x,y]>show[x+1,y] for x,y in grid if x<q):
                    continue
                if any(show[x,y]>show[x,y+1] for x,y in grid if y<r):
                    continue
                size=max(sum(a[x]*b[y]*show[x,y] for x,y in grid) for a,b in unsafe)
                if size<=alpha:
                    assert all(t<=s for t,s in zip(bits,forced))
                checked+=1
    return checked


def ratio_interval(a,b,G):
    if a+b==0:
        return F(0),F(1)
    return max(a,a/(a+G*b)),min(1-b,G*a/(G*a+b))


def possible_resp(a,b,p,G):
    if p==0:
        return a==0 # the hypothetical absent-class propensity can equal the other
    if p==1:
        return b==0
    pp,pm=a/p,b/(1-p)
    return max(pp,pm)<=1 and pp<=G*pm and pm<=G*pp


def main():
    alpha=F(1,4)
    ps=tuple(F(k,4) for k in range(5))
    unsafe=[(k,l) for k,l in product(ps,repeat=2) if min(k,l)<=F(1,2)]
    safe=list(product((F(3,4),F(1)),repeat=2))
    best_mon_det=best_mon=best_gen=F(0)
    for a in product(ps,repeat=4):
        size=max(power(k,l,a) for k,l in unsafe)
        if size<=alpha:
            worst_safe=min(power(k,l,a) for k,l in safe)
            best_gen=max(best_gen,worst_safe)
            if monotone2(a):
                best_mon=max(best_mon,worst_safe)
                if set(a)<={0,1}:
                    best_mon_det=max(best_mon_det,worst_safe)
    assert (best_mon_det,best_mon,best_gen)==(F(0),F(9,32),F(19,64))
    for a,size,worst_safe in (((0,0,0,F(1,4)),F(1,8),F(9,64)),
                              ((0,0,0,F(1,2)),alpha,F(9,32)),
                              ((F(1,4),0,0,F(1,2)),alpha,F(19,64))):
        assert max(power(k,l,a) for k,l in unsafe)==size
        assert min(power(k,l,a) for k,l in safe)==worst_safe
    print("two parents, one audit each: worst unsafe size / minimum safe power")
    print("independent local alpha-approved ties: 1/8 / 9/64")
    print("shared tie coin, exact monotone optimum: 1/4 / 9/32")
    print("unrestricted exact optimum: 1/4 / 19/64 (includes release chance on both negatives)")
    print(f"deterministic count-gate dominance: {finite_gates()} exact monotone rules")

    q1_exact=0
    for G in range(2,6):
        for p1 in (F(3,4),F(7,8)):
            weights=[F(comb(G,k))*p1**k*(1-p1)**(G-k) for k in range(G+1)]
            for level in (F(1,8),F(1,4),F(3,8)):
                fspace=combinations_with_replacement([F(j,8) for j in range(9)],G+1)
                feasible=[sum(w*x for w,x in zip(weights,a))
                          for a in fspace if (a[-1]+a[-2])/2<=level]
                assert max(feasible)==max(level,2*level*p1**G)
                q1_exact+=1
    print(f"{q1_exact} symmetric one-audit monotone optima at several group counts and levels")

    ratio_checks=0
    for n in range(1,19):
        for aa in range(n+1):
            for bb in range(n-aa+1):
                a,b=F(aa,n),F(bb,n)
                for G in (1,2,3,5):
                    lo,hi=ratio_interval(a,b,G)
                    for k in range(n+1):
                        p=F(k,n)
                        assert possible_resp(a,b,p,G)==(lo<=p<=hi)
                        ratio_checks+=1
    low=[i in (0,1,2,6) for i in range(12)]
    high=[i in (0,1,2,6,7,8,9,10) for i in range(12)]
    observe=lambda world,i: world[i] if i<6 else None
    calls=0
    for quota in range(13):
        for ids in combinations(range(12),quota):
            assert tuple(observe(low,i) for i in ids)==tuple(observe(high,i) for i in ids)
            calls+=1
    assert ratio_interval(F(1,4),F(1,4),2)==(F(1,3),F(2,3))
    print(f"{ratio_checks} exact risk-ratio completions including zero deliveries; {calls} same-ID revealed-subset checks")
    print("all checks passed; no model, receiver or live release used")


if __name__=="__main__":
    main()
