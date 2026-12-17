"""Exact finite design replay; no detector, input archive, or instrument."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod, comb

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def exact_zero_count(a, L, m):
    return sum(prod(L-a[i] for i in I) for I in combinations(range(len(a)), m))

def risk(a, L, m):
    return Q(exact_zero_count(a, L, m), choose(len(a), m)*L**m)

def optimum(N, L, B, m):
    if m == 0:
        return Q(1)
    K,r = divmod(B,L)
    if m > N-K:  # includes K=N and positive m
        return Q(0)
    return Q(choose(N-K,m),choose(N,m))*(1-Q(r*m,L*(N-K)))

def clean_budget(N,L,m,alpha):
    return next(B for B in range(N*L+1) if optimum(N,L,B,m)<=alpha)

def spread_risk(N,L,B,m):
    # Exactly i event sites intersect the B singly-viewed windows.
    return sum(Q(choose(B,i)*choose(N-B,m-i),choose(N,m))
               *Q(L-1,L)**i for i in range(min(m,B)+1))

def broad_budget(N,L,m,alpha):
    return next(B for B in range(N+1) if spread_risk(N,L,B,m)<=alpha)

def main():
    configs=schedules=exchanges=masked=literal=0
    for N in range(1,7):
        for L in range(1,5):
            best={}
            for a in product(range(L+1),repeat=N):
                B=sum(a)
                schedules+=1
                for m in range(N+1):
                    z=exact_zero_count(a,L,m)
                    key=(B,m)
                    best[key]=min(best.get(key,z),z)
                    configs+=1
            for B in range(N+1):
                for m in range(N+1):
                    assert spread_risk(N,L,B,m)==risk((1,)*B+(0,)*(N-B),L,m)
            for (B,m),z in best.items():
                assert Q(z,choose(N,m)*L**m)==optimum(N,L,B,m), (N,L,B,m,z)
                K,r=divmod(B,L)
                pack=(L,)*K+((r,) if r else ())+(0,)*(N-K-bool(r))
                assert risk(pack,L,m)==optimum(N,L,B,m)
    for L in range(2,20):
        for a in range(1,L):
            for b in range(1,L):
                aa,bb=min(L,a+b),max(0,a+b-L)
                assert aa+bb==a+b
                assert 2*L-aa-bb==2*L-a-b
                assert (L-aa)*(L-bb)<(L-a)*(L-b)
                exchanges+=1
    # Exhaustively challenge the exact K=1, r=1, N=3, L=2
    # game on every actual placement/independent deterministic signal type.
    N,L,B,m=3,2,3,2
    choices=[tuple((i,l) for i,l in zip(I,typ))
             for I in combinations(range(N),m) for typ in product(range(L),repeat=m)]
    permitted=[set(s) for s in combinations(list(product(range(N),range(L))),B)]
    # The compact plan, randomizing the fully observed slot and partial slot
    # and port (all equiprobable).
    packed=[{(i,0),(i,1),(j,l)} for i,j,l in product(range(N),range(N),range(L)) if i!=j]
    for w in choices:
        assert Q(sum(not s.intersection(w) for s in packed),len(packed))==optimum(N,L,B,m)
        literal+=len(packed)
    for s in permitted:
        assert Q(sum(not s.intersection(w) for w in choices),len(choices))>=optimum(N,L,B,m)
        literal+=len(choices)
    # Mark U eyes as unqualified: a legal event type is completely unseen
    # across their entire available menu; spend there cannot help worst case.
    for QN in range(1,5):
        for U in range(4):
            for L in range(1,4):
                for B in range(QN*L+1):
                    for m in range(1,QN+U+1):
                        h=max(0,m-U)
                        attained=optimum(QN,L,B,h)
                        # Direct maximization over feasible numbers of events in U.
                        direct=max(optimum(QN,L,B,m-t)
                                   for t in range(max(0,m-QN),min(m,U)+1))
                        assert attained==direct
                        masked+=1
    for n in range(2,21):
        # With two missed slots and two reads: compact beats one view in each
        # of two distinct windows; both plans have the same mean audited hits.
        compact=risk((2,)+(0,)*(n-1),2,2)
        spread=risk((1,1)+(0,)*(n-2),2,2)
        assert compact==1-Q(2,n)
        assert spread-compact==Q(1,2*n*(n-1))
    N,L,m,alpha=120,2,12,Q(1,20)
    p,b=clean_budget(N,L,m,alpha),broad_budget(N,L,m,alpha)
    assert (p,b)==(51,53)
    print("exact synthetic; schedules",schedules,"schedule-event-count checks",configs)
    print("strict two-partial-slot exchanges",exchanges,"literal no-hit checks",literal,"unqualified-frame checks",masked)
    print("2 reads, 2 missed tiles, N=3: compact",optimum(3,2,2,2),"spread",risk((1,1,0),2,2))
    print("N=120, m>=12, L=2, alpha=1/20: minimum port-window reads",p,"vs spread-only",b)
    print("same 51 reads: compact",format(float(optimum(N,L,51,m)),'.9f'),
          "spread",format(float(spread_risk(N,L,51,m)),'.9f'))
    print("no real signals or labels consumed; endpoint/replay outputs are not a detector score")

if __name__=="__main__":
    main()
