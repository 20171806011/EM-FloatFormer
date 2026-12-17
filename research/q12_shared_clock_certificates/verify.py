#!/usr/bin/env python3
"""Exact closed integer intervals; no network, float, RF samples or third-party deps."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter

# An input row (a,b,c,e,want) says shifted source [a,b]+d and independent
# reference [c,e] should overlap (True) or should not overlap (False).
def translate(rows):
    if any(a>b or c>e or type(want) is not bool for a,b,c,e,want in rows):
        raise ValueError("invalid citation")
    return [(c-b,e-a,w) for a,b,c,e,w in rows]

def bounds(D, hits, T):
    return (max([D[0]]+[T[i][0] for i in hits]),
            min([D[1]]+[T[i][1] for i in hits]))

def cover(l,r,misses,T):
    """Return a cover plus packing pivots, or one unexcluded offset."""
    chosen=[]; piv=[]; x=l
    while x<=r:
        elig=[i for i in misses if T[i][0]<=x<=T[i][1]]
        if not elig: return None,None,x
        i=max(elig,key=lambda i:(T[i][1],-i))
        chosen.append(i); piv.append(x)
        x=T[i][1]+1
    return chosen,piv,None

def audit(D,rows):
    if D[0]>D[1]: return ("invalid_calibration",None,None,None)
    T=translate(rows)
    P=[i for i,t in enumerate(T) if t[2]]
    N=[i for i,t in enumerate(T) if not t[2]]
    l,r=bounds(D,P,T)
    _,_,support=cover(l,r,N,T)
    # A single failed row suffices as a counter-world.
    counter=None
    for a,b,w in T:
        if w:
            if D[0]<a or D[0]>b: counter=D[0]; break
            if D[1]<a or D[1]>b: counter=D[1]; break
        elif max(D[0],a)<=min(D[1],b):
            counter=max(D[0],a); break
    if support is not None:
        return ("identified_true" if counter is None else "ambiguous",support,counter,None)
    best=None
    for k in range(min(2,len(P))+1):
        for Q in combinations(P,k):
            ll,rr=bounds(D,Q,T)
            C,W,uncovered=cover(ll,rr,N,T)
            if uncovered is not None: continue
            assert len(C)==len(W) and all(sum(a<=p<=b for p in W)<=1
                       for a,b,w in (T[i] for i in N))
            cand=tuple(sorted(Q+tuple(C)))
            if best is None or (len(cand),cand)<(len(best),best): best=cand
    assert best is not None
    return "identified_false",None,counter,best

def match(row,d):
    a,b,c,e,w=row
    return (max(a+d,c)<=min(b+d,e))==w

def test(D,rows):
    status,s,c,k=audit(D,rows)
    if D[0]>D[1]:
        assert (status,s,c,k)==("invalid_calibration",None,None,None)
        return status
    Ds=range(D[0],D[1]+1)
    sat=[d for d in Ds if all(match(x,d) for x in rows)]
    exp="identified_false" if not sat else "identified_true" if len(sat)==len(Ds) else "ambiguous"
    assert exp==status
    assert (s is None)==(not sat) and (s is None or s in sat)
    assert (c is None)==(len(sat)==len(Ds)) and (c is None or (c in Ds and c not in sat))
    if not sat:
        assert not any(all(match(rows[i],d) for i in k) for d in Ds)
        for j in range(len(k)):
            assert all(any(all(match(rows[i],d) for i in J) for d in Ds)
                       for J in combinations(range(len(rows)),j))
    else: assert k is None
    return status

def realize(spec):
    # Distinct non-overlapping source timestamps; can shift everything positive.
    return [(100+17*i,100+17*i,100+17*i+l,100+17*i+u,w) for i,(l,u,w) in enumerate(spec)]

def run():
    c=Counter()
    for m in range(1,5):
        ts=[(a,b,w) for a in range(m) for b in range(a,m) for w in (False,True)]
        for n in range(5):
            for family in combinations_with_replacement(ts,n):
                c[test((0,m-1),realize(family))]+=1
    print("canonical signed reports through four rows and four offset ticks:",dict(sorted(c.items())))
    e=Counter()
    ordinary=[(a,b,c,d,w) for a in range(3) for b in range(a,3)
              for c in range(3) for d in range(c,3) for w in (False,True)]
    for rows in product(ordinary,repeat=2):
        e[test((-1,1),rows)]+=1
    print("ordered physical non-point/point source and reference pairs:",dict(sorted(e.items())))
    for n in range(2,11):
        R=realize([(i,i,False) for i in range(n)])
        assert test((0,n-1),R)=="identified_false" and len(audit((0,n-1),R)[3])==n
    print("irredundant negative singleton covers: n=2,...,10")
    z=realize([(0,0,True),(1,1,True)])
    assert test((0,1),z)=="identified_false" and audit((0,1),z)[3]==(0,1)
    for row in z: assert test((0,1),[row])=="ambiguous"
    assert test((3,2),[])=="invalid_calibration"
    assert test((-3,3),[])=="identified_true"
    # Equal pair feasibility even though global inconsistency.
    n3=realize([(i,i,False) for i in range(3)])
    print("three negative citations, all pairs feasible:",audit((0,2),n3))
    mixed=realize([(2,7,True),(4,9,True),(4,5,False),(6,7,False)])
    assert test((0,10),mixed)=="identified_false" and len(audit((0,10),mixed)[3])==4
    print("mixed true/false receipt, smallest conflicting subset:",audit((0,10),mixed)[3])
    # No range enumeration in the decision/certificate code.
    big=10**120
    assert audit((-big,big),realize([(-big,-1,False),(0,big,False)]))[3]==(0,1)
    print("Large-span stress: endpoint arithmetic only; no grid expansion (D = +/-10^120).")
if __name__=="__main__": run()
