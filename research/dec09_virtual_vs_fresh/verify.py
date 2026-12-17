#!/usr/bin/env python3
"""Exact old-code and fresh-observation fixtures using binary vectors."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb


def xor_sumsets(A,B):
    return {a^b for a in A for b in B}


def word_parity(x,q):
    return (x&q).bit_count()%2


def blockMasks(widths):
    masks=[]
    for n in widths:
        j=sum(t.bit_count() for t in masks)
        masks.append(((1<<n)-1)<<j)
    return masks


def span(generators):
    D={0}
    for w in generators: D|={d^w for d in D}
    return frozenset(D)


def stable_mask(q, W):
    return tuple(word_parity(q,w) for w in W)


def decision_oracle(n):
    coordinate_mask=[sum(1<<y for y in range(1<<n) if y>>j&1) for j in range(n)]
    parity_mask=[sum(1<<y for y in range(1<<n) if word_parity(y,q))
                 for q in range(1<<n)]
    @lru_cache(maxsize=None)
    def exact(Y, q, h):
        A=Y&parity_mask[q]
        if A==0 or A==Y: return True
        if h==0: return False
        for probe in coordinate_mask:
            if exact(Y&probe,q,h-1) and exact(Y&~probe,q,h-1):
                return True
        return False
    return exact


def observable_support(S, W):
    Y=set(x^w for x in S for w in W)
    return sum(1<<y for y in Y)


def selected_pair_queries(widths):
    W=blockMasks(widths)
    queries=[(q,tuple(g for g,m in enumerate(W) if word_parity(q,m)))
             for q in range(1<<sum(widths))]
    return [(q,s) for q,s in queries if len(s)==2]


def nonadaptive_linear_check_holder(widths):
    W=blockMasks(widths)
    menus=[]
    for q,sig in selected_pair_queries(widths):
        pivots=[tuple(1<<j for j in range(sum(widths)) if W[i]>>j&1) for i in sig]
        menus.append((q,sig,tuple(q^a^b for a,b in product(*pivots))))
    return menus


def nonlinear_atlas():
    total=0
    for widths,bits_expected in (((1,3),1),((1,1,2),1),((2,2),0)):
        n=sum(widths)
        W=span(blockMasks(widths))
        exact=decision_oracle(n)
        questions=nonadaptive_linear_check_holder(widths)
        optimum=0
        checked=0
        supports=tuple(observable_support([x],W) for x in range(1<<n))
        for mask in range(1,1<<(1<<n),2):
            S=tuple(x for x in range(1<<n) if mask>>x&1)
            Y=0
            for x in S: Y|=supports[x]
            D=span(S)
            for q,_,menus in questions:
                adaptive=exact(Y,q,2)
                fixed=any(all(word_parity(x,r)==0 for x in D) for r in menus)
                assert adaptive==fixed
                checked+=1
            if all(exact(Y,q,2) for q,_,_ in questions):
                optimum=max(optimum,len(S))
        assert optimum==1<<(n-bits_expected)
        total+=checked
        print(f"widths={widths}: all 32768 arbitrary anchored cache cells; max cell {optimum}, exact old bits {bits_expected}")
    print(f"{total} arbitrary-cell/late-query direct adaptive-decision comparisons")


def all_subspaces(n):
    initial=frozenset([0])
    U={initial}
    queue=[initial]
    for D in queue:
        for x in range(1,1<<n):
            if x in D: continue
            E=frozenset(D | {d^x for d in D})
            if E not in U:
                U.add(E)
                queue.append(E)
    return queue


def finite_three_groups():
    widths=(2,2,2)
    W=span(blockMasks(widths))
    exact=decision_oracle(sum(widths))
    q=nonadaptive_linear_check_holder(widths)
    optimum=0
    all_D=all_subspaces(sum(widths))
    count=0
    for D in all_D:
        Y=observable_support(D,W)
        for mask,_,menus in q:
            fixed=any(all(not word_parity(x,r) for x in D) for r in menus)
            assert fixed==exact(Y,mask,2)
            assert not exact(Y,mask,1)
            count+=1
        if all(exact(Y,mask,2) for mask,_,_ in q):
            optimum=max(optimum,len(D))
    assert optimum==32
    print(f"(2,2,2): {len(all_D)} complete linear subspaces; {count} direct adaptive/fixed checks, max cell 32 and 1 old bit")


def tiny_packing():
    halfs=[frozenset(s) for s in combinations(range(8),4)]
    complement=lambda A:frozenset(set(range(8))-A)
    orbit=lambda A:frozenset(frozenset(a^b for a in A) for b in range(8))
    classes={orbit(A) for A in halfs}
    assert len(halfs)==70 and len(classes)==14
    sizes=sorted(len(cls) for cls in classes)
    assert sizes==[2]*7+[8]*7
    for A,B in product(halfs,repeat=2):
        assert complement(A) in orbit(A)
        explicit=len(xor_sumsets(A,B))==8
        assert explicit==(orbit(A)!=orbit(B))
    print("F2^3 half-alphabet: all 4900 pairs, exactly 14 compatible translation classes")

    def gf_mul(a,b,k,poly):
        w=0
        while b:
            if b&1: w^=a
            a<<=1
            if a>>k: a^=poly
            b>>=1
        return w
    for k,poly,h in ((1,0b11,2),(2,0b111,2),(2,0b111,3),(3,0b1011,3)):
        f=1<<k
        points=[]
        for a in range(f):
            powers=[1]
            while len(powers)<h:
                powers.append(gf_mul(powers[-1],a,k,poly))
            points.append({sum(gf_mul(u,v,k,poly)<<(k*i) for i,v in enumerate(powers))
                           for u in range(f)})
        if h==2:
            points.append({u<<k for u in range(f)})
        start=0
        for c in combinations(points,h):
            sums={0}
            for A in c:
                sums=xor_sumsets(sums,A)
            assert sums==set(range(1<<(k*h)))
            start+=1
        if h==2:
            diff=[xor_sumsets(A,A)-{0} for A in points]
            assert all(len(A)==f-1 for A in diff)
            assert all(A.isdisjoint(B) for A,B in combinations(diff,2))
            assert len(set.union(*diff))==(f*f-1)
        print(f"q={f}, h={h}: {len(points)} pilot blocks, {start} full sumsets in dimension {h*k}")


def correlation_case():
    widths=(2,2,2)
    masks=blockMasks(widths)
    D=span(masks)
    n=sum(widths)
    def predicted(x):
        return x^sum(w for w in masks if word_parity(x,w))
    assert len({predicted(x) for x in range(1<<n)})==1<<n
    for x in range(1<<n):
        assert predicted(predicted(x))==x
        assert all(predicted(x^d)^predicted(x)==d for d in D)
    count=0
    for h in range(1,10):
        for p in (F(1,16),F(1,4),F(1,2)):
            odd=sum(comb(h,j)*(p**j)*((1-p)**(h-j)) for j in range(1,h+1,2))
            assert odd==(1-(1-2*p)**h)/2
            assert odd<=F(1,2)
            count+=1
    print(f"old-dependent forecast is an involution; {count} exact virtual no-read risk formulas")


if __name__=="__main__":
    nonlinear_atlas()
    finite_three_groups()
    tiny_packing()
    correlation_case()

