#!/usr/bin/env python3
"""Exhaustive finite certificates; independent of the controller."""
from functools import lru_cache
from itertools import combinations,product
from fractions import Fraction as Q
from collections import Counter
import json

def C(n): return n*(n-1)//2

def exposed(m,B):
    r=1<<(m-1)
    return Q(1) if (1<<B)>=r else Q((1<<B)-1,r)

def setscores(k):
    edges=list(combinations(range(k),2))
    indicators=[sum(1<<x for x in range(1<<k) if ((x>>a)^(x>>b))&1)
                  for a,b in edges]
    @lru_cache(None)
    def value(cell):
        cnt=0
        for mask in indicators:
            if (cell&mask) in (0,cell): cnt+=1
        mass=cell.bit_count()
        return mass*cnt,mass*(cnt==len(edges))
    return value

def partitions(n):
    # Canonical partitions with block names ordered by their least word.
    blocks=[]
    def go(h):
        if h==n:
            yield tuple(blocks)
            return
        bit=1<<h
        for j in range(len(blocks)):
            blocks[j]|=bit
            yield from go(h+1)
            blocks[j]^=bit
        blocks.append(bit)
        yield from go(h+1)
        blocks.pop()
    yield from go(0)

def full_check(k):
    v=setscores(k)
    buckets={B:[0,0] for B in range(k+1)}
    n=1<<k
    checked=0
    for cells in partitions(n):
        checked+=1
        val,exp=map(sum,zip(*(v(c) for c in cells)))
        for B in buckets:
            if len(cells)<=1<<B:
                buckets[B][0]=max(val,buckets[B][0])
                buckets[B][1]=max(exp,buckets[B][1])
    for B,(val,exp) in buckets.items():
        assert val==n*C(min(k,B+1))
        assert Q(exp,n)==exposed(k,B)
    return {'k':k,'partitions':checked,'max_answered_edge_word_pairs_by_B':buckets}

def two_labels_4():
    f=setscores(4)
    full=(1<<16)-1
    best=best_exposed=0
    for a in range(1,full+1,2):
        b=full^a
        p,q=f(a);r,s=f(b)
        best=max(best,p+r)
        best_exposed=max(best_exposed,q+s)
    assert best==16*C(2) and Q(best_exposed,16)==exposed(4,1)
    return {'k':4,'B':1,'partitions':32768,'optimal_oblivious_pair_word_count':best,
            'optimal_exposed_word_count':best_exposed}

def concave_supports():
    def slope(r): return Q((r+1)*(r-2),2)
    for B in range(17):
        p0=Q(1,2**B)
        z0=p0*C(B+1)
        m=(slope(B-1)+slope(B))/2 if B else slope(0)
        assert z0>=m*p0
        for r in range(65):
            p=Q(1,2**r)
            assert p*C(r+1)<=z0+m*(p-p0)
    return 17*65

def failure_worlds():
    A={(0,0):Q(9,10),(1,1):Q(1,10)}
    B={(0,0):Q(4,5),(1,0):Q(1,10),(0,1):Q(1,10)}
    logs=[]
    laws=[]
    for err in (A,B):
        y=Counter()
        individual=Counter()
        support=[set() for _ in range(4)]
        w=Q(0)
        for x in range(4):
            for (e0,e1),p in err.items():
                z=x^(e0+2*e1)
                y[z]+=p/4
                for i in range(2):
                    individual[i,(x>>i)&1,(z>>i)&1]+=p/4
                support[z].add((x&1)^((x>>1)&1))
                w+=Q(e0^e1,4)*p
        logs.append((y,individual))
        laws.append((w,[len(z) for z in support]))
    assert logs[0]==logs[1]
    assert laws==[(0,[1]*4),(Q(1,5),[2]*4)]
    return dict(equal_marginal_calibration=True,equal_joint_probe_log=True,
                parity_errors=[str(p) for p,_ in laws],
                conditional_truth_support_sizes=[s for _,s in laws])

def planned():
    a=Q(3,2)
    M=8
    vals=(a*3/(2*C(M)),a/(2*C(M)),a/2,(a/M)*exposed(M,3))
    assert vals==(Q(9,112),Q(3,112),Q(3,4),Q(21,2048))
    f=Q(1,4)*C(4)/C(3)
    assert f==Q(1,2) and 2*f*3==3 and f*3==Q(3,2)
    return {'one_group_coverages':list(map(str,vals)),
            'two_group_late_cost':'3','two_group_early_cost':'3/2'}

if __name__=='__main__':
    print(json.dumps(dict(exact_partitions=[full_check(k) for k in (2,3)]+[two_labels_4()],
         dyadic_support_inequalities=concave_supports(),failure_negative=failure_worlds(),
         prediction=planned()),indent=2,sort_keys=True))
