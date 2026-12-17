#!/usr/bin/env python3
"""Independent integer tests; no previous controller-table search."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json

if not __debug__:
    raise RuntimeError("Assertions required")

CANON=(0,0,1,1,2,2,3,3)


def valid(pairs,N,k,table):
    # Each input label contributes all parent indices in its actual set.
    # To test a maximum distance, min and max suffice even with holes.
    c=[(3*N+1,-1)]*4
    for a,j in enumerate(table):
        off=N if a>=4 else 0
        u,v=pairs[a%4]
        lo,hi=c[j]
        new=(min(lo,u+off),max(hi,v+off))
        if new[1]-new[0]>=2*k:
            return False
        c[j]=new
    return True


def mesh(N,k):
    # Rename parents at 0,k,N-k,N. Rename children at
    # L(0),L(N-k),H(k),H(N). Gaps >= k,2k respectively.
    assert 3*k<=N and N<4*k
    marks=(0,k,N-k,N)
    anchors=tuple((i,i) for i in marks)
    child=(0,N-k,N+k,2*N)
    assert all(y-x>=2*k for x,y in zip(child,child[1:]))
    # Other four entries of the actual L,H maps are free. A,B resets
    # follow by distance and do not enter this search.
    possible=[(0,b,1,d,e,2,g,3) for b,d,e,g in product(range(4),repeat=4)]
    possible=[v for v in possible if valid(anchors,N,k,v)]
    assert CANON in possible
    choices=[[j for j,y in enumerate(marks) if abs(x-y)<k] for x in range(N+1)]
    assert all(choices)
    count=Counter()
    first={}
    def visit(i,pairs,lab,unordered):
        if i==N+1:
            count['parent_labelings']+=1
            count['nonmonotone_parents']+=int(unordered)
            for table in possible:
                count['full_map_checks']+=1
                if valid(pairs,N,k,table):
                    count['survivors']+=1
                    if unordered:
                        count['nonmonotone_survivors']+=1
                    first.setdefault(table,''.join(map(str,lab)))
            return
        for j in choices[i]:
            u,v=pairs[j]
            r=(min(i,u),max(i,v))
            if r[1]-r[0]>=k:
                continue
            bad=unordered or (bool(lab) and j<lab[-1])
            visit(i+1,pairs[:j]+(r,)+pairs[j+1:],lab+(j,),bad)
    visit(0,anchors,(),False)
    if 3*k<N:
        assert set(first)=={CANON},(N,k,first)
    return count,first


def finite():
    counts=Counter()
    samples=[]
    for N in range(1,33):
        for k in range(1,(N-1)//3+1):
            if 4*k<=N:
                counts['empty_by_parent_capacity']+=1
                continue
            c,m=mesh(N,k)
            counts.update(c)
            counts['eligible_meshes']+=1
            if N in {8,16,32}:
                samples.append([N,k,dict(c)])
    counts['boundary_distinct_maps']=0
    c,m=mesh(3,1)
    off=next(v for v in m if v!=CANON)
    counts['boundary_distinct_maps']=len(m)
    return dict(total=counts,dyadic_examples=samples,
        normalized_unique_map=CANON,
        sharp_finite_control=dict(N=3,k=1,noncanonical_map=off,parents=m[off],
            remark='not a dyadic grid, illustrates why 3k<N cannot be weakened in this finite lemma'))


def walk():
    # All 4-letter histories at depths 0..7, common denominator 256.
    pairs=set()
    totals=Counter()
    seen_by_depth=[]
    for t in range(8):
        by_x={}
        for word in product(range(4),repeat=t):
            i=128
            j=2
            early=2
            for s,a in enumerate(word):
                i=(0,256,i//2,128+i//2)[a]
                j=(0,3,j//2,2+j//2)[a]
                early=((0,3,0,3) if s==0 else (0,3,early//2,2+early//2))[a]
            assert 64*j<=i<=64*(j+1)
            assert 64*early<=i<=64*(early+1)
            totals['histories']+=1
            totals['early_vs_standard']+=int(early!=j)
            pairs.add((i,j))
            by_x.setdefault(i,set()).add(j)
        if t>=3:
            assert all(by_x[64*v]=={v-1,v} for v in range(1,4))
        seen_by_depth.append(len(by_x))
    # With this nonstandard first move, L coalesces with A and H with B;
    # no rank at that first step can satisfy the canonical specification.
    assert all(not (j//2==0 and 2+j//2==3) for j in range(4))
    return sorted(pairs),dict(totals,posterior_counts=seen_by_depth)


def frontier(pairs):
    out=[]
    count=0
    for i in range(24):
        r=F(1,8)+F(i,576)
        assert r<F(1,6)
        low,high=F(1,2)-2*r,(1-2*r)/3
        for j in range(11):
            M=low+(high-low)*F(j,10)
            D=(1-2*r-M)/2
            y=(r,(1-M)/2,(1+M)/2,1-r)
            assert M+2*D==1-2*r and M>=low and D>=high
            assert max(abs(y[u]-F(x,256)) for x,u in pairs)==r
            gap=[max(y[u] for x,u in pairs if x==64*j)-min(y[u] for x,u in pairs if x==64*j)
                 for j in range(1,4)]
            assert gap==[D,M,D]
            assert M>0 and D>0
            if i>0:
                assert low+2*high<1-2*r
            if i in (0,12,23) and j in (0,5,10):
                out.append([str(z/4) for z in (r,M,D)])
            count+=1
    return dict(points=count,examples_probability_e_M_D=out)


def two():
    # Counterexample to extrapolating rigid pair-merging to two labels:
    # parity-0 low iff x<1/3; parity-1 low iff x<2/3.
    N,k=16,15
    for t in range(2):
        p=[int(3*i>=(1+t)*N) for i in range(N+1)]
        c=[int(3*i>=(2-t)*2*N) for i in range(2*N+1)]
        for i,j in enumerate(p):
            assert c[i]==(j if t else 0)
            assert c[N+i]==(1 if t else j)
        for a,d in ((p,k),(c,2*k)):
            for j in range(2):
                inds=[i for i,v in enumerate(a) if v==j]
                assert max(inds)-min(inds)<d
        assert c[N]==(1 if t else 0)
    return dict(N=N,k=k,parities_checked=2,distinct_midpoint_required=False)


if __name__=='__main__':
    pairs,walks=walk()
    print(json.dumps(dict(finite=finite(),words=walks,frontier=frontier(pairs),
        two_label_control=two()),sort_keys=True,indent=2))
