#!/usr/bin/env python3
"""Finite exact audits, not a proof by simulation. Integer arithmetic only."""
from collections import Counter
from fractions import Fraction
import json

if not __debug__:
    raise RuntimeError("This check requires assertions")


def move(q,j,a):
    # 0,1,2,3 = A, B, L, H
    return (0,q-1,j//2,(q+j)//2)[a]


def alt(t,j,a):
    return (0,1,j if t%2 else 0,1 if t%2 else j)[a]


def closed(q,j,i,d):
    # q cells, x=i/d. The label's report is (2j+1)/(2q) in x-units.
    assert 0<=j<q and abs(2*q*i-(2*j+1)*d)<=d


def cell(q,i,d):
    return min(q-1,(q*i)//d)


def history_audit(q):
    tied=q if q%2 else q-1
    by_time={}
    by_x={}
    counts=Counter()

    def visit(t,i,d,f,c,b):
        counts['histories']+=1
        assert 0<=i<=d
        closed(q,f,i,d)
        closed(q,cell(q,i,d),i,d)
        closed(tied,c,i,d)
        assert c==cell(tied,i,d)
        # Use one common denominator through depth six.
        key=i*(128//d)
        assert by_x.setdefault(key,c)==c
        if q==2:
            assert b==int(3*i>=(1+t%2)*d)
            assert abs(3*i-(1+b)*d)<=d
            assert by_time.setdefault((t,key),b)==b
        else:
            assert by_time.setdefault((t,key),c)==c
        if f!=cell(q,i,d):
            assert q%2==0 and 0<i<d and q*i%d==0
            counts['free_vs_upper_cell_mismatches']+=1
        if t==6: return
        for a,z in enumerate((0,2*d,i,d+i)):
            visit(t+1,z,2*d,move(q,f,a),move(tied,c,a),alt(t,b,a))
    visit(0,1,2,q//2,tied//2,1)
    assert counts['histories']==5461
    assert bool(counts['free_vs_upper_cell_mismatches'])==(q%2==0)
    bl=move(q,q-1,2)
    ah=move(q,0,3)
    assert (bl==ah)==(q%2==1)
    if q%2==0:
        assert bl+1==ah and cell(q,1,2)==ah
        assert Fraction(ah-bl,4*q)==Fraction(1,4*q)
    return counts


def finite_obstruction_audit():
    counts=Counter()
    sample=[]
    for q in range(4,65,2):
        m=q-1
        h=(m-1)//2
        for n in range(13):
            N=2**n
            k=(N-1)//m
            if not k: continue
            assert k*m<N and m>=3
            a=[2*i*k for i in range(h+1)]
            b=[2*N-j for j in a]
            marks=sorted(a+b)
            assert len(marks)==q and all(y-x>=2*k for x,y in zip(marks,marks[1:]))
            assert all(abs(j-N)>=k for j in marks)
            points=[1+i*k for i in range(m-1)]
            assert len(points)==m-1 and len(points)+3==q+1
            assert points[0]==1 and points[-1]<=N-2*k
            assert all(v-u==k for u,v in zip(points,points[1:]))
            # Each possible gap g = y-a compatible with two equal child
            # reports requires g>N-2k; the point offsets do not depend on a.
            for gap in range(N-2*k+1,N-k+1):
                assert points[-1]<gap
                counts['candidate_gap_widths']+=1
            counts['meshes']+=1
            counts['child_marks']+=len(marks)
            if q in (4,6,8,64) and n==12:
                sample.append([q,N,k,str(Fraction(k,8*N)),str(Fraction(1,8*m))])
    return dict(counts=counts,example_q_N_k_finite_bound_limit=sample)


def negative_control():
    # m=1 is outside the large-even theorem. Both parity transitions admit
    # all finite hypotheses apart from m>=3, disproving that extrapolation.
    N=16
    k=N-1
    assert k<N and 3*k>2*N
    rows=[]
    for t in (0,1):
        parent=[int(3*i>=(1+t)*N) for i in range(N+1)]
        child=[int(3*i>=(2-t)*2*N) for i in range(2*N+1)]
        for i,j in enumerate(parent):
            assert alt(t,j,2)==child[i] and alt(t,j,3)==child[N+i]
        for states,gap in [(parent,k),(child,2*k)]:
            for s in (0,1):
                idx=[i for i,j in enumerate(states) if j==s]
                assert idx[-1]-idx[0]<gap
        rows.append([parent.index(1),child.index(1),child[N]])
    return dict(N=N,k=k,parent_cut_child_cut_midpoint_by_parity=rows)


if __name__=='__main__':
    counts=Counter()
    for q in range(1,65):
        counts.update(history_audit(q))
    print(json.dumps(dict(q_range=[1,64],max_depth=6,chronological_alphabet='ABLH',
        counts=counts,even_q_with_naive_tie_failure=list(range(2,65,2)),
        finite_certificates=finite_obstruction_audit(),small_q_control=negative_control()),
        sort_keys=True,indent=2))
