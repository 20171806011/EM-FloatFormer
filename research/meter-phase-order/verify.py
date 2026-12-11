"""Exact-rational cap-bounded energy certificates for a shared trace or clock.
No third-party Python packages. All inputs are rational (use Fraction for nonintegers).
A record is (left_edge, right_edge, cap, total_energy, window_A, window_B).
Windows are nominal intervals, or None (outside the measured bin); both shift by u.
Separate records may refer to independent traces or disjoint bins of the same trace.
For overlapping bins over the same trace extra consistency constraints are required.
"""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
import json

def both(*intervals):
    return max(0,min(x[1] for x in intervals)-max(x[0] for x in intervals))
def shift(w,u):
    return None if w is None else (w[0]+u,w[1]+u)
def part(r,u):
    l,h,p,q,A,B=r
    A,B=shift(A,u),shift(B,u)
    ov=both((l,h),A,B) if A and B else 0
    return (p*((both((l,h),A) if A else 0)-ov),
            p*((both((l,h),B) if B else 0)-ov))
def top(a,b,c,q):
    return min(q,a)-max(0,q-a-c)
def at(rs,u):
    lo,hi=0,0
    for r in rs:
        l,h,p,q,_,_=r
        a,b=part(r,u); c=p*(h-l)-a-b
        lo-=top(b,a,c,q); hi+=top(a,b,c,q)
    return lo,hi
def extrema(rs,left,right):
    left,right=F(left),F(right)
    assert left<=right
    cuts={left,right}
    for l,h,p,q,A,B in rs:
        assert l<h and p>0 and 0<=q<=p*(h-l)
        for W in (A,B):
            if W:
                assert W[0]<=W[1]
                cuts.update(F(e-w) for w in W for e in (l,h) if left<e-w<right)
    geo=sorted(cuts)
    for x,y in zip(geo,geo[1:]):
        for r in rs:
            l,h,p,q,_,_=r
            for vx,vy in zip(part(r,x),part(r,y)):
                for lev in (q,p*(h-l)-q):
                    if min(vx,vy)<lev<max(vx,vy):
                        cuts.add(x+(y-x)*(lev-vx)/(vy-vx))
    vals=[at(rs,u) for u in cuts]
    return min(z[0] for z in vals), max(z[1] for z in vals), sorted(cuts)
def logs(qs,window,sgn,width=4,p=1):
    return [(i*width,(i+1)*width,p,q,window if sgn==1 else None,
             window if sgn==-1 else None) for i,q in enumerate(qs)]
def oracle_pulses(r,u):
    """Enumerate all 0/1 traces constant on integer microcells; independent of formulas."""
    l,h,p,q,A,B=r; assert p==1
    weights=[int(bool(A and A[0]+u<=t<A[1]+u))-int(bool(B and B[0]+u<=t<B[1]+u))
             for t in range(l,h)]
    vals=[sum(weights[t] for t in ss) for ss in combinations(range(h-l),q)]
    return min(vals),max(vals)
def fpair(x): return [str(i) for i in x]
def test():
    totals=0; assignments=0
    # All nonempty contiguous windows, including all intersection patterns, and absent.
    for T in range(1,8):
        windows=[None]+list(combinations(range(T+1),2))
        for A,B,q in product(windows,windows,range(T+1)):
            r=(0,T,1,q,A,B)
            assert at([r],0)==oracle_pulses(r,0)
            totals+=1
            from math import comb
            assignments+=comb(T,q)
    rng=Random(12317)
    for i in range(500):
        T=rng.choice([2,3,4,5]); W=[None]+list(combinations(range(T+1),2))
        A=rng.choice(W); B=rng.choice(W)
        qs=[rng.randrange(T+1) for j in range(2)]
        rs=[(0,T,1,qs[0],A,B),(T,2*T,1,qs[1],A,B)]
        out=extrema(rs,0,T)
        # For single contiguous integer windows the exclusive part may have multiple
        # pieces but under common translation its intersection length has slope 0,+/-1
        # on each geometric cell (derivative is indicator difference at the bin edges).
        # Integral capacities and logs: all roots integer for these random fixtures.
        assert all(s.denominator==1 for s in out[2])
        allvals=[list(map(sum,zip(*(oracle_pulses(r,u) for r in rs)))) for u in range(T+1)]
        assert (min(x[0] for x in allvals),max(x[1] for x in allvals))==out[:2]
    trap=logs([3,3],(0,3),1)+logs([1,1],(0,3),-1)
    v=extrema(trap,0,4)
    assert v[:2]==(-1,3) and all(at(trap,k)[0]==1 for k in (0,1,4))
    trA=logs([4,1,0],(0,6),1);trB=logs([2,0,0],(0,6),-1)
    a,b,cc=extrema(trA+trB,0,4)
    sa=extrema(trA,0,4); sb=extrema(trB,0,4)
    sep=(sa[0]+sb[0],sa[1]+sb[1])
    assert (a,b)==(1,3) and sep==(-1,5)
    pertA=logs([F(39,10),1,F(1,10)],(0,6),1)
    pertB=logs([2,F(1,10),F(1,10)],(0,6),-1)
    pert=extrema(pertA+pertB,0,4)
    aa,bb=extrema(pertA,0,4),extrema(pertB,0,4)
    ps=(aa[0]+bb[0],aa[1]+bb[1])
    assert pert[:2]==(F(7,10),3) and ps[0]==F(-11,10)
    same=[(0,6,1,3,(0,3),(1,4))]
    indep=[(0,6,1,3,(0,3),None),(0,6,1,3,None,(1,4))]
    assert at(same,0)==(-1,1) and at(indep,0)==(-3,3)
    return dict(exhaustive_one_bin_instances=totals, binary_cell_assignments=assignments,
                random_phase_oracle_comparisons=500, 
                edge_only_false_positive=dict(edge_lower=[str(at(trap,k)[0]) for k in (0,1,4)],
                    interior_at_2=fpair(at(trap,2)), true_global=fpair(v[:2])),
                common_clock=dict(shared=fpair((a,b)),independent=fpair(sep)),
                non_saturated_clock=dict(shared=fpair(pert[:2]),independent=fpair(ps)),
                overlap_on_one_trace=dict(shared=fpair(at(same,0)),independent=fpair(at(indep,0))))
if __name__=='__main__': print(json.dumps(test(),indent=2))
