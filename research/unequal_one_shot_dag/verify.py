"""Exact 1-shot checking; integer grids + rational strict constructions, standard library."""
import itertools as it
import math
import json
from fractions import Fraction as F

def dag(no,w,B):
    e=min(no); n=len(no); ii=sorted(range(n),key=no.__getitem__)
    base=sum((e+x)*v for x,v in zip(no,w))
    if B<=e:return sum((x+B)*v for x,v in zip(no,w)),(),None
    best=(math.inf,(),None)
    for t in ii:
        for j in [None]+ii:
            if j==t or (j is None and B==math.inf):continue
            dist=[math.inf]*n; paths=[()]*n
            for i in ii:
                if no[i]==e:dist[i]=0;paths[i]=(i,)
                for nxt in ii:
                    if no[i]>=no[nxt]:continue
                    val=dist[i]+(w[i]+(w[t] if i==j else 0))*(no[nxt]-e)
                    if val<dist[nxt]:dist[nxt]=val;paths[nxt]=paths[i]+(nxt,)
            val=base+dist[t]+w[t]*(B-e if j is None else 2*no[j])
            if val<best[0]:best=val,paths[t],j
    return best

def exhaustive_chains(no,w,B):
    e=min(no); n=len(no)
    if B<=e:return sum((x+B)*v for x,v in zip(no,w))
    base=sum((e+x)*v for x,v in zip(no,w))
    idx=sorted(range(n),key=no.__getitem__)
    opt=math.inf
    for m in range(1,n+1):
        for ch in it.combinations(idx,m):
            if no[ch[0]]!=e or any(no[a]>=no[b] for a,b in zip(ch,ch[1:])):continue
            dv=dict((i,no[j]-e) for i,j in zip(ch,ch[1:]))
            t=ch[-1]
            cap=min([B-e]+[2*no[j]+dv.get(j,0) for j in idx if j!=t])
            opt=min(opt,base+sum(w[i]*v for i,v in dv.items())+w[t]*cap)
    return opt

def check_pairwise(A,no,B):
    n=len(no)
    for x,y in it.combinations(range(1<<n),2):
        lo,hi=-B,B
        for i in range(n):
            d=(((x>>i)&1)-((y>>i)&1))*A[i]
            lo=max(lo,d-no[i]);hi=min(hi,d+no[i])
            if lo>hi:break
        else:return False
    return True

def via_cover(A,no,B):
    e=min(no);L=[a-b for a,b in zip(A,no)]
    if B<=e:return min(L)>B
    if min(L)<=e:return False
    cap=min([B]+[l+2*h for l,h in zip(L,no)])
    r=e
    while r<=cap:
        next_r=max([r]+[l for l,h in zip(L,no) if h<r or h==r==e])
        if next_r==r:return False
        r=next_r
    return True

def perturbed(no,w,B,ch,j,eps):
    e=min(no); n=len(no)
    if B<=e:return [x+B+eps for x in no]
    L=[e+eps]*n;t=ch[-1]
    for i,h in zip(ch,ch[1:]):L[i]=no[h]+eps
    L[t]=max(e, B if j is None else L[j]+2*no[j])+eps
    return [x+l for x,l in zip(no,L)]

def display(x):
    return ('inf' if x==math.inf else str(x)) if isinstance(x,(int,float,F)) else x

def grid(no,w,B):
    E,ch,j=dag(no,w,B)
    assert E==exhaustive_chains(no,w,B)
    closed=exact=0
    # Independent pairwise geometry, and the interval greedy form, at every lattice panel
    # within the energy cap, and a few whole ticks past it.
    upper=int(E)+max(w)
    for A in it.product(*(range(upper//z+1) for z in w)):
        val=sum(x*y for x,y in zip(A,w))
        if val>upper:continue
        direct=check_pairwise(A,no,B)
        cover=via_cover(A,no,B)
        assert direct==cover,(A,no,B,direct,cover)
        if val<=E:
            closed+=1
            assert not direct,(A,w,no,B,E)
        if direct:exact+=1
    eps=F(1,64)
    A=perturbed(no,w,B,ch,j,eps)
    assert check_pairwise(A,no,B)
    assert sum(x*y for x,y in zip(A,w))>E
    return dict(no=no,w=w,B=display(B),initial_chain=ch,cap_witness=('B' if j is None else j),
                infimum=display(E),closed_lattice_panels=closed,
                direct_exact_just_above_cap=exact,strict_rational_panel=list(map(display,A)))

if __name__=='__main__':
    fixtures=[((2,3,4),(4,2,1),b) for b in (0,2,3,15,math.inf)]
    fixtures += [((0,0),(1,3),math.inf),((0,2),(3,1),math.inf),((0,2),(1,3),1),
                 ((0,1,2),(1,3,2),math.inf),((1,1,1),(3,2,5),math.inf),
                 ((1,1,2,3),(2,4,3,2),3),((1,1,2,3),(2,4,3,2),math.inf)]
    facets=[grid(*t) for t in fixtures]
    E,ch,j=dag((2,3,4),(F(1),F(1,2),F(1,4)),15)
    no,w=(2,3,4),(F(1),F(1,2),F(1,4))
    boundary=perturbed(no,w,15,ch,j,0)
    assert E==F(45,4) and not check_pairwise(boundary,no,15)
    # Exact agreement on smallest-amplitude ties and B equality, not sampling noise.
    cases=0
    for radii in it.product(range(3),repeat=3):
        for w in ((1,1,1),(2,5,1),(5,1,2)):
            for B in (1,2,4,math.inf):
                E0,ch,j=dag(radii,w,B)
                assert E0==exhaustive_chains(radii,w,B)
                A=perturbed(radii,w,B,ch,j,F(1,64))
                assert check_pairwise(A,radii,B)
                cases+=1
    print(json.dumps(dict(fixtures=facets, exact_chain_crosscheck_cases=cases,
                         boundary_radii234_B15=list(map(display,boundary)),
                         boundary_cost_B15=display(E)),sort_keys=True,indent=2))
