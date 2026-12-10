#!/usr/bin/env python3
"""Independent CPU audit, exact rational. No real RF, learning, or packages."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import json


def rank1_from_max(mat):
    i0,j0=max(product(range(2),repeat=2), key=lambda ij:abs(mat[ij[0]][ij[1]]))
    pivot=mat[i0][j0]
    if not pivot:
        return (0,0),(0,0)
    r=tuple(mat[i][j0] for i in range(2))
    s=tuple(mat[i0][j]/pivot for j in range(2))
    assert all(abs(t)<=1 for t in (*r,*s))
    assert all(r[i]*s[j]==mat[i][j] for i,j in product(range(2),repeat=2))
    return r,s


def graph_fit(rows,cols,obs):
    nonzero_edges = {}
    for i,j,v in obs:
        if v:
            nonzero_edges.setdefault((0,i),[]).append(((1,j),v))
            nonzero_edges.setdefault((1,j),[]).append(((0,i),v))
    vals={}
    comp={}
    bounds=[]
    members=[]
    for node in sorted(nonzero_edges):
        if node in vals:
            continue
        k=len(bounds)
        vals[node]=F(1)
        comp[node]=k
        todo=[node]
        mem=[]
        while todo:
            u=todo.pop()
            mem.append(u)
            for v,edge in nonzero_edges[u]:
                candidate=edge/vals[u]
                if v in vals:
                    if vals[v]!=candidate:
                        raise ValueError("nonzero cycle")
                else:
                    vals[v]=candidate
                    comp[v]=k
                    todo.append(v)
        rmax=max(abs(vals[v]) for v in mem if v[0]==0)
        smax=max(abs(vals[v]) for v in mem if v[0]==1)
        if smax>1/rmax:
            raise ValueError("bounds")
        bounds.append((smax,1/rmax))
        members.append(tuple(mem))
    forced=set()
    for i,j,v in obs:
        a,b=(0,i),(1,j)
        if not v:
            if a in vals and b in vals:
                raise ValueError("zero between live vertices")
            if a in vals:
                forced.add(b)
            if b in vals:
                forced.add(a)
    return vals,comp,bounds,members,forced


def interval_and_witnesses(rows,cols,obs,held):
    vals,comp,bounds,members,forced=graph_fit(rows,cols,obs)
    left,right=(0,held[0]),(1,held[1])
    assert not any((i,j)==held for i,j,_ in obs)

    def finish(choice=None, extras=None):
        choice=choice or {}
        extras=extras or {}
        out={v:(vals[v]*choice.get(k,bounds[k][0]) if v[0]==0
                else vals[v]/choice.get(k,bounds[k][0]))
             for v,k in comp.items()}
        out.update(extras)
        r=tuple(out.get((0,i),F(0)) for i in range(rows))
        s=tuple(out.get((1,j),F(0)) for j in range(cols))
        assert all(abs(x)<=1 for x in (*r,*s))
        assert all(r[i]*s[j]==x for i,j,x in obs)
        return r[held[0]]*s[held[1]]

    if left in forced or right in forced:
        return [(F(0),F(0))],[finish()]
    if left in vals and right in vals:
        i,j=comp[left],comp[right]
        amp=vals[left]*vals[right]
        if i==j:
            return [(amp,amp)],[finish()]
        ti,ui=bounds[i]
        tj,uj=bounds[j]
        lo,hi=abs(amp)*ti/uj,abs(amp)*ui/tj
        witnesses=[finish({i:k,j:l}) for k,l in ((ti,uj),(-ti,uj),(ui,tj),(-ui,tj))]
        return [(-hi,-lo),(lo,hi)],witnesses
    if left in vals:
        i=comp[left]
        hi=abs(vals[left])*bounds[i][1]
        return [(-hi,hi)],[finish({i:bounds[i][1]}, {right:F(sign)}) for sign in (-1,1)]
    if right in vals:
        j=comp[right]
        hi=abs(vals[right])/bounds[j][0]
        return [(-hi,hi)],[finish({j:bounds[j][0]}, {left:F(sign)}) for sign in (-1,1)]
    return [(F(-1),F(1))],[finish(extras={left:F(sign),right:F(1)}) for sign in (-1,1)]


def expected_radius(a,eta):
    if eta>=a:
        return F(1)
    return a*(1/a-1/min(F(1),a+2*eta))/2


def compatible_report(h,eta,y):
    return abs(h-y)<=eta


def candidate_worlds(k,eta):
    a=abs(k)
    sigs={a,F(1),min(1,a+2*eta),(a+1)/2}
    sigs.update(a+t*(1-a)/16 for t in range(17))
    return sorted(s*x for s,x in product((-1,1),sigs))


def posterior_bands(k,eta,y):
    a=abs(k)
    l=y-eta
    h=y+eta
    vals=[]
    for p,q in ((-1,-a),(a,1)):
        i,j=max(p,l),min(q,h)
        if i<=j:
            vals.append(tuple(sorted((k/i,k/j))))
    return sorted(vals)


def check_minimax():
    recon=0
    all_pairs=0
    all_panels=0
    vals=tuple(F(t,6) for t in range(-6,7) if t)
    for A,B in product(vals,repeat=2):
        k=A*B
        a=abs(k)
        for eta in {F(0),a/100,a/2,a,a+F(1,100),F(1,3),F(1)}:
            hs=candidate_worlds(k,eta)
            hi=F(0)
            for z in hs:
                rank1_from_max(((A,k/z),(z,B)))
                recon+=1
            for p,q in combinations_with_replacement(hs,2):
                y=(p+q)/2
                if not (compatible_report(p,eta,y) and compatible_report(q,eta,y)):
                    continue
                all_pairs+=1
                hi=max(hi,abs(k/p-k/q))
                bands=posterior_bands(k,eta,y)
                assert any(l<=k/p<=r for l,r in bands)
                assert any(l<=k/q<=r for l,r in bands)
                assert max(v for i,j in bands for v in (i,j))-min(i for i,_ in bands)<=2*expected_radius(a,eta), (A,B,k,a,eta,p,q,y,bands,expected_radius(a,eta))
            assert hi==2*expected_radius(a,eta)
            all_panels+=1
    for A,B in product(vals+(F(0),),repeat=2):
        if A*B==0:
            for target in (F(-1),F(0),F(1)):
                rank1_from_max(((A,target),(F(0),B)))
                recon+=1
    return recon,all_pairs,all_panels


def check_graphs():
    vals=(F(-1),F(-1,2),F(0),F(1,2),F(1))
    n=0
    groups={}
    coords=tuple(product(range(2), repeat=2))
    # All actually generated factor worlds and all proper observed edge masks.
    for factor in product(vals,repeat=4):
        for mask in range((1<<len(coords))-1):
            obs=tuple((i,j,factor[i]*factor[2+j]) for k,(i,j) in enumerate(coords) if (mask>>k)&1)
            for k,(i,j) in enumerate(coords):
                if (mask>>k)&1:
                    continue
                key=(obs,(i,j))
                if key not in groups:
                    bands,witnesses=interval_and_witnesses(2,2,obs,(i,j))
                    assert sorted(set(witnesses))==sorted({a for b in bands for a in b})
                    groups[key]=bands
                assert any(a<=factor[i]*factor[2+j]<=b for a,b in groups[key])
                n+=1
    all_zeros=((0,0,F(0)),(0,1,F(0)),(1,1,F(0)))
    assert interval_and_witnesses(2,2,all_zeros,(1,0))[0]==[(F(-1),F(1))]
    one_forced=((0,0,F(1,2)),(0,1,F(0)))
    assert interval_and_witnesses(2,2,one_forced,(1,1))[0]==[(F(0),F(0))]
    start=((0,0,F(1,2)),(0,1,F(1,4)),(1,1,F(1,2)),(2,2,F(1,2)))
    target=(0,2)
    ctrl=interval_and_witnesses(3,3,start,target)[0]
    same=interval_and_witnesses(3,3,start+((1,0,F(1)),),target)[0]
    true_bridge=interval_and_witnesses(3,3,start+((2,0,F(1,2)),),target)[0]
    assert ctrl==same==[(F(-1,2),F(-1,4)),(F(1,4),F(1,2))]
    assert true_bridge==[(F(1,2),F(1,2))], true_bridge
    return n,len(groups),[[(str(a),str(b))for a,b in s] for s in (ctrl,same,true_bridge)]


def main():
    rec,pairs,panels=check_minimax()
    worlds, graph_cases, contrast=check_graphs()
    critical=F(1,4)
    result={"rankone_box_realization_checks":rec,
            "compatible_bridge_pairs_checked":pairs,
            "noise_panels_with_exact_attainment":panels,
            "graph_cases_with_constructed_extrema":graph_cases,
            "graph_generated_world_point_checks":worlds,
            "within_component_reference_no_change_vs_reverse_connection":contrast,
            "A_and_B_one_half":{str(e):str(expected_radius(critical,e))
                              for e in (F(0),F(1,8),F(1,4))}
           }
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
