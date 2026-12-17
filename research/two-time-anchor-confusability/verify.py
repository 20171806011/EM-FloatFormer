#!/usr/bin/env python3
"""Enumerate compatible clock worlds; no cap formulas, graph solvers, or third-party imports."""
from itertools import product,permutations,combinations
from collections import Counter

V=range(3)
E=list(permutations(V,2)) # 01,02,10,12,20,21, low bit first
W=list(product(range(3),repeat=3))
STATES=range(64)

def allowed(m,x):
    return all(x[j]-x[i] <= (1 if m & (1<<k) else 2) for k,(i,j) in enumerate(E))

def build(panel, at_least_two_endpoints=False):
    out={}
    for m in STATES:
        worlds=[x for x in W if allowed(m,x) and
                (not at_least_two_endpoints or sum(t!=1 for t in x)>=2)]
        prof={}
        for a,b in combinations(V,2):
            c=3-a-b
            for s,t in product(panel,repeat=2):
                ys=[x[c] for x in worlds if x[a]==s and x[b]==t]
                if not ys:
                    continue
                for d in range(3):
                    prof[a,b,s,t,c,d]=frozenset(y<=d for y in ys)
        out[m]=prof
    return out

def audit(P, full, ignored_empty=False):
    witnesses={}
    for x,y in combinations(STATES,2):
        qs = P[x].keys() | P[y].keys() if ignored_empty else P[x].keys() & P[y].keys()
        ws=[q for q in qs if P[x].get(q)!=P[y].get(q)]
        if ws: witnesses[x,y]=min(ws)
    def conflict(i,j): return tuple(sorted((i,j))) in witnesses
    colors={}
    for x in STATES:
        color = next((i for i,g in colors.items() if not conflict(g[0],x)), x)
        colors.setdefault(color,[]).append(x)
    # Equivalence (including reflexivity by omission): this pairwise check
    # verifies transitivity AND both the upper coloring and lower clique.
    color_of={m:g for g,ms in colors.items() for m in ms}
    for x,y in combinations(STATES,2):
        assert conflict(x,y)==(color_of[x]!=color_of[y])
    reps=list(colors)
    hist=dict(sorted(Counter(map(len,colors.values())).items()))
    assert all(not conflict(x,y) for g in colors.values() for x,y in combinations(g,2))
    assert all(conflict(x,y) for x,y in combinations(reps,2))
    chi=len(reps)
    assert (chi,len(witnesses)) == ((64,2016) if full or ignored_empty else (29,1839))
    return colors,hist,len(witnesses),witnesses

if __name__=="__main__":
    for panel in [(0,1,2),(0,2)]:
        profiles=build(panel)
        colors,hist,count,edges=audit(profiles,len(panel)==3)
        print("panel",panel,"profiles",len(profiles),"finite worlds tested",64*len(W))
        print("conflicts",count,"classes",len(colors),"bits",(len(colors)-1).bit_length(),"class sizes",hist)
        if len(panel)==2:
            print("representatives",list(colors))
            print("non-singleton classes",[c for c in colors.values() if len(c)>1])
            # A nontrivial merge and a common-receipt witness for nonzero cost.
            assert 14 in colors[6] and set(profiles[6])!=set(profiles[14])
            print("first conflict witness 0,1:",edges[0,1])
            false_colors,_,_,_=audit(profiles,False,ignored_empty=True)
            print("if infeasible is mistakenly an output: classes",len(false_colors))
            assert profiles==build(panel,at_least_two_endpoints=True)
            # On the same restricted hidden-world support, one boundary
            # receipt still identifies all six caps via the d=1 queries.
            one_anchors=[]
            for m in STATES:
                worlds=[x for x in W if allowed(m,x) and sum(s!=1 for s in x)>=2]
                one_anchors.append(tuple(all(x[b]<=1 for x in worlds if x[a]==0)
                                         for a,b in E))
            assert len(set(one_anchors))==64
            print("same-world two-endpoint promise: boundary profiles unchanged; one-anchor classes",len(set(one_anchors)))
