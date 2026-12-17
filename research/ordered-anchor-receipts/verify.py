#!/usr/bin/env python3
"""Exact finite checks, Python >=3.10, standard library only."""
from itertools import combinations,product
from functools import lru_cache

def adj(n,edges):
    a=[0]*n
    for i,j in edges: a[i] |= 1<<j; a[j] |= 1<<i
    return a

def exact_color(a):
    # Exact unrestricted partition into independent color classes.
    n=len(a)
    @lru_cache(None)
    def independent(mask):
        if not mask:return True
        b=mask&-mask; return not (a[b.bit_length()-1] & mask) and independent(mask^b)
    @lru_cache(None)
    def opt(mask):
        if not mask:return 0
        if independent(mask):return 1
        b=mask&-mask; sub=mask; best=mask.bit_count()
        while sub:
            if sub&b and independent(sub): best=min(best,1+opt(mask^sub))
            sub=(sub-1)&mask
        return best
    return opt((1<<n)-1)

def max_clique(a):
    best=0
    def extend(size,nodes):
        nonlocal best
        best=max(best,size)
        while size+nodes.bit_count()>best:
            b=nodes&-nodes; nodes^=b
            extend(size+1,nodes&a[b.bit_length()-1])
    extend(0,(1<<len(a))-1)
    return best

def matching_chains(a):
    n=len(a); right={}
    def aug(i,seen):
        for j in range(i+1,n):
            if (a[i]>>j)&1 or j in seen: continue
            seen.add(j)
            if j not in right or aug(right[j],seen):
                right[j]=i; return True
        return False
    for i in range(n):aug(i,set())
    nx={l:r for r,l in right.items()}; chains=[]
    for i in range(n):
        if i in right:continue
        c=[i]
        while c[-1] in nx:c.append(nx[c[-1]])
        for l,r in combinations(c,2): assert not (a[l]>>r)&1
        chains.append(c)
    return chains

def conditions(n,edges):
    U=set(edges); allpairs=list(combinations(range(n),2))
    order=all((i,k) not in U or (i,j) in U or (j,k) in U for i,j,k in combinations(range(n),3))
    component=cut=True
    for i,j in U:
        safe=[(x,y) for x,y in allpairs if i<=x<y<=j and (x,y) not in U]
        seen={i}
        for _ in range(j-i):
            for x,y in safe:
                if x in seen or y in seen:seen.update((x,y))
        if j in seen:component=False
        if not any(all(not (x<=k<y) for x,y in safe) for k in range(i,j)):cut=False
    return order,component,cut

def all_graphs(n):
    pairs=list(combinations(range(n),2))
    def generated(monotone):
        gs=set()
        for i,j in pairs:
            N=j-i+1
            labels=([int(x>=k) for x in range(N)] for k in range(1,N)) if monotone else product(range(2),repeat=N)
            for label in labels:
                g=sum(1<<k for k,(x,y) in enumerate(pairs)
                      if i<=x<y<=j and label[x-i]!=label[y-i])
                gs.add(g)
        reach={0}
        for g in gs:reach |= {r|g for r in reach}
        return reach
    arbitrary=generated(False); mono=generated(True); oriented=0
    for m in range(1<<len(pairs)):
        e=[p for k,p in enumerate(pairs) if (m>>k)&1]
        order,component,cut=conditions(n,e); oriented+=order
        assert (m in arbitrary)==component and (m in mono)==cut and (not component or order)
        if m in arbitrary:
            a=adj(n,e); k=len(matching_chains(a))
            assert k==max_clique(a)
            if n<=5: assert k==exact_color(a)
    print(f'ordered n={n}: graphs={1<<len(pairs)} transitive_safe={oriented} interval_binary={len(arbitrary)} interval_threshold={len(mono)}')
    return oriented-len(arbitrary)

def graph_from_modes(origins,modes):
    # No side-query common receipt is omitted once within a known fixed shape.
    # Each mode yields mapping receipt -> answer, obtained by operational simulation.
    worlds=[[mode(u) for mode in modes] for u in origins]
    return adj(len(origins),[(i,j) for i,j in combinations(range(len(origins)),2)
              if any(any(x[r]!=y[r] for r in x.keys()&y.keys()) for x,y in zip(worlds[i],worlds[j]))])

def balanced(m):
    N=2*m; shapes=range(1-N,N); counts=[]; total=0
    def one_menu(T):
        cost=0
        for d in shapes:
            origins=[x for x in range(N) if 0<=x+d<N]
            def mode(t):
                def obs(x):
                    y=x+d; old=x-y; new=2*x-y
                    return {int(x>=m):int(new-old>=t)}
                return obs
            a=graph_from_modes(origins,[mode(t) for t in T])
            w=len(matching_chains(a));assert w==max_clique(a)
            if m<=3:assert w==exact_color(a)
            cost+=w
        return cost
    for t in range(N+1):
        k=one_menu([t]);expected=4*m-1 if t in (0,m,N) else 6*m-2
        assert k==expected;counts.append(k)
    all_=one_menu(range(1,N)); assert all_==3*m*m
    print(f'balanced m={m}: old={4*m-1} single-alphabets={sorted(set(counts))} all={all_} raw={N*N}')

def noisy():
    N=7; cases=0; receipts=0
    for d in range(-N+1,N):
        xs=[x for x in range(N) if 0<=x+d<N]
        for rad,cut in product(range(3),range(1,N)):
            modes=[]
            for ch in [0,1]:
                def measure(u,ch=ch):
                    named=u+ch*d; out={}
                    for e in range(-rad,rad+1):
                        noisy=max(0,min(N-1,named+e))
                        z=int(noisy>=cut)
                        # nonlinear calibrated answer intentionally depends on observed code
                        out[z]=int((u*u+d+z)%3==1)
                    return out
                modes.append(measure)
                for z in [0,1]:
                    fiber=[u for u in xs if z in measure(u)]
                    assert (not fiber or fiber==list(range(min(fiber),max(fiber)+1)))
                    receipts+=len(fiber)
            a=graph_from_modes(xs,modes)
            assert len(matching_chains(a))==max_clique(a)==exact_color(a)
            cases+=1
    print(f'bounded-error clipped measurements: {cases} cases; {receipts} distinct feasible (shape,mode,u,code) across cases')
    def mk(rad):
        return [lambda u:{int(u+e>=1):u for e in range(-rad,rad+1)}]
    assert exact_color(graph_from_modes([0,1],mk(0)))==1
    assert exact_color(graph_from_modes([0,1],mk(1)))==2

if __name__=='__main__':
    misses=[all_graphs(n) for n in range(1,7)]
    assert misses[:3]==[0,0,0] and misses[3]>0
    E={(0,1),(0,3),(2,3)}
    assert conditions(4,E)==(True,False,False)
    C={(0,1),(1,2),(2,3),(3,4),(0,4)}
    modes=[(lambda u,i=i,j=j:{('pair' if u in (i,j) else u):int(u>=j)}) for i,j in C]
    a=graph_from_modes(list(range(5)),modes);assert a==adj(5,C)
    assert max_clique(a)==2 and exact_color(a)==3
    print('fragmented two-point bins reproduce C5: clique=2, colors=3; 4-point safe-path obstruction verified')
    for m in range(1,9):balanced(m)
    noisy()
