"""Exhaustive finite audits. Python standard library only."""
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from collections import Counter
from fractions import Fraction as Q
import json


def subsets(labels):
    return [z for k in range(1,len(labels)+1) for z in combinations(labels,k)]


def group_audit(name,worlds):
    """Compare direct branching over all observed values with the identity
    stabilizer formula. Every subset of the four points is tried as menu
    and every nonempty subset as the family of late point requests."""
    coords=range(4)
    options=subsets(coords)
    worlds=tuple(sorted(set(worlds)))
    assert tuple(coords) in worlds
    assert all(tuple(g[h[i]] for i in coords) in worlds for g,h in product(worlds,repeat=2))
    calls=0
    successes=Counter()
    missing=0
    for menu in options:
        @lru_cache(None)
        def branches(W,i):
            return tuple(tuple(g for g in W if g[i]==v) for v in sorted({g[i] for g in W}))
        @lru_cache(None)
        def post(W,t,q):
            if len({g[t] for g in W})==1: return True
            return q>0 and any(all(post(R,t,q-1) for R in branches(W,i)) for i in menu)
        @lru_cache(None)
        def pre(W,tasks,d,q):
            if all(post(W,t,q) for t in tasks): return True
            return d>0 and any(all(pre(R,tasks,d-1,q) for R in branches(W,i)) for i in menu)
        lists=[()]+subsets(menu)
        @lru_cache(None)
        def fixes(S,U,t):
            return all(g[t]==t for g in worlds if all(g[i]==i for i in S+U))
        for tasks in options:
            for d,q in product(coords,repeat=2):
                fixed=any(all(any(len(U)<=q and fixes(S,U,t) for U in lists)
                               for t in tasks) for S in lists if len(S)<=d)
                direct=pre(worlds,tasks,d,q)
                assert fixed==direct
                calls+=1
                successes[direct]+=1
            missing+=not pre(worlds,tasks,3,3)
    return dict(group=name,worlds=len(worlds),comparisons=calls,
                feasible=successes[True],infeasible=successes[False],
                indistinguishable_menu_tasks=missing)


def all_cells(m):
    """For each subset of the cube test literal conditional second reads.
    ok[W] is the bit mask of coordinates separating all conflicting pairs
    of worlds in W for the current task; the two root arms either admit
    separate nonempty masks, or have a common coordinate."""
    N=1<<m
    total=1<<N
    roots=[sum(1<<x for x in range(N) if (x>>i)&1) for i in range(m)]
    adaptive=bytearray([1])*total
    fixed=bytearray([1])*total
    tasks=list(combinations(range(m),3))
    for t in tasks:
        mask=sum(1<<j for j in t)
        ok=[N-1]*total
        for W in range(1,total):
            x_bit=W&-W; x=x_bit.bit_length()-1
            V=W^x_bit
            u=ok[V]
            while V and u:
                y_bit=V&-V; V^=y_bit
                y=y_bit.bit_length()-1
                if (x^y)&mask:
                    u &= x^y
            ok[W]=u
            if not adaptive[W]: continue
            ad=False; fx=False
            for R in roots:
                left,right=ok[W&~R],ok[W&R]
                if left and right: ad=True
                if left & right:
                    fx=True
                    break
            if not ad: adaptive[W]=0
            if not fx: fixed[W]=0
    A=Counter(); B=Counter(); parallel=0; square=0
    for W in range(1,total):
        n=W.bit_count()
        if fixed[W]: B[n]+=1
        if adaptive[W]:
            A[n]+=1
            V=[x for x in range(N) if W>>x & 1]
            if any(all(W>>(x^(1<<i))&1 for x in V) for i in range(m)):
                parallel=max(parallel,n)
            if any(len({((x>>i)&1,(x>>j)&1) for x in V})==4
                   for i,j in combinations(range(m),2)):
                square=max(square,n)
    assert max(A)==m+1 and max(B)==4 and parallel==square==4
    return dict(subsets=total,task_count=len(tasks),adaptive_nonempty_by_size=dict(A),
                fixed_nonempty_by_size=dict(B),max_with_parallel_edge_partition=parallel,
                max_with_full_pair=square)


def syndrome(x):
    """Physical slots are numbered from 1; bit 0 is the first physical slot."""
    result=0
    while x:
        p=x&-x; x^=p
        i=p.bit_length()
        result^=i^(i-1)
    return result


def loader(m,x,flips=0):
    partial=0; t=0
    for i in range(2,m+1,2):
        bit=((x>>(i-1))^(flips>>t))&1
        partial |= bit<<(i-1)
        t+=1
    skip=(syndrome(partial)&~1)+1
    for i in range(1,m+1,2):
        if i!=skip:
            bit=((x>>(i-1))^(flips>>t))&1
            partial |= bit<<(i-1)
            t+=1
    assert t==m-1
    return partial^((1<<syndrome(partial))-1),skip


def route(c,x,t,flips=0):
    i,j,k=t
    b=((x>>j)^flips)&1
    if b^((c>>j)&1):
        a=1^((c>>i)&1)
        d=((x>>k)^(flips>>1))&1
    else:
        a=((x>>i)^(flips>>1))&1
        d=(c>>k)&1
    return (a<<i)|(b<<j)|(d<<k)


def direct_triples(m):
    N=1<<m
    cells={}
    omitted=Counter()
    for x in range(N):
        c,i=loader(m,x)
        assert syndrome(c)==0
        assert c==x^((1<<syndrome(x))-1)
        assert i in (syndrome(x),syndrome(x)+1)
        assert loader(m,x^(1<<(i-1)))==(c,i)
        cells.setdefault(c,[]).append(x)
        omitted[i]+=1
    assert len(cells)*(m+1)==N
    tasks=list(combinations(range(m),3))
    tests=0
    for c,xs in cells.items():
        assert set(xs)=={c^((1<<j)-1) for j in range(m+1)}
        # For m=15 use all 32768 loaders, then exhaust every task at the
        # zero-centered chain; the small cubes test every actual center.
        if m==15 and c!=0: continue
        for x in xs:
            for t in tasks:
                assert route(c,x,t)==x&sum(1<<j for j in t)
                tests+=1
    return dict(inputs=N,labels=len(cells),omitted_frequency=dict(omitted),
                triple_routes_checked=tests,all_centers_for_routes=(m!=15))


def noise_audit():
    m=7; C=comb(m,3); N=1<<m
    d,q=6,2; D=d+q
    tasks=list(combinations(range(m),3))
    stats=Counter(); paths=0
    for x in range(N):
        loaded=[loader(m,x,f)[0] for f in range(1<<d)]
        for t in tasks:
            correct=x&sum(1<<i for i in t)
            hist=[0]*(D+1)
            for i,c in enumerate(loaded):
                for j in range(1<<q):
                    paths+=1
                    if route(c,x,t,j)!=correct:
                        hist[i.bit_count()+j.bit_count()]+=1
            assert hist[0]==0
            stats[tuple(hist)]+=1
    out=dict(words=N,tasks=C,flip_strings=1<<D,paths=paths,distinct_error_enumerators=len(stats))
    examples=[]
    for den,alpha,kind in [(20,Q(2,5),"deterministic labels"),
                           (4096,Q(1,384),"shared-tape whole bits"),
                           (65536,Q(1,4608),"shared-tape labels")]:
        eps=Q(1,den)
        s=(1-eps)**D
        ceiling=s/{20:1,4096:8*C,65536:N*C}[den]
        assert 1-s<=alpha<ceiling
        top=max((sum(Q(v)*eps**i*(1-eps)**(D-i) for i,v in enumerate(hist)),hist)
                 for hist in stats)
        p,hist=top
        assert p<=1-s
        examples.append(dict(regime=kind,epsilon=str(eps),alpha=str(alpha),
                             worst_wrong_probe=str(p),worst_payload_risk=str(Q(1,8)+p/4),
                             constructive_miss_upper=str(1-s),strict_impossibility_gate=str(ceiling),
                             worst_enumerator=hist))
    out["examples"]=examples
    return out


def main():
    groups=[group_audit("S4",permutations(range(4))),
            group_audit("D4",(tuple((a*i+b)%4 for i in range(4))
                                for a,b in product((1,-1),range(4)))),
            group_audit("Klein",(tuple(i^j for i in range(4)) for j in range(4)))]
    data=dict(groups=groups,group_comparisons=sum(d["comparisons"] for d in groups),
              literal_trees={m:all_cells(m) for m in (3,4)},
              translated_chains={m:direct_triples(m) for m in (3,7,15)},
              independent_noise=noise_audit())
    print(json.dumps(data,indent=2,sort_keys=True))

if __name__=="__main__":
    main()
