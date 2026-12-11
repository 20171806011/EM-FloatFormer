#!/usr/bin/env python3
"""Exact and independent finite checks for a synthetic binary sensor ledger."""
from itertools import combinations
from collections import defaultdict, Counter
from functools import lru_cache
import json


def labels(n, edges):
    a=list(range(n))
    def root(i):
        while i!=a[i]:
            i=a[i]
        return i
    for i,j in edges:
        i,j=root(i),root(j)
        if i!=j: a[j]=i
    return [root(i) for i in range(n)]


def bit(x,j):
    return (x>>j)&1


def edge(x,i,j):
    return bit(x,i)^bit(x,j)


def obs(x,edges):
    return sum(edge(x,i,j)<<a for a,(i,j) in enumerate(edges))


def posterior():
    n=5
    available=list(combinations(range(n),2))
    ct={"graphs":0,"terminal_menus":0,"posterior_groups_checked":0,
        "named_query_groups_checked":0}
    for mask in range(1<<len(available)):
        es=[e for j,e in enumerate(available) if mask>>j&1]
        cc=labels(n,es)
        groups=defaultdict(list)
        for x in range(1<<n): groups[obs(x,es)].append(x)
        ct["graphs"]+=1
        for role in range(1,1<<(n-1)):
            targets=[j for j in range(1,n) if role>>(j-1)&1]
            h=len({cc[j] for j in [0]+targets})-1
            ct["terminal_menus"]+=1
            assert h<=len(targets)
            for worlds in groups.values():
                post=Counter(obs(x,[(0,j) for j in targets]) for x in worlds)
                assert len(post)==1<<h and len(set(post.values()))==1
                for t in targets:
                    vals=Counter(edge(x,0,t) for x in worlds)
                    if cc[t]==cc[0]: assert len(vals)==1
                    else: assert vals[0]==vals[1] and vals[0]>0
                ct["posterior_groups_checked"]+=1
                ct["named_query_groups_checked"]+=len(targets)
    return ct


def clique2(k,h):
    return h*(2*k-h-1)//2

def expected(k,w,h):
    if h==0: return 0
    opts=[w+clique2(k,h-1)]
    if h<k: opts.append(clique2(k,h))
    return min(opts)

def clique():
    k,w=6,3
    core=list(combinations(range(1,k+1),2))
    all_es=[(0,1)]*w+core
    best=[len(all_es)+1]*(k+1);opt=[[] for _ in best]
    full_best=[len(all_es)+1]*(k+1)
    named_all_cost=len(all_es)
    for d in range(1<<len(all_es)):
        kept=[e for i,e in enumerate(all_es) if not (d>>i)&1]
        cc=labels(k+1,kept)
        h=len(set(cc))-1; cost=d.bit_count()
        if all(cc[0]!=q for q in cc[1:]):
            named_all_cost=min(named_all_cost,cost)
        if d&7==7: full_best[h]=min(full_best[h],cost)
        if cost<best[h]: best[h]=cost;opt[h]=[d]
        elif cost==best[h]:opt[h].append(d)
    assert best==[expected(k,w,h) for h in range(k+1)]
    assert all(best[i]==min(best[i:]) for i in range(k+1))
    assert opt[1]==[7] and len(opt[4])==15 and all((x&7)==0 for x in opt[4])
    assert not any((x&opt[1][0])==opt[1][0] for x in opt[4])
    assert full_best[4]==15 and named_all_cost==3
    return {"erased_masks":1<<len(all_es),"k":k,"w":w,"minimum_cost_by_missing":best,
        "minimizer_count_by_missing":list(map(len,opt)),"all_named_hidden_cost":named_all_cost,
        "h4_cost_if_all_bridges_already_lost":full_best[4]}

def partitions(n,maximum=None):
    if n==0:
        yield ()
        return
    if maximum is None: maximum=n
    for a in range(min(n,maximum),0,-1):
        for tail in partitions(n-a,a):
            yield (a,)+tail

def partition_replay():
    total=0; cases=0
    for k in range(2,16):
        best={}
        for p in partitions(k):
            cuts=(k*k-sum(s*s for s in p))//2
            best[len(p)-1]=min(best.get(len(p)-1,cuts),cuts)
            total+=1
        for h,b in best.items():
            assert b==clique2(k,h)
            cases+=1
    return {"partitions":total,"k_h_cells":cases}

def shortest_read_tree(n,initial,menu,ts):
    # Unrestricted adaptive decision on known old reports, not a graph algorithm.
    # States normalized to old reference=0 by taking only even world indices.
    worlds=tuple(range(0,1<<n,2))
    old=defaultdict(list)
    for x in worlds:old[obs(x,initial)].append(x)
    @lru_cache(None)
    def go(ws):
        ys={obs(x,[(0,j) for j in ts]) for x in ws}
        if len(ys)==1:return 0
        ans=1000
        for i,j in menu:
            left=tuple(x for x in ws if not edge(x,i,j))
            right=tuple(x for x in ws if edge(x,i,j))
            if left and right:ans=min(ans,1+max(go(left),go(right)))
        return ans
    return max(go(tuple(g)) for g in old.values())

def menu_certificate(n,initial,add,ts):
    for q in range(len(add)+1):
        for es in combinations(add,q):
            l=labels(n,list(initial)+list(es))
            if all(l[0]==l[t] for t in ts): return q
    return 1000

def reread_replay():
    # All ternary edge statuses: initially stored / available on request / unavailable.
    # Includes candidate sets for which exact recovery is impossible.
    n=4; edges=list(combinations(range(n),2)); count=0;no=0
    for code in range(3**len(edges)):
        trits=[(code//3**i)%3 for i in range(len(edges))]
        old=[e for e,q in zip(edges,trits) if q==0]
        menu=[e for e,q in zip(edges,trits) if q==1]
        for tmask in range(1,1<<(n-1)):
            ts=[i for i in range(1,n) if tmask>>(i-1)&1]
            a=shortest_read_tree(n,old,menu,ts)
            b=menu_certificate(n,old,menu,ts)
            assert a==b
            count+=1;no+=(a==1000)
    path=[(0,1),(1,2),(2,3)]
    assert shortest_read_tree(4,[],path,[3])==3
    assert shortest_read_tree(4,[],[(0,3)],[3])==1
    return {"adaptive_trees_vs_menu_certificates":count,"unreachable_cases":no,
            "one_missing_bit_chain_reads":3,"one_missing_bit_direct_reads":1}

print(json.dumps({"posteriors":posterior(),"bridge_clique":clique(),
                  "clique_partitions":partition_replay(),"old_receipts":reread_replay()},
                 sort_keys=True, indent=2))
