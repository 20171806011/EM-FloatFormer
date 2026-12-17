#!/usr/bin/env python3
"""Independent finite replay: raw modular readings -> collider graph. No dependencies."""
from itertools import combinations

def clique(adj):
    # Exact maximum, not a greedy clique or the predicted slice.
    best = 0
    def visit(P, size):
        nonlocal best
        best = max(best,size)
        while P and size+P.bit_count()>best:
            v=P & -P
            P^=v
            visit(P & adj[v.bit_length()-1],size+1)
    visit((1<<len(adj))-1,0)
    return best

def greedy_colors(adj):
    c=[]
    for u, row in enumerate(adj):
        forbidden={c[v] for v in range(u) if row>>v&1}
        z=0
        while z in forbidden: z+=1
        c.append(z)
    return len(set(c))

def go(p,k):
    q=p**k
    windows=list(combinations(range(k+1),2))
    n=1<<len(windows)
    # Vary corrected channel, known affine intercept, and side-observation identity.
    # Under a given scenario the channel identity is fixed but public.
    def query(d,u,i,anchored=False,common=False):
        a,b=windows[i]
        h=(i//2)%2; g=i%2
        x=[u,(u+d)%q]
        r=x[h]%(p**a)
        v=x[:]
        for j in range(2):
            if common or j==g:
                v[j]=(x[j]+p**(k-b)*(x[j]-(x[h] if anchored else 0)) + (i+2))%q
        return (r,(v[1]-v[0])%q)
    graph_pairs=0; signatures=0; scalar_graphs=0; max_verified=0
    witness=None
    shapes=list(range(q))
    for d in shapes:
        by_mode=[[query(d,u,i) for u in range(q)] for i in range(len(windows))]
        for i in range(len(windows)):
            assert len({query(d,u,i,anchored=True)[1] for u in range(q)})==1
            assert len({query(d,u,i,common=True)[1] for u in range(q)})==1
        edges=[]
        for u,v in combinations(range(q),2):
            mask=0
            for i,arr in enumerate(by_mode):
                au,ou=arr[u]; av,ov=arr[v]
                if au==av and ou!=ov: mask |= 1<<i
            edges.append((u,v,mask))
        for menu in range(n):
            adj=[0]*q
            used={j for i,(a,b) in enumerate(windows) if menu>>i&1 for j in range(a,b)}
            msg=[tuple((u//(p**j))%p for j in sorted(used)) for u in range(q)]
            for u,v,m in edges:
                if m&menu:
                    adj[u] |= 1<<v; adj[v] |= 1<<u
                    assert msg[u]!=msg[v]
            # Independent raw-query decoder check: one actual receipt, no chained receipts.
            dec={}
            for i,arr in enumerate(by_mode):
                if not menu>>i&1: continue
                for u,(s,out) in enumerate(arr):
                    key=msg[u],i,s
                    if key in dec: assert dec[key]==out
                    dec[key]=out
                    signatures+=1
            expected=p**len(used)
            assert len(set(msg))==expected
            # Raw confusability matrices should be shape-independent; exhaustive
            # maximum clique on d=0, exact transported raw graph on remaining shapes.
            if d==0:
                if menu==0: graphs={}
                graphs[menu]=tuple(adj)
                assert clique(adj)==expected
                # Greedy coloring isn't used as a proof; different valid optima may exist.
                if menu==n-1: max_verified=clique(adj)
            else: assert tuple(adj)==graphs[menu]
            graph_pairs+=q*(q-1)//2; scalar_graphs+=1
            if p==3 and k==3 and d==0 and menu==sum(1<<i for i,(a,b) in enumerate(windows) if b==a+1):
                witness=expected
    print(f"p={p} k={k}: {q*q} raw worlds; {n} menus; {scalar_graphs} shape/menus; {graph_pairs} pair comparisons; {signatures} decoder receipts; max joint colors/shape {max_verified}")
    if witness:
        print(f"one-trit adjacent windows jointly require {witness} colors per shape; full fixed alphabet {q*witness} (single mode {q*p}; old only {q}).")

if __name__=="__main__":
    go(3,2)
    go(3,3)
    go(5,2)

