#!/usr/bin/env python3
"""Exact CPU checks of the balanced-cover theorem for binary banks."""
from itertools import product

def cover_cost(n, m, edges):
    # Enumerate left selections. The necessary right set is then forced.
    return min(max(s.bit_count(), len({j for i,j in edges if not (s>>i)&1}))
               for s in range(1<<n))

def encode(x,y,S,T):
    k=min(len(S),len(T))
    return (tuple(((x>>S[a])^(y>>T[a]))&1 for a in range(k))
            +tuple((x>>i)&1 for i in S[k:])+tuple((y>>j)&1 for j in T[k:]))

def check_codes():
    graphs=checks=0
    for n,m in product(range(1,4),repeat=2):
        candidates=list(product(range(n),range(m)))
        for em in range(1<<len(candidates)):
            edges=[e for k,e in enumerate(candidates) if (em>>k)&1]
            opts=[]
            for mask in range(1<<n):
                S=[i for i in range(n) if (mask>>i)&1]
                T=sorted({j for i,j in edges if i not in S})
                opts.append((max(len(S),len(T)),S,T))
            k,S,T=min(opts)
            seen=set()
            for x,y in product(range(1<<n),range(1<<m)):
                c=encode(x,y,S,T)
                seen.add(c)
                for i,j in edges:
                    if i in S:  # Read Y, recover X_i.
                        a=S.index(i)
                        v=c[a]^((y>>T[a])&1) if a<len(T) else c[a]
                        got=v^((y>>j)&1)
                    else:       # Read X, recover Y_j.
                        a=T.index(j)
                        v=c[a]^((x>>S[a])&1) if a<len(S) else c[a]
                        got=v^((x>>i)&1)
                    assert got==((x>>i)^(y>>j))&1
                    checks+=1
            assert len(seen)==1<<k
            graphs+=1
    print(f"{graphs} graphs, {checks} exact code/edge/state checks (up to 3x3).")

def check_fibers():
    # Independently enumerate each cell and test BOTH actions per edge by
    # running the decoder consistency test directly, without covers.
    n=m=2
    edges=list(product(range(n),range(m)))
    states=list(product(range(1<<n),range(1<<m)))
    maximum=[0]*(1<<len(edges))
    for mask in range(1,1<<len(states)):
        cell=[s for k,s in enumerate(states) if (mask>>k)&1]
        gs=0
        for k,(i,j) in enumerate(edges):
            dx,dy={},{}
            for x,y in cell:
                v=((x>>i)^(y>>j))&1
                dx[x]=dx.get(x,0)|(1<<v)
                dy[y]=dy.get(y,0)|(1<<v)
            if 3 not in dx.values() or 3 not in dy.values():
                gs|=1<<k
        sub=gs
        while True:
            maximum[sub]=max(maximum[sub],len(cell))
            if sub==0: break
            sub=(sub-1)&gs
    for em,achieved in enumerate(maximum):
        E=[e for k,e in enumerate(edges) if (em>>k)&1]
        assert achieved==1<<(n+m-cover_cost(n,m,E))
    print("65,535 nonempty candidate cells; exact maximum verified for all 16 2x2 graphs.")

def check_stars():
    for n in (2,3,8,16):
        edges=[(0,j) for j in range(1,n)]+[(i,0) for i in range(1,n)]
        assert cover_cost(n,n,edges)==1
        assert min(len({i for i,_ in edges}),len({j for _,j in edges}))==n
    print("Opposing-star examples checked at n=2,3,8,16.")

if __name__=="__main__":
    check_codes()
    check_fibers()
    check_stars()
