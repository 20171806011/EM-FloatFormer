#!/usr/bin/env python3
from itertools import permutations,product,combinations
from collections import Counter
from pathlib import Path
from json import loads,dumps

S=tuple(range(9)); U=tuple(range(3))
def pos(x):return divmod(x,3)
def bitball(x):return {y for y in S if any(a==b for a,b in zip(pos(x),pos(y)))}
def inv(p):
    z=[0]*len(p)
    for i,x in enumerate(p):z[x]=i
    return z
def compose(h,g):return [h[x] for x in g]
P=[v for v in product((1,2),repeat=4) if (v[0]*v[3]-v[1]*v[2])%3]
def code(A,B,mask):
    E=[(a-b)%3 for a,b in zip(A,B)]
    x,y= (E[0],E[2]) if E[0] or E[2] else (E[1],E[3])
    C=[[[None]*9 for _ in U] for _ in U]
    for k in S:
        c0,d0=pos(k)
        M=B if mask>>((x*d0-y*c0)%3)&1 else A
        for u in S:
            a,b=pos(u)
            c=(M[0]*a+M[1]*b+c0)%3
            d=(M[2]*a+M[3]*b+d0)%3
            assert C[c][d][u] is None
            C[c][d][u]=k
    T=[compose(C[0][d],inv(C[0][0])) for d in U]
    good=all(C[c][d]==compose(T[d],C[c][0]) for c,d in product(U,repeat=2))
    return C,T,good
def action(a,x):
    return x if a==0 else ((a-1)*3+x%3 if a<4 else x//3*3+a-4)
def options(p):
    if p==list(S):return [(0,)*9]
    out=[]
    for side in (0,1):
        can=[any(all(action(a,u)==p[u] for u in S if pos(u)[side]==i) for a in range(7)) for i in U]
        out.append(tuple(1 if can[pos(u)[side]] else 2 for u in S))
    return out
def verify_cert():
    hist=Counter()
    for z in map(loads,Path("terminal_hall.jsonl").read_text().splitlines()):
        C,T,good=code(z["M"],z["N"],z["coset_mask"])
        assert good
        F=z["F"];P0=z["P0"]
        K=compose(P0,compose(F,inv(C[0][0])))
        Ps=[compose(K,compose(C[c][0],inv(F))) for c in U]
        assert Ps[0]==P0
        assert all(v in bitball(u) for p in Ps for u,v in enumerate(p))
        exists=False
        for costs in product(*(options(p) for p in Ps)):
            if all(((z["early"]>>(i%3))&1)+costs[c][F[i]]<=2 for i,c in product(S,U)):
                exists=True;break
        assert exists
        Qr=[compose(K,compose(t,inv(K))) for t in T]
        allow=[set.intersection(*(bitball(inv(Q)[i]) for Q in Qr)) for i in S]
        assert [sum(1<<b for b in a) for a in allow]==z["terminal_allowed_masks"]
        J=[i for i in S if (z["terminal_Hall_subset"]>>i)&1]
        assert J and len(set.union(*(allow[i] for i in J)))<len(J)
        hist[len(J)]+=1
    return hist
def verify_OA():
    squares=[]
    for rows in product(tuple(permutations(U)),repeat=3):
        if all(len({R[j] for R in rows})==3 for j in U):squares.append(tuple(x for R in rows for x in R))
    expect={tuple((s*a+t*b+k)%3 for a,b in product(U,repeat=2)) for s,t,k in product((1,2),(1,2),U)}
    assert set(squares)==expect
    orthog=sum(len(set(zip(p,q)))==9 for p,q in product(squares,repeat=2))
    assert orthog==72
    n=m=0
    for i,A in enumerate(P):
        for j in range(i,len(P)):
            B=P[j];a,b,c,d=((x-y)%3 for x,y in zip(A,B))
            if (a*d-b*c)%3:continue
            for k in ([0] if i==j else range(1,7)):
                C,T,g=code(A,B,k);n+=1;m+=g
    assert (n,m)==(104,32)
    return len(squares),orthog,n,m
def verify_upper():
    words=list(product(U,repeat=4))
    out={x:((2*x[0]+x[1]+x[2])%3,(x[0]+x[1]+x[3])%3) for x in words}
    n=0
    for k in range(3):
        for erase in combinations(range(4),k):
            seen=set()
            for x in words:
                u=tuple(x[i] for i in range(4) if i not in erase),out[x]
                assert u not in seen;seen.add(u);n+=1
    return n
if __name__=="__main__":
    h=verify_cert()
    assert h=={1:96,2:96}
    A,B,C,D=verify_OA()
    assert verify_upper()==891
    print(dumps({"independent_Hall_witness_sizes":h,"ternary_Latin_squares":A,"orthogonal_ordered_pairs":B,
        "endpoint_partitions":C,"separable_endpoint_partitions":D,"explicit_upper_full_mask_cases":verify_upper()},indent=2))
