#!/usr/bin/env python3
from itertools import combinations,product

def mask(n,route):
    if n==2: return 5 if route<2 else 3
    return {0:25,1:11,2:11,3:11,4:19,8:21}.get(route,7)

def targets(n,x,y):
    return tuple([((x&1)^((y>>j)&1)) for j in range(1,n)]
                + [((y&1)^((x>>i)&1)) for i in range(1,n)])

def test_certificates():
    count=0
    for n in (2,3):
        for route in range(1<<(2*n-2)):
            selected=mask(n,route)
            assert selected.bit_count()==n
            for value in range(1<<(2*n)):
                for w in range(value):
                    if (value^w)&~selected: continue
                    x,y=value%(1<<n),value>>n
                    u,v=w%(1<<n),w>>n
                    assert any(a!=b and (((y^v) if (route>>i)&1 else (x^u)).bit_count()<=1)
                               for i,(a,b) in enumerate(zip(targets(n,x,y),targets(n,u,v))))
                    count+=1
    print(f"{count} distinct pairs conflict within a frozen-complement cube.")

def words(n, e, s, x):
    out=set()
    for k in range(min(n,e)+1):
        for P in combinations(range(n),k):
            p=sum(1<<j for j in P)
            remain=tuple(j for j in range(n) if not (p>>j)&1)
            for l in range(min(s,len(remain))+1):
                for Q in combinations(remain,l):
                    out.add((p, (x&~p)^sum(1<<j for j in Q)))
    return out

def test_corruption():
    count=0
    for n,e,s in product(range(1,7),range(3),range(3)):
        base=words(n,e,s,0)
        for v in range(1<<n):
            assert bool(base & words(n,e,s,v))==(v.bit_count()<=e+2*s)
            count+=1
    print(f"{count} observed-word intersection checks for marked and silent corruption.")

def multiply(a,b,m,p):
    out=0
    while b:
        if b&1: out^=a
        b>>=1
        a<<=1
        if a&(1<<m): a^=p
    return out

def power(a,k,m,p):
    out=1
    for _ in range(k): out=multiply(out,a,m,p)
    return out

def test_moments():
    count=0
    for m,p in ((2,0b111),(3,0b1011),(4,0b10011),(5,0b100101)):
        for a in range(1,1<<m):
            assert {multiply(a,b,m,p) for b in range(1,1<<m)}==set(range(1,1<<m))
        n=min(12,(1<<m)-1)
        for D in range(1,8):
            r=D//2
            columns=[[power(a,k,m,p) for k in range(1,2*r,2)] for a in range(1,n+1)]
            for size in range(1,min(n,D)+1):
                for support in combinations(range(n),size):
                    s=[0]*r
                    for i in support:
                        for j in range(r): s[j]^=columns[i][j]
                    assert any(s) or (D%2 and size%2)
                    count+=1
    print(f"{count} exact nonzero-syndrome checks over four binary fields.")

if __name__=='__main__':
    test_certificates()
    test_corruption()
    test_moments()
