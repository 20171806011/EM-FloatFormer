#!/usr/bin/env python3
"""Exact tests of finite-group and quantized-circle bridge routing."""
from itertools import permutations, product

def cache(X,Y,S,T,m,inv):
    k=min(len(S),len(T))
    out=[m(X[S[a]],inv(Y[T[a]])) for a in range(k)]
    if k:
        if len(S)>k:
            out.extend(m(X[i],inv(X[S[0]])) for i in S[k:])
        else:
            out.extend(m(Y[j],inv(Y[T[0]])) for j in T[k:])
    elif S:
        out=[m(X[S[0]],inv(Y[0]))]+[m(X[i],inv(X[S[0]])) for i in S[1:]]
    elif T:
        out=[m(X[0],inv(Y[T[0]]))]+[m(Y[j],inv(Y[T[0]])) for j in T[1:]]
    return out

def query(c,Z,S,T,i,j,m,inv,readY):
    k=min(len(S),len(T))
    if readY:
        a=S.index(i)
        if a<k:
            Xhat=m(c[a],Z[T[a]])
        else:
            base=m(c[0],Z[T[0] if T else 0])
            Xhat=base if not k and a==0 else m(c[a],base)
        return m(Xhat,inv(Z[j]))
    a=T.index(j)
    if a<k:
        Yhat=m(inv(c[a]),Z[S[a]])
    else:
        base=m(inv(c[0]),Z[S[0] if S else 0])
        Yhat=base if not k and a==0 else m(c[a],base)
    return m(Z[i],inv(Yhat))

def subsets(n):
    return [[i for i in range(n) if (mask>>i)&1] for mask in range(1<<n)]

def finite(G,m,inv):
    checks=0
    for n,r in ((1,1),(1,2),(2,1),(2,2)):
        covers=list(product(subsets(n),subsets(r)))
        for X,Y,h in product(product(G,repeat=n),product(G,repeat=r),G):
            Xt=tuple(m(x,h) for x in X); Yt=tuple(m(y,h) for y in Y)
            for S,T in covers:
                c=cache(X,Y,S,T,m,inv)
                assert len(c)==max(len(S),len(T))
                for i,j in product(range(n),range(r)):
                    target=m(X[i],inv(Y[j]))
                    if i in S:
                        assert query(c,Yt,S,T,i,j,m,inv,True)==target
                        checks+=1
                    if j in T:
                        assert query(c,Xt,S,T,i,j,m,inv,False)==target
                        checks+=1
    return checks

def s3():
    G=list(permutations(range(3)))
    def m(a,b): return tuple(a[b[i]] for i in range(3))
    def inv(a): return tuple(a.index(i) for i in range(3))
    assert any(m(a,b)!=m(b,a) for a,b in product(G,repeat=2))
    return G,m,inv

def quantized():
    from random import Random
    rng=Random(20261206)
    count=0
    for M in (4,7,13,37):
        # Circle in exact integer ticks; M code points separated by 16 ticks.
        N=16*M
        m=lambda a,b:(a+b)%N
        inv=lambda a:(-a)%N
        q=lambda a:(16*((a+8)//16))%N
        for _ in range(5000):
            X,Y,h=tuple(rng.randrange(N) for _ in range(4)),tuple(rng.randrange(N) for _ in range(4)),rng.randrange(N)
            S,T=rng.choice(subsets(4)),rng.choice(subsets(4))
            c=list(map(q,cache(X,Y,S,T,m,inv)))
            for i,j in product(range(4),repeat=2):
                for readY in (False,True):
                    if not (i in S if readY else j in T): continue
                    Z=tuple(m(a,h) for a in (Y if readY else X))
                    pred=query(c,Z,S,T,i,j,m,inv,readY)
                    err=(pred-X[i]+Y[j])%N
                    assert min(err,N-err)<=16
                    count+=1
    return count

if __name__=='__main__':
    for k in (2,3):
        print(f'C{k}: {finite(range(k),lambda a,b:(a+b)%k,lambda a:(-a)%k)} exact decodes')
    print(f'S3: {finite(*s3())} exact decodes')
    print(f'Quantization: {quantized()} exact integer-tick bounds checked')
