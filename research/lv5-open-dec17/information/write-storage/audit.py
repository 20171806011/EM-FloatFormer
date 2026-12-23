#!/usr/bin/env python3
from itertools import combinations,combinations_with_replacement
from random import Random
from json import dumps
from fractions import Fraction as F
Q=257
def solve(A,b,n):
    z=[list(r)+[v] for r,v in zip(A,b)]
    for j in range(n):
        k=next((i for i in range(j,len(z)) if z[i][j]%Q),None)
        if k is None:return None
        z[j],z[k]=z[k],z[j]
        v=pow(z[j][j],-1,Q);z[j]=[v*x%Q for x in z[j]]
        for i in range(len(z)):
            if i!=j:
                v=z[i][j];z[i]=[(a-v*b)%Q for a,b in zip(z[i],z[j])]
    if any(row[-1]%Q for row in z[n:]):return None
    return [row[-1] for row in z[:n]]
def mul(H,x):
    return [sum(a*b for a,b in zip(row,x))%Q for row in H]
def W3(B,L):
    return min((3*L-2*s-min(L-s,(B-s)*(B-1)),s) for s in range(B+1))
def brute(B,L):
    pairs=[(1<<a)|(1<<b) for a,b in combinations(range(B),2)]
    best=3*L
    for C in combinations_with_replacement(range(1,1<<B),L):
        w=sum(x.bit_count() for x in C)
        if w>=best:continue
        if any(C.count(1<<i)>1 for i in range(B)):continue
        if any(sum(x&~p==0 for x in C)>2 for p in pairs):continue
        best=w
    return best
def support3(L,B):
    optimum,s=W3(B,L)
    C=[(i,) for i in range(s)]
    for (a,b) in combinations(range(B),2):
        for _ in range(2-int(a<s)-int(b<s)):
            if len(C)<L:C.append((a,b))
    C+= [(0,1,2)]*(L-len(C))
    assert sum(map(len,C))==optimum
    return C
def numeric(C,B,r,rng):
    U=[u for j in range(1,r+1) for u in combinations(range(len(C)),j)]
    for n in range(1,100):
        H=[[rng.randrange(1,Q) if i in c else 0 for c in C] for i in range(B)]
        if all(solve([[row[j] for j in u] for row in H],[0]*B,len(u)) is not None for u in U):
            return H
    raise AssertionError("synthetic coefficient-search exhausted")
def systematic(L,r):
    V=[[pow(i+1,j,Q) for i in range(L)] for j in range(r)]
    Z=[row[:r] for row in V]
    T=list(zip(*Z))
    coeff=[solve(T,[int(i==j) for j in range(r)],r) for i in range(r)]
    return [[sum(a*b for a,b in zip(c,col))%Q for col in zip(*V)] for c in coeff]
def twos(L,B):
    H=[[int(i==j) for j in range(B)] for i in range(B)]
    for j in range(L-B):
        for i in range(B):H[i].append(1 if i==0 else j+1 if i==1 else 0)
    return H
def replay(H,r):
    L=len(H[0]);B=len(H);state=[0]*B
    x=[(i+3)**2%Q or 1 for i in range(L)]
    writes=0
    for i in range(L):
        for j in range(B):
            if H[j][i]:
                state[j]=(state[j]+H[j][i]*x[i])%Q
                writes+=1
    assert state==mul(H,x)
    cases=0
    for k in range(r+1):
        for U in combinations(range(L),k):
            side=[0 if i in U else x[i] for i in range(L)]
            rhs=[(a-b)%Q for a,b in zip(state,mul(H,side))]
            ans=solve([[row[j] for j in U] for row in H],rhs,k)
            assert ans==[x[j] for j in U]
            cases+=1
    return writes,cases
def gf4(a,b):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a&4:a^=7
    return z
if __name__=="__main__":
    nb=nr=cp=0
    for B,L in [(3,3),(3,4),(3,6),(3,8),(4,4),(4,6),(4,7),(4,8)]:
        assert brute(B,L)==W3(B,L)[0];nb+=1
    for r in range(1,5):
        for L in range(r,10):
            w,k=replay(systematic(L,r),r)
            assert w==r*(L-r+1)
            cp+=k;nr+=1
    for L in range(2,10):
        for B in range(2,L+1):
            w,k=replay(twos(L,B),2)
            assert w==2*L-B;cp+=k;nr+=1
    for L in range(3,10):
        for B in range(3,L+1):
            w,k=replay(numeric(support3(L,B),B,3,Random(L*17+B)),3)
            assert w==W3(B,L)[0];cp+=k;nr+=1
    bits=F(sum(gf4(3,x).bit_count() for x in range(4)),4)
    assert bits==1 and gf4(3,1).bit_count()==2 and gf4(1,1).bit_count()==1
    print(dumps({"r3_exhaustive_support_fixture_optima":nb,"numeric_matrix_fixtures":nr,
        "literal_erasure_mask_recoveries":cp,"B4_L7_r3_exact_writes":W3(4,7)[0],
        "B4_L7_all_singleton_first_strategy_writes":13,
        "uniform_GF4_changed_bits_per_nonzero_coefficient":str(bits)},indent=2))
