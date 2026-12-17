#!/usr/bin/env python3
'''Exact class-conditioned pair transport for D shifts and one W correlation.
This diagnostic is separate from the stated single-center relaxation.
'''
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from itertools import product
import json
if not __debug__:raise RuntimeError('Assertions required')

def degree(k,n):
    g,u,v,w=k
    if g==0:return (0,0,n,0)
    return (int(g==2),v+(g==1),2*w,n-(g!=3)-v-2*w)

def massbins(H,n):
    L={(g,h):Counter()for g,h in product(range(4),repeat=2)}
    for k,a in H.items():
        g,u,v,w=k
        for h,b in enumerate(degree(k,n)):
            if b:L[g,h][w]+=a*b
    assert all(sum(r.values())==sum(L[h,g].values())for (g,h),r in L.items())
    return L

def rearrange(P,Q,reverse):
    src=[[k,P[k]]for k in sorted(P)]
    dst=[[k,Q[k]]for k in sorted(Q,reverse=reverse)]
    val=0
    while src:
        p,q=src[-1],dst[-1]
        m=min(p[1],q[1])
        val+=p[0]*q[0]*m
        p[1]-=m
        q[1]-=m
        if not p[1]:src.pop()
        if not q[1]:dst.pop()
    assert not dst
    return val

def intervals(H,n):
    L=massbins(H,n)
    # For a diagonal block, symmetrizing an optimal pairing preserves
    # its objective and both marginals. The opposite off-diagonal block
    # may always use the transpose of its partner.
    return [sum(rearrange(r,L[h,g],rev)for (g,h),r in L.items()) for rev in (True,False)]

def real_sets():
    # Real six-slot examples with nonzero A_03 and A_05.
    n=6;N=4**n
    masks=[3<<(2*i)for i in range(n)]
    def typ(x):
        d=[(x>>(2*i))&3 for i in range(n)]
        return d.count(1)+d.count(2),d.count(3)
    A=[typ(t)for t in range(N)]
    # Distances among the first three words are 3,4,5.
    S=[0,sum(masks[:5]),masks[0]^masks[1]^masks[5]]
    for i in range(N):
        x=(i*137+721)%N
        if all(sum(A[x^y])>=3 for y in S):S.append(x)
        if len(S)==48:break
    assert len(S)==48
    for m in (3,12,48):
        U=S[:m];H=Counter()
        Y=[]
        for t in range(N):
            C=Counter(A[t^y]for y in U)
            cls=[i for i,k in enumerate(((0,0),(1,0),(0,1)))if C[k]]
            assert len(cls)<=1
            k=(cls[0]if cls else 3,C[2,0],C[1,1],C[0,2])
            H[k]+=1
            Y.append(k)
        direct=0
        for t,k in enumerate(Y):
            neigh=[Y[t^v]for v in masks]
            assert degree(k,n)==tuple(sum(z[0]==g for z in neigh)for g in range(4))
            direct+=k[3]*sum(z[3]for z in neigh)
        pairs=Counter(A[x^y]for x,y in product(U,repeat=2))
        assert pairs[0,5]>0 and pairs[0,3]>0
        assert direct==(12*n-30)*pairs[0,3]+30*pairs[0,5]
        lo,hi=intervals(H,n)
        assert lo<=direct<=hi
        print('real six-slot size',m,'raw correlation range and actual',lo,direct,hi)

def run():
    d=json.loads(Path(__file__).with_name('certificate.json').read_text())
    for name,rec in d['cases'].items():
        H=Counter({(0,0,0,0):F(1)})
        for k,t in rec['weights'].items():
            z=tuple(map(int,k.split(',')))
            if len(z)==7:H[z[:4]]+=F(t)
        lo,hi=intervals(H,192)
        C=2274*F(rec['shells']['0,3'])+30*F(rec['shells']['0,5'])
        assert C==F(rec['transport']['spectral'])
        assert lo<=hi<F(rec['transport']['cap'])<C
        print(name,'range',[float(lo),float(hi)],'required',float(C))
        print('exact max',hi,'deficit',C-hi)
    real_sets()
    print('PASS D-neighbor transport tested separately. No refit.')
if __name__=='__main__':run()
