#!/usr/bin/env python3
"""Supplement T5–T7 and delayed mutually-exclusive reference cross-check; stdlib only."""
from itertools import combinations,product
from collections import defaultdict,Counter
from fractions import Fraction as F
from math import prod
import json
from verify_a import (ZERO,ONE,I,U,QUAD,V,E,ALL,det,real,principal,ip,sc,W,cj,n2,allsets,
                      exists,signed_cycles,phase,edge)
class DS:
    def __init__(self,n):self.p=list(range(n))
    def root(self,a):
        while a!=self.p[a]:a=self.p[a]
        return a
    def join(self,i,j):self.p[self.root(i)]=self.root(j)
    def count(self):return len({self.root(i) for i in range(len(self.p))})
def ds(edges):
    d=DS(4)
    for (i,j) in edges:d.join(i,j)
    return d
def excl():
    cnt=Counter()
    for tags in product(range(3),repeat=6):
        H=tuple(e for k,e in enumerate(E) if tags[k]==1)
        Fs=tuple(e for k,e in enumerate(E) if tags[k]==2)
        dsH=ds(H); inside=tuple((i,j) for i,j in Fs if dsH.root(i)==dsH.root(j))
        s=len(H)-ds(inside).count()+dsH.count()
        # zero phase on a known late edge suffices for exact equality testing
        rows=[c for c in ALL if any(exists(set(H)|f,c) for f in [set()]+[{f} for f in Fs])]
        for q in (2,3):
            seen=set()
            for x in product(range(q),repeat=len(H)):
                d=dict.fromkeys(E,0);d.update(zip(H,x));seen.add(tuple(phase(d,c,q) for c in rows))
                cnt['old_assignments']+=1
            assert len(seen)==q**s;cnt['configurations_at_one_q']+=1
    return dict(cnt)
def cactus():
    count=Counter()
    for n,cy,bridges in [(5,[(0,1,2),(0,3,4)],[]),(6,[(0,1,2),(3,4,5)],[(2,3)])]:
        guard={}
        for p in product(range(4),repeat=2):
            M=[[ (8+i,0) if i==j else ZERO for j in range(n)] for i in range(n)]
            for j,c in enumerate(cy):
                for k,(a,b) in enumerate(signed_cycles(c)):
                    z=U[p[j]] if not k else ONE
                    M[a][b]=z;M[b][a]=cj(z)
            for a,b in bridges:M[a][b]=M[b][a]=ONE
            vals=tuple(real(det(principal(M,z))) for z in allsets(tuple(range(n))))
            count['principal_minors']+=len(vals)
            assert min(vals)>0
            guard.setdefault(tuple(U[u][0] for u in p),[]).append(vals)
        assert len(guard)==9 and len({xs[0] for xs in guard.values()})==9
        for k,xs in guard.items():
            assert len(set(xs))==1 and len(xs)==2**sum(v==0 for v in k)
        count['phase_orbits']+=16;count['minor_signatures']+=9
    return dict(count)
def cycle4():
    count=Counter()
    for d in product(range(1,4),repeat=4):
        for t in range(4):
            M=[[ (v,0) if i==j else ZERO for j in V] for i,v in enumerate(d)]
            for k,(i,j) in enumerate(signed_cycles(QUAD[0])):
                M[i][j]=U[t] if k==3 else ONE;M[j][i]=cj(M[i][j])
            K=prod(d)-sum(prod(d[k] for k in V if k not in (i,j)) for i,j in signed_cycles(QUAD[0]))+2
            val=real(det(M));assert val==K-2*U[t][0]
            proper=list(real(det(principal(M,z))) for z in allsets(V) if len(z)<4)
            psd=(min(proper)>=0 and val>=0);sing=(min(proper)>=0 and val==0)
            assert psd==(min(proper)>=0 and 2*U[t][0]<=K)
            count['matrices']+=1;count['psd']+=int(psd);count['singular_psd']+=int(sing)
    return dict(count)
def bloch(x):
    a,b=x;s=n2(a)+n2(b);v=ip((a,),(b,))
    return tuple(F(w,s) for w in (2*v[0],2*v[1],n2(a)-n2(b)))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def det3(a,b,c):return a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0])
def spinors():
    cols=[(ONE,ZERO),(ZERO,ONE),(ONE,ONE),(ONE,I),(ONE,(-1,0)),(ONE,(0,-1)),(ONE,(2,1)),(ONE,(1,1))]
    N=[ip(x,x)[0] for x in cols];r=[bloch(x) for x in cols]
    M=[[ip(x,y) for y in cols] for x in cols];C=Counter()
    for i,j in combinations(range(len(cols)),2):
        assert F(2*n2(M[i][j]),N[i]*N[j])-1==dot(r[i],r[j]);C['pairs']+=1
    for i,j,k in combinations(range(len(cols)),3):
        a,b,c=r[i],r[j],r[k];x,y=W(M,(i,j,k));l=N[i]*N[j]*N[k]
        assert F(4*x,l)==1+dot(a,b)+dot(b,c)+dot(c,a) and F(4*y,l)==det3(a,b,c)
        C['triads']+=1;C['nonzero_chirality']+=int(y!=0)
    return dict(C)
if __name__=='__main__':
    print(json.dumps({'exclusive_late_reference':excl(),'T5':cactus(),'T6':cycle4(),'T7':spinors()},sort_keys=True,indent=2))

