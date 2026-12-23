"""Existing short-component test. Run once per exponent 1 and 3. NumPy with int64."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product,permutations
import numpy as np
if not __debug__:raise RuntimeError('enable assertions')
q=Q('.452635694308432');r=Q('.283617917258445');c=Q('1.1303531785')
ql=Q('.452635694306432');rl=Q('.283617917258245')
assert c*c<1+ql*ql+2*ql*rl**2 and 1+q*r<c
I=np.int64;D=10**10;S=5*10**5
def bt(i,j):return (i>>j)&1
def tt(v):return sum(int(z)<<i for i,z in enumerate(v))
@lru_cache(None)
def words(d):
    n=1<<d;z=np.arange(n)
    x=np.array([bt(z,j)for j in range(d)],np.uint8)
    w=np.vstack([np.zeros(n,np.uint8),np.ones(n,np.uint8),x,1-x])
    return np.unique(np.where(x[:,None,None,:],w[None,None,:,:],w[None,:,None,:]).reshape(-1,n),axis=0)
def ess(F,d):
    t=np.arange(1<<d)
    return np.array([np.any(F!=F[:,t^(1<<j)],1)for j in range(d)]).T
def canon(n,m):
    G=words(m+1);A=ess(G,m+1)[:,:m]
    if n==1:B=G[A.all(1)][:,None,:]
    else:
        ok=(A[:,None,:]&A[None,:,:]).any(2)&(A[:,None,:]|A[None,:,:]).all(2)
        B=G[np.column_stack(np.where(ok))]
    for p in permutations(range(m)):
        if not len(B):break
        z=np.arange(2<<m)
        y=sum((bt(z,j)<<i for j,i in enumerate((*p,m))))
        f=B.reshape(len(B),-1);g=B[:,:,y].reshape(len(B),-1)
        i=np.arange(len(B));j=(f!=g).argmax(1)
        B=B[f[i,j]<=g[i,j]]
    return B
def profile(n,m,B):
    x=np.arange(1<<n);y=np.arange(1<<m)
    u=np.array([int(a).bit_count()for a in x]);v=np.array([int(a).bit_count()for a in y])
    k=u[:,None]+v[None,:];H=v[y[:,None]^y[None,:]]
    w=np.array([[1+int(D*q**i*r**j/c**(n+m))for j in range(n+m+1)]for i in range(n+m+1)],I)
    M=[]
    for b in (0,1):
        f=B[:,:,y+(b<<m)].transpose(0,2,1)@(1<<np.arange(n))
        e=u[x[None,:,None]^f[:,None,:]]
        M.append(np.maximum.reduce([w[k,e+h].sum(2)for h in H]))
    return np.stack(M,axis=1)
def allp():
    U=[];A=[];V=[];W=[]
    for n in (1,2):
        for m in range(2*n+2):
            B=canon(n,m)
            if not len(B):continue
            M=profile(n,m,B)
            Z=[(n,m,tuple(map(tt,f)))for f in B]
            U.extend(Z);A.append(M.reshape(len(B),2,-1,2).sum(2))
            if n==2:V.extend(Z);W.append(M)
    def pack(Z):
        P=(np.concatenate(Z)+(D//S)-1)//(D//S)
        assert (P>=0).all()and P.sum(2).max()<11*S//10
        return P
    return U,pack(A),V,pack(W)
def keep(P):
    i=np.argsort(-P.sum((1,2)));k=[]
    while len(i):
        j=i[0];k.append(j)
        i=i[(P[i]>P[j]).any((1,2))]
    return np.array(k)
def scan():
    U,A,V,B=allp()
    M=keep(A);R=A[M]
    print(len(U),len(V),len(M))
    W=np.array([[1+int(S*q**b*r**(b^z)/c)for z in (0,1)]for b in (0,1)],I)
    assert W.max()<S
    for d,H,T in [(1,U,A),(2,V,B)]:
        for g in (d,d+1):
            G=words(g)
            for h in G[ess(G,g).all(1)]:
                Y=W[:,h]
                if g==d:
                    ids=np.flatnonzero((T*Y).sum((1,2))>=S*S)
                    for a in ids:yield (H[a],),d,tt(h)
                else:
                    Z=np.einsum('bui,nbi->nbu',Y.reshape(2,2,1<<d),T).reshape(len(T),4)
                    J=np.flatnonzero((Z@R.reshape(-1,4).T).max(1)>=S**3)
                    for j,a in zip(*np.where(Z[J]@A.reshape(-1,4).T>=S**3)):
                        yield (H[J[j]],U[a]),g,tt(h)
    F=[((R*W[:,::s]).sum(2)+S-1)//S for s in (1,-1)]
    T=R.sum(2);mx=0
    for H in R:
        for L,N in product(F,repeat=2):
            M=(L*H[:,0])@T.T+T@(N*H[:,1]).T
            mx=max(mx,int(M.max()))
    print('three singles',mx,S**3)
    assert mx<S**3
def tensor(C,q=q,r=r,c=c):
    n,m,F=C;out={}
    for b,x,g in product(range(2),range(1<<n),range(1<<m)):
        w=0
        for y in range(1<<m):
            z=tt(bt(a,y+(b<<m))for a in F)
            w+=q**(x.bit_count()+y.bit_count())*r**((x^z).bit_count()+(y^g).bit_count())
        out[b,x,g]=w/c**(n+m)
    return out
ext=(ql*rl/(1+ql*rl),q/(q+rl))
def miss(a,b,k=2):
    if not k or a*b==0:return min(a,b)
    return min(miss(a*x,b*y,k-1)+miss(a*(1-x),b*(1-y),k-1)for x,y in product(ext,repeat=2))
def verify(P,d,h,power):
    if P==((1,0,(2,)),) and (d,h)==(1,2):return 0
    n,m,F=P[0]
    A=tensor(P[0])
    if P==((2,1,(8,8)),)and (d,h)==(2,8):
        if power==1:
            z=0
            for b in (0,1):
                L=[sum(A[b,x,bt(g,x)]*q**b*r**(b^bt(h,x))/c for x in range(4))for g in range(16)]
                assert all(L[8]>=L[g]for g in range(16)if bt(g,3))
                z+=max(L[:8]+L[9:])
            assert z<Q('.998')
            return 0
        cu=Q('1.130353179')
        assert cu**2>1+q*q+2*q*r*r
        W=tensor(P[0],ql,rl,cu)
        w=lambda x,b,g:A[b,x,g]*q**b*r**(b^bt(h,x))/c
        v=lambda x,b,g:W[b,x,g]*ql**b*rl**(b^bt(h,x))/cu
        L,H=ext
        assert 1-H>=L
        for x,b in product(range(3),range(2)):
            assert v(x,b,0)>w(x,b,1)
        a,b=v(0,0,0),w(0,0,1)
        assert a*(1-(b/a)**3)*L**2/3>w(3,0,0)-v(3,0,1)
        assert v(3,0,0)>w(3,0,1) and v(3,1,1)>w(3,1,0)
        ideal=v(3,0,1)+v(3,1,1)
        for p,t in [(1,1),(H,L),(1-L,1-H)]:
            s=p*w(3,0,0)**3+(1-p)*w(3,0,1)**3
            z=t*w(3,1,0)**3+(1-t)*w(3,1,1)**3
            u=Q(int(float(s)**(1/3)*10**8)+1,10**8)
            assert s<u**3 and u<ideal and z<(ideal-u)**3
        return 0
    if len(P)==2:
        l,k,_=P[1];B=tensor(P[1])
        A={(b,x+(y<<n),g+(j<<m)):v*B[b,y,j]for (b,x,g),v in A.items()for y in range(1<<l)for j in range(1<<k)}
        m+=k;nx=n+l
    else:nx=n
    val=0
    for x in range(1<<nx):
        t=x%(1<<d) if len(P)==1 else (x%(1<<(d-1)))+(bt(x,n)<<(d-1))
        W=[[A[b,x,g]*q**b*r**(b^bt(h,t))/c for g in range(1<<m)]for b in (0,1)]
        a,b=map(max,W);s=0
        for i in range(m):
            e=[[max(v for g,v in enumerate(w)if bt(g,i)==j)for j in (0,1)]for w in W]
            for j in (0,1):
                def adj(a,b):return a*(1-(b/a)**power)/power
                s=max(s,miss(adj(a,e[0][j]),adj(b,e[1][1-j])))
        val+=a+b-s
    assert val<(Q('.996084')if power==1 else Q('.998790'))
    return val
patterns=list(scan())
for power in (1,3):
    v=[verify(*p,power)for p in patterns]
    print(power,len(v),v.count(0),max(v)*10**9//1)
    assert len(v)==43 and v.count(0)==2
