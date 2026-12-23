"""R304 working note. Integer endpoint tests for small and one-sided ring segments."""
from fractions import Fraction as Q
from itertools import combinations,permutations,product
from functools import lru_cache
import numpy as np
if not __debug__:raise RuntimeError
q=Q('.452635694308432');r=Q('.283617917258445');c=Q('1.1303531785')
ql=Q('.452635694306432');rl=Q('.283617917258245');cu=Q('1.130353179')
assert c*c<1+ql*ql+2*ql*rl**2 and cu**2>1+q*q+2*q*r**2
S=10**6
def bt(i,j):return i>>j&1
@lru_cache(None)
def words(d):
    n=1<<d;z=np.arange(n)
    x=np.array([bt(z,j)for j in range(d)],np.uint8)
    w=np.vstack([np.zeros(n,np.uint8),np.ones(n,np.uint8),x,1-x])
    return np.unique(np.where(x[:,None,None,:],w[None,:,None,:],w[None,None,:,:]).reshape(-1,n),axis=0)
def tab(n):
    def w(a,b,z):return np.array([[int(S*a**i*b**j/z**n)for j in range(n+1)]for i in range(n+1)],np.int64)
    return np.stack([w(ql,rl,cu),1+w(q,r,c)],axis=-1)
A=np.array([0,783,355,885,355,885,710,1000,161,944,401,1000,401,1000,756,1000])
I,J=np.array(list(combinations(range(4),2))).T
D=np.array([7,7,10,10,7,7])
N=0;eq=0;peak=0;rel=0
def test(K,same):
    global N,eq,peak,rel
    L=K[:,:,:,0];U=K[:,:,:,1]
    assert L.min()>=0 and U.max()<=S and (U>=L).all()
    v=U.sum(2).clip(max=S);p=np.argsort(-v,axis=1)
    u=np.take_along_axis(v,p,axis=1)
    d=u.copy();d[:,:-1]-=u[:,1:]
    a=((A[np.cumsum(1<<p,axis=1)]*d).sum(1)+999)//1000
    assert (a<=S).all()and same[a==S].all()
    B=np.zeros(len(K),np.int64)
    for i,j,m in zip(I,J,D):
        U1,U2=U[:,i],U[:,j];L1,L2=L[:,i],L[:,j]
        W=np.maximum(U1[:,I]*U2[:,J]-L1[:,J]*L2[:,I],U1[:,J]*U2[:,I]-L1[:,I]*L2[:,J])
        V=(W*D+m*S-1)//(m*S)
        B+=(V*V).sum(1)
    B[same]=0
    b=(B+S-1)//S
    assert b.max()<=S
    f=b*b;g=S*S-a*a
    assert (100*f<=8*S*S).all()and (100*f<=84*g).all()
    N+=len(K);eq+=int(np.sum(a==S))
    peak=max(peak,int(f.max()));rel=max(rel,int(((f*10**6)//np.maximum(g,1)).max()))
def two():
    w=tab(4);t=np.arange(256)
    C=np.array([0,1,1,2])
    K=np.zeros((256,256,4,2),np.int64)
    for x,y in product(range(4),repeat=2):
        u=C[x^(t>>(2*y)&3)];v=C[y^(t>>(2*x)&3)]
        K[:,:,2*(x&1)+(y&1)]+=w[C[x]+C[y],u[:,None]+v[None,:]]
    f=words(3).astype(int)
    g=(f[:,None,:]+2*f[None,:,:]).reshape(-1,2,4)@np.array([1,4,16,64])
    for h in range(0,len(g),12):
        z=g[h:h+12]
        B=K[z[:,None,None,:],g[None,:,:,None]].reshape(-1,4,4,2)
        same=((z[:,0]==z[:,1])[:,None]&(g[:,0]==g[:,1])).ravel()
        test(B,same)
    print('2x2',N,eq,peak,rel)
def one(m):
    w=tab(m+1);n=1<<m;t=np.arange(2*n)
    W=words(m+1)
    for j in range(1,m):W=W[(W!=W[:,t^(1<<j)]).any(1)]
    for p in permutations(range(1,m)):
        u=sum(bt(t,i)<<j for j,i in enumerate((0,)+p+(m,)))
        v=W[:,u];a=np.arange(len(v));b=(W!=v).argmax(1)
        W=W[W[a,b]<=v[a,b]]
    codes=np.indices((n+1,)*4).reshape(4,-1)
    z=np.arange(n);C=np.array([int(i).bit_count()for i in z])
    for f in W:
        T=np.zeros((2,n+1,2,2,2),np.int64)
        for x,y,b in product(range(2),range(n),range(2)):
            T[x,:n,b,y&1]+=w[x+C[y],(x^f[y+b*n])+C[y^z]]
        L=[T[i%2,v]for i,v in enumerate(codes)]
        K=np.concatenate([np.concatenate(L[:2],axis=2),np.concatenate(L[2:],axis=2)],axis=1)
        same=(codes[0]==codes[2])&(codes[1]==codes[3])&bool((f[:n]==f[n:]).all())
        test(K,same)
    print('1x',m,len(W),N,eq,peak,rel)
for m in range(1,5):one(m)
two()
