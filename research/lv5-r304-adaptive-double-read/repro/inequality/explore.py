import numpy as np
from math import comb
q,r=.452635694307432,.283617917258345
P,B=1+q*q+2*q*r*r,1+q*r
L0=(1+q*r*r)/P
M0=B/P
L1=np.array([q*r*(1+q)/P,q*(q+r*r)/P])
M1=np.array([q*r*B/P,q*r*(q+r)/P])
def branches(n):
    A,B=zip(*[(comb(n,t)*L0**(n-t)*L1**t,comb(n,t)*M0**(n-t)*M1**t) for t in range(n+1)])
    return np.stack((A,B),axis=-1)
def funcs(m):
    N=1<<m
    lits=[0,(1<<N)-1]+[sum(((v>>j&1)^s)<<v for v in range(N)) for j in range(m) for s in range(2)]
    return sorted(set((x&z)|(y&~z) for x in lits for y in lits for z in lits[2:]))
def scores(m,F):
    # F.shape = (#models,m); m includes hub; private flags ordinary outside
    V=np.arange(1<<m)
    pc=np.array([v.bit_count() for v in range(1<<m)])
    A=(F[:,:,None]>>V&1).dot(np.eye(1<<m,dtype=int))
    Y=(A.transpose(0,2,1)@(2**np.arange(m)))
    K=r**pc[V[:,None]^V[None,:]]
    B=q**(pc[:,None]+pc[None,:]) * r**pc[V[:,None]^Y[:,None,:]]
    return np.stack([B[:,:,s::2]@K[s::2,:] for s in range(2)],axis=-1)/P**m
def evals(X,n):
    W=branches(n)
    A=np.einsum('xugs,tys->xutgy',X,W,optimize=True)
    return A.max(axis=(3,4)).sum(axis=(1,2))
def show(m,F,nn):
    X=scores(m,F)
    for n in nn:
        z=evals(X,n)
        ix=z.argsort()[-5:][::-1]
        print(n+m,[(F[j].tolist(),float(z[j])) for j in ix],flush=True)
if __name__=="__main__":
 m=3
 N=1<<m
 mask=(1<<N)-1
 leafs=[sum(((v&1)==0 and (v>>j&1))<<v for v in range(N)) for j in range(1,m)]
 F=np.array([[f]+leafs for f in funcs(m)])
 show(m,F,[n-m for n in [20,30,40,45,50,53,54,55,60,70,80,100,105,120,140,147,150,160,170,180]])
