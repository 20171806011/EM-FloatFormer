"""Search periodic two-sided depth-two gates on a circular chain of panels."""
import numpy as np,itertools,time,sys
NQ=.452635694307432016913
NR=.283617917258344563047
from functools import lru_cache
def library(d,allg=False):
    y=np.arange(1<<d)
    roots=(y[None,:]>>np.arange(d)[:,None])&1
    children=np.vstack([roots,1-roots,np.zeros_like(y),np.ones_like(y)])
    tables=[np.where(a,c,b) for a,b,c in itertools.product(roots,children,children)]
    H=np.unique(tables,axis=0)
    if not allg:H=H[(H[:,0]==0)&(H.max(1)>0)]
    S=np.array([[np.any(f!=f[y^(1<<i)]) for i in range(d)] for f in H])
    return H,S
class Panels:
 def __init__(self,m,L,B,q=NQ,r=NR,allg=False,seed=1001):
    self.r=r;self.q=q
    self.rng=np.random.default_rng(seed)
    self.m=m
    self.L=L;self.B=B
    n=self.n=1<<m;D=self.D=n*n
    self.H,self.S=library(2*m,allg)
    self.Hd=self.H.astype(float)
    self.pop=self.S.sum(1)
    self.G=len(self.H)
    z=np.arange(n)
    bits=self.bits=(z[:,None]>>np.arange(m))&1
    self.factor=(q**(bits.sum(1)[:,None]+bits.sum(1)[None,:])/(1+q*q+2*q*r*r)**m)[None,None,:,: ,None]
    self.W=r**(self.H[:,None,:]^np.arange(2)[None,:,None])
    self.U=np.empty((L,2*m,B),int)
    self.Da=np.empty((L,2*m,B,n,n,n))
    self.T=np.empty((L,B,D,D))
 def update(self,i,j):
    m=self.m;n=self.n
    ids=self.U[i,j]
    v=self.W[ids[:,None],self.bits[None,:,j%m]].reshape(self.B,n,n,n)
    # F reads low prev-y, high curr-y; G reads low curr-x, high next-x
    T=self.Da[i,j]
    T[:]=v.transpose(0,3,1,2)
 def fresh(self,i):
    m,n=self.m,self.n
    T=self.T[i].reshape(self.B,n,n,n,n)
    T[:]=self.factor*self.Da[i,:m].prod(0)[...,None]*self.Da[i,m:].prod(0)[:,None,...]
 def trace(self):
    K=self.T[0]
    for A in self.T[1:]:K=K@A
    return np.trace(K,axis1=-1,axis2=-2)
 def initialize(self,dense=0):
    m=self.m
    for i in range(self.L):
        for j in range(2*m):
            aim=(m+j)%(2*m)
            if dense==0:mask=self.pop>=1
            elif dense==1:mask=self.S[:,aim]&(self.pop>=2)
            elif dense==2:mask=self.S[:,aim]&(self.pop==3)
            elif dense==3:mask=self.S[:,aim]&(self.pop==1)
            else:mask=(self.pop==3)
            self.U[i,j]=self.rng.choice(np.flatnonzero(mask),self.B)
            self.update(i,j)
        self.fresh(i)
 def step(self,i,j,K,temp,pin=0,diagnose=False):
    m,n=self.m,self.n
    d=self.Da[i,j]
    T=self.T[i].reshape(self.B,n,n,n,n)
    V=(K.swapaxes(1,2)*self.T[i]).reshape(T.shape)
    if j<m:
        a=V.sum(-1)/d
        ran=self.bits[:,j]
    else:
        a=V.sum(1)/d
        ran=self.bits[:,j-m]
    # a has shape (B,low,site,high)
    s0=a[:,:,ran==0,:].sum(2).transpose(0,2,1).reshape(self.B,-1)
    s1=a[:,:,ran==1,:].sum(2).transpose(0,2,1).reshape(self.B,-1)
    v=(s0+self.r*s1).sum(1)[:,None]+(1-self.r)*(s1-s0)@self.Hd.T
    if diagnose:
        assert np.max(np.abs(v[np.arange(self.B),self.U[i,j]]-self.trace()))<2.e-11
    if pin>=1:
        aim=(j+m)%(2*m)
        v[:,~self.S[:,aim]]=-1.
        if pin>=2:v[:,self.pop<2]=-1.
        if pin>=3:v[:,self.pop<3]=-1.
    if temp:
        sel=np.argmax(np.log(np.maximum(1.e-80,v))+temp*self.rng.gumbel(size=v.shape),axis=1)
    else:
        sel=np.argmax(v,axis=1)
    self.U[i,j]=sel
    self.update(i,j)
    self.fresh(i)
    if diagnose:assert np.max(np.abs(v[np.arange(self.B),sel]-self.trace()))<2.e-11
 def sweep(self,temp=0.,pin=0,diag=False):
    after=[None]*self.L
    step=np.arange(self.L)
    if self.rng.integers(2):step=step[::-1]
    r=step[0]>0
    for pos in range(self.L-2,-1,-1):
        a=self.T[step[pos+1]]
        aft=after[pos+1]
        after[pos]=a if aft is None else (aft@a if r else a@aft)
    before=None
    for pos,i in enumerate(step):
        aft=after[pos]
        if before is None:K=aft
        elif aft is None:K=before
        else:K=before@aft if r else aft@before
        for j in self.rng.permutation(2*self.m):
            self.step(i,j,K,temp,pin,diag)
        if pos+1<self.L:before=self.T[i] if before is None else (self.T[i]@before if r else before@self.T[i])
    return self.trace()
 def graph(self):
    n=self.m*self.L;m=self.m
    A=np.zeros((self.B,2*n,2*n),bool)
    for i in range(self.L):
        a=self.S[self.U[i]].transpose(1,0,2)
        for j in range(2*m):
            c=(i*m+j)%n
            p0=((i-1)*m+j)%n
            A[:,i*m:(i+1)*m,n+p0]=a[:,:m,j]
            A[:,n+i*m:n+(i+1)*m,c]=a[:,m:,j]
    return A
 def report(self):
    v=self.trace(); A=self.graph()
    R=A|A.transpose(0,2,1)
    for _ in range((len(R[0])-1).bit_length()):
        R|=R@R
    involved=(self.pop[self.U]==3).any((0,1))
    connected=R[:,0].all(1)
    return v,involved,connected
 def run(self,nrep,diag=False):
    t=time.perf_counter()
    top=[-1.]*4;wins=[None]*4;count=np.zeros(4,int)
    steps=0
    def track(v):
        nonlocal steps
        steps+=1
        if v.max()>1+1.e-10:
            print('HIT',repr(float(v.max())),self.U[:,:,v.argmax()].tolist(),flush=True)
            raise RuntimeError('check')
        if steps%2==0:
            v,I,C=self.report()
            for a,mask in enumerate([np.ones_like(C),I,C,C&I]):
                count[a]+=mask.sum()
                if mask.any() and v[mask].max()>top[a]+1.e-13:
                    top[a]=float(v[mask].max())
                    wins[a]=self.U[:,:,np.where(mask,v,-1).argmax()].tolist()
    for t0 in range(nrep):
        self.initialize(t0%5)
        track(self.trace())
        for k in range(14):
            pin=(3 if t0%3 else 2) if k<3 else (2 if t0%2 else 1) if k<7 else (1 if t0%3 else 0) if k<10 else 0
            temp=[.012,.004,.0001,.009,.004,.001,0.,.004,.0008,0.,.001,0.,0.,0.][k]
            track(self.sweep(temp,pin,diag and t0==0))
        if t0%max(1,nrep//5)==0:
            print(t0,round(time.perf_counter()-t,3),top,count.tolist(),flush=True)
    print('done',self.m,self.L,self.B,nrep,self.G,round(time.perf_counter()-t,3),top,count.tolist(),self.B*nrep*14*2*self.m*self.L*self.G,flush=True)
    for j,w in enumerate(wins):
        print(j,w,flush=True)

jobs=[[2,4,384,700,False,31703],[2,9,192,300,False,31704],[3,3,48,430,False,31705],[3,6,32,240,True,31706]]
if __name__=="__main__":
    args=sys.argv[1:]
    if args==['smoke']:
        for m,L,_,_,a,seed in jobs:Panels(m,L,3,allg=a,seed=seed).run(1,diag=True)
    else:
        ids=list(map(int,args)) if args else range(len(jobs))
        for i in ids:
            m,L,B,nrep,a,seed=jobs[i]
            Panels(m,L,B,allg=a,seed=seed).run(nrep)
