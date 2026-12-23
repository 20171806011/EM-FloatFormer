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

class Hub:
 def __init__(self,m,L,H,B,offsets,seed,allg=False,diag=False):
    self.m=m;self.L=L;self.H=H;self.B=B
    self.offsets=offsets
    self.diag=diag
    self.gates=2*m*L+2*H
    self.rng=np.random.default_rng(seed)
    q=NQ;r=NR;P=1+q*q+2*q*r*r
    self.masks,self.S=library(2*m+H,allg)
    self.h64=self.masks.astype(float).T
    self.cnt=self.S.sum(1)
    self.H0=np.any(self.S[:,2*m:],axis=1)
    self.H1=np.any(self.S[:,:2*m],axis=1)
    self.G=len(self.S)
    n=self.n=1<<m;R=self.R=1<<H
    D=self.D=n*n;ZZ=self.ZZ=R*R
    nn=np.arange(n)
    self.bits=(nn[:,None]>>np.arange(m))&1
    zz=np.arange(ZZ)
    a=self.a=zz%R;b=self.b=zz//R
    hp=self.hp=(zz[:,None]>>np.arange(2*H))&1
    self.hh=np.arange(B*ZZ)//ZZ
    self.hubterm=q**hp.sum(1)/P**H
    self.site=(q**(self.bits.sum(1)[:,None]+self.bits.sum(1)[None,:])/P**m)[None,None,None,:,:,None]
    self.out={}
    self.faces=[[] for k in range(L)]
    self.nodes=[]
    self.HS={}
    for i in range(L):
        for j in range(2*m):
            x=np.broadcast_to(self.bits[None,:,j%m],(ZZ,n))
            self.nodes.append((i,j<m,x,j))
            self.faces[i].append(len(self.nodes)-1)
    for j in range(2*H):
        i=offsets[j]%L
        x=np.broadcast_to(hp[:,j,None],(ZZ,n))
        self.nodes.append((i,j<H,x,2*m+j))
        self.faces[i].append(len(self.nodes)-1)
    self.U=np.empty((self.gates,B),int)
    self.Da=np.empty((self.gates,B,ZZ,n,n,n))
    self.T=np.empty((L,B,ZZ,D,D))
    self.weights=r**(self.masks[:,None,:]^np.arange(2)[None,:,None])
    self.slt=[];cache={}
    for k,(i,isx,x,j) in enumerate(self.nodes):
        gh=(b if isx else a)
        if j not in cache:cache[j]=self.weights.reshape(self.G,2,R,n,n)[:,x,gh[:,None]].transpose(0,1,4,2,3)
        self.slt.append(cache[j])
    self.masks0=[]
    for k,(i,isx,x,j) in enumerate(self.nodes):
        aim=(m+j)%(2*m) if j<2*m else 2*m+(j-2*m)%H
        cond=self.S[:,aim]
        hub=self.H0 if j<2*m else self.H1
        self.masks0.append((cond,hub))
 def update(self,k):
    self.Da[k]=self.slt[k][self.U[k]]
 def fresh(self,i):
    T=self.T[i].reshape(self.B,self.ZZ,self.n,self.n,self.n,self.n)
    T[:]=self.site
    for k in self.faces[i]:
        if self.nodes[k][1]:T*=self.Da[k][...,None]
        else:T*=self.Da[k][:,:,None,...]
 def trace(self):
    v=self.T[0]
    for t in self.T[1:]:v=v@t
    return np.trace(v,axis1=-1,axis2=-2)@self.hubterm
 def init(self,kind):
    for k in range(self.gates):
        cond,hub=self.masks0[k]
        pin=np.ones_like(cond)
        if kind==0:pin&=cond
        if kind==1:pin&=cond&(self.cnt==3)
        if kind==2:pin&=cond&hub&(self.cnt==3)
        if kind==3:pin&=hub&(self.cnt==3)
        if kind==4:pin&=cond&hub&(self.cnt==2)
        if kind==5:pin&=cond&(self.cnt==1)
        self.U[k]=self.rng.choice(np.flatnonzero(pin),self.B)
        self.update(k)
    for i in range(self.L):self.fresh(i)
 def step(self,i,k,K,temp,pin,freeze):
    n=self.n
    # T has row=(previous Y, X), column=(Y, next X)
    _,isx,x,j=self.nodes[k]
    w=(K.swapaxes(-1,-2)*self.T[i]).reshape(self.B,self.ZZ,n,n,n,n)
    V=(w.sum(-1) if isx else w.sum(2))/self.Da[k]
    # V has axes batch, hub, low, target, high
    V*=self.hubterm[None,:,None,None,None]
    u=V.sum((1,2,3,4))
    z=(V*(2*x[None,:,None,:,None]-1)).sum(3).swapaxes(-1,-2).reshape(self.B,self.R,self.R,n*n)
    z=z.sum(2 if isx else 1).reshape(self.B,-1)
    score=(.5*(1+NR)*u-.5*(1-NR)*z.sum(1))[:,None]+(1-NR)*z@self.h64
    if self.diag:assert np.max(np.abs(self.trace()-score[np.arange(self.B),self.U[k]]))<5.e-10
    cond,hub=self.masks0[k]
    if pin>0:score[:,~cond]=-1.
    if pin>=2:score[:,self.cnt<pin]=-1.
    if freeze:score[:,~hub]=-1.
    if temp>0:
        self.U[k]=np.argmax(np.log(np.maximum(score,1.e-80))+temp*self.rng.gumbel(size=score.shape),axis=1)
    else:self.U[k]=np.argmax(score,axis=1)
    self.update(k);self.fresh(i)
    if self.diag:assert np.max(np.abs(self.trace()-score[np.arange(self.B),self.U[k]]))<5.e-10
 def sweep(self,temp,pin,gate):
    aft=[None]*self.L
    seq=np.arange(self.L)
    if self.rng.integers(2):seq=seq[::-1]
    rev=seq[0]>0
    for r in range(self.L-2,-1,-1):
        T=self.T[seq[r+1]]
        aft[r]=T if aft[r+1] is None else (aft[r+1]@T if rev else T@aft[r+1])
    bef=None
    for r,i in enumerate(seq):
        if bef is None:K=aft[r]
        elif aft[r] is None:K=bef
        else:K=bef@aft[r] if rev else aft[r]@bef
        for k in self.rng.permutation(self.faces[i]):
            fr=gate==1 and k>=2*self.m*self.L or gate==2 or gate==3 and (k>=2*self.m*self.L or k%(2*self.m)==0)
            self.step(i,k,K,temp,pin,fr)
        if r+1<self.L:bef=self.T[i] if bef is None else (self.T[i]@bef if rev else bef@self.T[i])
    return self.trace()
 def flags(self):
    n=self.m*self.L+self.H
    hub=np.arange(2*self.m,self.S.shape[1])
    uses=self.S[self.U]
    ternary=(self.cnt[self.U]==3).any(axis=0)
    A=uses[:2*self.m*self.L,:,-self.H:].sum((0,2))
    F=(uses[2*self.m*self.L:,:,:2*self.m].any(2)).all(0)
    return [np.ones(self.B,bool),ternary,(A>=self.L)&F,(A>=self.L)&F&ternary]
 def run(self,reps):
    top=np.full(4,-1.);winners=[None]*4;counts=np.zeros(4,int);t=time.perf_counter()
    ntests=0
    for rep in range(reps):
        self.init(rep%7)
        for t0,tmp in enumerate([.018,.006,.0001,.012,.002,0.,.005,.0007,0.,.002,.0002,0.,0.,0.]):
            pin=(3 if rep%3 else 2) if t0<3 else (2 if rep%2 else 1) if t0<6 else 1 if t0<9 and rep%2 else 0
            gate=2 if t0<3 else (2 if rep%2 else 3) if t0<6 else (3 if rep%4 else 1) if t0<9 else (0 if rep%3 else 1) if t0<12 else 0
            v=self.sweep(tmp,pin,gate);ntests+=self.B*self.gates*self.G
            if v.max()>1+1.e-10:
                print('hit',float(v.max()),self.U[:,v.argmax()].tolist(),flush=True);return
            for j,f in enumerate(self.flags()):
                counts[j]+=f.sum()
                k=np.argmax(np.where(f,v,-1))
                if f[k] and v[k]>top[j]+1.e-13:
                    top[j]=v[k];winners[j]=self.U[:,k].tolist()
        if rep%max(1,reps//6)==0:print('state',rep,round(time.perf_counter()-t,2),ntests,top.tolist(),counts.tolist(),flush=True)
    print('result',reps,round(time.perf_counter()-t,2),ntests,top.tolist(),counts.tolist(),flush=True)
    for i,w in enumerate(winners):print('winner',i,w,flush=True)

jobs=[[1,52,3,16,[0,17,34,0,17,34],48121,False,500],[1,101,4,4,[0,25,50,75,0,25,50,75],48122,False,400],[1,12,5,2,[0,2,4,6,8,0,2,4,6,8],48123,False,750],[2,6,3,4,[0,1,2,0,1,2],48124,False,300],[1,10,4,4,[0,3,5,7,0,3,5,7],48125,True,800]]
if __name__=="__main__":
    if sys.argv[1:]==["smoke"]:
        def validate(h):
           m,L,H=h.m,h.L,h.H
           n=m*L+H
           w=np.arange(1<<(2*n))
           bits=(w[None,:]>>np.arange(2*n)[:,None])&1
           v=np.zeros(len(w),int);P=1+NQ*NQ+2*NQ*NR*NR
           for b in range(h.B):
            v*=0
            for k,(i,isx,_,j) in enumerate(h.nodes):
                site=(k//(2*m))*m+k%m if k<2*m*L else m*L+(k-2*m*L)%H
                target=site+n*(not isx)
                jl=(np.arange(2*m)+(i-int(isx))*m)%(m*L)
                inds=np.r_[jl,m*L+np.arange(H)]+(n if isx else 0)
                code=(1<<np.arange(len(inds)))@bits[inds]
                v+=(bits[target]^h.masks[h.U[k,b],code])
            q0=(NQ**(bits.sum(0))*NR**v).sum()/P**n
            assert abs(q0-h.trace()[b])<1.e-11,(q0,h.trace()[b])
        for m,L,H in [(1,4,3),(1,3,4),(1,3,5),(2,2,3)]:
         h=Hub(m,L,H,2,[k%L for k in range(2*H)],51292,diag=True)
         h.init(2);validate(h)
         h.sweep(.01,2,1)
         validate(h)
         print("validated",m,L,H,flush=True)
        print("smoke OK")
    else:
        which=list(map(int,sys.argv[1:])) if sys.argv[1:] else range(len(jobs))
        for i in which:
            cfg=jobs[i]
            Hub(*cfg[:-1]).run(cfg[-1])
