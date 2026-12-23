"""R304. Generate the local certificates for joint_verify.py.
Python 3.12 with NumPy and SciPy. No private data or network calls.
Example: python3 -B joint_generate.py 6 > joint.json
Use joint_verify.py to check the output independently.
"""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
import sys,json,lzma,base64,hashlib,itertools,multiprocessing as mp
import numpy as np, scipy.sparse as sp, scipy.linalg as la
from scipy.linalg.blas import dsyrk
from functools import lru_cache
from time import perf_counter
if not __debug__:raise RuntimeError("enable assertions")
threshold38=.207
lambda38=.158
q=.454
r=.279
@lru_cache(None)
def outputs(d):
 n=1<<d
 y=np.arange(n)
 half=[(y>>j)&1 for j in range(d)]
 v=[np.zeros(n,int),np.ones(n,int)]+half+[1-x for x in half]
 return np.unique(np.array(v+[np.where(a==0,x,z) for a,x,z in itertools.product(half,v,v)]),axis=0)
class Local:
 def __init__(self,d,m,u=None,h=1.,q=q,r=r):
    if u is None:u=(1<<d)-1
    self.d=d;self.m=m;self.u=u
    self.q=q;self.r=r;self.c=c=np.sqrt(1+q*q+2*q*r*r)*h
    self.k=k=u.bit_count()
    z=np.arange(2<<(2*d+k))
    x=self.x=z&1
    y=self.y=(z>>1)%(1<<d)
    Y=self.Y=(y[None,:]>>np.arange(d)[:,None])&1
    b=self.b=(z>>(1+d))%(1<<d)
    t=z>>(1+2*d)
    h0=self.mt=np.array([j for j in range(d) if u>>j&1],int)
    e=self.e=b^sum(((t>>a)&1)<<j for a,j in enumerate(self.mt))
    g=self.g=np.where(x,e,b)
    G=self.G=(g[None,:]>>np.arange(d)[:,None])&1
    B=self.B=(b[None,:]>>np.arange(d)[:,None])&1
    E=self.E=(e[None,:]>>np.arange(d)[:,None])&1
    f=self.f=(m>>y)&1
    self.lbl=np.vstack([x,Y])
    self.val=np.vstack([f,G])
    self.wt=q**self.lbl*r**(self.lbl^self.val)/c
    self.n=len(x)
    self.C=np.log(self.wt[0])
    self.subsets=[]
    self.lam=[]
 def entropy(self,a,h0,w):
    if np.max(w)<1.e-14:return
    pc=np.unique(h0,return_inverse=True)[1]
    self.subsets.append((a,pc))
    self.lam.append(w)
 def setup(self,j0=.2,j1=.2,online=.0,horizon=None):
    self.subsets=[];self.lam=[]
    d,m,u=self.d,self.m,self.u
    x,y=self.x,self.y
    real=1-online
    self.C=np.log(self.wt[0])
    for j in self.mt:
        self.C+=real*(j0*np.log(self.q)*(self.Y[j]-self.x)+j1*np.log(self.r)*((self.Y[j]^self.G[j])-(self.x^self.f)))
    self.cidx=[]
    self.refG=-(self.f*2+self.x)[:,None]
    rf=np.eye(4)
    self.rc=np.zeros((self.n,4))

    if d==3:
        small=(1-(self.f^((m>>(y^1))&1)))*(u&1)
        active=(u>>(1+(y&1)))&1
        self.entropy(x,self.f,online*small/6)
        self.entropy(x,y,online*(2-(u&1)-active)/6)
        self.entropy(x,2*(y&1)+self.f,online*(2-active)/12)
    elif d==2:
        for j in range(2):
            if u>>j&1:
                quiet=1-(self.f^((m>>(y^(1<<j)))&1))
                self.entropy(x,self.Y[1-j],online*quiet/4)
            else:self.entropy(x,y,online*.25)
    else:self.entropy(x,y,online*(2-u)/4)
    o=sorted(range(d),key=lambda j:(u>>j&1, j!=1 if d==3 else False))
    def rates(seq):
        cum=np.zeros(self.n,int)
        pr=[1./(cum+1.)]
        for j in seq:
            cum+=2-(self.B[j]^self.E[j])*(self.typ[j]!=2)
            pr.append(1./(cum+1.))
        return pr+[np.zeros_like(pr[0])]

    def pieces(seq,k,st):
        if k==len(seq):
           yield st,rates(seq)[k]
           return
        j=seq[k]
        pr=rates(seq)
        if not u>>j&1:
           yield st,pr[k]-pr[k+1]
        else:
           t=pr[k]/(1+pr[k])
           yield st,pr[k]-t
           h=self.B[j] if self.typ[j]==2 else (self.B[j]^self.E[j])
           yield st*2+h,t-pr[k+1]
    arr=rates(o)
    w=x*0
    for k in range(d+1):
        for st,rate in pieces(o,k,w):
            wt=.5*rate
            self.entropy(x,st,online*wt)
            u0=st*2+x
            for j in o[:k]:
                if not u>>j&1:continue
                use=self.B[j]^self.E[j]
                self.entropy(self.Y[j],np.where(use,u0,0),online*wt*use)
                u0=u0*2+self.Y[j]
        if k<d:
            j=o[k]
            w=w*8+2*self.B[j]+4*self.E[j]+(1-(self.B[j]^self.E[j]))*self.Y[j]
    for pos,j in enumerate(o):
        if not u>>j&1 or pos==0:continue
        wt=.5*((1/3 if self.typ[j]==2 else 1/2)-arr[pos+1])
        use=self.B[j]^self.E[j]
        short=4*x+2*self.B[j]+self.E[j]
        if pos>=2 and not (u>>o[0]&1):
            shift=.5*((1/5 if self.typ[j]==2 else 1/4)-arr[pos+1])
            self.entropy(self.Y[j],np.where(use,4*short+self.Y[o[0]]+2*self.G[o[0]],0),online*shift*use)
            wt=wt-shift
        self.entropy(self.Y[j],np.where(use,short,0),online*wt*use)

    self.onlinelen=len(self.lam)
    order=sorted(range(d),key=lambda j:((u>>j&1)==0, j!=1 if d==3 else False))
    if horizon is not None:order=order[:horizon]
    w=np.zeros(self.n,int)

    for k in range(len(order)+1):
        for st,rate in pieces(order,k,w):
            self.entropy(x,st,rate*.5*real*(1-self.k*j0))
            self.entropy(x,y+(st<<d),rate*.5*real*(1-self.k*j1))
        if k<len(order):
            j=order[k];w+=((self.B[j]*2+self.E[j])<<(2*j))
    self.tra=len(self.lam)
    rest=np.arange(d)[[(u>>j&1)==0 for j in range(d)]]
    if False and self.k==d:
        h0=np.zeros(self.n,int)
        for j in self.mt:
            self.entropy(self.Y[j],h0,j0*.5*real)
            self.entropy(self.Y[j],h0+(x<<d)+(self.b<<(d+1))+(self.e<<(2*d+1)),j1*.5*real)
            h0+=self.Y[j]<<j
    else:
        from math import comb
        for j in self.mt:
            for s0 in range(1<<d):
                if s0>>j&1:continue
                wt=.5*real/(d*comb(d-1,s0.bit_count()))
                h0=self.y&s0
                self.entropy(self.Y[j],h0,j0*wt)
                self.entropy(self.Y[j],h0+(x<<d)+(self.b<<(d+1))+(self.e<<(2*d+1)),j1*wt)
    return self
 def ops(self,level=0):
    n=self.n;d=self.d
    a=self.lbl
    U=[]
    for s in range(1<<(1+d)):
        dead=[j for j in range(d+1) if s>>j&1]
        live=[j for j in range(d+1) if not s>>j&1]
        mat=np.ones((1,n))
        for j in dead:
            choices=[0,1]+[a[i]^k for i in live if i*j and level>=1 for k in range(2)]
            options=np.stack([(a[j]==z)/self.wt[j] for z in choices])
            mat=(mat[:,None,:]*options[None,:,:]).reshape(-1,n)
        U.extend(mat)
        if 0 in live and level>=1:
            ids=[i for i in live if i];y=sum((a[i]<<k for k,i in enumerate(ids)),np.zeros(n,int))
            h=outputs(len(ids))[:,y]
            ext=self.r**((self.x^h)-(self.x^self.f))
            U.extend((mat[:,None,:]*ext[None,:,:]).reshape(-1,n))
        if level>=2:
            for j in live:
                if j==0:continue
                H=[0,1,self.B[j-1],self.E[j-1]]+([self.x,self.x^1] if 0 in live else [])
                ext=np.stack([self.r**((a[j]^h)-(a[j]^self.val[j])) for h in H])
                U.extend((mat[:,None,:]*ext[None,:,:]).reshape(-1,n))
    self.R=np.array(U)-1
    return self
 def flipdata(self,M=6):
    H=np.zeros((self.n,8))
    n=self.n;d=self.d
    D=np.zeros(n,int)
    for j in range(d):
        if self.u>>j&1:
            D+=(self.B[j]^self.E[j])*(1-2*(self.Y[j]^self.G[j]))
        else:
            piv=((self.m>>(self.y^(1<<j)))&1)^self.f
            e=self.x^self.f
            index=4*self.Y[j]+2*self.G[j]
            H[np.arange(n),index]+=piv*(1-2*e)
            H[np.arange(n),index+1]+=piv*e
    self.H=H
    odds=self.q*self.r**(1-2*self.f[::2]+D[::2])
    self.odds=odds
    self.M=M
    self.arrive=[]
    for m in range(-M,M+1):
        t=odds*self.r**m
        p=1/(1+t)
        f=self.f[::2]
        dp=np.zeros((n//2,8))
        idx=np.arange(n//2)
        dp[idx,2*f]=p*m
        dp[idx,4+2*f]=-(1-p)*m
        dp[idx,2*f+1]=p*max(0,-m)
        dp[idx,4+2*f+1]=(1-p)*max(0,m)
        self.arrive.append((m,p,dp))
    return self
class Role(Local):
 def __init__(self,d,m,u,t,*args,**kw):
    super().__init__(d,m,u,*args,**kw)
    self.t=t; self.typ=[2*((t>>i)&1) for i in range(d)]
 def ops(self,level=2):
    super().ops(level)
    R=[self.R]
    self.ph=[self.x]
    for j in self.mt:
        if self.typ[j]==2:
            self.ph.extend([self.B[j],self.E[j]])
        else:self.ph.append(self.B[j]^self.E[j])
    if len(self.ph)==1:return self
    U=[]
    for bit in self.ph[1:]:
        for v0 in (0,1):
            U.append((self.x==(bit^v0))/self.wt[0]-1.)
            for i in range(self.d):
                U.append(self.r**((self.Y[i]^bit^v0)-(self.Y[i]^self.G[i]))-1.)

    R.append(np.array(U))
    T=np.stack([bit^v0 for bit in self.ph[1:] for v0 in (0,1)])
    rout=np.stack([self.r**((self.Y[i,None]^T)-(self.Y[i,None]^self.G[i,None])) for i in range(self.d)])
    remove=(self.x==T)/self.wt[0]
    for mask in range(1,1<<self.d):
        live=[j for j in range(self.d) if not mask>>j&1]
        mat=np.ones((1,self.n))
        for j in range(self.d):
            if not mask>>j&1:continue
            choices=[0,1]+[self.Y[h]^v0 for h in live for v0 in (0,1)]
            vals=np.stack([(self.Y[j]==d)/self.wt[j+1] for d in choices])
            mat=(mat[:,None,:]*vals).reshape(-1,self.n)
        R.append((mat[:,None,:]*remove).reshape(-1,self.n)-1.)
    n=len(self.ph)
    for j in self.mt:
        if self.typ[j]==0:
            piv=self.B[j]^self.E[j]
            v=np.stack([self.r**((self.Y[j]^np.where(piv,self.G[j],d))-(self.Y[j]^self.G[j])) for d in [0,1,self.x,1-self.x,*T]])
            R.append(v-1.)
    if n<=5:
        ix=(1<<np.arange(n))@np.stack(self.ph)
        vv=outputs(n)[:,ix]
        for j in range(self.d):
            R.append(self.r**((self.Y[j]^vv)-(self.Y[j]^self.G[j]))-1.)
    for i in range(self.d):
        R.append((rout[i,:,None,:]*remove[None,:,:]).reshape(-1,self.n)-1.)
    self.R=np.vstack(R)
    return self
class OrigRole(Role):pass
class Role(OrigRole):
 def ops(self,lv=2):
    super().ops(lv)
    a=self.lbl;b=self.val;e=a^b
    Q=[a-.285,b-.318,a+b+e-.694,.11575-a]
    self.R=np.vstack([self.R,*Q])
    return self

class NewRole(Role):
 def __init__(self,d,m,u,t,high,*args,**kw):
    super().__init__(d,m,u,t,*args,**kw)
    self.h=high
 def ops(self,lv=2):
    super().ops(lv)
    U=[]
    for j in self.mt:
        b,e=self.B[j],self.E[j]
        if (self.t>>j)&1:
            U.extend([b-.285,.11575-b])
        elif (self.h>>j)&1:
            U.extend([.715-(1-b)*e])
        else:U.extend([(b^e)-.285,.11575-(b^e)])
    if U:self.R=np.vstack([self.R,*U])
    return self
 def flow(self):
    E=np.zeros((self.n,24,24))
    for j in self.mt:
        v=self.m
        src=1 if v in (228,78) and j==0 else int(v==14 or v==6 or (v==2 and (self.d==1 or j==0)) or (v in (228,78) and j==1))*2
        tgt=1 if (self.t>>j)&1 else 2*((self.h>>j)&1)
        f0=(self.m>>(self.y&~(1<<j)))&1
        f1=(self.m>>(self.y|(1<<j)))&1
        g0=self.B[j];g1=self.E[j]
        a=self.x+2*f0+4*f1+8*src
        b=self.Y[j]+2*g0+4*g1+8*tgt
        E[np.arange(self.n),a,b]+=1
        E[np.arange(self.n),b,a]-=1
    return E[:,np.triu_indices(24,k=1)[0],np.triu_indices(24,k=1)[1]]
Role=NewRole

class Priority(Role):
 def __init__(self,d,m,u,t,high,split=2,*args,**kwargs):
    super().__init__(d,m,u,t,high,*args,**kwargs)
    h=high; self.split=split
    self.guard=None
    if self.k:
        j=min(self.mt,key=lambda j:(d==3 and j!=1,1-(h>>j&1),j))
        b,e=self.B[j],self.E[j]
        self.guard=b if t>>j&1 else 1-(1-b)*e if h>>j&1 else b^e
 def ops(self,lv=2):
    super().ops(lv)
    if self.split==2:return self
    G=self.guard
    R=[threshold38-self.x] if self.split==-1 else [self.x-threshold38]
    if self.split>=0 and G is not None:
        R.append((threshold38-G)*(2*self.split-1))
    self.R=np.vstack([self.R,*R])
    return self
Role=Priority
def append38(L):
    if L.split==0:return
    s=len(L.lam)
    if L.split==1:
        K=L.guard
        assert K is not None
        for i in range(L.onlinelen,L.tra):
            a,b=L.subsets[i]
            L.entropy(a,2*b+K,lambda38*L.ng[i,0])
    else:
        L.entropy(L.x,L.x*0,lambda38/2)
        L.entropy(L.x,L.y,lambda38/2)
    G=np.zeros((len(L.lam),29,L.n))
    G[:s]=L.ng
    G[L.onlinelen:L.tra,0]*=(1.-lambda38)
    for i in range(s,len(L.lam)):
        G[i,0]=L.lam[i]
    L.ng=G


def role_src(d,m,j):
    if d==3 and j==0:return 1
    if d==1 or m in (6,14) or (m==2 and j==0) or (d==3 and j==1):return 2
    return 0
def tag_src(d,m,j,y):
    return y*0+8*role_src(d,m,j)+((y>>j)&1)+2*((m>>(y&~(1<<j)))&1)+4*((m>>(y|(1<<j)))&1)
def initrates(L):
    L.setup(1/6,1/6,.5)
    L.ng=np.zeros((len(L.lam),29,L.n))
    idx=np.arange(L.n)
    for i,u in enumerate(L.lam):
        t=L.ng[i]
        if i<L.onlinelen:t[1]=u*2
        elif i>=L.tra:
            j=L.mt[(i-L.tra)//(1<<L.d)]
            typ=1 if (L.t>>j)&1 else 2*((L.h>>j)&1)
            if (i-L.tra)%2==0:t[2+typ]=u*12
            else:t[5+8*typ+L.x+2*L.B[j]+4*L.E[j],idx]=u*12
        else:
            t[0]=u*2/(1-L.k/6)
            t[1]=-t[0]
            for j in L.mt:
                if (i-L.onlinelen)%2==0:t[2+role_src(L.d,L.m,j)]-=t[0]
                else:t[5+tag_src(L.d,L.m,j,L.y),idx]-=t[0]
    return L
def prep(args):
    key,seed,q,r,g,depth=args
    cap=.5*np.log(2)+np.log(q)*(.110027864438+g)+np.log(r)*g-.5*np.log(1+q*q+2*q*r*r)
    L=Role(*key,h=np.exp(cap),q=q,r=r).ops(2).flipdata(depth)
    L.key=key; L.name='.'.join(map(str,key))
    L.known=set(seed) | set(range(len(L.R)-(4*(L.d+1)+2*L.k-L.h.bit_count()+int(L.split!=2)+int(L.split in (0,1) and L.k>0)),len(L.R)))
    initrates(L); append38(L)
    L.f0=np.log(L.wt[0]);L.Gall=np.c_[L.flow(),L.H]
    L.cache=[]
    return L

def edge167(L,j):
    p0=(L.m>>(L.y[::2]&~(1<<j)))&1;p1=(L.m>>(L.y[::2]|(1<<j)))&1
    b0=L.B[j,::2];b1=L.E[j,::2]
    A=4*role_src(L.d,L.m,j)+p0+2*p1
    B=4*((L.t>>j&1)+2*(L.h>>j&1))+b0+2*b1
    D=(L.B[:,::2]^L.E[:,::2])*(1-2*(L.Y[:,::2]^L.B[:,::2]))
    u=D.sum(0)-D[j]
    return A,B,L.Y[j,::2],u

class Pair168:
 def __init__(self,types,r=.269,q=.458,MA=2):
    self.types=types=sorted({(a,b)for A,B in types for a,b in ((A,B),(B,A))})
    self.MA=MA; self.io=io=2*MA+3
    self.r=r;self.q=q
    self.size=2*io*len(types)
    self.ix=np.full((12,12),-1,int)
    self.p=p=np.r_[1.,1/(1+r**(-np.arange(-MA,MA+1))),0.]
    self.D=D=np.zeros((len(types),2,io))
    for j,(A,B) in enumerate(types):
        self.ix[A,B]=j
        for y in (0,1):
            f=(A>>y)&1
            b=B&1;e=(B>>1)&1
            Z0=q**y*r**(f+(y^b)); Z1=q**(y+1)*r**((1-f)+(y^e))
            D[j,y]=(1-p)*Z0+p*Z1
    self.rows=[]
    for j,(A,B) in enumerate(types):
        if A>B:continue
        k=self.ix[B,A]
        for i in range(io):
            for m in range(i if j==k else 0,io):
                cs=[((2*j+y)*io+i,D[j,y,i]*[1-p[m],p[m]][y])for y in (0,1)]
                cs.extend(((2*k+x)*io+m,D[k,x,m]*[1-p[i],p[i]][x])for x in (0,1))
                d=sum(v for _,v in cs)
                self.rows.append([(b,-v/d) for b,v in cs if v>0])
 def design(self,L):
    ma=self.MA;n=self.io
    M=L.M if L.lim==99 else L.lim
    assert ma<=L.M-2
    ids=np.arange(-M,M+1)
    if L.lim==99:ids=np.r_[ids,100,-100]
    N=L.n//2;s=len(ids)
    ii=[];jj=[];hh=[]
    for j in L.mt:
        A,B,Y,D=edge167(L,j)
        ix=self.ix[A,B]
        w,u=L.q,L.r
        a=D+ids[:,None]
        P=1/(1+u**(-a))
        P[-2 if L.lim==99 else 0:]=P[-2 if L.lim==99 else 0:]
        if L.lim==99:P[-2]=0.;P[-1]=1.
        F=(A>>Y)&1
        b0=B&1;b1=(B>>1)&1
        Z0=w**Y*u**(F+(Y^b0)); Z1=w**(Y+1)*u**((1-F)+(Y^b1))
        z0=(1-P)*Z0+P*Z1
        h=np.clip(a,-ma-1,ma+1)
        ta=np.where(a< -ma,1./(1.+u**ma),u**ma/(1+u**ma))
        gamma=np.where(a< -ma,(P-ta)/(1.-ta),np.where(a>ma,1.-P/ta,1.))
        gamma=np.clip(gamma,0.,1.)
        ind=(ix*2+Y)*n+ma+1
        for r0,beta in [(h,gamma),(np.clip(a,-ma,ma),1.-gamma)]:
            valid=(ix[None,:]>=0)&(beta>0)
            rid=np.flatnonzero(valid.ravel())
            cid=(ind+r0)[valid]
            ii.extend(rid);jj.extend(cid);hh.extend((beta/z0)[valid]*self.D.ravel()[cid])
    return sp.csr_matrix((hh,(ii,jj)),shape=(s*N,self.size))


def init166(args):
    name,seed,q,r,g,lim=args
    L=prep((tuple(map(int,name.split('.'))),seed,q,r,g,4))
    L.lim=lim
    L.base=name
    L.name=name+'@'+str(lim)
    L.inbound=0 if lim==0 else 1 if lim==99 else lim
    if getattr(L,'extra_count',None) is not None:L.inbound=L.extra_count
    L.P,L.dp=arrive162(L,lim)
    J=np.eye(4)
    L.Xc=-J[2*L.x+L.f]*L.inbound
    for j in range(L.d):
        if not L.u>>j&1:L.Xc+=J[2*L.Y[j]+L.G[j]]
    L.JJ=pair.design(L)
    L.n0=len(L.R)
    L.Lst=None
    return L
oldinit=init166
def init188(args):
    from math import comb
    name,seed,q,r,g,lim=args
    base,rc,tag=name.split('/')
    recv=int(rc);tag=int(tag)
    L=oldinit((base,seed,q,r,g,99 if recv else 0))
    assert L.k or recv
    L.base=name;L.name=name
    L.rcv=recv;L.tag=tag
    extras=[]
    coef=[]
    fees=np.eye(4)
    charge=-fees[2*L.x+L.f]*recv
    N0=len(L.lam);d=L.d;L.tagN=N0
    for j in range(d):
        if not (tag>>j&1):continue
        assert not (L.u>>j&1)
        y=L.Y[j];gg=L.G[j]
        charge+=fees[2*y+gg]
        for s in range(1<<d):
            if s>>j&1:continue
            g1=L.y&s
            g2=g1+(L.x<<d)+(L.b<<(d+1))+(L.e<<(2*d+1))
            wt=.5/(d*comb(d-1,s.bit_count()))
            L.entropy(y,g1,wt);L.entropy(y,g2,wt)
            coef.extend([wt*np.stack([np.ones(L.n),np.zeros(L.n),np.zeros(L.n)]), wt*np.stack([np.zeros(L.n),1-gg,gg])])
    ng=np.zeros((len(L.subsets),32,L.n))
    ng[:N0,:29]=L.ng
    if recv:
        for i in range(L.onlinelen,L.tra):
            rate=L.ng[i,0]/(1.-lambda38 if L.split else 1.)
            if (i-L.onlinelen)%2:ng[i,30:]=-rate[None,:]*np.stack([1-L.f,L.f])
            else:ng[i,29]=-rate
    if coef:ng[N0:,29:]=np.array(coef)
    L.ng=ng
    L.Gall=np.c_[L.Gall[:,:276],charge,L.H]
    return L
def field188(L,z):
    L.u0=z[311:319]
    L.C=L.f0+L.Gall@z[31:319]
    L.lam=np.einsum('k,ikb->ib',np.r_[1.,z[:31]],L.ng)
    L.price=-(L.JJ@z[319:]).reshape(L.P.shape)



def front286(L):
    if not 0<L.k<L.d:return
    j=min(L.mt,key=lambda j:(L.d==3 and j!=1,j))
    obs=L.B[j] if L.t>>j&1 else (L.B[j]^L.E[j])*(1+2*L.B[j])
    for i in range(L.onlinelen):
        a,b=L.subsets[i]
        if b.max()==0 and np.array_equal(a,L.x) and np.allclose(L.ng[i,1],1/3):
            L.subsets.append((a,b*4+obs))
            ng=L.ng[i:i+1]/4
            L.ng[i]*=.75
            L.ng=np.concatenate((L.ng,ng),0)
            return
    raise AssertionError((L.name,L.onlinelen))

def type279(L,j):
    b=L.B[j];e=L.E[j]
    return b if L.t>>j&1 else 1-(1-b)*e if L.h>>j&1 else b^e
def guard279(L,variant):
    n=L.n;d=L.d;k=L.k
    if k<2 or not variant:return
    j,u=sorted(L.mt,key=lambda j:(d==3 and j!=1,j))[:2]
    p=type279(L,j);q=type279(L,u)
    if variant==2:
        diff=(p!=q).astype(float)
        L.R=np.vstack((L.R,diff-1.e-6))
        L.known.add(len(L.R)-1)
        return
    assert variant==1
    obs=L.B[u] if L.t>>u&1 else (L.B[u]^L.E[u])*(1+2*L.B[u])
    iv=[L.onlinelen,L.onlinelen+1]
    if L.split==1:iv.extend((L.tra+k*(1<<d),L.tra+k*(1<<d)+1))
    ng=[]
    for i in iv:
        a,b=L.subsets[i]
        L.subsets.append((a,b*4+obs))
        ng.append(L.ng[i]/3)
        L.ng[i]*=2/3
    if k==d:
        for i in range(L.onlinelen):
            a,b=L.subsets[i]
            if b.max()==0 and np.array_equal(a,L.x) and np.allclose(L.ng[i,1],.25):
                L.subsets.append((a,b*4+obs))
                ng.append(L.ng[i]/3)
                L.ng[i]*=2/3
                break
    L.ng=np.concatenate((L.ng,np.stack(ng)),0)

orig188=init188
def init188(args):
    variant=0
    if ":" in args[0]:
        nm,v=args[0].split(":")
        variant=int(v)
        L=orig188((nm,*args[1:]))
        L.name=L.base=args[0]
    else:L=orig188(args)
    guard279(L,variant)
    front286(L)
    return L


def late497(L,mask,small,triad):
    j=1 if triad else 0
    if (small or triad) and L.h>>j&1:
        if small:
            assert L.u==L.h==1
            assert np.allclose(L.ng[0,1],L.Y[1]*.25) and np.allclose(L.ng[1,1],.25)
            L.ng[0,1]*=.5
            L.ng[1,1]*=(2./3.)
        else:
            assert not (L.u&1)
            assert np.array_equal(L.subsets[0][1],L.y)
            assert L.ng[0,1].min()>.166
            L.ng[0,1]-=1./16.
    entries=[]
    for j in range(L.d):
        if not mask&(9<<j):continue
        assert L.h>>j&1
        assert role_src(L.d,L.m,j)==2
        alt=sorted([a for a in range(L.d) if a!=j],key=lambda a:(L.u>>a&1,a))
        if not alt: hint=rich=L.x*0
        else:
            a=alt[0]
            rich=L.Y[a]+2*L.G[a]
            hint=(L.B[a]+2*L.E[a]) if L.u>>a&1 else rich
        v=type279(L,j)
        if mask>>j&1:
            entries.extend([(L.Y[j],hint,v/8.),(L.Y[j],4*(L.x+2*v)+rich,1./12.)])
        else:entries.append((L.Y[j],4*(L.x+2*v+4*L.B[j])+rich,1./16.))
    if entries:
        first=len(L.ng)
        H=np.zeros((first+len(entries),32,L.n));H[:first]=L.ng
        for rid,(lab,obs,rate)in enumerate(entries,first):
            L.entropy(lab,obs,1)
            H[rid,1]=rate
        L.ng=H

old461=init188
def init188(args):
    name,*oth=args
    base,vs=name.split('#')
    mask=int(vs)
    L=old461((base,*oth));L.name=L.base=name
    simple=L.d==2 and L.m==2 and L.u==1
    triad=L.d==3 and not L.u&1
    n=L.n
    extra=np.zeros((n,320))
    for j in L.mt:
        if not (L.h>>j&1) or role_src(L.d,L.m,j)!=2:continue
        A=tag_src(L.d,L.m,j,L.y)-16-L.Y[j]+L.x
        B=L.Y[j]+2*L.B[j]+4*L.E[j]
        assert A.min()>=0
        if simple and mask>>(j+3)&1:extra[np.arange(n),192+8*A+B]+=1
        if triad and mask>>j&1:extra[np.arange(n),192+8*B+A]-=1
        if triad and mask>>(j+3)&1:
            extra[np.arange(n),256+8*A+B]+=1
            extra[np.arange(n),256+8*B+A]-=1
        if triad:extra[np.arange(n),128+8*A+B]+=1
        if mask>>(j+3)&1:
            extra[np.arange(n),128+8*B+A]-=1
            L.R=np.vstack([L.R,.11575-type279(L,j)])
            L.known.add(len(L.R)-1)
        if simple:extra[np.arange(n),8*A+B]+=1
        if mask>>j&1:
            extra[np.arange(n),8*B+A]-=1
            if simple:
                extra[np.arange(n),64+8*A+B]+=1
                extra[np.arange(n),64+8*B+A]-=1
            L.R=np.vstack([L.R,L.B[j]-1.e-6,.11575-type279(L,j)])
            L.known.add(len(L.R)-2)
            L.known.add(len(L.R)-1)
    late497(L,mask,simple,triad)
    Z=L.P[:,:,None]
    X=Z*extra[::2]+(1-Z)*extra[1::2]
    L.JJ=sp.hstack([L.JJ,sp.csr_matrix(X.reshape(-1,320))],format='csr')
    return L

def gen162(L):
    n=L.n; a=np.stack([x for x,b in L.subsets]);b=np.stack([b for x,b in L.subsets]); w=L.lam
    index=b+(np.cumsum(b.max(1)+1)-(b.max(1)+1))[:,None]
    k=index.max()+1; U=np.bincount(index.ravel(),weights=(w>1e-20).ravel()).astype(int)
    ix=np.where((U[index]>=2)&(w>1e-20))
    x0=index[ix];r=ix[1];j=2*x0+a[ix];ww=w[ix]
    large=U>35; largeindex=np.cumsum(large)-1
    flag=large[x0]; h=largeindex[x0[flag]]
    H0=np.zeros((large.sum(),n)); r0=r[flag]; Hx=h*n+r0
    J=np.flatnonzero(~flag)
    order=J[np.argsort(x0[J])]
    u=U[~large];u=u[u>=2]
    ptr=np.cumsum(u)-u
    ii=np.repeat(order,u[x0[order]*0] if False else np.repeat(u,u))
    jj=order[np.repeat(ptr,u**2)+(np.arange((u**2).sum())-np.repeat(np.cumsum(u**2)-u**2,u**2))%np.repeat(u,u**2)]
    ok=r[ii]>=r[jj]
    ii=ii[ok];jj=jj[ok]
    pos=r[ii]+n*r[jj]
    hhead=H0.ravel()
    def gh(v,hh=True,retcost=False):
        val=np.bincount(j,weights=ww*v[r],minlength=k*2)
        p=val[j].clip(1.e-280);q=val[j^1]
        log=np.log1p(q/p)
        grad=np.bincount(r,weights=ww*log,minlength=n)
        if retcost:
            full=val.reshape(-1,2)
            return grad,full
        if not hh:return grad
        ell=(1-2*(j&1))*ww*np.sqrt((q/(p+q))/p)
        hhead[Hx]=ell[flag]
        H=dsyrk(1.,H0.T,lower=1)
        a=np.bincount(pos,weights=ell[ii]*ell[jj],minlength=n*n).reshape(n,n)
        H+=a.T
        return grad,H
    L.gh=gh
    return gh
def arrive162(L,lim=99):
    n=L.n//2
    P=[t for m,t,d in L.arrive if abs(m)<=lim]
    D=[d for m,t,d in L.arrive if abs(m)<=lim]
    if lim>=99:
        P.extend([np.ones(n),np.zeros(n)])
        for side in range(2):
            h=np.zeros((n,8));f=L.f[::2]
            h[np.arange(n),side*4+2*f]=L.M
            T=L.odds if side==0 else 1/L.odds
            h[np.arange(n),(1-side)*4+2*f]=-T*L.r**(L.M+1)/(1-L.r)
            D.append(h)
    return np.array(P),np.array(D)
def fast162(L,R,tol=3e-7,imax=90,lim=99,start=None,verb=0,reg=3e-15):
    t0=perf_counter()
    gh=gen162(L)
    P,dp=L.P,L.dp;C=dp@L.u0
    if hasattr(L,'price'):C=C+L.price
    n=L.n; d=n//2;k=len(R)
    if start is None:
        e=np.ones_like(P)/P.size
        b=np.ones_like(P)*.2
        s=np.maximum(0.1,-R.mean(1))
        lam=.05*np.ones(k)/max(k,10)
    else:
        e,b,s,lam=[a.copy() for a in start]
    ord0=np.arange(0,n,2)
    def v2(a,b):return np.column_stack((a,b)).ravel()
    def bv(e):return v2((P*e).sum(0),((1-P)*e).sum(0))
    def bt(v):return P*v[::2]+(1-P)*v[1::2]
    def step(x,dx):
        return 1./max(1.,float(np.max(-dx/x,initial=0)))
    mu_floor=tol*.36/(k+e.size)
    oned=len(P)==1
    best=1.e8;win=None
    ts=np.zeros(6)
    for it in range(imax):
        ta=perf_counter()
        v=bv(e)
        g,H=gh(v);g+=L.C
        rg=R@v
        reduced=bt(g-lam@R)-C
        primary=g@v-(C*e).sum()
        obj=np.max(reduced)
        if obj<best:
            win=(e.copy(),b.copy(),s.copy(),lam.copy(),primary,v)
            best=float(obj)
        infeas=np.max(np.abs(rg+s),initial=0.)
        dfeas=(reduced+b).ptp() if False else np.ptp(reduced+b)
        gap=np.dot(s,lam)+(e*b).sum()
        mu=gap/(k+e.size)
        if False:print('it',it, 'dual %.8g pri %.8g mu %.2g rp %.2g rd %.2g gap %.2g'%(obj,primary,mu,infeas,dfeas,gap),flush=True)
        if gap<tol and infeas<tol and obj-primary<tol and obj-primary>-3*tol:break
        if it>4 and (not np.isfinite(gap) or gap>1.e10):break
        ts[0]+=perf_counter()-ta;ta=perf_counter()
        D=e/b
        D0=D.sum(0); mean=(P*D).sum(0)/D0; Pd=P-mean
        var=(D*Pd*Pd).sum(0).clip(1.e-75)
        W0=lam/s; A=R*np.sqrt(W0)[:,None]
        H=dsyrk(1.,A.T,lower=1,beta=1.,c=H,overwrite_c=1)
        if oned:
            h0=P[0];h1=1-h0
            H[ord0,ord0+1]=H[ord0+1,ord0]
            K=h0[None,:]*(h0[:,None]*H[::2,::2]+h1[:,None]*H[1::2,::2])+h1[None,:]*(h0[:,None]*H[::2,1::2]+h1[:,None]*H[1::2,1::2])
            K[np.diag_indices(d)]+=1/D0
            H=K.T.copy(order='C').T
            scale=np.sqrt(1/np.diag(H))
            H*=scale[None,:];H*=scale[:,None];H.ravel(order='F')[::d+1]+=reg
        else:
            H[ord0,ord0]+=1/D0+(1-mean)**2/var
            H[ord0+1,ord0+1]+=1/D0+mean**2/var
            H[ord0+1,ord0]+=1/D0-mean*(1-mean)/var
            scale=np.sqrt(1/np.diag(H))
            H*=scale[None,:];H*=scale[:,None];H.ravel(order='F')[::n+1]+=reg
    
        ts[1]+=perf_counter()-ta;ta=perf_counter()
        try:
            cf=la.cho_factor(H,lower=True,check_finite=False,overwrite_a=True)
        except la.LinAlgError:break
        ts[2]+=perf_counter()-ta;ta=perf_counter()
        def solve(y):
            return scale*la.cho_solve(cf,y*scale,check_finite=False)
        unit=solve(np.ones(d if oned else n));uni=unit.sum()
        def direct(corr=0,corr2=0):
            w=corr/e-C
            if oned:
                lh=corr2/s+W0*rg
                de=solve((bt(g-R.T@(lam+lh))+w)[0])
                nu=(de.sum()+v.sum()-1)/uni
                de=(de-nu*unit)[None,:]
                ds=-R@bv(de)-(s+rg)
                dl=(corr2-lam*ds)/s-lam
                db=(corr-de*b)/e-b
                return de,db,ds,dl
            z0=(D*w).sum(0)/D0
            z1=(D*Pd*w).sum(0)/var
            zw=v2(z0+(1-mean)*z1,z0-mean*z1)
            lh=corr2/s+W0*rg
            dv=solve(g-R.T@(lam+lh)+zw)
            nu=(dv.sum()+v.sum()-1)/uni
            dv-=nu*unit
            ds=-R@dv-(s+rg)
            dl=(corr2-lam*ds)/s-lam
            t0=(dv[::2]+dv[1::2])/D0
            t1=((1-mean)*dv[::2]-mean*dv[1::2])/var
            de=D*((t0-z0)+(t1-z1)*Pd+w)
            l=np.arange(d)
            ferr0=dv[::2]+dv[1::2]-de.sum(0)
            ferr1=dv[::2]-(de*P).sum(0)
            ix=np.argmax(D,axis=0); x=P[ix,l]
            iy=np.argmax(D*(P-x)**2,axis=0); y=P[iy,l]
            ry=(ferr1-ferr0*x)/(y-x)
            de[ix,l]+=ferr0-ry;de[iy,l]+=ry
            db=(corr-de*b)/e-b
            return de,db,ds,dl
        de,db,ds,dl=direct()
        ap=min(step(e,de),step(s,ds));ad=min(step(b,db),step(lam,dl))
        gap1=((e+ap*de)*(b+ad*db)).sum()+(s+ap*ds)@(lam+ad*dl)
        sig=np.clip((gap1/gap)**3,.002,.6)
        tar=max(mu*sig,mu_floor)
        scale2=min(1.,max(0.,mu/mu_floor-.99))
        de,db,ds,dl=direct(tar-scale2*de*db,tar-scale2*ds*dl)
        ap=.985*min(step(e,de),step(s,ds));ad=.985*min(step(b,db),step(lam,dl))
        if verb>1:print('steps',ap,ad,sig,flush=True)
        e+=ap*de;s+=ap*ds;lam+=ad*dl;b+=ad*db
        ts[3]+=perf_counter()-ta
    if False:print('times',np.round(ts,4),'elapsed',round(perf_counter()-t0,3))
    return best,it,win

def top166(L,d):
    return np.max(d[::2]*L.P+d[1::2]*(1-L.P)-L.dp@L.u0-L.price)

DATA=b"""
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
"""
meta,raw_seeds=json.loads(lzma.decompress(base64.b64decode(DATA)))
sel={k:list(itertools.accumulate(ids)) for k,ids in raw_seeds.items()}
K=list(sel)
z=np.round(np.array(meta['master'])/1.e11,11)
params194=meta['params']
pair=Pair168(meta['pairs'],r=float(params194[1]),q=float(params194[0]))


old523=init188
def init188(args):
    name,*oth=args
    key,status=name.split('@')
    status=int(status);private=status>>3;unit=status&7
    L=old523((key,*oth))
    L.name=L.base=name
    assert not (unit&~L.tag)
    n=L.n
    S=np.zeros((n,12))
    if L.tag:
        jlist=[j for j in range(L.d) if L.tag>>j&1]
        start=L.tagN
        for ix,j in enumerate(jlist):
            y,gj=L.Y[j],L.G[j]
            if not (unit>>j&1):
                i=start+ix*(1<<L.d)
                assert np.array_equal(L.subsets[i][0],y)
                L.ng[i:i+(1<<L.d)]*=.5
                L.Gall[np.arange(n),276+2*y+gj]-=.5
            else:
                f0=(L.m>>(L.y&~(1<<j)))&1
                f1=(L.m>>(L.y|(1<<j)))&1
                a=(f0^f1)*(1-2*(L.x^f0))
                S[np.arange(n),3*(2*y+gj)+a+1]+=1.
    if private:
        assert L.rcv==1 and L.lim==99
        i=L.M-1
        idx=np.arange(i*L.n//2,(i+3)*L.n//2)
        L.lim=1;L.P=L.P[i:i+3];L.dp=L.dp[i:i+3];L.JJ=L.JJ[idx]
    Z=L.P[:,:,None]
    X=Z*S[::2]+(1-Z)*S[1::2]
    if private:
        f=L.f[::2]
        for b in range(3):
            X[b,np.arange(n//2),3*f+b]-=L.P[b]
            X[b,np.arange(n//2),3*f+6+b]-=1.-L.P[b]
    L.JJ=sp.hstack([L.JJ,sp.csr_matrix(X.reshape(-1,12))],format='csr')
    return L

prior575=init188
def init188(args):
    L=prior575(args)
    p=int(L.name.split("#")[-1].split("@")[0])
    new=[]
    for j in L.mt:
        v=type279(L,j)
        for h in range(L.d):
            u=L.Y[h]
            a=u^L.G[h]
            for bit in [0,1]:
                if bit==0 and (L.h>>j)&1 and not (p&(9<<j)):continue
                new.append(((v==bit)&(u==bit))*(1.1308/L.q**bit)**2*L.r**(-a)-1.)
    if new:
        L.known.update(range(len(L.R),len(L.R)+len(new)))
        L.R=np.vstack([L.R,*new])
    return L

prior587=init188
def init188(args):
    L=prior587(args)
    mask=int(L.name.split('#')[1].split('@')[0])
    cond=[];strata=[]
    for j in L.mt:
        p=type279(L,j)
        for a in [0,1]:
            if not a and L.h>>j&1 and not mask&(9<<j):continue
            cond.append((p==a)*(1.1308/L.q**a))
    if cond:
        cells=[np.ones(L.n)]
        D0=L.d+1
        for subset in range(1,1<<D0):
            idx=[i for i in range(D0) if subset>>i&1]
            if len(idx)<2:continue
            val=np.stack([(L.lbl[i]==a)/L.wt[i] for i in idx for a in range(2)]).reshape(len(idx),2,-1)
            mat=np.ones((1,L.n))
            for t in val:mat=(mat[:,None,:]*t[None,:,:]).reshape(-1,L.n)
            cells.extend(mat)
        rows=(np.stack(cond)[:,None,:]*np.stack(cells)[None,:,:]).reshape(-1,L.n)-1
        L.R=np.vstack([L.R,rows])
    return L

def obs594(L):
    name=L.name
    mask=int(name.split('#')[1].split('@')[0])
    variant=1 if ':1#' in name else 2 if ':2#' in name else 0
    ss={}
    C0=1.1308
    D=sorted(L.mt,key=lambda j:(L.d==3 and j!=1,j))
    def valid(j,p):return p or not (L.h>>j&1) or mask&(9<<j)
    for z,j in enumerate(D):
        b,e=L.B[j],L.E[j]
        if L.t>>j&1:
            for p in (0,1):
                for i in (0,1):
                    ss[(0,j,p,i)]=((b==p)&(e==i))*(C0**2*L.q**(-p))
        elif not L.h>>j&1:
            ss[(1,j)]=((b==1)&(e==1))*(C0**2/L.q)
        for l in D[z+1:]:
            real=variant==1 and j==D[0] and l==D[1]
            for p in (0,1):
                for q in (0,1):
                    if not valid(j,p)or not valid(l,q) or (not real and p==q):continue
                    ss[(2,j,l,p,q)]=((type279(L,j)==p)&(type279(L,l)==q))*(C0**2*L.q**(-(p+q)))
    return ss
def grow594(L):
    out=[]
    for sub in range(1<<(1+L.d)):
        ix=[i for i in range(1+L.d)if sub>>i&1]
        val=np.ones((1,L.n))
        for i in ix:
            t=np.stack([(L.lbl[i]==b)/L.wt[i]for b in range(2)])
            val=(val[:,None,:]*t[None,:,:]).reshape(-1,L.n)
        out.append(val)
    return np.vstack(out)

prior595=init188
def init188(args):
    L=prior595(args)
    D=obs594(L)
    if not D:return L
    G=grow594(L)
    rows=(np.stack(list(D.values()))[:,None,:]*G[None,:,:]).reshape(-1,L.n)-1
    L.R=np.vstack([L.R,rows])
    return L

def project196(L,z,order,lam,v):
    statew=np.clip(v/max(v),1.e-36,1.).astype(np.float32)
    w=statew.astype(float)
    Y=np.round(lam.clip(0),11)
    H=np.zeros_like(w)
    for (a,b),rate in zip(L.subsets,L.lam):
        ids=int(np.max(b))+1
        mass=np.bincount(2*b+a,weights=w*rate,minlength=2*ids).reshape(-1,2).clip(1.e-80)
        prob=(mass[:,1]/mass.sum(1)).clip(1e-18,1.)
        prob0=(mass[:,0]/mass.sum(1)).clip(1e-18,1.)
        H-=rate*np.log(np.where(a,prob[b],prob0[b]))
    U=L.C+H-Y@L.R[order]
    v=float(top166(L,U))
    dual=[[int(i),round(float(a)*1e11)]for i,a in zip(order,Y) if a>0.]
    return v,[statew.view(np.uint32)[np.lexsort((L.x,L.e,L.b,L.y))].tolist(),dual]
def obtain196(k,steps=8,tol=2e-9,tar=-2e-6):
    import zlib,base64
    t0=perf_counter()
    q,r,c,g=map(float,params194)
    L=init188((k,sel.get(k,sel.get(k.split('/')[0],[])),q,r,g,99))
    L.c=c
    L.f0=L.x*np.log(q)+(L.x^L.f)*np.log(r)-np.log(c)
    field188(L,z)
    assert L.lam.min()>=-1e-12
    best=1.e9
    data=None
    for it in range(steps):
        order=sorted(i for i in L.known if max(L.R[i])>1e-12)
        R=L.R[order]
        obj,nt,w=fast162(L,R,tol=tol,imax=100,lim=L.lim,verb=0)
        if not w:break
        e,b,s,lam,pv,v=w
        val,row=project196(L,z,order,lam,v)
        if val<best:best=val;data=row
        err=L.R@v
        if best<tar:break
        if max(err)<5.e-8 and nt<47:break
        if max(err)<5.e-8:
            tol*=2.
        v0=np.argsort(-err)[:24+int(L.n>=512)*16]
        L.known.update(v0[err[v0]>3.e-8].tolist())

    if not best<0:
        raise ArithmeticError((k,best))
    return k,data

base=meta['master'].copy()
for i in range(64):
    base[473+i]+=2450000
    base[665+i]-=2450000
z0=np.round(np.array(base)/1.e11,11)
z1=z.copy()
def build(k):
    global z
    d,m,u,t,h,s=map(int,k.split('/')[0].split('.'))
    mask=int(k.split('#')[1].split('@')[0])
    change=(d==2 and m==2 and u==1 and h==1 and not mask) or (
       mask&7 and not (d==2 and m==2 and u==1) and not (d==3 and not u&1))
    z=z1 if change else z0
    if k in ['2.2.1.0.1.0/1/0#0@8','3.228.7.0.7.0/1/0#2@8']:
        return obtain196(k,steps=14,tol=7.1e-8,tar=-3.e-6)
    if k=='3.228.7.1.2.-1/1/0:1#16@8':
        return obtain196(k,steps=12,tol=6.e-8,tar=-4.e-6)
    return obtain196(k,steps=6,tol=1.6e-7,tar=-5.e-6)

if __name__=="__main__":
    workers=int(sys.argv[1]) if len(sys.argv)>1 else 1
    if workers<=1:out=dict(map(build,K))
    else:
        with mp.Pool(workers) as pool:
            out=dict(pool.imap_unordered(build,K,chunksize=1))
    assert len(out)==len(K)==3678
    meta['cases']=out
    raw=json.dumps(meta,sort_keys=True,separators=(',',':')).encode()
    print("witness",len(raw),hashlib.sha256(raw).hexdigest(),file=sys.stderr)
    sys.stdout.buffer.write(raw)
