"""R304. Generate the local certificates for distinct_verify.py.
Python 3.12 with NumPy and SciPy. No private data or network calls.
Example: python3 -B distinct_generate.py 6 > distinct.json
Use distinct_verify.py to check the output independently.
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
    # online circuit with simultaneous response groups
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
    # local atom substitutions of the central bit by a known same-bank literal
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
    # a neighboring gate may use any new legal tree of the projected literals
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
    Q=[a-.285,b-.318,a+b+e-.694,.116-a]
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
            U.extend([b-.285,.116-b])
        elif (self.h>>j)&1:
            U.extend([.715-(1-b)*e])
        else:U.extend([(b^e)-.285,.116-(b^e)])
    if U:self.R=np.vstack([self.R,*U])
    return self
 # extra flags flow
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
    # oriented pair types A, B; state carries y, external pressure a. Origin k odds as above.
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
    # surcharge as a function of actual and predicted true values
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
        # actual two addresses coincide 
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
    # Online if the first two are mutual. Their real checks are distinct under the variant.
    # This scheme does not generate the partner early, only retains the new known information.
    # Optional on k=d. Find layer where root first at empty history, theta/4.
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
            L.R=np.vstack([L.R,.116-type279(L,j)])
            L.known.add(len(L.R)-1)
        if simple:extra[np.arange(n),8*A+B]+=1
        if mask>>j&1:
            extra[np.arange(n),8*B+A]-=1
            if simple:
                extra[np.arange(n),64+8*A+B]+=1
                extra[np.arange(n),64+8*B+A]-=1
            L.R=np.vstack([L.R,L.B[j]-1.e-6,.116-type279(L,j)])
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
    # Primal is over e on (row,state) and positive slacks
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
            # stabilize near rank-one blocks by a change of coordinates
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
            # desired products (including corrector) e b = corr, s*lam = corr2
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
            # fix lost digits of the conditional regression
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
vFPaAgABrsMCnuASnem1vrHEZ/sCAAAAAARZWg==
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
    # Two non-private representatives each receive half.  Leave affine coefficients for private uses.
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
        # Keep only t=-1,0,1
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
    if L.name not in ["3.228.7.0.1.2/1/0#0@8","3.228.7.0.5.1/1/0#0@8","3.228.7.0.7.1/1/0#0@8"]:return L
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

def build(k):
    return obtain196(k,steps=7,tol=1.4e-7,tar=-4.e-6)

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
