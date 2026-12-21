"""R304. Generate the local certificates for ready_verify.py.
Python 3.12 with NumPy and SciPy. No private data or network calls.
Example: python3 -B ready_generate.py 6 > ready.json
Use ready_verify.py to check the output independently.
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
    N0=len(L.lam);d=L.d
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
/Td6WFoAAATm1rRGAgAhARoAAADMkDPp5TppwT5dAC2ewEcDQ4E5eQqBx8vcDuJWBhYNnD7TVTdnNPSeYDXcVvh5cs8kGMfSZZ5GLLHBCGAP2R72LXzrMKuT
NmyAV4ePmpTAr8ACFXsWpnx5o0x/9+p9QRE/Dn4nwUoH3HCeTwImNfC3xYNt5kvLrl2U9hCoLSfzs6CyZls8Q3pTCagX3x4Y/JgE53o0CyzAFHVK5cAp45x0
VapEF8fdnC92Nh79CexwhVSllZjMtr+1pywloroYhG3O6ztcGuZsRxejeBtwb6bJrZt0/ulP0uAn3JbMBt3fHhUNAudVZhkEofmO0OnA/0LAys9viCYJ7d5h
fvGsTRISYmfTeY+LE0XqO2AJYKHXafU2Pv/dbEPe6j43ZdUzgeSG+SPz4y42wkiNqwZcDmZYdA3GoWIl3Hf0cKlj0wSOGj9QtX2VldGNrsWM7oBog48RwP9K
M34TdMQZO4XD5B5hZbxVZz0krit/ZLUE5s4CU84/UFqTlLHpVIWbUXpm1Mvop122YVOwdRvPTnsYC5INzERerIoRJsclsiKWc+DnyV1Hv/2mpMLz+30/OoBv
Gc/E/g0nonTsi5TKaa5yPCrYrBxIc+EEkDAwFYz2YR0wVEE3qZNANe1BYJpJTaQWrWc/FD5T3H1sioXiJOg0uyLhAv8ovR/HcyjCVL5WMmfllM6z5//r5NWf
gDI+C+CL1DsuaVjcomF/IPQbQ13dGZMP1GowvR8BAIUC0Skt0sKG8RyepT4IvkMOPM01gqPdcxhMGsqieDqnSX3TrHtPEPCsjPw10DzLZBYLe3nhW9BRfAUR
51ib+xvUF12CS175vFBfJD6DHBiHcHunJbUCZKx6HUosAyUbUl/xZYq1Ic/otxg6hhRrmzdxJA4MQMaWU68JEfs0mzj6aQEI2gUfYdDTW8G/hfNdqNlJ0hiR
YbdDcZySNNrOdJIwkDuDrNUiHYgCAXIYB/heXR01rW78NGbnaOEm4j5vNexKQaE1n08PN8ta3NRAyBk7K+84BCWANUwxr+il31bII1roox4DbhYm49gBphBc
XA2vecukpeYRMi9HYUujj+me/fSuVrgthq16w1QSB7L9/lmx6ICfaSqFfdnohlMSnyhY7ZgQ1QYnUttQz5mxe87qHK6LRk3vJ6iGnhlwlBSb77SIyritoqBd
v8u4R69CeR9YdfpAn+itv72E5cCkOdzMozDNzs0JhUvRwYML4ar9IHrjlw4O/hxZy2VA1YfZnNckde2JoXFSgpEX0MKTWPNrMEwyhHA+j7SLkP7NYU5JmtXH
h2CPyzVB3Jz4Kxd5TGsYXDP+3LUK5WuQ2i5BRn7lDbgwvQsF6yuFFZmUryCVbmMR+d9m3txnMZfbNU8dfyjNNV1X3dcEw8GvCQxByZ3rmzL3ZImN4H5eSQJ7
45YDZBBQB7ElRwwe6czVYvf3xplwrW+yhZh1Y601LxlRvevDiX/Kal34UIB9+GwcM7uO2jB/N50Qs7xOWJ4wwnqcKjDCkixHAMoFZFOEcD4M9zsB9pSFIDnc
IqgUltczUeqXmZZV/o8/dFduwrULwa3S8Q4VSEIRK5wLrsKU8Gg8s/QjTzSY5WhD+hzE/qmlDKh4lutZl/tSug+ede4OWt1O90atBjswmYO2KT+wj28jOYuR
QU6gfow9g/9phiDIfr86E4xYkP7oGUQqNLe9c5xLUv//3uI4GV7QCgxVwwf535HbOdjkLFO9cljBIBda+ftjQiNsU3FCqVqhop1xIIsmfQZwlOcm5JQwdg4z
UYXL3WT+nY6g64bA7RO93+8xD7WNW0DdzLmRy9ipv5sAEObp46xv9CyslMqe970AFUH/ryhbm3HLPHG31hpHKTuCp2bYZad/RC93qGzXSgw3B5C2bWvOHdJT
KF4ymGrWouPscKtSYrrFi1MoeUn1Ym+54Mr+xFtYAjQERekqtpAXILFlQzJKmaqD+kDlVIWDolaiZQH9b+N4vDRHgmclCh3PiEgg9pt6aJxEdsn5J97JV7oi
7eAO1Q9/yq0kfiur/XeyR/hciay9sdYYdhrLCqixy1WJPtsIomy3UUCK+r8JO5y0IbGgQqNgJ6Bop7XC9+MXwiSecMG5wZraasFqMpBJzd2IsJpV1FCwlmTF
VuJ1YJmYAbNLlJZldP+068joyTDj0qIXt0RAr2bGDS2BXAkN3o6tgu4GQMU8SPj0xKFDK+r5H9Vk+LjnONZQbgGzeFbSD6kLDCwJ60z8l9BwueYOmcOW1A/D
28LwEbQ9t/QBk7oMoqVJHBD93ar0UxlingIDyUT3XM1ae2VlNVJ+Z2JMf1wBEqlHM9hcpWJv5zYQHP437i4ad3U/ycjvsGEcJC8d6NONq1D5HdHe5pqY2jde
00f+b7eJRA4PjUy3rO5tA9F9H93yKtA5+jkzenuEBjBYK9ZGlu5fGFtkB7STLB6X7to9wPj45+2nZLwfnG5RCNZVO6zKaXFdZ2amKBpBenJXjx9hF7V5VOU6
RZvBHCG9xz5dGq5nZxu/sp47JMasz+cCLoXY/6WauMKIdsmMJL+8MTdXSi+s1sS5lJF4tKkpYJal1bwPgyTWgLTkqLlaPKHCDrdp0+KM9ssPhSAKDJIFQQtJ
uQ+zXC09yJmwCmxw9Tl1DDxGnkAuUnuA2UKfLTTQXu5CEt3RzAicsj+6l2Lm9ihgZFYBP/ps+cBi67vW2RTHQxx+GEXrS0L5mGqjAyv4Zce1Eyg698+eVG5j
DhjOJuOQKmZpk7CICbVR9c7Nk7h1kZKNtHI0Ca8GlxX+ALxqCCH3iVm4vLMDB6YUv6mdFGLPrFQw/bflDj9dgVUJaXpcW/FcWVEnFw9LCLGN5pOr9c1qCXcN
Nigm6gyz+Qgp2R9SygjB819ouBC853bnRaItpk05dsYCFFpHbI06RrVUDbuYsnRNRU431KYP/2lWynPnx33kNAejQMQqr5cd1TTYYFerdBW4IBPtWFn9GJs+
G22PmNVX5PS/xRgUVQdxQDDL135nJp0mcR/1M1I/BQ/MdVzljeAFcoyej72yI5vC76Yw+7y+zMgh6DLP5yfewZW5Kt4Wmy1kJyuDejaK0PGbFiDwbPWRTxQ5
a8bOXz8gz/zU3cgYaVlJwEPctd/FA77IZzVM8C9yIalpa21nrY3ztP0hE1B8c4NNEVOcc5ETdkX4bYrKmO5d3/HcU7R4bmcLs9kWGlcf00UVqNFoj/Idll2p
wehx30x1pavOdaaTY+/Gy5etahM2MKT+Af/h4hTDIHT9pPMc/GeEJQDZdmQqstXATM4/sX1HLcB0JaeRqnTIIriavMEYL1FDiomThZLxZnunidn1F1vh2gBl
tGhR5tWvHiQGey95BO+rxDKC6OPaesi7MOOohdeA+aoadUQEKugeIPWefGBtAGqNBZnQd7AcvcuHTpr4iVe89pTr5UY9sTkWDz62amJBXWrsYzqIrleWlXV4
m96YS9pkhWAI5OXPBn47IEGrzw4u1cYjxvMr3Kj/ZdMTDjN5Lsq6kuIc6Tw1ml0bANUEIfJjxAOP0EWnmHckvVJzFqfVJaGCl+weMhiBJL3WTb8pdrqbK3kP
iRs3BUXSv5tY9lyeH9LSFCvbnihJJsnF9NRCG5a8eoIvzJp/mxUU/0NeeyYcC15Y8ZXQFHTRrF7q91O37NcTAhgsa2GwmYo0GpVQzirNLCeiXZh0ksRnm8wa
nuEnOJOY47kEdOwqpZLOYnibkLvnRRQ7b+CMviMj7JzkyxzAWls4sgJO0gB53iDRa2WNEzBN1N7AoD/D7Txxxp5hcVwHV26rEQFlh95xi5Rht0bd2OGOxNrC
WUyBw6bi5NQgOtwDPpdOPdQHnfz5+R2Y2/h6IFbDZwTC351I5ibip3abgguTzg0Ui1sEqZNRlKu+oz1+UyIKZZoV1pzdUZeX1equxKb/FSGeX4SXCIvwqXfx
NVIr8p/9IdAd5agwwbPRIERsyIfGJ8mxt4SBn6ZsikPbVafZo+TAcTjgDMKbCBX+9DleVaselwh1bQojLyIBXmiGy0SPl9NgLIPJlfeJV5rEUEDjic4RLD2p
A1jIdV6qA9nj6yVHO+HcAgepYu8OD7/mAl49iLJcNx9QhGinQ7/1DB+oggCNHQhPsItd/wyL3s2nDukKWJf8BenTGajvf3Mfr0Pl9XyKpFeuPugAhtnmPXtL
iiZnbpQICXjptVsNLoWhX+BtiioiJwdKD0ywz+vu2bLTCIELnC21CvP6I815/n8D3k2vHfbMYYAZnm+MKPa57AxYDU5JhboFaRg+lJa19pIUtshxMA+b32gK
WpHbd9ZWbhGbVwzME3HR5v/g0mdtTLq2EajudrcKOF4Uzjy/Hjv2QaJTSUTjnxhYbKfc/Urze647sLvd+faeCcmgdAAu//V0zSXgEnoCW632uyg8sJnuvZ+k
LL2vHt8qy2AxosA2KCuac/VI1P1IyqLkFxGe/MIeCH1Z9at72SWxLSjkdYLE49AYKE5M8gr/S/QDXRkggzefQsWKOk48XMDxhcIUGf27/eKfH1pvm/TNj6IR
O2Sxkz24OrlJLrl5zs+gx6aCuSHg3ILbvTqEK7PfAZbbTWNUizTgP5v53S6EfLVFprytbW9csthVT5oQFv2rlzmfsFm+5L/UXlkC3pVcUX4jojPZcMCr4fUi
Bekqv7xT8KC37gP9IiR48n2OiUPPbuvwDe8KadrzS34zFr4AADamA9ujEXi3M8j0Bdl9IbOBOm5rIDBSrtAPvlXgh9EZ9Kh4ws4J/PPMyg615+x/aOrw3KxV
OCLJEY8wacH4shJSu7TqYoWT05Iv7RL0wqyqhgjr6fkFmsMHNjKp1QhMHRniVeaAGeNNt/7F+jC8MaykHl1QF7gj/k04H4ICjatpbNN8PiYXBlQ33y6jYBpC
iWuiRgrj52+HA5mAI4NcYjOIJ0P4HlIYjaBZ/Kz3GKFlMFO2hfCfT+pqIMvrI5XPEwz3ls6MlOekHJ3SWn1/fAj46Teid3gc4SZzICVasTe44Gmcag8k6jwg
gDhLHGmC/jXDu2xj1XfONzE80/TbgpflmtOhJ6vJYYbJ55CxqgzE9OT2/53wEkt34iNwIkFDFNycSN3A4YACE85TmjUx71WR+FA0k2Kz3o19NH6L8NMSiK6H
iPEUaogBvpXVgy4Vk3qVc0Nu55+bexpghofPeGjgjRWNXEiJYfo6nu+LafWwMmnQUYwm5n6XLsUwW4EXqBZ3mq1eOxAWesZMXqKJNUZw0oJx2vK4K0H/dWxx
O6oDTmi/RpPaAg0AJWBHVHKIDlfJo0drGUyO53MRtdTmhVr6Peq9b034aMKlYbYDHJ0QHOXPAshSj2G2Sl3ddBZ3S0uwd9/16HYPGXCSqGRtnuy5qfJrk+Wa
1RAHmnnPPswlGD2YPcJNYlms6yQkfqJW0xrBZLJPszLv7DdkAIj3Dj/RaPome3v1D97JyrkoLLyZDO+1hJR4Ax3SCYWgjJRW2V2RNKT0LuL5muAW9kSq3kLY
36oje6RugW8vDnmMwi2odvnbcKc98wMWLdSb6F60bOenJIksbMes/oiRpDuQQUo/uUxgBqaCyskIeYOI8VaSE7+SM2F6vsPO82uj8nRVTV+skQFsppG8xCMt
WFptW14vJ8BWRyILb1ijdWdyt3yYJ/J5rpv4la3dcaEFK3y/JGoz4OBGu5o/Hmp3nyKWy5Wn0dSI0ozYYtWTya6RgCqVo1JG5kE0W3f7zWvBroXe7I2Rczq6
Ymq6PcLZB4xtn7fDnmp4zO9j3uJVfGdk4pF6KR9c8kuv9uo7gDiM4323m6Uxn4drVAgeHuMajTZVut+kWRfYj/bRy+r3jc8NRLqSVtF5y9qS6Q8AyKYdbost
vtRdhXU598tLadN158oXP94RL9qE+5Q3AmgEKs+OnemtM/WpomhcqTf4brA6CDHYo8F5Upypmzaj8HZ97ImwxtmB+V3bVSwmfK2JRs7BwwasOWg8i3qu9nMu
tuqNXN7sq/oCzGrqqzoMVxWX+zYbkvf6CyZkiy4GKA4SzG7aePLQRX57aSiAeOjzRrE7yk/LBbCUSq5Jgk+tal15Wjzw2oAC/+j61QMUBi+VKJ9AeiKXeF+V
SUmUVq8dTt4Gj9nmRgzmj9H+F7ixdCuYTXl6g3sfjqBRpV1pvZbFC53BwkFTQrXcBNA50y17JiOXgu8qFxEb3Z2jdB9dsI1CXLZCZpY4phI/GrT6v9fRZ3I5
uCDN8cRRZVVixIfesRk5XeLN03zG518JfOnCbjpHqjkhY4JpNkQYFGZ8uA9uXQG0I/y6ocUOowvJbw3lvA9sxSdiMwdEGbL9Wl+WfkV+9VoFJkFBvD08aALw
RZLbLrQaTsjIIUNvw0aLYDrIZICFrvYVjBpxzUAI5mRevc1sVToQVjNCxpSObee+BR++Aa53lC66dADwKuqRf3zaKhL2asNQfWYhTyEtleltIB0cES5+HlLF
cHgA2RLkvrrYaq1hhe4nrhAB7Tn80EUcmcBrXjMMld7dTicb03rU7e3VMjXBa0naQyVazXLJpjO1V6cFSg+uQXPHoP/1L9irKJ7oUCAmMNxhYuoPUj+iW98w
7Fyx+Ks7GYDj2EltCLs3FXRTkSAE/ATCqnR0SexEWXPHoEUP3PFDThlUjysGWu+LBeXeoQQ+R91HxejOFCUg8g6dw9O6P0q8oEAPUwfPR7yWvfAw05UHmBGt
tM9EmYj7uVhlwSFYuOcRXWtNlzKFJM1nVIEyY4+skCfKsNRn/UEb/5l/IbdRjO7yqTceRMSW3ghBHQbY+TVGdVCYGMlqgnw8hIgsSTjTWJ2hnqtXSVEV09zM
Azt06irTbtS/i7RpZhobzcQoxGVpbQ8GM6dTzg5Q2aypAmdMTPoVN8unedyJggaCf78xrRmeGvma4qL4+BVbesutQ758xlr4kqPTxZ6XMOt8f37XF/KnUcQj
jlQARheUzc2eRlY+ndVtp6hM0brF7f1w+ZiZh5FyIh3d66E3CHvsMfT7A0UWUodGI48Nm7BvfHYBJTdrcESJwGpmS8JagGwL5XnSaFwFqQMaYwymo9OanWGN
TTXDPORFTmCfnwU0DJP7e40Q3ZclMbi8X29EcAjWUrJT87LgMnQ2srnhxq/0ksEatvc4dFoEO/xjXB4FSoiMPwAqmsBdvKj5xvLjdRYgnkWhbn2Zv8GAwwlm
IMGOYYJaE67aWsC5cdYaSvIk1p/6gRObpkBDgzsgcLxOhnyP5F9qrftTaqS6RTAN54cjeiJ+LJDp9ka1/bXdMcQawSfEPqaR6K1foLvYitZiHSVRcUiDUKP3
+ewQFJ9HFmGstG7RhfCbw1uJTDO4eAccaFfTZYBDM8aNPOXt7Ztmhumrm0RlMeYtTU38WFRUgzB4+QXvkrmdJYs6TKiF21zKb34YnqIBJ92FL0v4Fd3vSYcO
8Q0sToSmOtpi64ZG9P3frDnAGv0PfoO1ON5YG9pBR09nhZVlTMyc8mMvM+pddH7EePyvK46nQfou1yj8Sqllc250Vi1xt6TZMumuo302C2ejOQak1Hyprc9t
eU0J0B+s+YDfUWCKy08iFr76kpf6597epl//E/4O8jOM4toMAlEw6l8Qffw9obmvWUd5ayMgsKPXTS5B5XYBDLbVJJ4ZRK852bvmGJiv4tnrbRduHehwlUvV
LOTOUw2n9nqDPvieuwMoUaDSNIXUyGY0NUBFPB8MIBtbOWjLHiQh91g2XsiBWlAI4Zg5xR3xAoGd56iSyWNR1uhZaR5fn8itcxyqKPL9lPWkKtfmVhf0t64t
pouYMcspAUcshMA2mE1tFDpGZD5VDQHu78k7/otedCt8iEMESrcOvzfnk/ErKyVCDpi/G2XbrAPETQ8kyboc7ER1kpO2H0ONsGWHVh6wfKSQrTbJd23w67aV
ZJBIC0umttdZrERUQUhXkoLD20m0V/JjGgd1ZqkuzRpfW1pZjUHV6co3iFKa8RPrRFGFbPeCy2o7OxXyN+g8PMUvXOKBpXHBh3i0WwdwveSz50jTgyQ7Jhp1
eiHFm6N0vtUI61boNijxt4XmxscCK7fNRBlbHS0kjfFZ7uAaTYeYlcG3rUcVG60RD0BidiwixnLO18E1wJiqEx7/zIX1l3lg7qPXmiEtq9XKLFK29on4m4Dm
LQ6a3M+dctsnFpk833AqGpOVYGPn1UqQE80yVyffeevjJWmgcb/Vq+qLkL4Mq50+NItf3vucSm4F7wcH3wFRG9qdAUxCWSOTuWLHz57GiLwJomBuFDaPXwJq
mHBKf0JwrHCNtWfRX3ZCyOYJilIaMwLx32eDS0tHz8iDnOKNBfEtrrr2SzcBNzeXdHEhjitme36I4i9AhOEo1ganfQcKWKmkG50lmKcSBlvAwPAaFBeTdI2W
MM4xcFqvgA9mRn+XcARdey8mNxPLg9f0rwRWVWUmOjHtZnJdyA98tfZszbN2ysHfOZL1rJ+6dXIjHnUG10F1Ce81b9hEq/G2v21I9jle0Edvflc4yUEvUWGr
dUFUs0fBnI9ZXQElqnjAQ6RDW1mgau7Gp2ttKynmvllGDAZWUBYKpO3v8Qlsm5S64qz2Eaf31MfTd0ejeZsYCJGGJGkvaPT4fAa5tKnw1k2HVYZnenaVeYph
0b0IAptS2k5o3I+ro7XQh6UZXFtFfmOEHUJ2pF768JfFjx1kB8ukhcew8J0jisihYDG+ocgnhGtjKPkAssTL7AtxCDKffIE6zQsOjtzdppEqLVB/+zSsOgXT
hTZeI2tH1fNG+LmjV3k63/18NNbDU0aEPWDFUB4k3YhC+CVUT9f8l4pHAwaLzfjqP2qjw1TqvEJraK79be3B2zA2P5xn5Kc9EN/JtijhOKu3nhjsAxW2UD8t
DjdK3Cn7Bi20uVJSeZpvSbt/rv3vwdsdrUOXMiGWd/RAQNirDf2o3kEXlInQYoIi2dS4BogbkUnkxm9l6SY1y7SmWyaXPGwpCmf8quqbPY3YKzK4QE3OyP9X
tOwLmLYIw3c/DIRhCB+PonlN+mU4PQQZWCWObowmtrbi+72xYwJ2ZMVQKeujf9j5EdkPHxNP0YTBLuiyg8cY8tb329qf0LQHqFIEWsscObBdF3FuVF1rXEZB
D7yS6DBmOG5YZ67qRiFmwMFe/xKiuZQ2rwGJnFpJrPKMr8ipM/TEWHZpkZjb2Xz8VlYLEfzqT8Ho7v4MhZmaOEzYcCtZR4oEczMrcIuB6qj3C5gvzox8mbG2
bbXrUpUSECtTSk3hIPFimoYkkqdbXyfQxaMK/X4vIJe7popCJKW/KAj0heVT1tTay2UIoG1mi3D3zQWcPzU/bOHrDmikYSwhLNgRoN5RfaGuvI84CC4eT67F
iJ1wNNO3vVFuQII3olUL/8+zIysJwbdQJXB2aRhS6dMPiPNtC9UI5aFVqd4UlCC3KqD9QMcTRlTq8yvSE5NvLUWnwaRqfzCH2wpNssv3w3YGn1A6ZpVaO6is
C6kLuRQxpL96GxoQhuLTvFSSwxvvkDHlvReL6iG79cmg+KAvU6u4kwVJ9HjE6pLXalHCVDliFSiJTkiOSCNFuFf3Xy+Hkcrsz4cx6Vnq5eppxJJqx00xQqHy
dLoZTa5qcVccB5HAbtlxeJAdnu2bH7jejGnGyskcvWo/9VWuiLOo8SSqTX13l+w7+su7JAbZp4+/jb844FOEpy9NQx8xtYqDC6YW4EVESFbSRwjJFxvbfKjD
2FaY0eD42SjgbDbfjRjPHfeXNVvmYj3aA5Er10RQKWKB0goZtR47cMaR5H9DnP+z6/8WN6GMH5andTt6BeE8ydsDdIuPHJPSOMTxcaiTY8gxFgUBS4YSbXNA
1iBmCka467Omr08wZGwCgR6uevDigtqz+EzG7OmKtOxRpVx6aY06lI44VblnE5O8FkKWf3Xmod5ZIfMUY3klW6LgIzLE99+9ED10exfn6Q9+PasTdAQGYSDm
HJoDAXCEfeOnxmooxgvBJ0Y4toxG6lPjy5w3H80CAYCgHSFwkHvKrkUeWbDVZYr2A3nq2BypFgkVjzB4jshPj53eXZCTomm/hjkQxz8Ma4HS+lPwUL6rrNlR
rS14yja3dxDzeDTLHqK5bs7ouHoo65WlfYKK/I+YJXyQktqJMGcjKM9BYMFGlOYO+upSHA3tPY3bg2X6r7uA84lDfARLinLDsFYGYTohB1MJ4XB7mK7qW9L8
VQR6PDqTB+Mic70qNPwON0sY8cU+YUAJfF+jRdCIi47kVXBxIP+koutTMppWC6cO/ZQmGrcRv7imFrInBPdm9iuZYdJRBTD3p4BjLZHygTns4UlG+G6qm1wm
sZKsY/FrpCfNwZOxQauWqxWGW/dfV/p4vrNDfcgj0deqOz8ayL1Y1kXPe22XxrXuQ5zQ871liU7POCD/Ll4fwHCG3QdT08lIN/UY5BeoViAEmBwVyhzHJK3d
ksGzlQ327OPs+8+U1qgWdR37ibAU9/BEOuogzS6QZb8WvLEC/btKYWawWlEgfM9JjjsnlHmGBkYJTHy49JryBqVOf3QBODvBARh4t/MmHz0EUqulDt7KWvvF
7PLfVKnqyYGP1TyXMhh6OiT7iK82nyBIfZGjw+Nb7WCT5b9RaPkkO9T1ShI1w0gk6onqnnZhfLFucBMHMlSz8GfW7Rra/p6pBwEDds6ys51m2BHfRa0Ee8j4
qZDXlcU6+rWxorHGy9ne548VA/5aYhDQ7XZmJ7LukF6etwGGcPDYNqwJvbQ42M+R9LsTjcvGAr/LuO8aRGpz6GQVgrQyW1J0qNQrM7igmAbEAhZILWZrn1JP
65NvHdnxZ2C9HVuHTEDQcY0Wjd9YAIlu0ZKJ54mA72MlHrNdfM6pW3l6YuCotKXWy0/UtzJL0SljJtDQb/T5NALqbDcWRwyawC7S8f+DFINqeLM4PpPkwSJ9
vSCnGFQ+g8qpte6yt1lIqAe2IIx39I2QCwgP1svsONIZiNo8EtnhEDJcnjzNzUp1zoA7QiGyVA8QBcf76Dltly/UKWNzg9BMevYULw3pGVMaHjDayurfiZYM
2S1wi6lthmhCmuauVU1i0B0yJTcay4Eb+xX+MKMCOwLy3uhgZ/R7H0uor999QdulXIwx4HMUaRZHZRdDC4Qt2wIHMlDhlg7CkTSl6JqcWvQIufq22fg0SyPU
V16TnAGxWf+k2MJSiasl1AK5kh/vvM8c690eBBdpBBP6exk2wBG4XUWuQk6K5h7A+qTOw+gnXV5O3nocsx+1/g/sXuRvCY7qWLhR37OkCkA/UTanQl3wArtn
u+5hwC8NO8FWFGqHNXEze1cDY4tj3sKuo/t/eqSFer5sj737E+o1vpe3UpRNlJ26J2g0mNtMoPkO+wJV8ykMsqzFJhVU92BUOCANrQfy5fIitV6FtoiGajCE
i7Cl90A9/JNhi8+20ajhoe9jmYLEEVRcdj0c7SMK1J7NJG4CUp08SDjtkYku29NdLfg1Aq1mV5O7KDARgeLQ7ccjlwi9mNRkfOP7zMDrWt9+CqO3ZDFhYgQ4
g+4g2r7ECnbam5/aP9rjbgX+4h0sItd5fIQLs9C/p8bMxcn35Zf1mCzNLDBEtNgm1IffoqZgCB8FeJwwwZjtcgJW4puOdTh0wdJZcmykDLK+A1yo7WHoDl/9
dnsAa1pqR3wcmpP22rt+tCyI0x1W9nRuy3tKrbMDNRfzQhyGtzXQp36WqZRvjMonnqdhI64TJAyFWRNR/i7N3sk1enr0dR06KsamrANmf9/rCWbkWCQyjN36
V09vwWOSqwDxy4/BTyQf5IxIMtnnbvXKOmeuikBQlufB8ENTIZD9MjkSrO4P07JZCtWGM4Oku4V2uZzBb3+vGBuok3CqOpWkAifCT1T3GyHBxFUhZ/dNRofE
jbSgzXp1KaFQsdxg8LEGYvmdC5HhMeT9pFhW6ieCOxl5+w1SZKRL/LaRlDWSakec/O9NilgMsWUhUIEa+2TYXPDI4htzzLnvHNQ06jOnw5skm27BAqJ/9ECe
mqoMPieik0zhjoVd0s2vLMNOPO8nXznwdkPWhB8nPg6dmqv0jhpGNrNAkNUy6Pno70Xy9flDMwDQLpinEd3lraTZst493HBokwZsK2hFc1mbMTyAub+h9Nky
Lq+TIA59jgdGMMoAhfuOgZBi4VlZtyGAEl0TjvKGyGWrmOcEMzifwxxvdObfJed4N9snyYCySeqIQwU2VZTYqgCLJRl9z0aZQLlhqTyZF9RTkTok1Wh0pNZZ
vmgmL9kI1G3sMNTADVDicH8lBGJG1Har10ZCca6TbvQl072HBrcJmbSWeR7eSpb8gNueSJENnZ58nxyvQjEDVyf+Cd/nLIg+agQb+vWz7N2lYvrJ4sBrTVE+
eMbKXfw4LV/K4x+UHLu4++3rNEQ4uSWPqYr/kO/G71xK60x/lwh0SgEXMWIYSxyM4JMiAvzjMF4mTSl1jylnJZUuqXgVmLV81zZRXfO5UEuzwn4evwlxu3Js
MgcJ/DRuwCCXG48pYbMSMsvneBlMOais7wuAXKP5/jvHmSSiiNl+ZPojRelc0TUbwsU1Xas5mgtwEWpX7TRnO7AVG2GkqvUMDalcuMmQWuCsWULUjQD8WxdV
YXorn68jkdsulNX7zetdfm9VYnzp9RPHrvbGXpBC4QWMsaW9Uyhue3pF0BUij0QrRKiAF3B37iUNbxivF5Q8dk/jyievH9+O0GKXk3qAsALHQDkdS4VlXx1k
VHrd4Cy7odAOyQ0kiiLCkcwTwpdaRhx/tafwx351S/tgsxQopTaOgri8aM8nAs4QqGxa/tBrPF/Dob/f/H/5PVvX4/RrjF8Ye+Hm/mIYLPRqWK5R9QVPe/0v
8P4pd7A1AhDRjdF5G8yUtuvd/CYGS/4B+Kebf6hx767HKQBORCEVg1/+37tMM3dUP1s/j2pPFfZx7+HgLVLMfc8yAsTrsSDMFhwdayNUWWJaxuPucBjggC+F
L6aCsa4eM6+WLjOkVQGUCdZ+nPzIVeDZI/5XaNXjlRI+c0v3Paz9JhSIqdhwx/PnhAOpA+ZZ6q700chwOKGANyIZ3+nJ1lwNUe8SbkrVxbYPN4y58d5mYp/K
q4F+MsIrHkwjUXufQDWqBRuo+QQBH1Vp7ibqOHKA7+PwJvMD6a5w9ZmFvwRQKSovIbL8sVp8DbHw8eQk3y+sLyPBeNrNsCR72rtXyjMOmxfo9HnOCOW1xANC
ipJzxCIDoePhBIS47CNV1bCxWw7Qe5TUZ+B3rkSO90U7IFjDo/2dPGfJU9OPZabV+oH0kx6OPJ57iAWnD3uTlviRTmEFUKBSGE/XG5b8LpVT0N8st9JKNEh8
0G5AIS4JSdi8uDUBj4QxnbQTFShfxAXcSWtzrN43vHEjXhrpo2VgOWW5+OanjcIIftPavu/Ht/+0qa6WntnB9Vlo3rXI2wQOOjFYH2EH+turPqdylzOimdD4
6F81csx3NFtIr1cdw9hvuLsF44bw4cjwjZVCMJzX6fu2s+i4OAlyWdOOwf6NeDV+gBG9lL9So1Hjnx8OD3f3zXqvljQj3Nv70tcdUQqlW1K1bcTqF7ECPAvg
q43yf+H7WqkEUKtjMMpGuFnJ8AaRFwdtShNSCQyKK4g9o8lz1ZL/ZZgF/a1PRse53d6zcYRo/hbacyigGrrz/BMEvLtKRTvbw3thTaxttEDhiFUsRjz7h/aE
lryelTc/e3v2fnvdC46YM55mPSF3oNhmDZOZuSrsS+pbuUxmxVEd7G4ookwdm3zZMo5BvMnsg2CN1RVNiC/Wx0gC0ykrM/bD/yhHfgdAjKc2H8xymHaEYJvi
rW6L9jHLNESwf5qo1dZNpzTCsYKN6csrSuhlNuWu2+oOW7MK/N5hEFDLNSWYne+ZcFSLMLwVDuH8EwRsMkqTD24COLtV2szKIb1wk39zo7/K0SNQOqvZuZgB
7dWZQEahBtr6FMCC4NXhh+/o+LK8g2Ygs32HBTCvcqHD7py3X0QcOlbBs59xhxKpcC22OQANfqkDabtkGyLbZgQKHd4Ku3idoxsdXgBByXvvuIxZiqKdtS+t
VrNTs4veCuLJBFaC/7XYMJUxUM2IQVN5cDEoTqcDqOH4qMRdUBbINN9u/+QKfF0gcc15L1tmGWzk/hgfX2s7v6TS3mKX9I/SdQ+0zbsn9/e02EpMST9OHHnV
G6K1FyLKeE1jcRzzWwy+W8UKXTM58SEcWAiIRW6sHB3lUz9TJhWyw29WRqxknGOBgTVWz+rzW4e1fpoWXnm5OxKFz6miwTl2CabCPGodJl++jhi7kn98S3VI
qqVaCLqRcsqEc0wJBFoKJJVz/MNPYXeTYn6g5n1zr4MdNaXCA3RB49gMs6NUWPmxzT5+xgmKvze3lhPIu+eCc7f4qp5sYKtM0tn4Q9VjFu2UYPfgD0Qbv5pf
zZEUUTmdZlu/TZMCbd+AF5BUjlxhkfiNKAmvB2oPKcPMqWxiBl0oB1jieQ9LDZ/rorZq34Uf8h4UhLmAo/OpgG3RofEvyedgj30GvB1nGoBTp9oM7efU24Lf
ISGvKF0YGhVPAwlJFRihtxVuI04Jg/ou8TEzMCcwgtoJyVWj3i4PSVDXFah2XB0PUJ3v8ocXfnQqHuCehKvQCBaG3+KqJm3EHzuZ+XJI43UeRuG8xYRtj13q
9rDTg0cTKYzcOd6cVRusCw2RYUPVpfDqcYVAmMqw9EG4sxPVoWG4hC2t/33tK/UarwmYCunpfhZy96Hy6z/2WwqYfFmPHqOrhQavkR6XE27rNVtrOU4kqIq5
/LrE+dCEuzDDGEarC/l8tW3m5RVKpt882LY5Y2Ag/ocEW+aUfrYEFMOlx+kSM0+lxjQ4Bn5ViJE1KN8n+J5UtElierZaVpQ7FB1n0p2jQ2EK12pdoVJW6Sma
C/0lWz+za50fyxwmVeXTSPbW6vMmnGPzZhkNDYgtAxLaTq9l9RbhEz1zBBtQe/hRyWFNpfCXNLRz1BRnKrlvKU2yUDWKWt3PDbq5+hc2y8QZupbsBukiaP51
MwqQz2nCzuOOHhRdkecIr2ZkZJZoktN73yMga+u9tNabCjG97B9s+sxCCFtdoYUC21ac545qK5WGVPjIMJPVaSBLNxu0IGh4VEyavcjz7M8s4L1aYljMhqhe
7Xwsaq3dVBNIqNI49NaALP9XFGBMopRbUM9851RzOSDuOlmdTaEyPM9FdSNDk+lilgALa4YbypoCW/ryR2+RLLIcELHZ2Y0LmvKARL+ysxHl0vFGnWsAtEe1
Xi1THYQZlE2YA+LMXm2Xuj031MxpAn3ds2BbKqThYM8CZaWjva23Fyi+lEmy/RWsUYm7N1TpCy1pU8U9G/57Qo5UXnWDNGkfl8yrdvx97QuzeYf2wf4DQn+w
oansHVHyypbvrAWFKjSi6FDDjzcY68OGSgoERaK/4fOqg4aS41F0iNmyq0ODqVXseTzcW+DZToLm3OKH2UJaGS6tkHT9FGpCsETPSibi5zM0cMToUgpXFmmI
ip0l9yoTbNXVoLXQTcguBzgeJX8N2zdfCrVvSYxQQCXFGZGZx/t/QUXW3aueAOFh153xYEbYuanNqmWILn4tUzR+Ac/Spx2YWvzj3V2gY7Qhg2niOQi4xYcU
PGA6rT/ZTKzkLJPnOf2sP1sSdfx6q1zuz0tap4wDwGVysFmI4wU5Cd3vnQuEQa6hVoAGfVvB8S2dn00mQ/lrIHqXDvIhhXsUQksiegl/urW2fiF1VfkSrdCg
8p1NbqEKMfQS2vfAcyy7p4aXLE8G701Uc38B1DzPpCar1Vf1YOTbwcsP7y4Atastc9bAChDmJ4leP0NL93pYwCrCK1a8PEZ03UzpwLp62OrjVueMZk0HIm+9
Yx/UafTg8TFjwhZ8bWH8zbbwcn4Z82lp9ZmjHHojeFSjOEnZuTNrTNULjbedxCb/M6f6hgN0bHU2gBIsrWxp/eVTdD9iRedDJ3FipgTP1M4949VRrgV0KEU8
WWbcww/bCHX6LKJCbAtnfNsbNzEGYq3guCrV8MxhMWFvGm/N6JjKlLknviQsWJmvOUpBN9fcdeg+KJByvJAnvExQmKdX5s/KiJCgW8a7Xh1uw6cB1om375GS
FgOW8aMW/0mLbi/8CsXHfnNFyGEVWMxabYNKmGkz0IZkq0Xhn4i/HrBhtlJrg+IgdRFG0SaLJNVMlXfJjK6GRDiWFM3PveKjn/lFfb/JyF5eeWhtGm+KvjFd
x5wqbD8+k+L/eqvfywTVgx2LIkq6pLMX1Fp9AV2ePRlDvFCWxcYOCK5VPwElg6wjlhNybFw82WPAX+nrINDZU4Pz7NIli8zJYNnfW8vA4AU2c/McpE2ANZw7
ys3VPJbxQN55YR3U3A4zNsOMD2bOrOsshzUjS2XaudmTg56WfGTOO4MmOpIvydtQ8hLXM5Z7UpoUJhwSgk2jkdK3K6AWJlvSwCS3UiC+kt+OfY3Wi0euwjxU
JH7II6lPcLeY4GsZHsWQmjzWrvzzYphyZe7rsua56UQiEDE6dGHYh7cmkxzHYsC7+jdEzJHvoXI0R35+srcF/etJsTqtCQa/OjxyoGopVJ/TWR7jVXBBW7sJ
faPB3CqOggMOeJUCJxnKA6R1DK/fg4yNF43Cd3g22t2mqvB4VyMiX+DYxlXcwq50T+agLcmHU+Bizc9ukll1+3OUbrZH9qbmBA+lAwWoqj6RFR54gk1qiagd
nAYK+fLIDMf+WX4vqahst/8hGkRlGN1j7QC/q9j4fL6jUgdIoDPyupp6gh2cosFvIdYVHbIAJaILL4g1YrCTa5ne+2/pZMzjNSUoxwcoI0BP8T/o3TR74o1Y
5mYTMXthRqbSn218v1OW+JhYWis24IJHNZyZmCmxZ4AMIO/41IINy0OejmaUyddRxVlGHGgmu5Hk72A4sxsUc7M+ozQxUMRRjNdWKijOBjH23uAHxqGE01Zq
Qu37EIpLigDuqjcErD17ufo4svbO/YmIuXcvdrIdX8SwnPMzj7HrO9qidWiXIE/mASqOXobxg0PYBcdhI/qgzgT5bz0u/Uo9WFHK/l9nwcIC1PryTTeFRXGd
B3jnaixGAOOydqnJtTvBiha2EFrmq5YjtXruqoNdyBuOR66TwY70h9Pqhwp7aVpWRJXky1GqRQrLVXX3rbs+ZfuvEge73wI9kTavIHQ6gqiWxADttpS1ZsBv
LpRWz23vGH9b1QKW4kGSAuAOB9koipMeKsBK18ZB9A+vGAYbLbfve+nY2GV7zk34DlalDC+H1FLTj/AdrBGzffU3GyXCnU6KmjBtAS2ytPMPSELn9a3QL8iV
7o7qqPmw7nU06b58s1Y91vhHTC4PMLSSIeDqm5c/IWD/3+9A0KWcw/hoj9+Ii2r6QX25rMyctU+YHWsrMKCPK0D0zN1ng0xFNobzfGYAbdMgsL7IpmoC3PvG
Lp07TENL2CY1tCL6gqefMI1y3YcyLaJ1s4i5+2yR4bJNtG1ntQIB1a6JwLecYkrUJvuFeiQTonJkq6MLfh9EQVVRC4O8vbl6lg4sT0ImHvxAL40ZS0+4h5YW
t4qVT2rX0DtwN23GryLRViFPAX9xoTELn2wL5fmVEW1W1L5bgCDI4hHaD2pzKyHC45HDtH9/SfLsNPRcvhqXdMeNCZXEp/b+i/UDMTedlw7IJlceVchj6IKA
EzvI5CXALAJorxiTZRwkQ39/k67dAdFTi/Gif4gPA9XlzFnESYsKCwP2zeNu9kZe1lOTNlnvd49B4NNHcZz9eHPSoFqECgWoy5DbF+s6UWOdVN9ksAcoUTpC
mvxbGvCYK+O2miAed+56ilSi/AOx+vLptWzsvMGkHKryWLhc9x2ubq0rKdU8RA3TgtE7HJIBDAu8DkOTaNMUXgC+laPV+VNourvl4bP6FnaJfhP9EQyNQOoH
THdKXyZJVO/pkjd3mECSHh+KXU8YGB/7UecbF7ukRNq9lGnYPsTemkqiwpr17CSr+4l7y/VnW1rLQNhrWZkh0AmJcefXwn7KFpo7SUgI8+jL13hbfO1F8jZH
kxXnJPLToZ081+xVieqdgbT7kFoNBg+vB+ry3VKxGGu9F2ulv7IJitl6Q/Kw+uwPj6ZzTHZHfsoFXyUiHeykqfEeuQhZmXswKelQsoK1UIhtcEyJk95kTGKs
6PnA6V/UXoRNHdaX/oHjTYvtvzov6AfDiS49pkNfZN9Ud07Cmf0xok0vuSnj6hm2xIuBI7PLpLR9l1lsn5u6n7fAghpghP6vX/7NuPS70weQjEP7LOa8gMhA
1lI+DXlcvuV/rY849Sez41/ejc8dQxtWp+/+NFqzKpfFu47lIQH/9JsZKTaeEv0DGlIF5hLqfy166RvT5CPVYUvfoisXmWC7NqM/M5P/gRs+2nRvbftwGrRm
ZrUnrF9MufDh+licdRU/pJIcDsLj5McXvmmUGD8vuCwqvk/j6dhrTxc/iP4ZYujHcxB4uKQmFTBvH6RAuSXmY6mXWfondTeS3LonbMNaWUI5b4USnYxRs6K2
nzYCqS0rkwe/+rIa8s042TP/RFQrNMY0veNQEHXWIGoMagGoN68vBiPTvMsXu5TMythudlnUcurbr5p8Q0eE0swT8KYLU92iIlFYExVs3UFkNgmWk01eUrTS
2evcn+PeRw7R8LwDBjd4oc2nrtyK+HjYt8ItQZF2gWyElgU8XkjbqOER00yajGszNM4oVq1Vje2EhDBYMVQpQL7rK1d41cNat9fnFjgkVgsX/V5jExRbTTLY
zIO5z7BDNPUPTO6LEKlX7JsEDZ1NoOJgDp6UPCIqA6SSSPFrRRsf6kYDZEVFJK2l9GNnV70w2bRN9O7e6nDM5rXLiM5ebu7Afr3yeaU6Td+bebcSPbZpJiyo
Z/JAFgcugpZxUQsxANZCAn4l33q5+qEb+3hVsAYLZ8NfT7IXXSadomyVTegCPbBzJoZtM0sOYLn9lp0xDeSRv2zn+wP2rxkIbGiI1arDrv8USYzGvg2BZ7SD
sZdtK5aHyFdmYp+LbyBfbe/i7bBHAxQ4lnG2CKamoN5u0uVfWgH1kJTryU/abjpOarIx5EkqlNWHVQKaFC5RD1+SmOb322b5lTQhG95WD31+aTxUY4/+45or
IJ7UQ1cSPepI83Ds6kKIIRAMNw42MAm+Sp8wcajDHBXR9B6a+Pwa+0gBsKpnpQlYSGBBR0MAhb8WpY9tMJDmot7XhkFQ3quc/iGCerFiU4vFlIv/CAx2fDFp
/UO0A7zQzF4UVRsWIOxT1rXuYCgK5RYzwpo02+SeHQodAVUehIIVTlFYueQKE/lAarRJWJcE/Q6eSd+/GMqzFFOC1/EDZ1Ye0rzhgphd7fFRFgO/06hHicBu
ngqj1mcNmx/TMvNwglbL6psckLOJ5YFsKiTwX88wBLwQvW7wqxGknJt0BQZyHac999tw/6suR28a48+1MK4fqT9eKD5N9Z8EFE9rE5J6MDH7OOYwduECoCMN
tR7Jjb6OlbNbYuijQmRTj8snK+aWBkbypScoQ77qGQ9l0gStGnXN+JduQhCbsROsYsvY5g3XZh0gvDFCUpdEbz2sMVPqrOvjs1N+I+AadQAbsb5M27h08LWI
z1ocuWlRlQl72E/WjwyBGoKtyEVkBO31/iiYXgNAvGpEi4p3cT7af/Zqe8p47vEat45bLkittYOfi0fHLG/PTIPi3AW5I16jWmModHXDWdmpu2+pghKqxRfH
JNVj1dYD/zsXBL15ER717GPlzAFlOoBY8D6PJM8cdazCCRMMJEqXzMIC4WNV5kCTUPpcAeHISaljQQOOBRgG/iAJ7n7MA55sjXYwIoSXABlidEw9JJXKFaG4
GbN/0esi3ROCsyUt+1L0sPjmaOXoeSyEWDM6uT2NI1D+Mb448cgfhBguQNkfD7SgP4ZL3YWfS7HwNPJEa6/iYy498voT3RDiAE2FubVtnvM0KAIBK/yccBli
7yPgjXYZrIj1/joYlkCxlklwLhYgTfpNyfLpgtEgxuOnBQo5eZEzkCv6H74SBzeCw0EqoOgkJINjZrvWNWOYeANIenPGsYvVA0HI59coxUiNG0JMFqQDu4EP
xZJiMScbVwJAqGN8IqoVaScmn+8iXlkiTFXMwD90X4KgOPt32aKIXxUWXNWzkvAP1qeEmwUOCHMQZUYn68CbnWclgc6NXo8ySS8y1BNMJNYNJG5VzI7neqS8
4lpKyJax0Qr7RUKP9HQ15G9Vk1nkisbX013WEfBSahVdNVZUkoZXcN7R6KrGDDB2cBhszg2EOOVfdXHxz3H/OujrXyysJSqEotkxS5yZ9O5VNNmnkUhHNPyu
yUSQfLZldrtuL4aMTQmo39VzM3an9VeKvbwm7GtqouysF9gAVkoQF8Z4w/aS048doFSmn1NdX6jb8/s3dSpkkn7nvS/QshH9CE/D7zbJKHEZpOohT0P60Vr0
2EjDNZybfMZb9ytvWtS36JhS8zojggV5mS0H4BMxBVYKdSlPNQGr8lCWrgnKTLiE+493RlphVBk2MO2N2N5bTvg/NQDvdvSRrhCNVampOgoLIoFwRaLkO/LJ
uayTy/aNTOZFv17iZjeWy/8V9Om0X1yG7bGFaAos35LgWKQqHppVpbeEvOUavksV6sSKSS8n1v4yF3bFcJ96Ud1WuhYCeKDqcgCFdhpz8V/yzB3K5K7+vXf3
pxKet4aFxjUKtNPEFOpEptLFDkIH51P+7sFHaa+DyR+bQ6xE3ZtMrjWaCiovzvHhdn9UZ5EHuaViW0xlRHShAzaa9z2OacLwCJ54b5A/BalJ/jyr051yWbbX
qclNpW27kuQ1HwIQNG/pOFKKqSQkILlVg3Oy9b1MVmyQ9IQ+2W6FuiTYQpPh0pXYevu52pSc/DYjegr8O3R67a5bblBfxPOQHTjzxohObFbtiWrSs0YOS2v3
rIuO0qTm20xdIsE4OGpVV+0gGWDMgC2Xqn+uO0qCLmkU/G0nXRl6+qAwevAPiPkkA2q7c66qC19dNIfja7GeNPLe4zO4sLThMwVzDLGt6cCFJv4eDWYlGv/A
PnLO/EH+tK/Y8IcAk53VaeEO/mkLn1q1hLLGjhcY2ANVX5HuynnPKtMaAiBKn8QsfJnuoJdtKu+WHO9qpq0plEOIbiUiQgoF+J6cbwtzfQmCRRvGJfMp4X3S
jKb64BDd8YxJA6vV6EYzF4oG0hCROgf0/AC3QMGTAMtevkqm6+EfSDVXZO6MqgFFz8AsPuv540pqzHvtdZ3fLjVUORaqk5gCICrXGsj34Eta9A01FU4Qh12w
IZA+CvfPBixi1Mxv0os9L/lpF2BVnUZZScczMolDrTu1SsPq0IYx1sFvM+7M0LMdAFE5DLSA8IzcFqgEMSTYIB8nbUtyuTrZV8qnh36q2Hnm0dTCZwjr5C3J
14Zhsc3NJ1xWIZhLM82oXqQaq/KBU2Ij3FUWslMlx3vDRzdmnJvNuk+sEWeiPskqn3qIbPbSK4zNCh48fHc6N9qMVeRWlzU7qTTA4JRxWrIt74zFdbjoUr1D
E688SNqYWgYdN123jFVuOAMm87s/W0vnesluVhaT/4f/D2rrjZQ8jXNmXTAbdQ0PIexJ1M6RUEhecP9Cshzm681093odjc8DXq6Cy4fy5PwZkltQdItRCp0Z
aarEfktPxJLyoMhda1ylyQJssedVhzgQ5eB+mSSeIRjfI8kWiBbLxCm+HuK4/AWnxnb0Iig8RXI5YI1TSmnMzvU5iKyRfK0N0DCry4FTr6a5MNDd6lp3taZG
aJrhciuSwnB6KfI8zpKUEtPmS3aPKBMRL+l6EK8TAO58mGpOpEYUHiKyn7eWpQqMnLYK/puzLo0vPL80Qi6jj7DcYZ2Vw/8v4uMM1ePw5jEYWrLJyB6fDv7R
WDwN9VHvaiigm2sydbLsB6MnBqHz14eJndKaRidn3pI2QNrTdgYaHc9MHf4MDopP/mIytY+py4pRCNiy6Oihsfb4c2pKxgPqwRfYf2b712goC8yQXIX+m6rp
06QBLBoa3vkfDmvefpxxBrk0x/qPLlH+Qwg0+dtyQQsEM3zhEtfyNwY/I6Tn7z3I5kmwz2QRBTFGtiCCsiSXpChGQ/LIuuKtqSGAKJKLQPihCTswQ3h4I+dd
piPqDQJuRttuVOwiWIsaNM7dr/W9y7zbRYjOKQYTTIWs+urScFLl7uo+JsLj4GsA67xX6D7StrjCkBZGHS+Q3Btkq0KEMUhftzYI2jsIcKJTzKilFliC10TL
RybNbjGYp6ZcZP4sfUk2vTPQSNW/1vAWSk8nR0EumwedqmGM4fnnbQufTrKszeqVGNOXUmQ4daiD2/U7DPdcSUP27rlQgc3/Evxdu3DyNT+te95tf9lCpV25
C54BvDb3hYFU436Qqw1LWrDsD1TdfRamrUw0RYGfgtBXq3NhttdD9TID8+W0rr9xznBXPwf8AX/LCijGhqFXLMWOTUyacr1xoybLkfM3XIZthAcE2KYxYq9t
EsQ9MZTdYNEg/vroLIIhAT0VwstJeRyM3P83+wwWZDaplY0PcNUMp8uB6eYf9VmolEU7hEB7ke09GXpvxr1T+pOcCpHvuGewkULVDydkGujvTgrCkCyC7skf
3uoQoU5HncFImdBBXqYoPilB6yZArpjk/lSVVI8IDQS0YcLBgXdd3H5KWaAYW+DO17NrzW4jmbiG2qRxZaCu2R3qWDQ4w8bhaoUB4xS6NMO8Hw1dmk27x/9u
Ag/jKV60EbzqIsfUATPCJ6gWvZkI7jKq2HgwniCm2PAiIbv/rObnyTM6NmsiGreDnDQ0vzttUEJfmbKzu/tl3U68oTMAp6Jt2+UHuS4PvBvvyJlUu/bkiNtN
rxOO7gPZrhi4ibZ0BUJ0VQkRq41s0pfxSLjT9U5wKfIo++Rrcw0ZIUTOFhB/QWP8+4vyX7xTCzxMVNn8gUzGFHSTT73n1DNgElplC+zlQDF/Rpz1EfB/Jt9K
qiQAzLT3yhYVnd2dO+0T3KB4qEexkNNvrQXclQrpLtsHfsgJ8BfneG2ncRO5NQGePsjBPhUeWUtPzOU9dSR2W9ZqgsWqAh/wLlVGFsCl+PhbbxqxQxgVswPl
v5kxiyUPNgqvua3UAUP/LveS3bocJ8t2jGbKyR016GbLh6LRZUTPs+DrtF51FSz6TtSbaKzYn+ATupab0XuFNR0pkkI7lBG6SRVe3jWfQUXycESnXc984Fzy
n8FlnqmR+ErgglG4v7FXGn903/ItYmKysF0dVTYV7UPic9qzTb67Dm0zRAOtFDuw/W9wdbl/vooHtAzPiG46YGXfOqZt7lO9LlvdyM1wNv2dleYMnbBnOyj/
hIESmh/ce0KRKCXNHmj+WAzSLWasBaecoXGP2iFIeM6lJLTjGOId7QLDGJ51cgrmFiayOzd5In5HutA/OmBOW6OhdzJPHlk+sx7scMBOnVSV9oF7FlOYuFUJ
+93uAFLXHHYQv5bt4IRgXrk6cHsvTgdrDT56+XhZhd2CCJ/+bv8sevqpEhsgLd/PXSjv4oHtu0jS2VL4kpZ5HrUj0Q9YSQaHXRq3Z0NKAky/BpgDigpzN9PI
u648nZ8tH3MpkzO7iHewjakHPqb3mwvkf5hwj96aJxIqZUyXjjPgyrV6ZhLBJFCpnanqEUH6OLPoHdbKaxSG4eWw+plOMPTMG4pMqvo04r/lOeKCYHigtzwk
jM9xHfacZ0iMrKiZIsJCnIO461U8Le22gVir2s8EeS4jCYCityqSBfPjY074HFH/vQEy9WQWLCp+mr+j9ioN3ywCwayIxFMgjKWvO7JE2gaCXJoJEwVekDNr
Afn8DsWILKa1V8iEG3akCvIejlFeKBvLEGX03BJP+rxnPRot0T7V5l76uMMv8k+/oquci9oHhv/zm/TzS3BogIvtrNLJ01fOGD3q8xbmF9+vlXk7XZK2dt8I
suqJZCMn4yxsVxCZ95RCxjYHLrf1bsa5tJUjrjFO7cSg6sBOoEpZuH++kHVhN7wGpaJyBFbl7bL4z94Yv1mGpLxKj57HTJJEVH+giyh1IYCm+cQsq3NU2y+g
l8N0l4jWgoM3Z4LhyHPfDVDZjXG2BUokec6Rd4axU2dx2toKMB0dWofXj4tXML/Y+/0yyYk4VoWTf/mFyEQZD0AW89r/Wy3fa/ayr4K3gXnTQbSsbFp5ymD8
Oce+EWPyj5hT3hqA88wZnsrXPaeDLHVbgG/dCIuaCsdOqovK7lF8cUMZeaaGdsqEn3DB7Nv304Wm3YgB45O+3Mx5TrUXUDd/mWM9rCN+smayGe+fCW9ess4N
Bnxk8ZYDLCFTKHi/is7rjFO4g1U2UdR9H4Drwjsgs2Gc0kxQlMQGcp2c4E7sxAddKVkwLfnrT6ZXzSHD2mApohx/tO+0LPLcUUJ45IPcj3C7q0CiB2NvO4JA
nhropMJMhHuGRVGoxZyu8NS/MUmQ6lWioPIQmRe0gKtLYWDxkKDknmWG6tRwUvmAteDq6bB9efT5LnDtvpEM/tWQoza7HwIDxZlTGlv2PEOHphspabRJTiuz
ZAdmyUaCoeoOIjtn+cj432BJHvjSkTZt9/3UhdQ/mIXjLel876uMTyEuBcBlAvsn0eBjLwKviSQKIj9B/4JAfhugNiMbMvyzKXIC/ovG0v8faV71RJVH8bCG
JpHK21nwRFhW+6DC03yF66nE0ymvvo5CcONw91Nyj5nWN6k8xTMvEUTiIjIVK6Omx/96DZ9bjcfJhCWK+Cn6bJykgTxXVrug/lE0t0tasOPA+TGfb72FXLtp
pQ+LNnEgX7ecO4R00VXFt3fD/gbKRGqcYXwDjnRnBRPq1XCpcoXDD4IInjcu0F2BsEkhvW5MaxMd74220467jfZHpXdsJi5468il33wEBBXc0aT50dYYr9wI
2/UNl1PbTpQVFAGy6RRGSlHXXC7aRCSmB8VRoR1P6JLmATbxOMyhL0MOA7bB/nTp+17hBY9LhcqqVZC8uO4wzM/U8IuOhW5Lin+jp1CeUPtCCnnW6DbW20P7
zHUF/C3nE2GWyd+gsaOrLuobVKSKO3weVxUlitKHcu2MS7Qm4bNdYB3itBcseG5/3Pe+WsQunhjuXSnEamues74L3/m5q8VrXX64CcQHtVmjIRMK7uLCentp
xBuNaREWMTYILiFAMRkZXZgYTNU1Kdnk3sHaMrG4CGTVf22vW0KVgefMc71iVisn5i4Yz7zO/dwDlNZ6I8k7+Ll5c7Mw6daTNFqU6x8ugCNvIaMp0PD3sKmE
eJZ5axZcWpMHp6SKs3/sq5i2Se6bQHOTX7HbOjwDjYEzVlowZZW5+dS7YLWJuFyUrgRmyOa1psW5UoLJN0L8KzFm6UAZSbIC38WBn/Q7aQ3RxSrJXIgXBiuM
Xo+/s4Boi3Bcvd+Fg8bn5r9KvugXG54tfOVLcowWsKA37FUaZm3RB5nRgGKSCKxfpsd5wG3NuTWjUos9ZxuE5eDKgzxUasmYJLMNCuhrmSeZVU5mlHoiq5/A
9BenmqyON45UPHCi+vSalhxkL0jrUvZLGpjmhLKLAZVJ9RIlMMHiVYgqY+7883XMdr+GXx/k/KajL8VyZmc8vNlspihe05gxshxBAngbvYyu41TfiI3JV97r
TDmEXhFRtQCFS6xL90f3M5bmsbOCf2c/aKiWkgargLdTLAPjLiuOvMbw2Tz+xuzJpTq/2hzqscBryhVrUrrTadRg5mwVu+SvWWoyeYEY8lfB6ixwrKZXeUvX
gYkWF7AbsiU0JlJaO6nzqM7cresb1YtEtjjBrtlpuLx0p1KjbDybJDqUllH3Ke0Sz4418q3rPvX9iOA6i1TT2clxQbtHhE9WzTmuSOCUXK3I5rek7E1BYFXO
tlOhMUbOoSubTnsu1fRU0B/Z5Fi//hhcyj94vex83Kd3YGQS+UFgPMf/I4gdZjfh0j1R0JkofmpgwmhxZciuzMr3TI9q5MFzwzT0i20w/1nB7FJpcqg9j4Pp
4jmLFhzKPdBiZJ8dxSQ+lDMWKu4IyNbQNhDYbPB5P7gV4/A6bBpCeuSiietktNWHkXiDb20xR3ThQDPNgDinxVSkPDFCHN0V0XDBk1a4KkN1b1g2hdnsL5a+
/kIWAxTbaIDRqOIr/yNIF0EOPiAD2efFmMwJOkE2s1Hd0xNdyux4Qmd+t271Bf78dCgQveDk3pGeCfpI7aGYkSBsReMpxM3ttNwLRA9+6u4zF1mROuqXiElZ
Bv2w8Jj4La0QcKm9LnWS4HK77820rHn7n6HfUDH19BlJQoQSmJ7Mbeeq6wofuImvi9cJVXycOlWiIbtfw7owWmuwfJ7y1w5AmQF58VISjwUZRyulLLyHXEQn
kIS6p/y/REPA9/fBjFCCE2Byee/eyB6VxjIOGMHNxGq5kFvw/ApL4iWFBUbBXPDrUl58+7Jk9G/Uoy8R0Djvf+Ybz4ot1rVzH973JRRPekTNW8j+rWRK/wu3
VDzjKMdA9VMmdYqJ9VUA6MO3J+Coi0JNOw2x1J5wdRvsLzxI3ruDN5STIvvTDerSWt7MrcCtMxL3Tdn8Entn1ICZj7FC8rz2b9Ocqscd5qjgUy8NdgusAiro
OLzJkRnuWMT354Cj0+xK2VXTYAvjlloXZBZFhMKdBM9dyWS/BVAb5HzBHFvK1s57ANJUCs9Gp5/OLBub/aSGGn+vVKfTkHUpCRkyqiwGa91gm6UWSnbIKqFw
4nXBXGfVTYqbbjThPAOOIrcH7Fp0NASp2lSXD305H8rDdEjT4kvxXmH7JBtKXqRs0vYg//W3LZIDuqWFClm9FeiRVxJltnQQc4PefXBZ4YxF61h9pt0kMPLV
YM6E2G6GaCGs6VqFjtLK0EJBARbaNWO1AKxl2/LgR53pUSm9AADCSkAgt6amTTqbjVbcvfbOhzNO6za+Zpl4SYsAq6AqeOVMOyPcuPyvz3piHhXsc+QUZCRb
Dp+/nxfgUsoSeB6v5l3VCnlJYJF2VU07c8JOpcAtF96OtijWsNKtX/SzgAYUFayDxMuIOzrl5PsdmsVEJ1xMBokY8U7Bn/quhKCKuLi/FFQqoDvwovxLr9/i
hHA/tatRsgmq+GzpZX26HPswUTyGag9oKpFZDrKzXuxR2cE/Xp81wGIqMVXJT/8JhFDzFBp1C17r1JwWcvU/REqRcaR+brVOUf6pvEvZfX821elREUl/8UxQ
u9ofnbyzQoyZgQVNZYtZRypK+wKn3jCzUsyYks+0NU7SyIo2g3BmI76cOxdVNhEn1iR7yz/6+SsAwYLH6cBdsl0SkfiTJO2FMFoMt6ATA7dK28bXn93KnbBz
nJegIQzIZtWwJ/M/T1vNZ+akFSo9Bbvh2497109CsPpNny9eZdLFzG8UCDp8gIaGlRPz1EcE9G4I4MH3Q19EbT07Nj99FW+aMIprZe2G54PtDLr0V/uGkqFs
9ZPRnKH6wHv3zK0dGadglKiyqbRCwHAd18An4wtxyRW5kkKgg9Ci3PiJ/uCzD8ANyH4rmtBjwnLeTBahR7+sJqKK/fKuy/jFTaHbgDT28eT/3Ghpe1G+Zgkb
q6yOUDFQFrYfXwLH6nb6e9T8WZtLdibKaQmppXyZ+9dd39ecc4dq563aYACILIEN43bFHfRbDW4v4iO5btUWpeku51meYkgpRkfo0cj1KyXl6VatnpSuBYpZ
jQif7ePblXw6Rk12f3O97QnaxqJGn87Ls4tFA3/8v1rVGiDIKAAsjh5jTIt74znmIPuW1XYCPG6saYhUObzaFWbEEeS0n/Vzr9gkmyv/azfNigha9YYbkyZ3
CKyFZoZEKwAuyiMaj7BapVCSDCpr0GV/tRngbU7/JWUYco49a6ZVZxs59LKkogNW0RVjmTWmiXOlpDrBR0dEhD3cbYabcnY0CjI4TfnnnTOs34rQi5dOvK+t
bEf2edsnvgbNd1StDBN2WGoBvLz0UphsoRhwf3LiHVaODszJdFsCYb3BRQTO7f5ZEx5L32C0z97M1EjsqJMqDlWxBtx3y8zHOMAs6Hd0frbTYTEGOtk1WVsj
Ty8lw/cbC9L4t+A6thgBD8YyoilzXTp4qPGlJdCdfnCXRC0TlmUEuInSrlvKJBuRxucDkFVNTqnapY5bc+OtgoiLRwszT0wfBGOwdr6T6Hd9xROamj/J9nlG
eDT/hcHfyv3hYlv716xY0C7DQn42RIbxAS+Q0xSnXEynWCJpY4dH/gkNDZlDurZ/PeY5Jec1zi7ZmTlO+A7h/tukpVLFJTCVkbcWvTCj9DRZ03t7vUdunABa
srugmj4ZVV5Pj7DBIaJe7HuBbQeu+cnKsNk0b/66E6PRfoVK3s2HN7FA7wC6oW4xDlAYLZEvoiFOFdb938+hyf8nTyKb+1ZrgERjXGfA93/WVOegMV3IOSxz
Xx3mcjNOiYqMdoOqiB5gG2YQ4pofxgKvgooR1JOR/JuHPyP3GUUB4VZUH7m6oXq5JcvskC/gm6Rm4gY27u52kb1JISXR+jScg2LVWnlyGMN1EW0gMhbRgj9z
dJF9cOrziV6wbvZlHWMiuFuCkwINKjMEqY1RnpNCfWzNxDZ10iY9+Jzzo1xi+ZIEJTIZ+hQ8frzwKovdE2e0PmdVmZ9qi8/H/EU2FqC4izn+r1+ZssnAv+3B
Vwbr8TxOrNlA48OZlLq3+SCOFRQPAFnR4exMtrAAXeJPCc6H+b79RGU1wiViUCwxZtRnSrlBQQDoWC9tW6UaAVSOnXohOBZ0cPoE4Pc38JNrjl3f86PkPlPC
lpPu+riYSrIw/6l3QCZc1v5Aqhret4K4JMgZ9miNxW71INKS5GFnhXUgDy4VF8w84mWHdep41qh4TXQ7WtQPLLLCckwDExVve+UDXj1G5StTr8hKxohAE/DW
5W3776P1aoapwt8LNTmgEMDAiNGEmHsm65jtTRWVEGjKn8SeWfFO+Wl8QB9hK0r75FrLaHAn7cSArhQSOlapABPo+QWBveGvs32Abruhr/MtX+ns/a3Wtyps
X6Qxm10HJ/sf+3pcv+0C3BRwnbG1tq7t7EUXuC5Cm90VnlQBGIW9v1GmiNz++pDiybw6QeLpLo7lJuAMoo7NAP0ofuJdW6b2yG1hr0uVWsW0gpBH2PHyr93g
yF8arzy9Ysf8f+/E1f18YihUbe2tBaUU1WcT3xYjtC3i+XA0nKNzDIcYl04tSfmTauvb5ZS4sFHvsn55vL/J1cwnKRgAEK1ihLgjiNBKBNbQ1kwFQjM5MqhY
b6He2ut/lBCY0a0YTStlE2Yr2n8lj0BbHwa40Z4kK0n4wa4zL6NJpIuSrp5HrjMsPJtjIUiDhnWRfw7AQ7y75Xaj3u6mgGzPa4Zk5Xfos86lbOt3BpIcBRNh
i9rlmisym3ILYc+jTe5zYMMZQIG1HjfoLwXFpzBR62IT3/Hb4eoH7mxCm9cDwfYIKJd7msuq2Puw2MVqbvyrX96vdwj04hwD4jtOh/+oEyxKX09FILZwQFwb
NPMyTLviN6l83YFELV0Thy/Ss2hgmraefVmuUYHUtmD2flxY/43yyEDv/12PoRBA1b6e/W3R+mDKMzVOL5aSG1FqtQZ2BBS7hQ2p4kAWdA1w5TPspENz0tk+
xNULEHsQs/prQUCYxiu577jPQrgwYrNh9RA6i/gPxraFBlJaVsAXB/zSZzarjRaIvrAZ8hKShcN5RZP7I2v/6GlqxQs9GsBfMCPOOD5qSXiX3UBqtf0pQpEb
bwQCSERxfNNJCUU9oFeiE9JBTqmugohig0Zuh3fvTxztlSXox6eLlvYLDqQnr95bvblOEnIcc9ObSlvSNqNum2pNGOsDtWxoj7kNd6g0zcFRGNyg0k4NTVSX
aheOxLZ2wIzvnN1ByHAbM86QySqUDjDx7S/znscRkCAcrzC4pp+RD87JigbVX2hLAboYijAeFM0sI2kRDSga+k+iH1qJ6I+KNPw3AXN1z5P0uKJbBaBoqq/5
pk9ebAglFW9kJRCts7FVaVB860bJevETE/CQWj9sLsyidi6mRoCzXAxoM5Rx0n/bNdzn8DpDOWG6/sQjZGo+YMpmN1p3zEYNSUHt9hLdQXNGRy6TbtbHjJEg
W/Er0ifDjzfxK32jJiPFe5N3OVmk9II6Zbkcpd/KRDqRFUtL/5xp8r9U4NrbjeV0hAGzA/pTVsvWTVo5weE9GblzIG/mBDkrKqejixjxfWaIQtUfRkS1JCs3
gs9/Jei1aMEZWz559Pl8u93bhU20+etz4Ng70w4oIK6O4r75zZmEKo6GZj/7R2SbrfsSWQx7h8PQoehEpE0Eos0Y0XjtUdFF0d3qrRMyACEuHxyzdLavZTIr
LHltXkVBOhHOh78SIZSNEMGtVpLjpOoIXHxrBqqNbxvutTVg58fcROJ0BAbqrZtDrYTQ6qjuGMioOMsXHUiQk2ONSL60ExHScmcey8Nh0yGGDFMTUmgVQsiK
nW82psC1SCfHtQi1EI+Ztfdl2IYVqiV2K/vZuhiyxLGjiT3LiaGqLTVgJ3n/s1BTiQ0PVH2eimQq6qsUCO7/W+PINosu9T2+Q7lnd5TxYE5om8VfKA7iN/3v
wus4Irt323Dw66A1zQuaTTz4kThw02s9YrPvaiQ0f3QuUz6SJieEWgyPUEkKoMGYShNizbabd6HETPSziOIjEwQWSAPwdQDr4zLC7YK1eZDUWU8TKkslyRLk
srJia0MEH5/rxruPXh9blBQ4K6qOY56V7kqxo7pz58fElO26zPKPc8Hb9j51OFjq0UF2l7N7qY4IE+VWrTdGJQbz8zbiB6ZaOLV/CQK5tZcG22JkHvi1M3YW
/djAvS/v+PeNmYA202cwAEFKGixIYpS0Yye7ObQDUcVOrgqkQkBkBDRGg1pA4itYQh7gvgih/sliqoH19R9u19tFJvcrI1CNG3MMX/NkEA/KJ/o2pO4cu3dF
4w1LkGVS+G7DUc+ep7LAOvriPYthgC/CDg8SjfBw1cKQHOj2dhXDKuRCnF5e7Rbuld7RbvahmcwAoq73rD13VgQVaigJ09ksdlcr7/Suo2npomisLZI5DNUs
9OCNzyD95O3PZs6bvIFphKc2pe2iys1a68f5ZP9u2+vSkp49qvX/zFbuelQhb6a88xnlC6VSkK9NG00RVhS3Nu5xcaQA5hYAryllsOGRzVBVSVz300q460/l
uOfiXB2osZHdjyZ2HRDTVWKchvTAqR5kDcEnTtGXBGhUxcyqHmF4KXM1Wf2bFafgvwiIojvOxHFWJj3vCZuBk0ZhFwcN2Mm5jLBotEcFM5seyTSlbI/eNiXy
wH49CIxMR+D8YwR9/mhj68vOJzhU4dtMAJT+zeOzXzOFCZyAZCIy5ZdDfWFFaUftuUnEg1OqRPjk/YaGFOXZtcRCIBdqTuIhkPVDNGuVXreBDgo3/Ef0O0h0
aWwieloJhTcYAuwTk/p01zUP/2o4JTJvVzs/I97Lh4E1eCxEkj/PVUfZJTl1vY9+16hVq2uIU3uIqAYOWlqGe3zENjnt6g9NAqekEqHcqh+yFoT9cLqz5LDq
OCRKeAgJvGMsc2zgGM2y4xSVRQznaLXTkrLwJR6QwOGdxI88hEeWqYAQANK0ySFK43cMMxUSD9lyoiKpP0JF7j52I1uOiqTplQ56bqcmdIGbp6tq2avidmf7
TGxl3i3Qjl6B44bVkeKWCEL7jj0p3etSfeXoOWyc1kS/QXF/sk/2mkGm69Kd3gA8FSOXYo9z85FzvheWXhNJNHIkKhPa8t5uexOjoZf6v5TusA5cyMS+uUWZ
0inrCDWW2WT68HfIZXIjh7+Ne5DREli4NYNg9vqGP7TIjEjHqIAULejK7/Wt8zU+6HTzsOhXmPsQvR17v/oIPsDki/QJ2vI7ynEelB3uSO6+eOcJNUxymi3A
EQSdbh630FK2cdmTyqMyVEbK42gcHYgcYfLwFroV0yzhki4f9PVqDwBT9KB3LSairKJrtLxa4ZLcYSk27lJjsjRdUeAKx3PNEsEciegUFEJQsZ0ttoqFSNRd
6jU9KeK+46WYh1QLVVrbqoLZpGeMvnPgIzRG/G3GEEaTtaAaBysCvKg03nKeoI/pmRTp6uPws20v5BNCXvUCZ4w3M+5VteEqHPTHgL9Q8b4kSOT3G9NggOXR
G+YcbsDay8MOT78U10FZgl/OBw8s3QgYI3AAV77ZhxZnOGF3PT5BSkVXkVZ8/h8H2ORSkuiMOe1SPtabCse11uSs8WiX2uYE9wPKevZyhwbpr425aR0gaJqp
LTqAGvZokPgOSaUDpva1t84mUzZ7o6y13XdEt2tKA4O5a9XsXmGPEiFfrOFwzTANma/BBE62duWr4jpmKaRhAFjyaHwIW5rH1Kxa8YfuD19WsgKI8cvst8o+
GKKLu6ywBQmZnQA+8svNpgbXWGv+YSARi4bkwa+Xk81i+lovuqT3df/fDizrIXszMSQYijY378yhvZq3ljt8R/olKiqdkQ+aiE+9wmRxODi27ygacEehcHgT
VuHNtgmQl1uDqjMINvHq8mYHX4DirRy/0CDlGOgrZ+Ts8iyjTHHbTEXw1ptBSROzfMybmdzI7W+rbOsztz4iR5FMBrYw5cn+oBZEkdjgDJQJDXK3wwFgz/LH
qtBVoSKr4xg9G6uLb/ASn/ZW4UsHiQByi0JBJzoaFubBq1BTFh+Sc6aFJ2/AWRkC21doDLQ/vUJroADSpHR/xVoj248UU1X5sKeCDCsJ8AN62IEJiPSrXQk9
s/Kt4f9eMoVHI/1d1GD7NctJBKMcM1BrY5louTWPwL3TVmFqsNusUeP4WCQSWMx8uuX2NS/jKzV6WklHpOCP0WMjs8TcK2ZVdZBYVGFTbDZlgWhgwZ0dKuWj
awlwtAiJz7dE08UDiaFXzG4GyU4ZDiA8Xf1H2eb9kPJa50qUniZnVYz9yvOb+ru0sgq11ugJ7lCfz1GFRff0luAg6rLvOPwuA/PAgOuvk9/JgT0IHT3y6pez
e/xaWOuiD4ZvHLk+rBIcuIWwakhtbW5/8H5yJa863u43qOPGRIbp4h+2Ez3WdNb+q9ZE+Xsf2VEswzfKsEiEEw8o1gppaGtqJ6ZYrAHD/i/pg0b8aHn3xe9B
OIhNNvVcJaji5PgVt7dzrJGCPwHiefDqem6NURczA1N4dArRRiJDx0VKZLDybrdCk6Vy82npgyXvT6+POAhyfApwMef7z19uZ8Jt359Z6FZf5F8SL3P8NNe6
nWRWNBsYD9ZHCFCvVEEAdcVJr1ZLgucvuVoo5mim4R1QS03g4Wp6YIvZ1HB9R8XskkeNnCqbXLhYYHvQZ8efElnhNIa4ElnM51o1x3NrSDFmwUzHzhxhngK2
M2aP1xsIcBDz72SPV9FxS6uy8Fm+qLv6BZCJKJgNgRgr6ujnnEGRBVY13LlRdTQYjDMmcxNduBi8CczW7y9D77x2hqoEUM81+xa1/ARk/PQnPFXZ4uwGiyzJ
x9qGVuToZ/3JQyA4hgL35JyVLSRdMBx9cMoIESyruPPoYRVIwcWJwWFuttMS0GQgANl15H03EUosoGVP7elVN/X0h8lxtZ9+kmqOFTUG3l3ZSsVKlmlnmTwG
bm4K14XstOxvn0qTBw6YZ6NixPwGhgicY6HZ7dFQQ46ROBmXCgDGRgeIGKezU9/55635her9Oheb21RVg8pLSTFoUB4K/yd8DYSn4IcHhbfoy/5poCLbCBd+
Y57paieSi0uGeumE1IM7muxdnfHtpwCt6yznjsZiep57m7M0BEaGdQqE47TRIl+NRd592wnKIYas+PIld0KE6a4ZkCFl0HGVdtPSoUlb5JLZi2oR/sqI3fnJ
I4Wbxtj27WPTuHl3EBHoTAUdiuI2mEhUMtktWdHU4aPeBLjvRxUliam2akQNOqEFeuJDSEKw3CXPmw+rG1frww/3r+DK93kkko4NWTuHx7n1v4dQzLYqXq0d
k3aeliO92/CAoTyyaynaVV2lJQ8+yWNZnIKnmvhyq8cbhtNe4lsZIERMEvldvgPijV+N0+A1/5ri31p/zf6aKD2knNvcDcSKZBn2PspALTWMaMCvHBUzUSOt
+BfPeJIJ8bw1wENE3sIIWqyp0TESpNCo5rtNUlXrwNIRBJf/N8uknOvxwAL6Ut6+H1ZTeUa0dC+ZHKTdgGHb0s+rBk6Hrb7MX3iYoWylqIlPIDNuE+3/mA7D
lhvle5lmQkHlrj5XQ0r09jv7A0pRNK9s9klkzV3OZSkCLmP/dSibn1U30kf2dRzPobP15Bsr1nmj+sXxeLLXApEaWR3PBQcgqFdfozFdp9e1UqjphabTPt9L
h4WPtq+JjXHmI649DnT8braxejgStTETKUt7Bq6rPX3Yk/R8Mryts0bJtnqbitwNVQKwhP0Bc0c4IDEIp+yMR52681N8XQklR8HT19dyYXNc9YSZjBYmhCe4
X7oRuZTRpKs6+scQcLOFEOj8snkOIHTO55tPFljWVSVkrP6ykhWM3Uc+cKbhLYZUFa46x2bwPmBVD37s+e71k2/dfnWFCfVCyibc5SlHLTWNkAsmDzDj6+d/
UfSrDou507EaDihjqqgISpFvoSlCkJ289pZDLOC+BrMUZ2zzs+nrS0GG/J2yI/knfibdS5VZ2A20CUjpnWSEZR+5N3bnzax7fKcI5EmjAslxanyfFPW3Tkec
rSKACw6o5w0y1bXlDW4GYLP0ARbMe7bf+n1tuk9dgBHCUnfeRJ+uDUbjQPh4/R9Pm81bFKbqLeKzi3rNCejBhGfzOMGqFjW7AO4d+NSwVWsdkAFfwSH0O/Hy
Ow/W34Eh0OHntb9qKsCXqb0Wq+kPgcDEt1mohVylyGh2Px5wMGhiIcoT+gJyaEvdw1HOtOY3jH9qoFhQlyaSd9X+r2f2QgXs9eP8KErHFpAE3Fb/m2ydQ3gw
hE7Bi3338UiKHKiYV3tzKZbsUjHYbSSTUqJpW421wKrCG8OmhlULFAwGHNJJFxg4h+0mNAwWnsty+61epriX06/wJ0BjKIjIXdA1FLwJ6uH9PdBHvvIJZv1M
pcGCVM4c5s4BXfQlKs0Bu/xEopkAuNu1dxXP/XKsyVCYLbHxAkGC7N9gbYb5zkrnZFP8Ep/uR2S1HZvjcU7CwvJXguOunHf2mcCALVgbdApFXb7511aDEzDH
u6P1upj5BHsFQDDb477gYLOKqvdIcJhhxiYVseeqTHwOd+kzahKRnNum4dZbxi35kIVYN48uOCOl8miOYwrMseAPJ8N+n+Ws6n3DpB597gQBIgw7O5SHjBrI
dHzHY5MvCv2v9QVPMFv7TYOnkRQJWiG7aneW2j7ejc3kbvRfBdpFq7QPOGkKir2993p62zdMB8P3MF+DQCaD1WyL9Mt5q0Yuacqy58ubOsBACesluH4yxekN
X829IbsnNSS93ygte0qKhh9QGAT7twFOf1A6P5IHOwHGl6dOoN4gP4L5hxU8yHlf77s1K/EgucuDeT0lYEGsRADAmcaQ+qByK3gnAuxkHm7XKu6LbSYOpQhF
QlOvNylZQ0IMuSENI9PgQMFuGTeZZBiH8e9T2VMSiSSLTiCTw6CnmcRZ1laTN2i5wMACWefosQWKoMKYHBf0sa7AB2Eyk2yXjoa7ooNvdRE0tLv7aPDIzZk2
aSwM5qHXz0FGp9EpKgg8yj6AJ2d4V+Y6vKaHuN2tz2sa9TGSaqL3UlvSl/VQ0UoqaYJ+3JQnq648aes5PO4tr7A7uJkxD8bMTt/HDlF5DKPXcq5oXWE9cefa
tDbv0wFWMoeD4vVPidkv+sjo5rbezd6vBvwQ4vOUX18UBo13nVtXlX7wRfzvdFKtgr3SCtIXE7WU57uPQxKl92IWPzhxeMut5ZNasSwUsrfqBqMmhvgIVJsc
2+hGQbAhvVgnhw5xkRjCxyfJjAqWhvMi/fqeM2Ldk5wm0dsDl5kOHc6DoUaPQ1db3lSRRVTq/TWyiIQh6dnRYK/jdLQtY6IbwglkABJwBznscourcF6YkoZo
DHP7X3mWOhYy8qQLBpPBi4Bc/NYc0BP6Hce9/UbStjNmo494zKcOkaIBRDYWlXgiQ7aVZX0OHph9KRSCpUnF8fmr77luZG+hQXHSOV5Po3FwGbrlWe4ZBKjc
G7cZ9QQTt05DcpEfCe1Z1B4d91qAGbVNwvPA4olquFx2N0BUy11sbZp2+4PSeNurfDuQUA8qsMvOjFAwkHgYI1BFUVKkFckd3jKojEDYYXUOqm+9mmJSNRO/
SkptnWw30XxQILvCNRRdgiah2rm3ZHcBH7Y3g/6414OKgBscOIgqroEO2juIpIuDVyG6XXITsyilPD71f84/z726yA3PXgJ6PtjpTuLkyQmmztRpcYQhB3ZP
9gcAt83h4asUoQ672s7y2AXSW/fJE05vHL4q55fkwQhoMtP5chh3DcjpKmZ+s2lCDawM12u+kP0yq07Gb/6edf2dSu7gMKJQDtRhpaWlbOMdbDQKof3Kpofg
R8HWQFFqX7y1tfHqWIC7pgoklzg1Tz59+fDbbqayAN5p8cvDuO/WqAIauAtWJHLcJ6I8OrQcNWiFVc2LRpC3Pf4bb5NzWPjg9QK4kPelblebv9sZj6P6lJlr
AZYFG25/v0gBv4/aKMyJQiRFxdSYf44mK1vVMXuRZn5wkQoIYEhLdP8smO8R1pD5Mw7QNAh3JRcycw6FwlYvoulN5p58bv5kURXhr2wzWNZAJu3uz61XmcEC
g5aL1sgrLb5Qd9fN9BdPCiVlc3AMR456YR3iD6l84uD034IjKVWvuK/nx7gEWwhRwSceONltt3kkX2TWOkzOoiBOHiFMoAstQphsOdK0QIshy1du8UqVl1ji
+dLOv2qYyIx4nJyyCcjbBeTnjhACDTjx2/vORcxzD/9vH6x/qfyiw/fFkySJzm7T5esvWDW55HibNOiV9mCmjWVn8knbpV/erYhBsK2TuZFptJ5+bMfQQYKD
aSt/s24lZJdy3eSO34/skr+G9F0wx3s/pucd/pP2AGij+NVTXJswUa7sLlOIIdn/P6L5s0JjsuPFfb1wvUVTVWsgfAH36JpZxKGUeT1L7fOWcBxy9XWiginU
zChd5n6WZgPxKZ3x8L2/iLZ5UwsLSGGvDs49/vb3WZQHN02p38qTEjq0SRjd3cqWNoAG93LSr4WkrkrtJC3Qr6lUtiOHVZOWQ6JQNCeD0Sbfo0Fpheigx34B
FVjovRT0i4WsE5nvm7nxkBq4xy9koQqgOVsn2cdf2Fc/O7NwU/wgfiyWwkcsTTZtIE1dz6WHHorT5C7eUm9FuIJxPreRLp2Gal3KU9TU49rFNWkVFKMFMCzz
0jDI7OI7MUgNkjYSPxpexHQ8tDTXwcGXk0v12Uqn7E8BTMuqFJ38+72QU3Yo4h1iJKhTlCwu0X7GqSaQnd/U8urKCqHx4rKOvjJe9KNoaJXQTDeH5tlPYhtm
MlPfPKkkHAQkLXLL9XxBWvAwV4qKqP/SmKG+P5BHyUQjmcIQt4o/WkIL+wNdKG8eaK5ylace1G6W6s4LgEdtOrVXGkxtQ+tgXl1Lgaojy5iw3Jx8nERobjeY
BHlb5eqIVpkTK7pYKlSzceE2zVN3IZ9F3ttYQQpDIZ4n+WQo1YzvIL0l87gImAnApNFzSbxcSbPHD6IjJEGN/e9a0XdqciERLl7BCEOnbIb+F+yYFPFponnH
S1IH+1/rGmPvOw6cgINS9Qes7YuFaX4zOpqpdHiGRmRjwFeHFW6jKQpZu9b6km8H9UVggefLpj+c10L0P0MR8FBV4ZumLB+XVB6yLZ+YU1TQRT0Yrp9wKh+a
VmK1MYxOdBGs0CXfvBc6iXayGkC78EkIheXP707Z1iAziOxxEE8Jc/HL+n7Mao2yA6HbQyugzu+ra6CfDcUn4Vn5XAve6h7w407iJcc2CNXGYy9JlJfn2CB7
mYyo1mqt5oEa8zZtQWLqiEnYI9NWIIT19MpAMS1a8A11qK8Y8MifTE+v6vFx5H8Fn4o8/UoDBc7YqEG1W/9CYhk+72IBXCWfgXfCl1uBVr8qClPCBV7PvsvM
Jgy8FaxJfqwAA8Q8BcfPUUddVKYGCJVSOlLfct4S4nZMgWkXKCkNI7RHAoJZJzrd4oH01eRrEVAMPDOsA2uD0Kn+i1GiRYKI06E8z42WdHH+Erjkb7wBDFEJ
5pUxpMPC19X1ruegN9ZJ9dni6UeS8eKEITAOJnqM7nngUbkj/IOquR3waBihf9nRJh80DAGsjXa7JoGalGp7S5PUqvyxwvK56XptokO81Ivz3qGi2uPpjohA
mk3bws1G4nT1OPS+Qg+cbgOy1g+iIqrMfG8fXX6COENcQwggC2KRhVxghTUCxypE0L9MCYpCKEEEiyhLJPAouu2DpKZ3xrTXJR8n3SK5u98ycgsXRvo7c5/w
KaJMmANcVYXxkUM/tKR014sh/V7lybkvQDLEc/pi18iO75vyloYQGG3ZI1qJxnPky0oDBOGpm56M1mm21hhzd6dBTg9a3/XdAubh54kyf6gKK0dUn1Yr9O5E
WaG7EWI0IWsJLg0fMSUVMd1QbhBR4HSa+9FJCpkPOp2cTW7nYLHGNiyO4jdDYLevz07tU5m2E2G/lWHcEhdV1r3q5gh0oOKZGe4YG6+yRHzIi99/2OxP9xME
R0nZEXjreNXZIs5D+i2UQ9v3i4kJm61CfmLTUlXVrzV2vz1H8BJxZ2pUL2a3TUBiuVPuMaaJu50078YSyFrNDO+ioDBKBN2m+UKiS5+eUefaIhvbvlldoZlx
xtk3br7PRuN8lR5Vcy1nhO/mYRKLaQlqtrwVRIDxZg0BFo+1GQTnq8xLtB6Lvttx+CoUGvDVJoJeFKDynZ3wVNDSx5IiRQaDqzsUaotnI9EpXhGOA+kLpBhk
35m29wYTkd4Gkc2Ovx4mUo16eWgIpI2IvHoMK6VJUgJAZUrWV09WOoYhF3xTm+Ymxa0DROOGptW5md9veXfo2Zrdth2y12C1tBJDMZnNWUT35FVFRO1OJY50
R92KnIbTcPoBzVkPuTKcYn+QSvLZqptyVCoMB4Ei5Sy2Tb9Qnt/sRqivjKqZlcyvgPS2AXdT9AH2ye4EnKicqi23+rbWB4ND5F8npF0Vt9zcx9kKkKY8se/N
OUuR64o5emddfsw7p6dE+S5SmHmdjbnJQvoAlz1/pT5fyalqMUcm7CIpJSllupN0A/jv5hjnk3uhd0yCe0ikzojf4QrHms9Z9l5yk6U29lEwWDABDbbG9eCx
Gn0zyn24qF8BnBqEx2ahxi5ORiflSmK+WM4iTH/APDouupr1lCOomn/MH489TaQ+/1tZp3YePbLxhp+prT6C9fUtDdQQ5xjx0UHvVWYkBWaQhUoTBYkcfSxI
AxGOO0qnF/2EAsDW0OKzC8siV/3i+Udyfax2mqE7/SPjk1k85NCppJYjB7RRjbt5JU6Xb7trVCEegKeb6O3Z2pVvMR9ZRucGDz1ryqZyiQ+8kWnXj85pqIXS
iPs079z2s3lTd1R5c+6gedPhSqBAN4IdwX2cgxb6q/rEqpFm+mKKmZ7dLwdsXJb5jHW+9ho1Lme8+YxGZg5s78LczppDeoKbGEebK3aKfLGyFu60L47mJFUz
OpnQryxn6DxqgRuUQW+u65UL4ENmpKleDYlkBTowbqLHI1sLtzZQ6E5kpAo1/shro3ZbkNIQCU+8eG3HdIwQGKEwqjOl5/0nwQWmiNvgyC3I5hpjtbYDvIIp
HB+Zy2fcxt82IxaxVEPbnkFajo+AR8dZX9RXVqCygC7V7A+eJ+Z4BaBfFjgtbKoCp3EF/rZTRtcsIbb0Wxfaur0iHsS4ysMexE0f2q7XcymIPkJQ9+Yq8VhM
MaV9ADd64Ize+I/bMIimO7hbvuEKVWA9eDeIcxJakqgyPBTLPGhrdY9zckaKN2pOZaMUM46PKw/Wuy2umeGVsUroDjPBxlW/ss1Eh9XhD4umukmYU+CcAt1v
+oGcyvrbitIR5sedS9RXwN5tKaEcM7bjbo8gJv73cCawNO+UsHzFoYo0Wjy2wnWKjZWWskACqw8A9MNEVxIon2NdH+ukbHz+ThfWEiZ44lbSxYv5B3T7WU19
aItkoNh5cva/+paDGFAkIRO7dEmijuqGRE4SnKDSnfGpqfPDyZSGJKPYgrpix7NtyNjPE1vZnUBnmNfhdY/u45sIUC3M7FxZ5UUP4zUUtuxBHz0HlzNyILKW
24KpYHkSM4tibPGnUx1BpHmE2vNjqKPJSKNiTagmZqNJySVM/8aOR9L3pmRltbKtLQ764awDV0y56ZaCMPNcJhRg6zZueaM+Gcv8YGGDgAG6fuAS5nvSSKst
IgZY63z9Kpqx/ObRRtBqZwY2uqewvkvfj2r9U8z8lm1THtNN1sr+Ynz7BKhG0h/8oAjL31jmIb36rAOAr/hrtH8M5+wwNlPtqWvSc+GL9NuN1G9YOQ/jUlv7
7a+Zy2DTzwPcX43waz+7xr3s3HZfORiJStCUcatLw8gPE+EsEaVvDD52HN3cAp7+l0TqpIlYMaWK6lfMsI/VjRS+FxxLwj2cVu2Q6hwvTcyXQpwpPB+zON0t
ST5nVAoWjzVo6/gM3o7ulHY2eXYSFP3R8g2pvHlaanzEwrXwyB2lkxcrkFjgbw1LWoldPDk0QfQq8ozLxT6zW/fq1PlKlLaSiEbgEYat87+tk6yJLIgnIdz/
VPWK1ptj3P+sO0FsXWIlmFdzEwJJZQzQ3An1MhA0i6WdHZb/J4pOc+ikUPCPCneRa87hDCAu3ee2nyVOiEqSjyJY5uaPqq7j1FqQPL9ZoTCc0SSckFNHixUO
EUE6WB65x5mlFDt7ztTdioLVV+1kTMOLwqFrjKVwiFo5KvCn0vBE5Vecrs59G7WTYtv7lxtkBTHrO5AXHNUU0GWXLjY2KZHaVwsgW+qazOPia/HBvdc9wGUj
xT9kFqGcZoON4yb4vnJ6n1Z2kPnSG2FrmXUrIRcIL0M+IXEKTCU4WjIWLUVobBPX3UoK5OseeLoXt139FX+gaIO1dBi2v3FZy3+EHuZbuaDxff4sA6Md7pLG
85lr/33rM6XMhCZ7kMIS3fEpI+Rrr238DNReAxUhwBYC3dWKInWZ7HTEcQvknE0gaaH4LP+j8WTt0ILk29u13czDnkzQTr21L+Q5BEwbOILKm08IvmkZJd6D
5ERrTwpfDkmOZJOoCa6e/FBYccyPGh0boDiNnhMi6R9VF+h6nn7Hr4gniBJY8LXbVE/6obpbk20IXTspRU9fosZaXbTP+XRm1ltQ367+lgaewKSWXVcpIx1H
UQWEg02x85cIxghFYl5YiDlwgRqUkvoOQXQSL7yqL0W0/sXol5VI8T3cuJDaxyj5t6Xqe6+Vi9jaK1SYbHfa9j5AL+HaicExonxa/pZt9yBt6CUAD3v93exB
MS8iyE9vLXBq+sfV/ZVlTY/6bFQ/0I55ERGPb6molVhrj1flonUmFs6Qg7D+8bSf1MsNfA9Kw8MPWjm52mzyqVio4CqB9CDebNPbWiXDuKSEe9ieooNAKZtj
DPSbx/nSA7OLPgMn6AY5xdj1wFX7mAW7eCOq2J/IK935lTiCFxFx5Tag5AMxVp++IarIZrFsmwzGe4RuDWepkuMtKdNft2XNAb4ODz11TGoEL+6hvg+TdfOT
hs7AlFzAVAYLBFZlo230aook4c3fHhQVpORTylXa0pbIUXVIrXbhTWbq5XT72IvPTJvc2hkDxvgajkcFWkmRjErupMQMUxTKCrzT9rwiZv6UpDPCXq3IwQNh
C78vkHPHqoVrdY+2YJiMVgvPHl6BXDebMMpn4V1EX3LMjDzG8Rf3dMiiJBhVW1VVW/g++1HLrl8/t9NhjjWpAXOXm5DuT8YarSIdsllvGQ0TKEyPn7YFXFmP
A8eoJPEprow+C1ufbBT9/U0eM3V/5hd2SwEWuCvwJEnmfBURpExIk4FUp96i2efSAa/PZDxFIPdbkkYDryc4KZfwJUMPz0iYl9sG6y5KXOLFk/QZ3uOC3jwz
h67PXe3+kntKM5xRZ0ZBWQhNatsnTGPwbChNdxh1Or/I02NTMgcgb3ohjxLMCwEvv6kOGVCcYt0UrhHAmg1/HZIAS4Gf0UApiYV+PR99H18nqG0lTZSY1sFJ
rAGr27MQaEqlH3lHi8LRQ4HP1/o3h8GH9Qppnx33608YswK36n8BUhizV1QG+3gk9pQRz2zy1jN2a++tkTYnwV6xyYTodOCO5lWVAeH5F5olJ/GXerUOrUxk
K/pQkRbsNNvWCogtKnMTntwPK5uolDnKNTuE6JJaXXwXXzMgRlqyg/JQSETKfh740aLkiiyJvxNxWrRHPTy4iaDhW6DLs2okdJGmMoQaxzh65cu5FdUO2ngB
M3ioFXP4QlBHulylduPE5U7V++ChOIbRXbsMuWKMR1kBenR9ZZeXll7amZZvxi6/FRNdiM3t/wr/73GexANx/amMGRl3V9ijRcrBIO+UdxUSRtQppe9PO8aE
0Y+ivJLWi651/MH0uMBJVZJ/1KeLk7c2Msqxajbq5bTWUePu7EhY+YqUuuNdnOGyFjmaR3tbykuAuA0JXmn46uRY9gaARy6n94rKtLQ5ih2HCI1K8GFA4sk+
Efdvyp81VbMRKdgo5vRaLi5kwpUg9wP4awYxE29Glq1Eyen5aSow3gK2Nw5VQhzbkV9YszV6ZTInuEHV42btBzWXdBi3Z5ngjAx0umnfaF8NCJC+627zCwjW
O4DiTT9h2csqyV9mCc36KLwm+haT5ZGcbGG5DMDM5WTUNiBE42YT6T9agkVBmoKlk/vnRYaoWsLK+QaQZRrdUXzqMSPAPQyL9njYNaJeDVUi22T8JujJJwPU
tgmW1qOEZ7boXulig4ZhRn/47LBun8O9+6YyyHYwsCnV70eps0hB6L75UMATMgbJWJC1D9NINexxRiEJc/9e1eQhmqKW3aYmXoR0a51Ph6kmvA0Lh2MrD7lR
VbEph2vxGgLTVwnnT6U9+TRv+WOMRN+UJdLrhHRFaJHwe14eVzShrCE5cSCM/0Emeqv+dvBpH+cjoh75OCcRncjCL58oCfEB7SMHC+VtT0zrDq8QMceZp1WW
wJW5dN0nNfrH6hQFWRduGpsjp9kj4OFN0YWEd2oX9nyT37obxZ22ApuXaq52gWYK7Gof+JMpYqR0xF9O7/JCAB5NDp6UDSxtGGdoQpCOVRM/oaaxza6PRpDZ
7nn/HCBB+ssf2LUy34vTQFjhpmB+xiEp9kYhXqS07faYMmac/YyFztGtwDo1zuVm0y1BYy2voyGfPkHe4GRkcAAT+q88ZN33ES+Hm9wupfsYue8tSpRdAPFS
pybRgVcE/aJbqYXzptEFyjcMpcEYlVXwzSCJPPktQh7if43DR28srtKAq214MY8ro2h2pHTTyY0jYwtAMASLR7+7MmpDMwq7AfFZgxm7ZIcfo71x4pje/Dw9
0dgncr7DtdXjJB5zaFY5e7y3R5HtVPKUHQIT6cxrB9/VeecPWi9xWZDOISQGjHNqhpjtotz2XLYKzal8PQW8SEOPDe8ynmC3b/CMDsu7+IH7yaS+ueDaaWxS
5y3IDhhU+11bIgqnvv0EiFXMwjhhSqkcDVVwDRnLpqEGdm+j0NoTcOw2TTIaw3N780R58jO7QkPNQhHgAzva/+M9S0AclztIxswFJ7w9ai/T64JvIIQ6jj8Y
rBOgboU5NeDoYBeyPotWyHDrZsNwwzNXJUcfRp0lBarqWNg3PScYmYOmAp6TF0mMPn+ls9GD0wSNCjYifKnMzo/LApDxchE1KdQerZw6BVfl93hwJBq0r2TE
0hMTMJ+l6d8e0aXEmx9BZrRT2aI6g6j4vSPPUKmOVbJc5KKW9mmI8cwR5U0PguhL4QW+Hg2x01kzM2QXOfB70dIe/do3rNE6T4wKWFkCJlDxgUC3mEpZEgc9
NGl0P5ELZcTRS/EDIfYXpklrWNzudfSPpcSUSEbxNSL97GkTL8611PZJvtmryHCFwoMGbPW6xmydemElSlo+m9Z90SeMJDcXlM2qgFeNofpB2zuOdy0U1eEK
7ixeyFiQxwHyq7XNoo9AWg/EH2OSnMfwMEGMSlZDOnBrRg8tbV0hPbKPtvrpv8IFFAzwS1DfNPRkHZlmMnS5LpjNfS8AmmmtVxaUk9BYe27++RpUew42dCKc
yGxmEY6J/lcrynhWrD/5qDdWvS4nBsu+zS60A6Nw48S+bqb4BTZgqE2TiJ8u7NNMAkfQgTt6q1oMNx89g/GNvB+Sy3lmflZTnc9EfcDhRh/k3EwSrhDZddx/
SNkOKl3UNVkuPdcuDHWyDFRkOEWpB+O0Z3KWfzhcinwTL0nRSj3kFFMNuAdwa2/PeCFVBzwIgdZMyzkoCa0UPLRUyiFUwdWM4KF4sIRv1Y+uZiWuf1J+UlJE
EI80yggyjYQGnNMSO000ewcO9DubqlmCiJ4KPXLCb3UzNx1VvTtZ3RFuakrMT2BvIcuhBjKZB/X9Wei3eqg/oES00iTCcPE75wBR3nTjN1eoLa49k2SR6Xxm
Fo85k3LTpWQ8uMTJoowwl2P8mjHMDXIZkJiOwudpSAWD1AQBQbvMV2jo6fqlPrcCud36nidtj6Mft2Hq1TVas6Ik4IaBcm5htINAlDPvNrd0xXIC9M/Bb8nN
7mMSe3st4elAt82GgWbPpdacWjkc5Icr5F2IJUVT+KoGLnZlezZQRyrFNwxMnMg/PMUPBi9Pzh4wQPJip5P2lUnTA6nESyrlsw8ZrJ5weOqO9v+8PkyBzD8E
nfPULFwj45STfYEZ0n254pMGtP3Mkp6fGOKZJRNdCdUTmFO0Q6yk/PAvWpHjUoGF5gKDOw5uDtyiNO8b91MZi3cIXv/oov4PbF4cLTWLgGlRwQHmAVbUcoV2
/iWBefC961HOAlPb2VIO8N4eQAHsIPaaE/c5Emb5znZF8uHrZrruql9JdPXxu0s1g09zaUvm7HwG84zgYJ/8dbIjUI4IVwi3AP54w4n6dy2D2CWOOY2m7Mcq
BZ2uQTgbQ3R2rjwlRKyb5g5673DPxw/fFvVZqisEjJ+Au/lkPGr2SE86urQIVPRQAwTHUrG0X5naenkK3WtXRibUfIjMh2pAeRPw5IcfZXwYaDvJ7d3Z0L+i
BQrWFTi8+o7IdRKIf/fuqd6smTifmsl4SxBbpP1Qd3lCe2xHdRzfa8DqZbh9fP/YBu9zMjcS03NDWtX/fNpcxUQ6xIf73Pn+ocWwLs3sUZ69DQZy3X+zrO5a
WznuG355AdLtHQAFkmFRRl5XVIRHcD4lsbtq3dNUABXUfYatvH8Xum7gaiYQandoBaBQ8Jfq9zX3Cx9cGGGGzCyKeE66GfgEWRsHHZA7bGoMo/pNhlrHEqlc
XB7Clt6rcgBc1SHyhP01/GEe9TX0IXiSGqb+GJAcvI8pUGKG9C6RLHBt3vM+RBhCiNi4hN/b9xw6wzM4h6jk6h+/+Gj6QEXeeun4Zav+Q7u1iaBLjf85YAAV
l3kPYwgU5Q/qbJWlaB5sGk+p7577gOXmtHGJPCwJt+Y6yS85SpMUdH/u5cWaDkhkQsOgnTZ290z3tQuqyMzEyv798qGjMS+BA0GBgDkRl2QOVzp7jxzgCOjd
KCx4TBjTbIjb8hxN8GNKwaf8LMmigNEiWtURq8IttxmqMtf1rjT2iQpA6v758MrFzllZ71BG6/3NkkdhBQlM1xtqDmYTZiXPMwncwhaLdh5RBmlKqqiwYCMl
PA1hofNANtwUjCj3xEf8Yb3qEz8ESoY8mOahXW4WdWWLc/VuixytmmWe/dZm2hv1CdrjZeOAQ+R6os9VVt3TzZv/p56JuTcrIU8zIoXsRbZ3pr9BFOhTuP1d
QQ7Q7OSgMY9XJBhSEohWtGEsTexx57buKuTy7Dyx8BGslOr6wx5AVSgDNVtBHJMiSjAse7h3pikvVBJ+f1VwyDBIsmrrUJ5Zvo+QPT0NNoDOUlhydyNRp2QJ
b5jvXMDPgqNlO9et2FIXchyWQsmCdH4b5kGl1H2arUPXxvpJmAxtXrFSfbEKmjs55zBgcCYKKRnbGOApntpqW/8iyC3X+oV43v7kzT438hOP+iIBv4xqs532
QCEn0k7/W+qoZRByFUGIog+5z5dn4zJOcDmjcnfY+BbCnMunUZ6s8YVgtzhVXYOCRchgLsqvdecbWTSN6if/g1lKBZlz7Fuq8qrNuOKYyxl6wa5iJgpX+4zf
gbGN1SQ6hBH1Tn5Fw0xlZNu4dVlW41W1Fpj+Sdgp3OLgr34pwizRoSWGdFbULLaAIJeyYH3l7trVG/Q1kE1hMcosvp+u40whEUn5YOrts+eHlEOhYk4BD73Y
bKGTI97nL5sV8o9Jt/NCz93+XnpmuD0eYBX/+FdB0/9F15HOh5kv8EkBJlmk7OWw37ZWjUND4JXJjvmjE71zpojOPPHR1j5J4aCdvuE2bOc7gsG5VG2aVeFI
7DdPFf9ZmrgJHXdUdCKcEP9vo7LDMSpwBj84gTPBJwfWX37t9pT8x2Fnhu1KksrRutON3yP1Os1M12b3w9k3zltKC7eRnhPG7fbqbzVvAKubakq2GLBmlWyY
FB5e0iWBOZMhwSJOrRrt2ia4I4wwxp6IeNGCsnY/YrynKG/cMMQUtrVF00hXKZVlMO06B9n6F/tPqw/RPQ3IoMYGe0OnsEA50wKS6xz1gP8YX8V+m7luPOVT
AfJSB2SVw0M0lI/b1CKzXWzbvk3oYKAPZJU026J8K5rHi+DZGAAnMBfcEuxQ/K8CnqVUitTQeddpz5IkMTXFmfSBJuERpKffMnl5oEQpJZlIpc7zoKF5SvAE
Rp5iyHw/+w7q0KNBYe4ZoaO8/ABUJw8r4KxN7eRX2GmQrwQXOKt8Kkq56HOmlnXRem9bmpguoy26thbP5xw4kyeiLzyCl33/yde7OSw/ZxshUcLnoc6GO+93
Pxbv7mgBVulBCrUpGPtrspX9nVw+jW9V6NTlqHtdsAK91VRcWykQpeuWlkSzf6MaxhpWPwsde2GNdPnIxV60eOy3E5CFzNt/Zy3v+F+JyG6KUHlDVXDaaIat
54y7eWhSr0r5TXojb3DS9nwK63Djc5BkNDIJr5j1S/+0Pe6GQiwSg1cX2d4k6xW8OtRzh/9fcVpx6JpeiyfsXaRao1O3RRjT7ZQv5NaDB3npNTuIms1jvVE/
CY/zFbmTrRM9frk2lTAk3rhyOJ3GFGV13Y/y1tR5e59R79/0h5TFc5y2u/J8/8zvKJlECs9nvQk8OVRAreM9EBtl4whyPKWE+iDrzZiGX/GTpXAzkyD72dCM
sPJDWtq/24Jw/KaDhbnUow+NJZ8ZIBwfoHL9eh7EOeJznCZFwgFuFIOI5cUtPDXpU+qsim5/bXreBH+9MrMPRkeibdfacNk4il7IOB18wpRYSPEwUPDYkcDI
LdN9juyGgFAO0aCHxmewOBMAzDeu0EfCriYxpsfpB+UcudS0qPwDISWlsYPLioMZikPfZVUWD7lHZPMmzZwVJS83+/EWZFjL9OL+hkbZnr4+ngDAMSd3f8Ib
+Kj76bFGD2CB61PlG8vLFlXIKluV0ru/SOj7FB3h9SL8NLUHLleZ76VEsKE1fOkL+fjfzGNjcrwyhI64XoUcf+vrjiJULaFYHL47KdOMZY3J3x6rqBoKfEha
P0/feteynGcvoDXMsYkgcOc/mhA72cBKj6vSEgAlaTec1dyeDS6wC0yuxzM8m3bXu/Ygo3UWdrMJZzTAFvItbBPtTjZX/CW9wao3yPcR8PfweNXs5T0pOY0S
ZeSkj3htBCxqVOKyU8yn87GSBhHvwK5Vi7i4v5PvVWb9EXjwdsLWOd4oMEPnr6xfAzr/fK4G3y0fIKpZEBwFEy51j0MFDd+KEprt9brPkF3AEMfPUnVVBuAX
E6+8hZXULEzWdm+srQneLENPuyds061wd1yWfdRqPXh3u002861PHRXMEfg4K8UBE3QswOS05FhIT2VRA9p3vxpB/uchVkecvUIhN1TjCCyGctQtlqpLIe5U
bmvmDsTg92/B+N9lJxRcNVzAG4G7d/kUTuzbkbloqhlQ1LMzP27njVQ0LbqHiXHyL5syhMRPaJ9MSviQmiv9ISALV3KzsBoI3KWWNaAHeQywC1FcY2XjQnbE
nK0ygs5Dswq7TCy84Z1ufHk1y14Kq3ompsEnpeHOaBxGL3XKCtUsNZ7HCdhdnAoOViSfkB6Yt2BjyKeESZVufuI5OiIkcqmKeWDQYNFQ+qw+TzB3CZ+jBxm/
K+2tKCeaeZE13YcTjlVW2TQ3l5w8TNedp2VO1lhbwLU8G53SfyDRmMSnmwAO6QoEwdfQO2tlJLpuAUwthwH6y9MzZMX5vM8QJSr0YfV+Hgpx/1f47JoFGC0w
SSjtI/I91NmEAeqyxcADHs0aCzsMp7a+7sZ43M0Qdi4Z9FOe/9z+EmB21FHkbcdYeb/RXDBelk4/lKbJ9PkAA12s/bHWJXPgiftxFUpHktV8XPtN7JOw7Lze
a/0H8N/jG4LxbKfjm+OmY/orplJpKGBS0UZV4fxXCA1zZ9yoNMc5db3FUNAaGkprDEnPx6ocsnC7Ah7GpPGP48u30l0/zsksCjcnbAJK7WS9FymBJsPnIB5b
vaECl8yzYoXVYfu+D6pei2wwY0ABubVkR/tG+1K2Og3T6vvbiM4pxD9viXDZBja9YySqSlaEslGzF1SVhztfCumUhNLKu4abZ0jYdjp6FAkyDkoOQnxoZHd8
A3hnAyobVmyqEwJVTw/Ci6Gjs1bcmg66TdAJ3+NVpTFSrgfVkhc9y6phiE+ZSHiDjGQGXu/Z/prRrbh4E+5rX1vD6MYjflUWXyE/ko9B/CqWgb+FKACSgVX0
UJvmJHISoQonLc1hdgbp9QCxvvwL7P3DenIp5pTIdVVQwIy80uIU2Dbqx8H2jfToU5RTgy1Zrsid92tGQ+Bvgazlub81tabNQvAHNFIOJ8A0pnGcpzEkepod
18B5+SfQGmOXDGgDWEBYb933+qaJZlBvGVcXndtbzs+FxyHUsZaRZwnmy5R0xDlnqgQGonFKvTpYKOwkqeMT5WPuYUEAiRVJGU7g+7vS5Rzivs4FxS8uMIPw
OK3YbiWkyRDNz7pvCgFibACepbfmMs82wCy7gPczwRAyslOXryDClDclQ6K2q+GscA+SqeKBM+S0/DmRe7yUpq6RQvGYh9jERUcNRUTc0AcfIK96svpGAIhc
GolGwzUm0CL/jhGYNpGvI3mXgwbxLC/6mg3PZEyEYV6KohCkjqK5zLFLiZ2mDMOQ8bkBjLPcL1y4teoEMZRanbps8+shIIbB+aCc+14yHP2eVz0nw7V1HnNP
IIWMw7MHvVmMPb3QRDg7kd6BuwkPYnuhnexuq2Z5j84Y2x47wjE7i9Zza8zHQj9Lu6I/Ki4ekkuT3D7t+edqxZsWN+J0xt5ls0LDZeF/ZvyPjWOaB2dmNtDF
xFuxCAoiOJBU7t+pLC/DGbatOM5g9u2yMqUS7kaybUZF6TGaxw9xIjInQ9gT8iH0Q9XGiQOKIPTzg9d5AFtKqnx7WZFLLvUGWKAi5mfd+BYVqJKSYVCt2w3t
ySG5EhQVLiascUlpsV1HQ4vUZKK/mlbmwa4CZEQHWmKcyuVWAgQL6vkWNxXjdhOdkdB5iSKjQwnZUMJUlzMD5SnOsnW/XGqKCbNMUtN05ls/ZvhmzMy3J/LJ
+7WSAdoWqoaupV+HYukyynf1fDCepvkE93GIAduGQrZ7clKmyH2Jraf2N6tswOgmmc8k96yWeVYx2dC/fZNDFcxN7u4vQHt3TJ0//WMkgcNVu6VcSQRy3nDi
SObrZaOqWRcHHZ2P1Vk0x0/QTj9ly6j98G/UK9qLQ9l5MHa0f2mU735AbTaUznYfgfM4Q5mlS44JUVoMLKqdGj1rp93WPVvGRV2/SJydURwZTpEJX62wehbu
BpA7FaRBNFPjJPIkwIkHeWKZIkuvZImBR3+LagZ6O9Rlcj+n+W9fZalRoDVrKYgGWzOZpHs9ub4Ft8L9LQRQeLXEgdPUEmOIL0J8m5B59bR3y8n+xoN+EFVh
06R/WvZ+lDZitMJztFVC5bl7JDWpa5N77huMFTqAZTIUUdfgDY99vRmxb0wo2v7cSkhpYZ9GVRH1ZAV6+InhfUDBr3Fa/9lDnjo/xJfXmS8MM03Bz2Hx4V8k
9GaSlyMdZI6gfiBslrofSLDLTGH34YmkU7G81NfkLjRDagpqXnbDWHRlYcsEMJnmMhVF3PqOq5/zcqhg0mfqi75GZJd+goLgptX6dau5IbYKi9U/KI/RzwZ3
GvtAXYti0/+F+baNLGWADr9+AeT3DVJGL0gEXadthMftYeFoFrZx/YuMVIKohy4TSMgdB/pcHXlhTAnUu9utulxG3JTvitJDwtN1WPe86x6+ALGFgY7zH4FE
HKVNWFC7yW8FUQG3aiQ7xbHA6ryrIBFr47aA5PmzBIdcv8Sl3ZybMnfyNeTSbF9Jo9IWNx56iyCGawf/OaqgyPGWisLw7CemSTUYA9TGfmM7kuVH3HzGDgYJ
0h/9rxkSqzMYq2P/yyod4KH6uWXeTEi55WX5MHkxphXdNrwOU7HY0KBuT/ZEUt/kMGCBBk41IzAEWw+BiWTXFM4Vuaq8GipGz6mGKOSn8+gZP4ArmDuEOWMP
0GumMZ3V1FfdIVW/KuzAbAQ9Qh8yWVo5Mu/3L73rDGVSTLshYzJcDQjFtr92za0sO4T+bf1RUHiSfTt2EqyHUGDf1QPV04OlxzPdxhvphtyJ0K41EXA+OvbL
3tAwHnJaNFAHq0+vl1T/mxhJRiwm1yacUdJwaouXOUqsxnRFNIzbCOQU3B2wfudc1roRuwD+VVpAGIRs/E2ZqwScyd8K4V6McCWk0g5d8BBFrQ9abVGjk7AN
VlMAYoyrqceHr0Bf6nfk2yoc1BGBGrgNS46a8rIh8DhG9j8i1J5p/VJpqrtEl20EMgrRPDDypBl/Th+QzFcZGAITP5cnCUPAvrHOy73wXw/oC6OrFbJSMyYC
cP45tSU+sXW9185CiYmo+8C0Ur3MOo1Wck2fd+l755n2Q5Gf15G6PcnqqvjblOlbdWbvk4FqhhwlPzoRU/PEoT/Uwv2IDUhgvvLX1gUCTUVEYu8yJvHRc7m2
w3FKYxb82PLYrEA1cVVL8rCludl3fAgv4EZpvKAyxFgNr8k6QvudJaZYAOqmR3AxNm667TnhQU/kF7iKAPKKixUame2gJ4GHyhfZw+CxcnJ5MBuqJe3DODOH
1LxKTn6D7q6ApJhK8klTFCUhihQjKiq3Fx+hAFwSOVZe2PwCj9EsijXo/Uma8ZfEP75yOpc53s+fKPKcsOH1+CqBUilZ/OsVxdMVgAvGWzKUAfK0lhAAGkrr
EiuziAdlm401/oinHu/cwuwsNdzKZAoC+K430OMr+9dmjONHz8YZ01e4BodmG3x3U+rwiO+rOMSMnFSKWlSsCZEsyo7w8MSTbkFyGLmKa+eOSew/N891/vM2
hbLSzf/QLr4Xa6NqBzc9s3V8whyx4uThN8aHVjDcdjChrWkszIOp1o09nEbZN6Jy1ArD70Xx+7wxmYbRx95hZdW0rD92OXRG683SS7rlZo+nJZEWF/lCiwXK
8IYPXr9ZJzEfM2/d/sgribpeo3aQbS16HIIN9dk0ER2A6QconhPX7DtNA1n3m5ZKHSa3T1cLK5u/WBIntCDkTMPZEaeJ/kyuqCAEjX1JqZmix0p7MzJKt3pg
1PPe+Ie3BaMqob/3kJIBGKfSrJAr3YDa1W+uy1dm1ohT8HDVc48kKPNH8zcihnjj17b83pjTya6t/+Q23RvsTAaTvxu5DS1ld2ReSTInG5KM8yp4s53UY6Xz
jZ3duYHtu5NXGDWd6ekikcuSe9ag/vmpzJSXnL0D2/BJmNv3F3T2vxz76hBCrLyzV9Wt2WZowS2APdBB1dgOfdzY00508xa9oMIdwvrolYbGBNWqn1EbPEac
DwDWLV4fCsQK1yIr5jCWG0AYy140ps6HFKNCBHceA1hzj1/+iTwC8JEYNmHAAubhmJj9Bn24X7OIE6HhPv3y29FXXqxK6tn3z7EqGKdbssy2Vy3grWcd64wt
8zC6G0KKl6cEAf5R0wI82xOYGQTmVh/f2y2yE24QoCe1eGlVKwTsqqGvzBa1EsN46ru0pgZK/86yM3l2oy6HjfqTFmhQNLYFxU9WZiHSu2VVoHW86WAnZehy
b2e2ZANqxRs2wG027Xcc4COKXE76YpLWPB5xZ2dJypSoBylsLcldzFnJu0iIzS0sIaHb3Yi7+4PVG9+HXs15qpaY289vYsflajAjY0m57QWrbnQNK7UHgjF6
xoURjoqdNy4QcVm28HHiEQypHziRPMPvJru33XcXtWECl/5nCOlzGKqXrsuBuGbkTI+tj41WZzQa+QrcGGhT5kChNnEOSrZEoPDDny7mFV+dRq5/271C62yp
wSlVOYFPXuERSASRT61LYMsS0g6FdtSg9/6Qe4f08ktsAFSb3w2MAFIkn2ND7YKb6TSUqt77ffAon8dWBlKmQBJyQMt7OsnbjF2IdR0klTFYu662jkaNNWxB
XszKGvvvet5Eb+0Szl+jyRsSP8r+nPlAlD6I5gHLRA7s6LE2ioc8d/X5QefPUgqbg70pn0Igk7lFYMl5D5GSmgFiU7mtHWOj+Q+WTre4xct2krbYoxAT4GDd
Rvdo2Ws+5jYGMsd2slLv3HOsnuMDdh8p+O1eRhRXO2fmJ5pdsZ9JLGwojzeZOwsfG3Z6Dxdn/Mum/M0AAYOCaI3BRJljeX2xk8YBOEbcrEfGFB9Fgr4a61w2
peC7kjxY/VYVY4KfjAj0p62PQPAksM38RoJ2ABYTSmFDPUBzSJEcrKcanacThhte8J4bMrnmDebfsSd+xGaJOUaWvsNCwWqBA+04yjJQQNrEDeNNtmbKVOvF
5WwTg2fHhxqgTN7cDlT3c6ZrO6FzkaP5w15c9oayMU0YrLs142zNIArn9ZAA6+8yBJX9iF0spsppGpMaEk9aTB4uIHORI7CyxICdanun9+1eLLDlBZ+s9men
gpFgI/9c6h71+cNB3sIPcssOu0Kb3oiFcFy3hsUxFPtjM7ZmMMmAuip4xLWCDDKGh+UlxVgM2kT5tGNbVKv6YpMDl2NBXXVxaGMZyVAKYAql7wOTcdkPxbYk
4+15vfwAopTNmMhNsyL7Lf5jNaAAcTXqxMm92evMC5fgky5FOr8i3PSjEFYtDWu8SxYl0ik3kYgqfm2FYBOc1paEykpgHJ1U5G5NLtiqm+68RYf6MWp6Ce1N
36lAph7rXclNrfC4P3lhX/CooSKjIfzJca82g5mq3QruOloBxHvpzzrxbXdPk4M/GLn4zRYYmPqahksC7t6rF9IOvpJ1NGpM+mal8fsN/WzbW6whJG2ofVri
vLO0KnDe82dTv6yrU6ghq07CGWdgYvhZ3p21rc39/VNGMdZWMZjP4dEFJI7FYLF35Afc1l4f6QquKo9B0BxYeweI5tnqz6Aj8arwGxfBFvUGMwARPnyeVYpK
4CPS5fPyuNJEZnhkb7xhCY5QWS0BwniU7mNrOiEgR6laOinzd6Esqo+JpOdrQSvi45A3GbzzL32LWyVALjfZgDJbTq33kBiOZS79+hcC0WEETQjC6cMuRqWu
rFkEzFQOW1seh461/W3GfIIxidLYfIZGIYofP3pZsVymv7oLSpIra+84Z4VyX55Bk9ohbQjkJztVbAM2eVMi8ws7r79pSmfi75QQG+8JAioFjtFH+jsLf/yu
9A4SKS6CLRYbFJczigu7nowp7ByDhuMOAkFL6fOz/40EKqe0Hn2M643h+yhOipdtaRBJuxia5u8bL+wG2BIg6r5AcTW9OExaaxFSPtEj6ZMXvoMlFwFxupLq
9Z8W+3PhJRWQ4h6ZlPI2d9OrYv1DkP2G9FoBQyXSceoiNORMhWZbzxX+T3yLSOJAHBoJ0EiqZX8vXJyblR+KfTO61XTZkAlE5D6pSEWkkPhzb9HON/1U1c98
YEjZCAY8p873ApL14zNk9zYWLLVqA9nyt1do0KpKFaVICmcNo0QWpLsmFBb3F+oa/356Eyf+MvpDiqGgV2uCSiTkuYh2Iycp4pCpRXJvLl2qaZoIR9D/BTBD
eDmqmmK+mwURd2iAjtPQpHgiuyNCfa7C12EumHMvZJ2XyJHdTQIEaDbLOWHlIY44yMkI4GxoxyKZSy6DznOQc/Bv/KmDm6S7SeHtXU6Y6q3GK6unv14oKkdi
hG32cuBvzYOelyoho0+4aQkSrk/OxoN+GxJJDrtSrr4yxqi8a41GNYdqfd50vt2HdfpY78AKiWeppyBrLeUA2aLNdXWk6DAQzD+m/n8iKte9ofMS0wp+0Vpa
Kz8pa7vSTxWRYQig9T18IGfM4mI+7wpotjJQl9JXR24E3B38FoGcsRXd8eVmGGEOf2ksJ2L2Hfxjrp8XkFRtIUCfZFmirPjJI42t6Yamr25MZkSKZ/jeDXQN
ZtJNpXI8hIfVWjp+/W8fW8/aoTrCyQqRYsXo/kisvVaU283DFWS7OL6hOGgTLC7Z8swFauuwYY8BHyB8BMnogV/5JlEPg5DzUvhdGcPipCo+a+tUIX8c6zaK
zlQq6X8HyFcUqPPAQ+9U9ZLUxDw7vDSoXykWfzX7kooEWAsX2XMSLlBrXOieR0XMbv5gAg5pG6zeLAWzQ3r4Pbux5UkITcKBoR21IrINpVNVoSyAzArLi8Q4
Mhsltde6suMSH9ETVep9OSGXVDGPXpeerA3Aj1QTbrWULe9dm3owJlFh2iT8wCdCtsmS30Nb/zNMJvHQUYVhLnX8MCpobQjJu30sERLPZnvSNaj6i3OYSc33
0FY8I3Kl+wbtTHvwAEZpRlrP949nDdVaTBYlxfwtf4he7QSz1zp2sMoudUxp7Sr7aAw0y5AqiH+yfPzdIL6gx7eqlAaGgbSFxiBH0dnWSbNkhJnr6ZuNvIFR
2Gjh2MidLqiXMj1RNAuANWtKIp51+U6J2gZ3zx4OYIGI7GUYgY/6rIaA0e453odoJhmr44wY/oFeh+h1lHnhDQ2/NbR7r+fRB5tDcfaGS7F6AEQAbtVUNpEE
smyr4EIiod03qbMQ0EsYLBtR0/dDqrymNISxjcHayWUnQDGcK0aBhBE6JKvQNZRtW3GdfPLOXJdc5guGyBZGTT/5i233F5noZwmOgws+cDBdoeT7to6awmMY
NrHxfUV6MaGJaLl6V+X1PGRF22SvcNxO/+rNeDjG7VCS4hpWYdkasfVBmjGesrnSSzv0VG2uqA1iDQ1Lg4UmwafVf2pPnlMPizjCbl7kCo453GC+vQ6MxyOM
ucbJmh7R8B0vxyPtcomY8DLEsaFTYL1Mt1TIf4Y5djn3tRmOgKXFh3p+T9+XtNi+kZGrtwVWxJ4wXCX2huthyjDOgTsEK847IqIEdqHWoOHpoH53EI6qlmyi
XxtASotdILKIsBDdc27BBUIaplthtdfdNCBGc41MsKAcuOwPk6I+UD8NFhQ9QHNzbEikv2A/RyRWj3Rju4y9YSwjdaXYcvPJPsPIzyIA1spf6p2rZ7LvL3xY
DcQLe4v/NpL0PRg2G+8IS7T8F67ApVFg7SQ/sFdIgDh1STWxtwEUkPwEHqivs5GwQjGeAGRR+BE/0GsEPLEyG88n9Eu05DsdDRO7GjJxFIXCRqiTddf5PbHM
I+GFS2+IShlxXba6KR6LHNxRKU2aqEY8n0FbOM5m/MEaF4C0HfX+Qc7m3u3QWaeDAOxlBu7cObS8IDsVlhUYk9kKYwHh0qY1JxF+Tx/5z/ckyu1vObldhPAQ
CynWl01Ju788duruD+36zfgZ/axglveAVBx71FisiqXHvxazn7vHvLz3a4KJVwHHfcyo3OhcPzAIkkfdAji2JTveFk4fIMtPmhhaejX9cbDaqLCBYPGleZ0m
2DuIcP+ap/TQSw13Iiiy3SsTbyVmI1tZZDe3qI7skxDxJp1gq6WPrK9iU7jGksDSGqAyNOweZPFpfnamJmqzi5DAas4z01YVEEG32aY+7gdL64Z+gmfKom5i
61JBmEjwvwEbj5/g6upTGwJ7f3fKyKk5qEgZjUwqHyc1LRe7DeVaS1YMzq4hgMC7s0arCip33oBG4hXZ6aYytNhiDsPMJi6MYyEFfJOM+yUA94fl/9+P6PoJ
uoOGIw62Pd1Te2mNqlGqZEGLOpcCjXHXCoaLQ11iqWnHGqF0HgxwL7L3OwZPho+g5yVwx2lBdTWq1Ufk78G4ZY9U9/ayHiMuFojG+W5Q0HimhYqclyQGqgQi
yOvu+QXBst4EovLJrisMr8NwPJlziOtlbwOPB7/YP6utVCT1eN1+KFEXhc/2ni7WW+R4q49DJW3ogDkiIZuQ2BWlqFaXyahUUDtFEiRWZxtRGbUBscMYHrgu
dozPDKe75TiqGK+VgxmYxABwpaRAoaAtM7gi6VkDicS6ZtRs8Uh5wxRKM6G5lu9KKEaPWc1Ie1vljQ5evTdFZV/G0pjZFvTbFDXZcnVuU1Mu8gjh8aL+2c+r
p30lmNPihWXw+Ks9hG/5/INoQU4r+Rdf/h6NRQX4amu/Mxoe6Z1pB8jVmaPD4+ZPPUXdkAM8Jt8eY3dc8R2r/RbYhldigFt3xVCdxwUdzqFFlBA9uzF2GZ83
kJ6qpr8M4t6n4KzfiJvAw/pI7Sp++3/fthf0JWOPfTuunK0UKGViMDkYpGlhu97a9Fj61ogQj3VyCfWYxENtbqJKxd3MSjh/OfqhRvSAaW13bDEU9DMqWvFQ
7hEEc7idcGiq9QRMThfND0F60UITe+1qkuiwzcQlZpvPaSJu2pYyMll/6Ir4Hz0/TOuJaMA1CjoIvsfaP5kHAfGCXxLTyC4j3PF8eYhdSU963vcg/W3sFai0
p25+XToP7KaYzVCf+h+ocVChFT/VPhUiHH8xsBvL91xqZc/NG98KybvGOg8f8ZcILa0r5neKs7/b+8cE//0hvaUwzYD3a/i3zYHf6KcHrHOOObDwTZfbPnHQ
xe4h5L9VTu5CkeXkc0PW+I92b1pcTeGWyvioeLpYQ8ZexPbdKwZRs/4kdyjNz50dEgZH4O+bbiQsMr4nV0V4pr7vM7YihZYqHXJB0WYfL2H3qgjEwbUcd03H
9Z09cpbI1xFfBln9b2JtISMjz72/+HD0mtYe96JO2e7GOe+eeGWVMF80N45T89GiXVVO2VCheuiiNOacIaPLkwm8vmmQ4XVgevD7oYPbp7p4/RFyKClcAvh8
amevnPE+GhegoYWM7aya/rqoNFYVhIb3I7jqxDbX4EZtDtaaiOqpwaHj9cfPCobmAsRF1EIVjaegttgKu6H8cgr1yRwv76x5EQ+y2YQg1Ac55C2OBRkC1skb
t/HPdQI+KdQEawaphh27eE1r30XThagEYG3wsyKQoC4fh5NChxVd4XHc/F3EPSm+KDpaftAljg2oPZY4Jyx3TfNW+Hb1VG+ZAoU/izBb5zDdwTdChXSnpXCo
XBb66fa1WE1IPqSEbKx1RMSPMS7OrseU858TCbw01O4QrYsWNhCPOPZNhoFT4RBQLg019Nz+lrK8NpazVc9Wmd4/Re3Om7Q5uaF9N/lRda2Zzd7TcNydqr0R
ItE13NtY0jki5vb6VK71vz5qlL4W8LLP5Y2jUvO/+LPTlhePf5IiaN81PUgltVidT9I9sbXaKTVLhEVwm6tw0ylTBfb6vBwUVAmhkJRyXZsxcR42fbXY1TfV
mJ6ayDuMLvsPTS1TVffAWFOBGqbwmtducaxpijNh7dMdV9g9iqHl0EsfqcxLihsNaxd3vOrWSWSU+2R11GININdWAGhAyNSq/w3hulu1Rl3uf1gxFdravPmO
Qglzc5hiA9yHvIsIOLFhVb3TNGiwmtdM5n/8jW8jNdRW0/niNemNemR7Nxluq/QNFtBXZ/s/ge9udPBuWwXP6je08TGs2gPtD7PRLYZiT/8akj21a5QVG1ZR
ZXXG6yahk0j6bNj01j7gyhjTxNPzgX24GCrE59S2hdpGB+GvZxk2/RQPZPt/TSUGcn4BVdfG1vEE9Xye8j4rX5LJZSGaE5HN0MCvrzihxXfhZc3qoOjvexXu
dBmp9WB8+E9FW9RgxFil3VeF6OqXuxGycnJdghzS+AQvYig9DLcb/bEkG8n3N5fXwx+CwLNRdMnsFuWpdAiiYABY4qGS5EItyoNrX0r7NNWrOj8LVMlzcws/
Iq4kqaA9+cKAPdVEFBz0bbs6v1Lvp7qWDmaXc5xedn5kZ/LSCtg/U+7Owk+aQtisUUeC+P261FLNGRdP+ZYQ17px+2updg/jDgVcYMG8C1s+yPNmWIhxUvKD
OjhV9ba7bcLd5eIm9SypCqigAWZD8Ru5947P+oTd2fYZtlst1a/dvfGKxBl4AfynRvou9BMbtVLGH/0FDPCka5DoBtfiDqX6IA/qetTySeKonLX8WnFC5BFj
1rKHC6GuiqrehhGFRxilSvUcHYVD/i5fGzbN8CbST9bUtBd4j3s0dP2PXFk7wvuSHeuQ9qKkVeQrj9r7Mh5JqD6+jHA5ZczE1XeWVq8EnKHxdBijKTY8+t1E
4bwR3CzBSXXQwWEIFJfKWI/xkyc+ciTS5DEMal7CTpgfkQ8mlAaEJAVs+kSCVHApZFcQTKq/o9ira47UQkTI8Y9H24yJqqlovtCRYB1DT7MxFcZ8pFYktiGR
KIsoAba3uMokvYsxcT2B6bvxmzh8BEFQeW4PVKdc4OUuKOhjLo2GwXUn3VtQqNGaOEZsT3qGbDayETNWBKk6W9dOwip2m66uiBdJPVjrDWhseAtJG2/rUE18
JBcWiJfK+fNFG9D9x+Pqvz6YZh7DmoPvoAy351euhyyWLVe6z6sncwj4YUh8Ydp2Xus+xF+pbVWgLiRMv9JzkDZx+e17nZZaBlb99KG8D70HaqIbaNDYmENH
IBMHSqqBaJlsQIKVNrrTbN8y9Admccl+HVKqmSJSRkUtiOaHpOyAz4nKMiT1P4jZBgLmBXQCioS3n8P9Ym2dUCy7FItIqwQCPCdbHxZCrD+pZLAGkj4ppufM
br0nVtAYmmlfADY60Hjzau8yyiWLEjy+NY203zOx4Az877jZ7Dc47Z6yQkyJEZuajMcVSKwRhfjbmboy31HKqEGDbY9Lv+QBy90Dy57IE0vzOf8Ydo6qZT83
yoLgq3JuZ3sVT2o/DQgFSTS3R9iIVCNy4CL/QsVpBH1JMUWtCrMMPO9TJaJoEYmakjE8NDdHI1qkxoHcfe2okB8XjERuFC07TfzdDrdD6P7ewHjanj/F645g
mtlmHQ+0TOasrEat51BXHrOpN24LtjSZbHQV0hCxFsIcYLptc3OU30Xd3sAQjXjFs4gfbb1VYpJgS3BTwCdptHwp2Bf/zKhjg1KGJblyVThqyPp4kEj5f8El
jb7W8L4dHrPXVaOB5uJ0oUgQgVm4o8Et82Zq4h93Fd74vKSr/vqf24EiqTCuwBHQL91udW4A7/v0oeu6km4fS238H0+27Gb5pEnA7I/jVz781pyf0a3ufDuY
FteKleKg+KviRH8leEgpDbI0S9qzDJONkvwpz2A4F2X8uA6gkNkpLhhl83p72Ut5OsiZZgpN0xP3MVC1KQRJbN/sPGn1WJH3Q7pOtK2SRu86QZ72yldbh/hr
2ZfSODFrfNU/B+seUG8bGB+BQX3MzRr6YZ+MUqD1lKPISW4dz1P+s2CcwigRGEkhEIwin6iQn1cmaiy6r5qqY1yVfU8WQmg6A8LrJRz2iSae1v4YrVAKMRMK
164pLfGxvWbmm3lwKOhZQe3ZCJcyUbemwL25SpLEPKAjoDYPATY/c0DsABaVnObbOTugF7yBKkXz0uMxJAI5EHLl6ahJtjwUwE9GntdP4WpYNIlhtt+vRVyk
pY6u36333zaOEEw1O6R5spPASJQXJ8HUe5J1LuRmOlsWjsb3WQLdcTRl1Si2YM2M39skEbolyfppkNPDvf6dfYlJVGV2KnRgPOWutgjKxA5Fb2CTjMz5Idfs
ljVIOxucgGbK4NJYq5PWMIJH/YyyT9UjGuG6Hs6SVlITcTmsNoalCnOSPgx5cmUNA/EYtyGr4Q2skd1Qlpeihz4HDkxD7cbkd16cwHxdoCex3ER7AoUBWfNr
FP4fAtvrEmv9mSnfh0zOwte+2AhTczATdxp+w9b529HaNO6uX3tFv7JU/U01Vp8Gt5TCWNhUx4YZaOScTt50Pfv3ITin8XWkvJL/VH606Qjl3n7PgM8d5T7F
ZEaPA0CtTLtGRMrGEvpBSpLNtT+rqK3ePzw6rQzkbclgFqSZ5rqqsKv9KU+NgJ0Sf7viiLQXGnS3DeepxqqFwCnERRHFPYTWIv5yYHaiPRWuKsxszKK8k0kC
0LLhwbTJ7dzGjqgBuSlid11hqdDBq/nYA0b3ayAeT66YzWhm5EnX1lwn1pBT8a30fVSr30eI2kT41E+vcryjzoqDdCJNxA6DL1tBJWiYsl9kuhMwX5HyBCiT
YDbyYxWqKbDwQDkHkFUFiKjLpzfszR14KZi3M4aldxUUQbm22F5M7taen6kwQbP51bvIg7/8yXR2v9oTnWK4UHWDvM9bJHzFqHpKd8AtM0Mz09FlqycPHsWl
4EzkkdwcsD4HmhIUhEIc1wzpyV4Y4tUDKtE0SV2uyGMPdctvjY06kMS0om63SHA2qx//fmJ/rbCRUtsjBSzbJZcAxTHjU/fLj+1jxP2ajJJxj3FxUcWUKSz+
lUqrcVBGtpS5tTiN+OfPrC8RMrF7qvRsIh6/Qw5gsOEWA6ChkzExEGInNLySfwn69aee04DhYaog7XMEfE7Bos62hd9YwBHkX25upCDeVgR205yz+OtVqU2I
Py7ZJzgE018dspuCgvy8KipG1x9QAxIpKNkR/Vw7gUkP8SBgQCmGvHPJwQxwtO8BN+MvqzLQPMABc7fNVDhHBZPj/TJ/VVGuEuoERy6/+Rl4jmeVukzwN2nT
ZkHVSAdnVdchXt61L8H98sKE5JZmqwcuts5k0RbZqE8VL8ubcNi+NCFl112NUz5yPxtYccA8jcNjDvYCjgHIMV6lsNIvYyydVqeDd7o+OoGonneM/GouqXsB
1NHNjnfWQxFXatLa0fKSdqeMyE08nJKQC9fjbxf+yc8KQkJIK8K3sy3RsZ8wIaRxH9gd+GsaaBuYMdur1g7dPJPuC5pvkgXbqQNckEfS4aY2oX5lH2um1vIT
8CpBCckrvQOEL1OCa3FF9gEtKhZ0W4aevtRzIJiI7VNuhBPowdFKqzvyPqdBotX7f1DoYp32HGIB6c+iA5PHnSbIuGpof6MsqXuZTeXfOukgaxQyAQ1nW/0A
QcqbPtXSE8WT40CKk5HcZet17MBkokfYmkrVtBjeZvkziXrSv7xO37RHI9fcekLwi8VJ4WYPh/LGOtz7P1Aj0ie4JZFxQgNKU5yDUPaMaY7y3KpynoX5y5PK
4sOFOueltP3NA1Sf5b/wVJ45DI1J8Ox23CLY9uDrtB03qZadRnfjTkCTNEQrrjsloLzBZCdcQ8V2aZiMOgCSZfj3uCkJj5+PpvIIFiRtcN6KhJmolAP7IYDC
h1PKT25rp5Ps1OyCB8KMbHk94qS4QmNa00ndNZIuKrAVe+SQfTPjL+6VE4HMCY44/Tsn4nW86GEej6KkyjYoFWqSOGyP85GM2qBW6fZwcAb0PMR+Tfno2bhh
Y/i9wYCm071OwyeOElfWLo8cAARHZYAoqhug+NzR/WEZdbluY+pddwsARAkVGpn3BH+/BGNzc/sGCrTRXST+4RqSOmgPmStc6pfG+Vh+Dx0DghsHtn5NrO4x
Em2bq2SWm7BzFIe0xPyZMzRmVuTI3fgqgj1TBvY7qpblsrWZv+j0X9ovpogTIYjFHGhUn+1iJ2bDU5CShF92s0Ts2UfFOr/TgKdc37kFffZmeAklpQT3BZhr
00VTC37j1VeuTbM2qyRjGdLoQvz1OKEVi2g2Y/ffIhLiVSf1PrV0q6LnYD0Y44vJ4/czUjD0HUIrgJJvqEwwb64ayHopheJJX5RH0LDaiKHIfxGgveJYlUSr
sLAoiOka4raghSNNauFoyfaQ2u9yZVlcFKbMUn5KekYzO/xlfGnLzzKzUFUxbm30XuBP1xWQvz3qECc+SaKYlFDdYzR6RCVLTgw7GY2BfsMsKGhEzAuOamEd
ALstMxVHOk5W/rRqnaUGcxxn4rxtWTNtctRN20p50g8LEZvuOnZldcN/OYINfL5HWou08OR2LnTcGPO9jiY3T5XZcHLDNh6G7FZHeSH2QPwoWbBKEP7B5X4Q
7dEeU8osuUjjqRDB5AvQH8NFreiGJk9fzBJixM11JxvPp/1FTBzyXbY/4u/HZp+TgRIYADyW11tz4uAixL6fIgdvhE3Rg36fcyIfvh/s2LJaGYB2aN2FLGhY
kigHL1PHz7IT144/ifIlqYqj2nc37J0SpQw7QinB8//X7H3QjlquZxLfOhW6crfzRmxWVdq8kEvMua95dkuLRyFu1CTeYG+qipI+4PFwaqCeOma8sAiVugnK
6H37h4D8xepiT/uuueUjv8yVJ5s539MYSzBbhs2DrxVzKGVqYPltfxEKSpIA8AqiYaPkqpOCjBgOvhVxGdwg2tlLV4qnQ+1V8P7xBuT3VF9/GbqNiPAsgATS
7PmEe8spJDPs/LL+oZ9TKQyU1Y2nI/EVqJHmAHX5Laz9/DUnM9aWXexr91lK3ZH4mQwgiWlAE7mVtPtlmuCmvgZEPf635CDUwdz6HXPqBIND4eOntP2HVUZj
k+C8rNLBqKQfrnXS3a9OZHpIfQZST6K5cA8Ee4AUK7Ue0RYEAXbt7t3eBq6WpqOkTl3QjripyeHjSrt4jvJ5/HV+cPby+7QlCFCO81LBvFOjjWHuQWA6Jkj/
+cQN/TciBk6Axif0GU7gt6rk4UVKtwjb3V3Wg06lBvI+f6UhKMc4FTp+m1ugh0opA1bSX2j2scGqSijajB7b7AJbAaIEzjf/bcaN2RE3gX2Q7bBdFnj/ZHwW
C85M3WjmaOYJ2bPYrqGHmiE3c+Oddt8KcBrO/cgC/asU7slh3UadcP8+Nvm2OEZm7w2pQYUbNpN4UMJVUaiO7/Kz2CU3ACyVGK1Sri9Zw+wVKTomEpAk30Ew
vI0UvBL93++eQlgWw9R7zjlJFyL9e+2FLyDdS5CoMCkiKivc8Gb79OHyg7wIdHsinaEkPdqDBmrJ4u9R4Ac4jXMsJpB9elWqNm9bJHyAZCL3e/EMF5LPBhNw
m7g9RKS/B4UQqtQs/CbjhDqGZ8O5nUsd6OyE9vTIsrRUwqOk6JqwnZPdviWrIIK3HOLh0p0L3S1YXXaON4f+gTv4V/fBhacUm+J4TD2x68/RdBXZInvuU7xx
5TYoOMksm8vqGIG6qLFjbvmXqjM0CX0f8oPethaKPZb1AHJrWG9TkfBW8mBNGwubAQ4Ih06peDYpQsGLje9rYk2rN63vibogRlafJPqY4ApujW52OgKnq3xN
wU26jnY0z0EEf2zFPImHrqC2XGLoFokEqYBeqr8VUXy0V/FDnN9M7trh2hwoY0Io63Mpa7ApZiTM2ivwfNZRZr6su1HFL1KYq6tcSUr/8KzNupv4hOIxw/9P
IOyV/vCtfxArzy77tHEm3N/te6iWyLCU/ahNud7x97Xau3S5oRYOLdXEixMOQkdgSB2x7TWUm4fSCrfti/rCOvre4eqYmYhpX1wYjFA4uRwqmVzwXS8kmyPK
Pz43+NMJpox3gnm2zdkOPAiQphcGvnM8XfndjZe3B/tiRuhpOD1KCYTsDBwACpx8wBoKonhw/6q7+bM3taki7gr92+j4M26RlS6sMpglgwO5gY3w7MLAmmrR
MOnM20gQN3UkVoLMY/DLmPXs3j+qDLBGGI8pe1vLxY7iSkVDjgjpFZdUhBN8hTKleX7BSWaCzpF/bbS6T8qhfRnQaWdXlNmGxZvMMuccGUxQbpuWNGhC2+cq
tPbV/M88ZtN6bfKbYGw2AKb3/MOHUeTkFJkKmqbBfJq4fLVOknNZ1JDS5s7aYj4Xa5sKwWZd+BwGqQiA7hdL2LpTNdhAWVXRZXKsPa8AiDUEixZPlJtb3SXW
tW/h1bBgiPVwoPhD8tC4FIaaOml8KqlpYvguSHhQeHb1OCVeVWe1gstiJqXkkD0o9UymT3px4qjQEbKHIhEozLaj+u5mBYgNaPxu1lo2OelpUlIJnTpl4d4x
fJe366fiFymkTcils5DG3ABun8aeQfC3rJVJZRjeSZThqeh7UrxB8HVZg3jCHxA6UMblAwu9CPZgarMKXRwRQAOaxwB1pSHZ6RCnPVC5RM6WG/Mo23fapzSn
UIGcRQutoidMfmhZq+zPSTrzchOwkQIh376qMZx2FGuJ8SmExBAMXyHKktC8E+LyUH1HLL3Vclhn5GQLkOpSY8abKQ6Bsp35/n2Af1rqYZsLUBqLl8+KaUNe
WidbOBi56OL9IuH7QkNINglb3+b6scbNFOHHPxmDZkXgeW2l9zEIA/AM8tPs/MjOWrj0BIqsRDi9TyjW7a1uLGTjMlAmUxmC0axTo0C3sn3MdK3eqaJwMdh+
ej9593SfM3HwrnrwEbo+WkeLiA2E/ju5fOm+hw1WfRAk0l7/5OulifG2IWgpMf4iXQkViYNYwAAH6xbQQEEPb5EacFi0uDUNeUZhpHX4Yvn//AecOfCavXPB
4ikmYqo4tKqwsLXO/n/r01+h48H5bKfYuaAXji03IKuj3lhBR0xhWIKbdoLoIQ/02KmGsHOTLewsUIQn7bfSh24f1wVfu9WyqdJZEm5WGGp+wxtnV8VQvLw/
3ZsWBCHgVfcEuD2f6iXYhPbRUOf9ebFmIMbofEiavsCv0FWZeSgCZLj/7RszoOwCqPJn5EGeEYs1wHHCEtDV5Nd870jYA11xB9fR4+5gAph2qLSAKaQLrrDS
dOubCe44JG+FFO0KsawsOH+TSFBzsHoSFNeNFJKr1ZQnRvEhuGGUHIdBTNPmBXpk0AEiZxsf97qvCn4Zm5DOtA5LgbKbXGbBqkom4nTKLRFXhL9HMhqg/PlS
+z+U9TL9I5MILCmcuyNTXENpIeDbYMKfE/J71syBnyINVSc9aQcdhqY2GHuyESVUw48WE8AaGzKa1aEzgolOExt98wPFR0nrRAFAPag7SeqnOZh4t4LW4kE9
JIgSQ2Xek8AJtX1qXWxVdDWqMU6pU2Tq4SxkXDAZ21wSNffEmE71PzL8dPhmaoB343YSe+xnhMPQ0K1TeBYwUTf9JMMoV7xjtJd8Ot3bowT5YHpTQFQeC54I
Wk2zF6zp/r1vF3M/+zbqbdu/jiJnkmVWCNWT/sXtVY47SCSj7BgmP08AtJgkZMH0LH7VJ+9IhgipbppqOIeqWVXituH198bgtqYtnWCL2XF+4ZJtNauuak25
FyY0JVYeMxtlnIUvSR6Q2FTGAiWWAHv0KCvqXY9SWnneiiIGIhIzVzwrvYXbKIeaLo5G9g64rqhBGvw2fUeXRUs6cLkZeZ82S44MNAw8v781bJ9NPfUSuM3H
dmOGZKcLzXBz0TtAT0J7KEIVBKSlktzBBzida9WcrzDeaONhVHIkflJ9YGp2Ahc2NbZ3+2Rsc4ei1JgIRQUfC5FWFyRSsokpIAuSt8ijdvg+OlTG04iEFODl
O+qKYLN1ahUdQ4crCnFRz4Xl7it1BpnGcYyEJ+mBfjtpmmyIiU/2r8DK3g33T726d/L7isFMswHwxnyyfiuDb246ApyIfACWl7pMFxzINA/wdlpeopaTJmlt
k5rHseU2MCmMvIA8qQzXgmigK+uQDVIuqFSADKaXgeAvlTODvis9V2oi6j7pyVuxCrwivcmUUr9k0b2Pa5h9zyzS9xhkPeGCHIBdS4eBJgQAIp5FFHMJqWGq
6dSRxsOWvXAu4IgRpu0yNxTHoXZmgEEB3RxIOPWfTKbUAKeozfceRy6siwUyvk9pDy3elMz6WWoMECOE9LpSVACRsX8q2xfDYMaYn9PCg7DYNqnJnIuG6f1q
F3OeJKwJGlyupPUXaHEW7A+rbW/KaNFsJkLzPeL/wTKLMfzHAaSgkUJvEY8AECGKLvSHF7zYhzUVy99CuEXIIk7DP04r0vppJqzo6a8ue6dS8ViW83+K4ZGI
AAAAALYMbXiJAvSoAAHaggPq9BQ6AhxnscRn+wIAAAAABFla
"""
meta,raw_seeds=json.loads(lzma.decompress(base64.b64decode(DATA)))
sel={k:list(itertools.accumulate(ids)) for k,ids in raw_seeds.items()}
K=list(sel)
z=np.round(np.array(meta['master'])/1.e11,11)
params194=meta['params']
pair=Pair168(meta['pairs'],r=float(params194[1]),q=float(params194[0]))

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
    assert len(out)==len(K)==1613
    meta['cases']=out
    raw=json.dumps(meta,sort_keys=True,separators=(',',':')).encode()
    print("witness",len(raw),hashlib.sha256(raw).hexdigest(),file=sys.stderr)
    sys.stdout.buffer.write(raw)
