"""R304. Generate the local certificates for guard_verify.py.
Python 3.12 with NumPy and SciPy. No private data or network calls.
Example: python3 -B guard_generate.py 6 > guard.json
Use guard_verify.py to check the output independently.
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
AAAABFla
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
        # Add active constraints via outer separation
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
