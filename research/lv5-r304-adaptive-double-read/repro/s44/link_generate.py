"""R304. Generate the local certificates for link_verify.py.
Python 3.12 with NumPy and SciPy. No private data or network calls.
Example: python3 -B link_generate.py 6 > link.json
Use link_verify.py to check the output independently.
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
        self.entropy(self.Y[j],np.where(use,4*x+2*self.B[j]+self.E[j],0),online*wt*use)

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


old461=init188
def init188(args):
    name,*oth=args
    base,vs=name.split('#')
    mask=int(vs)
    L=old461((base,*oth));L.name=L.base=name
    simple=L.m==2
    n=L.n
    extra=np.zeros((n,192))
    for j in L.mt:
        if not (L.h>>j&1) or role_src(L.d,L.m,j)!=2:continue
        A=tag_src(L.d,L.m,j,L.y)-16-L.Y[j]+L.x
        B=L.Y[j]+2*L.B[j]+4*L.E[j]
        assert A.min()>=0
        if L.d==3 and L.tag&1:extra[np.arange(n),128+8*A+B]+=1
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
            L.R=np.vstack([L.R,L.B[j]-1.e-6])
            L.known.add(len(L.R)-1)
    Z=L.P[:,:,None]
    X=Z*extra[::2]+(1-Z)*extra[1::2]
    L.JJ=sp.hstack([L.JJ,sp.csr_matrix(X.reshape(-1,192))],format='csr')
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
