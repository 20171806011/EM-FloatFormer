"""Exploratory cone solver. Direct witnesses are independently verifiable."""
import numpy as np, scipy.sparse as sp
from scipy.special import logsumexp as LS,expit
import clarabel as cb
from time import perf_counter
from opt import funcs
import itertools,json,sys
from math import log
d0=.11002786443836
class Cones:
    def __init__(self):
        self.n=0;self.q={}
        self.b=[];self.i=[];self.k=[];self.v=[];self.cones=[]
    def var(self,*shape):
        n=int(np.prod(shape))
        a=self.n;self.n+=n
        return np.arange(a,self.n).reshape(shape) if shape else a
    def row(self,cons=0,items=()):
        r=len(self.b)
        self.b.append(float(cons))
        for j,v in items:
            if v!=0:
                self.i.append(r);self.k.append(j);self.v.append(-v)
        return r
    def ge(self,items=(),cons=0):
        r=self.row(cons,items)
        self.cones.append(cb.NonnegativeConeT(1))
        return r
    def logpair(self,*shape):
        n=int(np.prod(shape))
        u=self.var(n,2)
        for pair in u:
            a=self.var(2)
            self.ge([(t,-1) for t in a],1)
            for e,w in zip(pair,a):
                self.row(0,[(e,1)])
                self.row(1)
                self.row(0,[(w,1)])
                self.cones.append(cb.ExponentialConeT())
        return u.reshape((*shape,2))
    def solve(self,tol=3e-9,verbose=False,solver="qdldl",imax=140,threads=1):
        s=cb.DefaultSettings()
        s.verbose=verbose
        s.max_iter=imax
        s.max_threads=threads
        s.tol_gap_abs=s.tol_gap_rel=s.tol_feas=tol
        s.direct_solve_method=solver
        q=np.zeros(self.n)
        for j,v in self.q.items():q[j]=v
        a=sp.csc_matrix((self.v,(self.i,self.k)),shape=(len(self.b),self.n))
        o=cb.DefaultSolver(sp.csc_matrix((self.n,self.n)),q,a,np.array(self.b),self.cones,s).solve()
        self.o=o
        self.X=np.array(o.x);self.Z=np.array(o.z)
        return o
def params(ini):
    A,B,k,l,P,R,gamma=ini
    d=1-A-B
    J=(1-A)*np.logaddexp(0,-P/(1-A))+(1-B)*np.logaddexp(0,-R/(1-B))
    tgt=(k+P)*(d0+gamma)+(l+R)*gamma+J-np.log(2)
    return A,B,l,P,R,d,J,tgt
def allpairs(n):
    return list(itertools.product(range(n),repeat=2))
def projections(n):
    return [(s,y) for s in range(1,n) for y in range(n) if y&s==y]
class Local:
    def __init__(self,name,ini,pairs=None,theta=None,sub=True):
        self.name=name;self.ini=ini
        self.f=f=funcs()[name]
        self.n=n=len(f)
        self.m=m=n.bit_length()-1
        self.se=se=projections(n) if sub else [(n-1,y) for y in range(n)]
        self.O=O=len(se)
        self.hits=hits=np.array([[(y&s)==w for s,w in se] for y in range(n)])
        self.pc=pc=np.array([x.bit_count() for x in range(n)])
        self.mask=M=np.array([s for s,w in se],dtype=int)
        self.word=W=np.array([w for s,w in se],dtype=int)
        self.sizes=pc[M]
        self.wts=pc[W]
        self.dist=pc[(np.arange(n)[:,None]^W)&M]
        self.theta=1/(3*m+1) if theta is None else theta
        self.pairs=pairs=allpairs(n) if pairs is None else pairs
        self.L=len(pairs)
        A,B,l,P,R,d,J,tgt=params(ini)
        self.C=J*self.sizes+P*self.wts+R*self.dist
        self.factor=d**(d/(1+d))/(1+d)*np.exp(-self.C/(1+d))
        self.err=np.array([f,[1-x for x in f]],dtype=float)
    def append(self,prog,shared=None,fixed=None,cut=None):
        f=self.f
        A,B,l,P,R,d,J,tgt=params(self.ini)
        L=self.L;O=self.O;n=self.n
        self.prog=p=prog
        self.c=c=p.var() if shared is None else shared
        if shared is None:p.q[c]=-1.
        self.t=t=p.var(O)
        self.s=s=p.logpair(n+1)
        self.sz=sz=p.logpair(L,n+1) if self.theta else None
        t1=1-self.theta
        if fixed is not None:
            for j,k in zip(t,fixed['t']):
                p.row(-k,[(j,1)])
            for j,k in zip(s.ravel(),np.array(fixed['s']).ravel()):
                p.row(-k,[(j,1)])
            p.cones.append(cb.ZeroConeT(O+(n+1)*2))
        self.eta=eta=p.var(L,2)
        self.D=D=p.var(L,2,O)
        self.H=H=p.var(L,2,O)
        self.rowy=iy=np.empty((L,2,n),int)
        self.rowp=ip=np.empty((L,2,O),int)
        self.rowe=ie=np.empty((L,2),int)
        for z,gpair in enumerate(self.pairs):
            for x,g in enumerate(gpair):
                for j,jj in enumerate(t):
                    ip[z,x,j]=p.row(0,[(H[z,x,j],1)])
                    p.row(0,[(jj,1)])
                    p.row(0,[(D[z,x,j],self.factor[g,j])])
                    p.cones.append(cb.PowerConeT(d/(1+d)))
                core=[(eta[z,x],1),(c,-1),(s[n,x],t1*A)]
                if self.theta:core+=[(sz[z,n,x],self.theta*A)]
                ie[z,x]=p.ge(core+[(e,-1) for e in H[z,x]]+[(v,-1) for v in t],0)
                for y in range(n):
                    v=[(eta[z,x],-1),(s[y,x],t1*B)]
                    if self.theta:v+=[(sz[z,y,x],self.theta*B)]
                    v+=[(a,1) for a in D[z,x,self.hits[y]]]
                    iy[z,x,y]=p.ge(v,l*self.err[x,y])
        return self
    def witness(self):
        X=self.prog.X
        def renorm(z):
            return z-LS(z,axis=-1,keepdims=True)
        out=dict(t=np.maximum(1e-13,X[self.t]),s=renorm(X[self.s]),
                 sz=renorm(X[self.sz]) if self.theta else None,D=np.maximum(0,X[self.D]))
        return out
    def audit(self,w):
        A,B,l,P,R,d,J,tgt=params(self.ini)
        q=self.theta
        base=(l*self.err+(1-q)*(A*w['s'][-1,:,None]+B*w['s'][:-1].T))[None,:,:]
        if q:base=base+q*(A*w['sz'][:,-1,:,None]+B*w['sz'][:,:-1].transpose(0,2,1))
        t=w['t'];D=w['D']
        pen=d/(1+d)*D*(D/((1+d)*t*np.exp(self.C[np.array(self.pairs)])))**(1/d)
        scores=(base+D@self.hits.T).min(axis=2)-pen.sum(axis=2)-t.sum()
        return scores
    def results(self):
        p=self.prog
        w=self.witness()
        sc=self.audit(w)
        return self.name,p.o.status,p.o.iterations,p.o.solve_time,p.X[self.c],sc.min(),(log(2)+sc.min()-params(self.ini)[6]-self.ini[4]*d0)/sum(self.ini[3:6])
def solveone(name,ini,theta=None,solver='qdldl',tol=3.e-9,verbose=False,**kw):
    o=Local(name,ini,theta=theta,**kw)
    p=Cones()
    o.append(p)
    p.solve(solver=solver,tol=tol,verbose=verbose)
    print(o.results(),flush=True)
    return o
if __name__=='__main__':
    ini=json.load(open('sub.json'))['glob']
    for k in ['P','AND','andnot','mux00','mux01']:
        o=solveone(k,ini)
        print(o.prog.Z[o.rowe].sum(axis=1).reshape(o.n,o.n),flush=True)

