import sys
sys.path.extend(['../audit','../.numlib'])
from conic import *
from itertools import product,permutations
from scipy.special import logsumexp as ls
def logmulti(p,n,*shape):
    v=p.var(*shape,n)
    for row in v.reshape(-1,n):
        a=p.var(n); p.ge([(t,-1.) for t in a],1.)
        for z,t in zip(row,a):
            p.row(0,[(z,1)])
            p.row(1)
            p.row(0,[(t,1)])
            p.cones.append(cb.ExponentialConeT())
    return v
def restrict(F,S,w):
    vals=np.asarray([f for y,f in enumerate(F) if y&S==w])
    n=len(vals);m=n.bit_length()-1
    return sum(any(vals[x]!=vals[x^(1<<i)]for x in range(n)) for i in range(m))
def makeFs(items):
    fs=funcs()
    m=1+max(i for k,I in items for i in I)
    return tuple(tuple(fs[k][sum((y>>j&1)<<i for i,j in enumerate(I))] for y in range(1<<m)) for k,I in items)
class Joint:
    def __init__(self,ini,F,rew=[0,0,0,0],se=None):
        self.ini=ini
        self.params=A,B,l,P,R,d,J,tgt=params(ini)
        self.F=F
        self.k=k=len(F)
        self.n=n=len(F[0])
        self.m=m=n.bit_length()-1
        self.X=X=1<<k
        self.se=se=projections(n) if se is None else se
        self.O=O=len(se)
        self.hits=hits=np.array([[(y&s)==w for s,w in se] for y in range(n)])
        self.pc=pc=np.array([x.bit_count() for x in range(max(n,X))])
        self.mask=M=np.array([s for s,w in se],dtype=int)
        self.word=W=np.array([w for s,w in se],dtype=int)
        self.sizes=pc[M]; self.wts=pc[W]
        self.dist=pc[(np.arange(n)[:,None]^W)&M]
        self.c0=sum(rew[restrict(f,0,0)] for f in F)
        self.crem=np.array([sum(rew[restrict(f,s,w)] for f in F)-self.c0 for s,w in se])
        self.C=J*self.sizes+P*self.wts+R*self.dist+self.crem
        self.factor=d**(d/(1+d))/(1+d)*np.exp(-self.C/(1+d))
        self.err=pc[np.arange(X)[:,None]^np.array([sum(f[y]<<i for i,f in enumerate(F))for y in range(n)])[None,:]]
    def append(self,p):
        A,B,l,P,R,d,J,tgt=self.params
        X,n,O=self.X,self.n,self.O
        self.prog=p
        self.c=c=p.var()
        p.q[c]=-1.
        self.t=t=p.var(O)
        self.z=z=logmulti(p,X,n+1)
        self.eta=eta=p.var(n,X)
        self.D=D=p.var(n,X,O)
        self.H=H=p.var(n,X,O)
        self.rowy=iy=np.empty((n,X,n),int)
        self.rowp=ip=np.empty((n,X,O),int)
        self.rowe=ie=np.empty((n,X),int)
        for g in range(n):
            for x in range(X):
                for a,jj in enumerate(t):
                    ip[g,x,a]=p.row(0,[(H[g,x,a],1)])
                    p.row(0,[(jj,1)])
                    p.row(0,[(D[g,x,a],self.factor[g,a])])
                    p.cones.append(cb.PowerConeT(d/(1+d)))
                core=[(eta[g,x],1),(c,-1),(z[n,x],A)]
                ie[g,x]=p.ge(core+[(e,-1) for e in H[g,x]]+[(v,-1) for v in t],-self.c0)
                for y in range(n):
                    v=[(eta[g,x],-1),(z[y,x],B)]
                    v+=[(a,1) for a in D[g,x,self.hits[y]]]
                    iy[g,x,y]=p.ge(v,l*self.err[x,y])
        return self
    def witness(self):
        X=self.prog.X
        return dict(t=np.maximum(1.e-15,X[self.t]),z=X[self.z],D=np.maximum(0,X[self.D]))
    def audit(self,w):
        A,B,l,P,R,d,J,tgt=self.params
        v=w['z']-ls(w['z'],axis=1,keepdims=True)
        base=l*self.err+A*v[-1,:,None]+B*v[:-1].T
        t=w['t'];D=w['D']
        pen=d/(1+d)*D*(D/((1+d)*t*np.exp(self.C[:,None,:])))**(1/d)
        return (base[None,:,:]+D@self.hits.T).min(axis=2)-pen.sum(axis=2)-t.sum()-self.c0
    def primal(self):return self.prog.Z[self.rowy]
    def value(self):
        A,B,l,P,R,d,J,tgt=self.params
        v=self.audit(self.witness()).min()/self.k
        return (log(2)+v-J-P*d0)/(l+P+R)
    def solve(self,tol=1.e-9,verbose=False,solver='qdldl'):
        p=Cones();self.append(p)
        p.solve(solver=solver,tol=tol,verbose=verbose)
        return self
def evaljoint(group,ini,rew=[0,0,0,0],**opts):
    F=makeFs(group)
    o=Joint(ini,F,rew,**opts).solve()
    print(group,rew,o.prog.o.status,round(o.prog.o.solve_time,3),float(o.value()),flush=True)
    return o
ini=[0.03055812210767176,0.29258407230335415,0.,0.8730770174578104,1.5613073645350162,1.7962711629129073,0.]
if __name__=='__main__':
 for rew in [[0,0,0,0],[.001,.0007,0,0]]:
  for group in [[('AND',[0,1])],[('AND',[0,1])]*2,[('AND',[0,1]),('AND',[1,2])],[('AND',[0,1]),('andnot',[1,2])],[('AND',[0,1]),('P',[1])],[('AND',[0,1]),('mux00',[1,0,2])],[('AND',[0,1]),('AND',[1,2]),('AND',[0,2])]]:
   evaljoint(group,ini,rew)

