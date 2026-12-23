"""Symmetric minimal-obstruction tests (exploratory)."""
from make_focus import *
q=.452635694307432
r=.283617917258345
al,be=-log(q),-log(r)
J=log(1+q*q+2*q*r*r)/2
def plabels(name,M,labels):
    n=len(funcs()[name])
    legal={'0':[0,3],'P':[1],'N':[2],'pos':[0,1,3],'neg':[0,2,3],'?':[0,1,2,3]}
    if labels is None:return mutual_pairs(n,M)
    return [(g,h) for g,h in mutual_pairs(n,M) if all(2*(g>>i&1)+(h>>i&1) in legal[j] for i,j in enumerate(labels))]
class Sym:
    def __init__(self,name,M=0,labels=None,order=None,info=None,delu=True,delv=True,unite=False):
        self.name=name
        self.M=M
        self.labels=labels
        self.f=funcs()[name]
        self.n=n=len(self.f)
        self.m=m=self.n.bit_length()-1
        self.pairs=plabels(name,M,labels)
        self.L=len(self.pairs)
        self.info=seq_info(self.m,order) if info is None else info
        self.weights,self.index,self.count=project(self.pairs,self.info)
        self.x=x=np.tile(np.arange(2)[:,None],(self.L,1,self.n))
        self.y=y=np.tile(np.arange(n),(self.L,2,1))
        self.g=g=np.tile(np.array(self.pairs)[:,:,None],(1,1,self.n))
        self.err=(x!=np.array(self.f)[y]).astype(int)
        self.cost=al*x+be*self.err+J
        self.ht=[];self.tt=[]
        if delu:
            for a in [0,1]:self.add((x==a)*np.exp(self.cost)-1,'X%d'%a)
        if delv:
            self.pc=pc=np.array([x.bit_count() for x in range(n)])
            for s,w in projections(n):
                t=pc[s]*J+al*pc[w]+be*pc[(g^w)&s]
                self.add(((y&s)==w)*np.exp(t)-1,'Y%d=%d'%(s,w))
                if unite:
                    for a in [0,1]:self.add(((y&s)==w)*(x==a)*np.exp(t+self.cost)-1,'pair%d=%d,%d'%(s,w,a))
                if unite and s==n-1:
                    self.add(((y&s)==w)*np.exp(t+be*(2*self.err-1))-1,'Y%d=%d!'%(s,w))
    def add(self,arr,name):
        self.ht.append(arr)
        self.tt.append(name)
    def append(self,prog,shared=None,extra=None):
        self.prog=p=prog
        n=self.n
        self.c=c=p.var() if shared is None else shared
        if shared is None:p.q[c]=-1.
        self.z=z=p.logpair(self.count,n+1)
        self.t=t=p.var(len(self.ht))
        for v in t:p.ge([(v,1)])
        self.rowy=iy=np.empty(self.cost.shape,int)
        for j,gpair in enumerate(self.pairs):
            for x,g in enumerate(gpair):
                core=[(c,-1)]
                core+=[(z[cid,n,x],wt*.5) for cid,wt in zip(self.index[j],self.weights)]
                for y in range(n):
                    v=core+[(z[cid,y,x],wt*.5) for cid,wt in zip(self.index[j],self.weights)]
                    v+=[(a,d[j,x,y]) for a,d in zip(t,self.ht)]
                    if extra is not None:v+=extra(self,j,x,y)
                    iy[j,x,y]=p.ge(v,self.cost[j,x,y])
        return self
    def solve(self,tol=5e-9,verbose=0):
        p=Cones()
        self.append(p)
        p.solve(tol=tol,verbose=verbose>1)
        if verbose:print(self.name,self.M,self.labels,self.v(),p.o.status,p.o.solve_time,dict((n,round(v,5)) for n,v in zip(self.tt,p.X[self.t]) if v>1.e-6),flush=True)
        return self
    def v(self):return self.prog.X[self.c]
    def primal(self):return self.prog.Z[self.rowy]
    def stats(self):
        y=self.primal()
        print('pi',y.sum(axis=0),'gross',y.sum(axis=(1,2)))
        print('pairs',[self.pairs[i] for i in np.where(y.sum(axis=(1,2))>1.e-5)[0]])
        print('cost',[np.sum(v*y) for v in [self.x,self.err,self.cost]])
if __name__=='__main__':
    for k in names:
        for M in cases(k):
            o=Sym(k,M,unite=True).solve(verbose=1)
            if k in ('P','AND'):o.stats()
    for lab in [['P'],['N']]:
        o=Sym('P',1,lab).solve(verbose=1);o.stats()
    o=Sym('AND',3,['pos','pos'],info=seq_info(2,step=1)).solve(verbose=1)
    o.stats()
