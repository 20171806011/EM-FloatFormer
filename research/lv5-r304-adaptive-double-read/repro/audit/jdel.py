"""Joint deletion tests. Experimental search, no proof relies on its accuracy."""
from make_focus import *
def curve_grid(n):
    if isinstance(n,int):return expit(np.linspace(-9,9,n)).tolist()+[0.,1.]
    return n
def grid_min(b,d0,d1,y0,y1,r,n):
    # shape z*y
    p=np.array(curve_grid(n))[:,None,None];k=1/(1+r)
    score=(1-p)*y0+p*y1+(1-p)**k*d0+p**k*d1-b*entr(p)
    ix=np.argmin(score,axis=0)
    return np.min(score,axis=0),p[:,0,0][ix]
class Jdel(Market):
    def __init__(self,name,ini,cv,M,cc=-.023914853,pen=None,**kw):
        super().__init__(name,ini,cv,1,M,**kw)
        self.cc=cc
        self.params=params(ini)
        A,B,l,P,R,d,J,tgt=self.params
        self.pen=pen if pen is not None else B*self.weights[-1]
        self.localpen=B*self.weights[-1]-self.pen
        assert self.localpen>=-1e-10
        self.Sc=np.c_[np.full(self.n,-cc-self.bon),self.C-self.incr-self.bon-cc]
        self.Sf=d**(d/(1+d))/(1+d)*np.exp(-self.Sc/(1+d))
        self.Sh=np.c_[np.ones(self.n,dtype=bool),self.hits]
        self.Se=[(0,0)]+self.se
        self.k=1/(1+d)
        self.expy=np.exp(self.k*l*self.err)
    def append(self,prog,shared=None,grid=15):
        A,B,l,P,R,d,J,tgt=self.params
        L=self.L;O=self.O;n=self.n
        self.prog=p=prog
        self.c=c=p.var() if shared is None else shared
        if shared is None:p.q[c]=-1.
        self.t=t=p.var(O)
        self.vv=v=p.var(2,O+1)
        self.z=z=p.logpair(self.count,n+1)
        self.eta=eta=p.var(L,2)
        self.D=D=p.var(L,2,O)
        self.H=H=p.var(L,2,O)
        self.E=E=p.var(L,2,O+1)
        self.W=W=p.var(L,2,O+1)
        self.T=T=p.var(L,2,n)
        self.R=Rs=p.var(L,2,n)
        self.makekl(p)
        self.rowy=iy=np.empty((L,2,n),int)
        self.rowp=ip=np.empty((L,2,O),int)
        self.rowe=ie=np.empty((L,2),int)
        self.rowg=ig=[]
        self.cone0=[]
        for j,gpair in enumerate(self.pairs):
            for x,g in enumerate(gpair):
                for a,jj in enumerate(t):
                    ip[j,x,a]=p.row(0,[(H[j,x,a],1)])
                    p.row(0,[(jj,1)])
                    p.row(0,[(D[j,x,a],self.factor[g,a])])
                    p.cones.append(cb.PowerConeT(d/(1+d)))
                for a,jj in enumerate(v[x]):
                    p.row(0,[(W[j,x,a],1)])
                    p.row(0,[(jj,1)])
                    p.row(0,[(E[j,x,a],self.Sf[g,a])])
                    p.cones.append(cb.PowerConeT(d/(1+d)))
                core=[(eta[j,x],1),(c,-1)]
                core+=[(z[cid,n,x],wt*A) for cid,wt in zip(self.index[j],self.weights)]
                ie[j,x]=p.ge(core+[(e,-1) for e in H[j,x]]+[(e,-1) for e in W[j,x]]+[(e,-1) for e in t]+[(e,-1) for e in v.flat],0)
                for y in range(n):
                    v0,cc=self.klrow(j,x,y)
                    row=[(eta[j,x],-1),(T[j,x,y],-1)]+v0
                    row+=[(z[cid,y,x],wt*B) for cid,wt in zip(self.index[j][:-1],self.weights[:-1])]
                    if self.localpen>0:row.append((z[self.index[j,-1],y,x],self.localpen))
                    row+=[(a,1) for a in D[j,x,self.hits[y]]]
                    iy[j,x,y]=p.ge(row,l*self.err[x,y]+cc)
                    p.ge([(e,self.expy[x,y]) for e in E[j,x,self.Sh[y]]]+[(Rs[j,x,y],-1)])
            for y in range(n):
                pts=grid[j,y] if isinstance(grid,dict) else curve_grid(grid)
                rs=[]
                for z1 in pts:
                    z0=1-z1
                    rs.append(p.ge([(T[j,0,y],z0),(T[j,1,y],z1),(Rs[j,0,y],z0**self.k),(Rs[j,1,y],z1**self.k)],-self.pen*entr(z1)))
                ig.append((j,y,np.asarray(pts),np.asarray(rs)))
        return self
    def witness(self):
        w=super().witness()
        X=self.prog.X
        w.update(v=np.maximum(1.e-15,X[self.vv]),E=np.maximum(0,X[self.E]))
        return w
    def diag(self,w):
        A,B,l,P,R,d,J,tgt=self.params
        v=w['z']
        v=np.stack([-np.logaddexp(0,v),-np.logaddexp(0,-v)],axis=-1)
        zv=np.einsum('iqyx,q->ixy',v[self.index],self.weights)
        base=l*self.err[None,:,:]+A*zv[:,:,-1:]+B*zv[:,:,:-1]-self.pen*v[self.index[:,-1],:-1,:].transpose(0,2,1)
        base+=self.kl(w)[0]
        t=w['t'];D=w['D'];E=w['E']
        pen=d/(1+d)*D*(D/((1+d)*t*np.exp(self.C[np.array(self.pairs)])))**(1/d)
        qpen=d/(1+d)*E*(E/((1+d)*w['v']*np.exp(self.Sc[np.array(self.pairs)])))**(1/d)
        a=base+D@self.hits.T-pen.sum(axis=2,keepdims=True)-qpen.sum(axis=2,keepdims=True)-t.sum()-w['v'].sum()
        b=(E@self.Sh.T)*self.expy
        return a,b
    def audit(self,w,grid=809):
        a,b=self.diag(w)
        q,p=grid_min(self.pen,b[:,0],b[:,1],a[:,0],a[:,1],self.params[5],grid)
        return q-bval0(self)
    def solve(self,grid=17,tol=8.e-9,solver='qdldl',verbose=0):
        p=Cones()
        self.append(p,grid=grid)
        p.solve(tol=tol,verbose=verbose>1,solver=solver)
        if verbose:print(self.name,self.M,self.v(True),self.v(),p.o.status,p.o.solve_time,flush=True)
        return self
    def iterate(self,grid=11,iters=9,tol=8.e-9,solver='qdldl',verbose=0):
        if isinstance(grid,int):
            grid={(j,y):set(curve_grid(grid)) for j in range(self.L) for y in range(self.n)}
        ext=np.linspace(-14.,14.,8193)
        for k in range(iters):
            g={i:sorted(a) for i,a in grid.items()}
            self.solve(g,tol,solver,verbose=verbose>1)
            a,b=self.diag(self.witness())
            lo,p=grid_min(self.pen,b[:,0],b[:,1],a[:,0],a[:,1],self.params[5],np.r_[0.,expit(ext),1.])
            if verbose:print('  refine',k,self.v(True),self.v(),lo.min(),self.prog.X[self.c],sum(len(s) for s in grid.values()),self.prog.o.solve_time,flush=True)
            if self.prog.X[self.c]-lo.min()<2e-7 or k==iters-1:break
            for j,y in zip(*np.nonzero(lo<self.prog.X[self.c]-1.e-7)):
                grid[j,y].add(p[j,y])
        self.grid=grid
        return self
def bval0(o):return 0.
if __name__=='__main__':
    np.set_printoptions(precision=6,suppress=True)
    for k,m in [('P',1),('AND',0),('AND',1),('AND',3),('andnot',1),('mux00',2),('mux00',6)]:
        o=Jdel(k,FOCUS,REW,m,order=([1,2,0] if k.startswith('mux') else None)).iterate(iters=6,verbose=1)
        w=o.witness()
        print(k,m,o.v(True),o.v(),'x_delete',w['v'],flush=True)

