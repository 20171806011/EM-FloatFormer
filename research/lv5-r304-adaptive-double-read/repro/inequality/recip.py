import sys
sys.path.extend(['../audit','../.numlib'])
"""Conic search for root certificates with random ordering and profile information."""
from conic import *
from scipy.optimize import minimize
from scipy.special import xlogy
import math
from pathlib import Path
names=['0','P','AND','andnot','nor','xor','mux00','mux01']
def seq_info(k,order=None,step=2):
    if order is None:order=list(range(k)) if k<3 else [1,0,2]
    a=0
    ls=[(0,0)]
    for i in order:
        a+=1<<i
        ls.append((a,a))
    return [(1/(step*j+1)-(0 if j==k else 1/(step*(j+1)+1)),a,b) for j,(a,b) in enumerate(ls)]
def dist_info(k,order=None):
    if order is None:order=[(i,x) for i in range(k) for x in range(2)]
    a=b=0
    ls=[(0,0)]
    for i,x in order:
        if x:a+=1<<i
        else:b+=1<<i
        ls.append((a,b))
    return [(1/(j+1)-(0 if j==2*k else 1/(j+2)),a,b) for j,(a,b) in enumerate(ls)]
def project(pairs,info):
    ref={};weights=[];Y=[]
    for u,a,b in info:
        if u<=0:continue
        zy=[]
        for g0,g1 in pairs:
            key=(a,b,g0&a,g1&b)
            if key not in ref:ref[key]=len(ref)
            zy.append(ref[key])
        Y.append(zy);weights.append(u)
    assert abs(sum(weights)-1)<1e-10
    return np.array(weights),np.array(Y).T,len(ref)
def entr(p):return -xlogy(p,p)-xlogy(1-p,1-p)
def entx(mx):
    return -xlogy(mx,mx).sum()+xlogy(mx.sum(axis=0),mx.sum(axis=0)).sum()
def logsimplex(p,n,*shape):
    v=p.var(*shape,n)
    for row in v.reshape(-1,n):
        a=p.var(n); p.ge([(t,-1.) for t in a],1.)
        for z,t in zip(row,a):
            p.row(0,[(z,1)])
            p.row(1)
            p.row(0,[(t,1)])
            p.cones.append(cb.ExponentialConeT())
    return v
class Profile(Local):
    def __init__(self,name,ini,info=None,mask=None,w=1/3,**kw):
        super().__init__(name,ini,**kw)
        self.mask=(self.n-1 if mask==None else mask)
        self.w=w
        self.rv=[i for i in range(self.n)if (i&self.mask)==i]
        self.idx=np.array([self.rv.index(y&self.mask) for y in range(self.n)])
        self.pairs=[(a,b)for a,b in self.pairs if (a^b)&~self.mask==0]
        self.L=len(self.pairs)
        self.info=seq_info(self.m) if info is None else info
        self.weights,self.index,self.count=project(self.pairs,self.info)
    def append(self,prog,shared=None):
        A,B,l,P,R,d,J,tgt=params(self.ini)
        L=self.L;O=self.O;n=self.n
        self.prog=p=prog
        self.c=c=p.var() if shared is None else shared
        self.u0=u0=logsimplex(p,len(self.rv)) if self.mask else None
        self.u1=u1=logsimplex(p,len(self.rv),L,2) if self.mask else None
        if shared is None:p.q[c]=-1.
        self.t=t=p.var(O)
        self.z=z=p.logpair(self.count,n+1)
        self.eta=eta=p.var(L,2)
        self.D=D=p.var(L,2,O)
        self.H=H=p.var(L,2,O)
        self.rowy=iy=np.empty((L,2,n),int)
        self.rowp=ip=np.empty((L,2,O),int)
        self.rowe=ie=np.empty((L,2),int)
        for j,gpair in enumerate(self.pairs):
            for x,g in enumerate(gpair):
                for a,jj in enumerate(t):
                    ip[j,x,a]=p.row(0,[(H[j,x,a],1)])
                    p.row(0,[(jj,1)])
                    p.row(0,[(D[j,x,a],self.factor[g,a])])
                    p.cones.append(cb.PowerConeT(d/(1+d)))
                core=[(eta[j,x],1),(c,-1)]
                core+=[(z[cid,n,x],wt*A) for cid,wt in zip(self.index[j],self.weights)]
                ie[j,x]=p.ge(core+[(e,-1) for e in H[j,x]]+[(v,-1) for v in t],0)
                for y in range(n):
                    v=[(eta[j,x],-1)]
                    v+=[(z[cid,y,x],wt*B) for cid,wt in zip(self.index[j],self.weights)]
                    v+=[(a,1) for a in D[j,x,self.hits[y]]]
                    const=l*self.err[x,y]
                    if self.mask:
                        idy=self.idx[y]
                        const+=self.w*(P*self.pc[y&self.mask]+R*self.pc[(g^y)&self.mask]+J*self.pc[self.mask])
                        v+=[(u0[idy],self.w*(1-A)),(u1[j,x,idy],self.w*(1-B))]
                    iy[j,x,y]=p.ge(v,const)
        return self
    def witness(self):
        X=self.prog.X
        def odds(z):
            return z[...,1]-z[...,0]
        return dict(t=np.maximum(1e-18,X[self.t]),z=odds(X[self.z]),D=np.maximum(0,X[self.D]),
                    u0=X[self.u0] if self.mask else None,u1=X[self.u1] if self.mask else None)
    def audit(self,w):
        A,B,l,P,R,d,J,tgt=params(self.ini)
        v=w['z']
        v=np.stack([-np.logaddexp(0,v),-np.logaddexp(0,-v)],axis=-1)
        zv=np.einsum('iqyx,q->ixy',v[self.index],self.weights)
        base=l*self.err[None,:,:]+A*zv[:,:,-1:]+B*zv[:,:,:-1]
        if self.mask:
            a=w['u0'];b=w['u1']
            loga=a-LS(a)
            logb=b-LS(b,axis=2,keepdims=True)
            Y=np.arange(n:=self.n)
            G=np.array(self.pairs)[:,:,None]
            base+=self.w*(P*self.pc[Y&self.mask]+R*self.pc[(G^Y)&self.mask]+J*self.pc[self.mask]+
                          (1-A)*loga[self.idx]+(1-B)*logb[:,:,self.idx])
        t=w['t'];D=w['D']
        pen=d/(1+d)*D*(D/((1+d)*t*np.exp(self.C[np.array(self.pairs)])))**(1/d)
        return (base+D@self.hits.T).min(axis=2)-pen.sum(axis=2)-t.sum()
    def primal(self):
        return self.prog.Z[self.rowy]
    def gradient(self):
        A,B,l,P,R,d,J,tgt=params(self.ini)
        q=expit(-P/(1-A));r=expit(-R/(1-B))
        T=self.primal()
        T=T/T.sum()
        p=T.sum(axis=2)
        y1=(T@self.hits)/p[:,:,None]
        ex=np.exp(self.C[np.array(self.pairs)])
        w=self.witness()
        tm=w['t']*ex*y1**(1+d)*p[:,:,None]
        z=w['z']
        ve=np.stack([-np.logaddexp(0,z),-np.logaddexp(0,-z)],axis=-1)
        zv=np.einsum('iqyx,q->ixy',ve[self.index],self.weights)
        Q=(T*self.err[None,:,:]).sum()
        cA=(p*zv[:,:,-1]).sum()-(tm*np.log(np.maximum(1.e-30,y1))).sum()-(tm*self.sizes).sum()*entr(q)
        cB=(T*zv[:,:,:-1]).sum()-(tm*np.log(np.maximum(1.e-30,y1))).sum()-(tm*self.sizes).sum()*entr(r)
        cP=(tm*(self.wts-q*self.sizes)).sum()
        cR=(tm*(self.dist[np.array(self.pairs)]-r*self.sizes)).sum()
        return np.array([cA,cB,Q,cP,cR])+np.array([entr(q),entr(r),0,q-d0,r])
def solve_profile(name,ini,info=None,solver='qdldl',tol=3e-9,verbose=0,**kw):
    o=Profile(name,ini,info=info,**kw)
    p=Cones()
    o.append(p)
    p.solve(solver=solver,tol=tol,verbose=verbose>1)
    if verbose:
        print(o.results(),flush=True)
    return o
def full(x):
    return np.r_[x[:2],0.,x[2:],0.]
def small(ini):
    return np.array([ini[k] for k in [0,1,3,4,5]])
def value(o,raw=False):
    A,B,l,P,R,d,J,tgt=params(o.ini)
    val=o.prog.X[o.c] if raw else o.audit(o.witness()).min()
    return (log(2)+val-J-P*d0)/(P+l+R)
def constant(ini):
    A,B,l,P,R,d,J,tgt=params(ini)
    q=expit(-P/(1-A));r=expit(-R/(1-B))
    e=expit(-l/(1-d))
    c=-(1-d)*np.logaddexp(0,-l/(1-d))
    return c,np.array([-entr(e)+entr(q),-entr(e)+entr(r),e,q-d0,r])
def sop(ini,name,**kw):
    A,B,l,P,R,d,J,tgt=params(ini)
    if name=='0':c,g=constant(ini)
    else:
        o=solve_profile(name,ini,**kw)
        c=o.prog.X[o.c];g=o.gradient()
    score=(log(2)+c-J-P*d0)/(P+l+R)
    return score,(g-score*np.array([0,0,1,1,1]))/(P+l+R)
def test_gradient(name,ini,**kw):
    x=small(ini)
    grad=sop(ini,name,tol=2e-10,**kw)
    g=[]
    for dt in np.eye(5)*1e-4:
        g.append((sop(full(x+dt),name,tol=2e-10,**kw)[0]-sop(full(x-dt),name,tol=2e-10,**kw)[0])/2.e-4)
    print('expected vs. numerical',name,grad,g)
def printall(ini,spec={},tol=7e-9):
    print('params',ini)
    for k in names:
        if k=='0':print('0',sop(ini,k)[0]);continue
        o=solve_profile(k,ini,tol=tol,verbose=1,**spec.get(k,{}))
        print('active',[(j,'%.4f'%x) for j,x in zip(o.pairs,o.primal().sum(axis=(1,2))) if x>1.e-4])
def makeactive(ini,active,thresh=5e-5,tol=2e-8,custom={}):
    out={}
    for k in active:
        if k=='0':continue
        opt={**custom.get(k,{})}
        o=solve_profile(k,ini,tol=tol,**opt)
        if k.startswith('mux'):
            base=[j for j,x in zip(o.pairs,o.primal().sum(axis=(1,2))) if x>thresh]
            opt.update(pairs=base)
        out[k]=opt
    return out
def optimize(ini,active,opts,tol=5e-9,ftol=1e-9,verbose=1,stp=40):
    calls=0
    def cal(z):
        nonlocal calls
        calls+=1
        g=full(z[:5])
        res=[sop(g,k,tol=tol,**opts.get(k,{})) for k in active]
        v=np.array([x for x,y in res])
        j=np.stack([np.r_[y,-1] for x,y in res])
        if verbose>1 or verbose and calls%5==0:print('iter',calls,z,'vals',v,flush=True)
        return v-z[-1],j
    last=[None,None]
    def memo(z):
        if last[0] is None or np.max(abs(z-last[0]))>0:
            last[0]=z.copy();last[1]=cal(z)
        return last[1]
    o=minimize(lambda z:(-z[-1],np.r_[np.zeros(5),-1]),np.r_[small(ini),.063],method='SLSQP',jac=True,
               constraints=dict(type='ineq',fun=lambda z:memo(z)[0],jac=lambda z:memo(z)[1]),
               bounds=[(.001,.22),(.03,.65),(.02,1.9),(1.1,2.1),(.5,3),(.06,.068)],options=dict(maxiter=stp,ftol=ftol,disp=verbose>0))
    print('iter result',o.x,memo(o.x)[0],flush=True)
    return full(o.x[:5])

ini=[0.03055812210767176,0.29258407230335415,0.,0.8730770174578104,1.5613073645350162,1.7962711629129073,0.]
def run(ini,active=['P','AND','andnot','nor','xor','mux00','mux01'],**kwargs):
    print('constant',sop(ini,'0')[0])
    for k in active:
        n=len(funcs()[k])
        doses=[]
        for mask in range(n):
            o=solve_profile(k,ini,mask=mask,**kwargs)
            v=value(o)
            print(k,mask,round(float(v),10),o.prog.o.status,[(g,round(float(z),4))for g,z in zip(o.pairs,o.primal().sum(axis=(1,2))) if z>=1.e-4],flush=True)
            doses.append(v)
        print('min',k,np.argmin(doses),min(doses),flush=True)
if __name__=='__main__':run(ini)

