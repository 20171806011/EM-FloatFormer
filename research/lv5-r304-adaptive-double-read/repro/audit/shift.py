"""Oriented bound with antisymmetric price on a prediction. Numerical search."""
from make_focus import *
from scipy.special import xlogy
import numpy as np
from collections import Counter
def dec(v):
    A,B,l,p,r,h,z=v[:7]
    b=np.r_[v[7:10][::-1].cumsum()[::-1]/100,0.]
    d=1-A-B
    J0=(1-A)*np.logaddexp(0,-p/(1-A))
    J1=(1-B)*np.logaddexp(0,-(r+z)/(1-B))
    t=J1-(1-B)*np.logaddexp(-r/(1-B),-z/(1-B))
    return A,B,l,p+z,r,h,t,d,J0,J1,b
def init():
    return np.r_[small(FOCUS),0.,0.,-np.diff(REW)*100]
def un(v):
    A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
    return [A,B,h,l,p,r,0.],b
def reg(v,sc):
    A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
    return (log(2)+sc-J0-J1-(p+h)*d0)/(p+h+l+r)
def lscores(v,label):
    A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
    x=int(label)
    return reg(v,-(A+B)*np.logaddexp((-l*x-t*x)/(A+B),(-l*(1-x)-h-t*x)/(A+B))-b[0])
class Shift(Market):
    def __init__(self,name,v,M=0,**kw):
        self.vv=v.copy()
        ini,cv=un(v)
        super().__init__(name,ini,cv,1.,M,**kw)
        A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
        self.DJ=J0+J1-params(ini)[6]
        self.DT=t
        self.C=self.cm(v)
        self.factor=d**(d/(1+d))/(1+d)*np.exp(-self.C/(1+d))
        self.err=self.cost(v)/l
    def cm(self,v):
        A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
        dif=np.array([b[order_of(self.name,s,w)]-b[self.m] for s,w in self.se])
        return ((J0+J1)*self.sizes+p*self.wts+r*self.dist+dif-
                t*self.pc[(np.arange(self.n)[:,None])&self.mask])
    def cost(self,v):
        A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
        f=np.array(self.f)
        x=np.arange(2)[:,None]
        return l*(x^f)+h*x+t*f
    def klrow(self,j,x,y):
        v,cc=super().klrow(j,x,y)
        g=self.pairs[j][x]
        cc+=(self.DJ*self.M.bit_count()-self.DT*(self.M&g).bit_count())/3
        return v,cc
    def kl2(self,v,w):
        A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
        M=self.M
        if not M:return np.zeros((self.L,2,self.n))
        u,idx=project_word(M,self.n)
        u=u[idx]
        g=np.array(self.pairs)[:,:,None]&M
        q0=w['q0'][str(M)]
        q1=np.array([[w['q1'][f'{j},{x},{M}'] for x in (0,1)] for j in range(self.L)])
        return ((1-A)*(q0-LS(q0))[idx]+(1-B)*(q1-LS(q1,axis=-1,keepdims=True))[:,:,idx]+
                (J0+J1)*M.bit_count()+p*self.pc[u]+r*self.pc[g^u]-t*self.pc[g])/3
    def zs(self,w):
        z=w['z']
        z=np.stack([-np.logaddexp(0,z),-np.logaddexp(0,-z)],axis=-1)
        return np.einsum('iqyx,q->ixy',z[self.index],self.weights)
    def local(self,v,w,z):
        A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
        return self.cost(v)+A*z[:,:,-1:]+B*z[:,:,:-1]+self.kl2(v,w)-b[self.m]
    def v(self,raw=False):
        v=self.vv;w=self.witness()
        if raw:return reg(v,self.prog.X[self.c]-self.bon)
        A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
        D=w['D'];ts=w['t']
        lg=self.local(v,w,self.zs(w))
        powr=d/(1+d)*D*(D/((1+d)*ts*np.exp(self.C[np.array(self.pairs)])))**(1/d)
        return reg(v,((lg+D@self.hits.T).min(axis=2)-powr.sum(axis=2)).min()-ts.sum())
    def grad(self):
        pi=np.maximum(0,self.primal());pi/=pi.sum()
        pm=pi.sum(axis=2)
        ys=np.minimum(1,(pi@self.hits)/np.maximum(1.e-30,pm[:,:,None]))
        w=self.witness();z=self.zs(w)
        def fn(v):
            A,B,l,p,r,h,t,d,J0,J1,b=dec(v)
            co=(self.local(v,w,z)*pi).sum()
            mt=(w['t']*np.exp(self.cm(v)[np.array(self.pairs)])*ys**(1+d)*pm[:,:,None]).sum()-w['t'].sum()
            return reg(v,co+mt)
        return grad(fn,self.vv)
def grad(f,v):
    return np.array([(f(v+y)-f(v-y))/(2.e-5) for y in np.eye(len(v))*1.e-5])
def runone(v,k,m=0,tol=1.e-8,**kw):
    if k in ('0','1'):
        f=lambda v:lscores(v,k)
        return f(v),grad(f,v)
    o=Shift(k,v,m,**kw).solve(tol)
    return o.v(True),o.grad()
def report(v,kinds=None,tol=1.e-8,verbose=False,th=2.e-5):
    if not kinds:kinds=funcs()
    info={};scores={}
    print('v',list(map(float,v)),dec(v),flush=True)
    for k in kinds:
        print(k,end=' ',flush=True)
        for m in cases(k):
            if k in ('0','1'):
                z=lscores(v,k);g=grad(lambda v:lscores(v,k),v)
            else:
                order=None if k[:3]!='mux' else [1,2,0]
                o=Shift(k,v,m,order=order).solve(tol)
                z=o.v();g=o.grad()
                if k[:3]=='mux':
                    info[k,m]=dict(order=order,pairs=[a for a,w in zip(o.pairs,o.primal().sum(axis=(1,2))) if w>th])
            print('%d:%.8f'%(m,z),end=' ',flush=True)
            if verbose:print(g)
            scores[k,m]=z
        print(flush=True)
    return scores,info
def opt(v,keys,info={},tol=2.e-8,ftol=2.e-8,steps=40,verbose=1,custom=None):
    cnt=0;state=[None,None]
    def get(arg):
        nonlocal cnt
        if state[0] is not None and not np.any(state[0]!=arg):return state[1]
        cnt+=1
        arr=[runone(arg[:-1],k,m,tol,**info.get((k,m),{})) for k,m in keys]
        vals=np.array([s for s,g in arr])
        grads=np.stack([np.r_[g,-1.] for s,g in arr])
        if verbose>1 or (verbose and cnt%5==0):print('iter',cnt,arg,vals,flush=True)
        state[:]=[arg.copy(),(vals-arg[-1],grads)]
        return state[1]
    bd=[(.001,.2),(.01,.6),(.15,1.7),(1.1,2.1),(.6,2.8),(-.4,.7),(-.5,.7)]+[(0,1)]*3+[(.058,.067)]
    if custom:
        for j,x in custom.items():bd[j]=x
    res=minimize(lambda z:(-10*z[-1],np.r_[np.zeros(len(z)-1),-10.]),np.r_[v,.063],jac=True,method='SLSQP',
        constraints=dict(type='ineq',fun=lambda z:get(z)[0],jac=lambda z:get(z)[1]),bounds=bd,
        options=dict(maxiter=steps,ftol=ftol,disp=verbose>0))
    print('sol',json.dumps(list(res.x)),get(res.x)[0],flush=True)
    return res.x[:-1]
if __name__=='__main__':
    v=init()
    np.set_printoptions(precision=7)
    report(v,['0','1','P','AND','andnot'],verbose=True)
    v+=np.array([0,0,0,0,0,.02,.014,0,0,0])
    print('check',runone(v,'AND',1,tol=3.e-10),grad(lambda t:runone(t,'AND',1,tol=3.e-10)[0],v))
    keys=[('0',0),('1',0),('AND',1),('nand',1),('P',1),('not',1),('AND',0),('nand',0)]
    v=opt(v,keys)
    rep,info=report(v)
    print('worst',sorted(rep.items(),key=lambda a:a[1])[:10],flush=True)

