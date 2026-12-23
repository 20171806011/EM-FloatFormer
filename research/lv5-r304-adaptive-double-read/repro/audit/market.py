"""Support-restriction credits generate local KL budgets; numerical search only."""
import profiles as pf
from charge import *
from functools import lru_cache
def fees(ini):
    A,B,l,P,R,d,J,_=params(ini)
    gap=np.logaddexp(0,-P)+d*np.logaddexp(0,-R/d)-J
    u=np.array([expit(P),expit(-P)])
    return 1/(-np.log1p(np.expm1(-gap)/u))
@lru_cache(None)
def order_of(name,mask,w):
    f=funcs()[name];n=len(f)
    return sum(any((v&mask)==w and f[v]!=f[v^j] for v in range(n)) for j in (1<<k for k in range(n.bit_length()-1)) if j&mask==0)
def cp(ini,name,c,mask,w):
    return c[order_of(name,mask,w)]
def mc(ini,name,c):
    return c[len(funcs()[name]).bit_length()-1]
def fcredit(ini,classname,c):
    if isinstance(c,dict):return c[classname]
    return mc(ini,classname,c)
def marginal(ini,name,c,theta,M):
    m=len(funcs()[name]).bit_length()-1
    a=fees(ini)
    h=fcredit(ini,name,c)
    return np.array([theta/3*((M>>k)&1)+(1-theta)*sum(
        a[j]*(cp(ini,name,c,1<<k,j<<k)-h) for j in (0,1)) for k in range(m)])
def parts_of(prices):
    out={};h=0
    for x in sorted(set(prices)):
        mask=sum(1<<i for i,y in enumerate(prices) if y>=x)
        if x-h>1e-12:out[mask]=x-h
        h=x
    return out
class Market(Charge):
    def __init__(self,name,ini,c,theta=.4,M=0,**kw):
        self.credit=c
        self.th=theta
        super().__init__(name,ini,M=M,**kw)
        self.bon=fcredit(ini,name,c)
        self.incr=np.array([cp(ini,name,c,s,w)-self.bon for s,w in self.se])
        self.C+=self.incr
        d=params(ini)[5]
        self.factor*=np.exp(-self.incr/(1+d))
        self.prices=marginal(ini,name,c,theta,M)
        self.parts0=parts_of(self.prices)
        self.parts1=[self.parts0]*self.L
    def solve(self,tol=1e-8,verbose=0,solver='qdldl',imax=160):
        p=Cones()
        self.append(p)
        p.solve(tol=tol,verbose=verbose>1,solver=solver,imax=imax)
        if verbose:print(self.name,self.M,self.v(),p.o.status,p.o.solve_time,self.prices,flush=True)
        return self
    def v(self,raw=False):
        return value(self,raw)-self.bon/sum(self.ini[3:6])
    def sensitivity(self):
        w=self.witness()
        A,B,l,P,R,d,J,tgt=params(self.ini)
        p=self.primal();p/=p.sum()
        pm=p.sum(axis=2)
        ys=(p@self.hits)/np.maximum(pm[:,:,None],1.e-30)
        tm=w['t']*np.exp(self.C[np.array(self.pairs)])*ys**(1+d)*pm[:,:,None]
        tm=tm.sum(axis=(0,1))
        v0={}
        for mask in self.parts0:
            u,idx=project_word(mask,self.n)
            pg=np.array([p[:,:,idx==a].sum(axis=2) for a in range(len(u))])
            yy=pg.sum(axis=(1,2))
            t=J*mask.bit_count()+P*(yy@self.pc[u])+(1-A)*xlogy(yy,yy).sum()
            h=self.pc[(u[:,None,None]^np.array(self.pairs))&mask]
            t+=R*(pg*h).sum()+(1-B)*(xlogy(pg,pg).sum()-xlogy(pm,pm).sum())
            v0[mask]=t
        return tm,v0
def unpack(z):
    return full(z[:5]),np.r_[np.cumsum(z[5:8][::-1])[::-1]/100,0.],z[8]
def pack(ini,c,theta):
    return np.r_[small(ini),-np.diff(c)*100,theta]
def market_gradient(o):
    ini=o.ini;c=o.credit;theta=o.th
    tm,v0=o.sensitivity()
    grad=np.r_[o.gradient(),np.zeros(4)]
    def fixed(z):
        i,u,h=unpack(z)
        b=fcredit(i,o.name,u)
        dd=np.array([cp(i,o.name,u,s,w)-b for s,w in o.se])
        part=parts_of(marginal(i,o.name,u,h,o.M))
        return tm@dd-b+sum(x*v0.get(mask,0) for mask,x in part.items())
    z=pack(ini,c,theta)
    grad+=np.array([(fixed(z+dt)-fixed(z-dt))/(2.e-6) for dt in np.eye(len(z))*1e-6])
    obj=o.v(True)
    grad[2:5]-=obj
    return obj,grad/sum(ini[3:6])
def single(z,label,tol=2.e-8,op=None):
    ini,c,theta=unpack(z)
    k,M=label
    if k=='0':
        ct,g=constant(ini)
        score=sop(ini,k)[0]-c[0]/sum(ini[3:6])
        g[2:]-=score
        return score,np.r_[g,[-.01]*3,0]/sum(ini[3:6])
    o=Market(k,ini,c,theta,M,**(op or {})).solve(tol)
    return market_gradient(o)
def runmark(z,active,opts={},tol=8e-9,ftol=2.e-8,stp=50,v=1,custom_bounds=None):
    ix=0
    def cal(w):
        nonlocal ix
        ix+=1
        z=w[:-1]
        res=[single(z,x,tol,opts.get(x)) for x in active]
        val=np.array([x for x,y in res])
        j=np.stack([np.r_[y,-1] for x,y in res])
        if v>1 or v and ix%5==0:print('iter',ix,w,'vals',val,flush=True)
        return val-w[-1],j
    last=[None,None]
    def memo(z):
        if last[0] is None or np.max(abs(z-last[0]))>0:
            last[0]=z.copy();last[1]=cal(z)
        return last[1]
    bounds=[(.002,.10),(.03,.58),(.1,1.6),(1.2,2.),(1.1,2.9)]+[(.0,.6)]*3+[(0,1),(.06,.068)]
    if custom_bounds:
        for idx,b in custom_bounds.items():bounds[idx]=b
    o=minimize(lambda z:(-z[-1]*10,np.r_[np.zeros(len(z)-1),-10.]),np.r_[z,.063],method='SLSQP',jac=True,
        constraints=dict(type='ineq',fun=lambda z:memo(z)[0],jac=lambda z:memo(z)[1]),bounds=bounds,options=dict(maxiter=stp,ftol=ftol,disp=v>0))
    print('opt',json.dumps(list(o.x)),memo(o.x)[0],flush=True)
    return o.x[:-1]
def table(z,select=names[1:],tol=8e-9,opts={}):
    ini,c,theta=unpack(z)
    print('start',z,'fees',fees(ini),'credits',c,'constant',single(z,('0',0))[0],flush=True)
    out={};masks={}
    for k in select:
        print(k,end=' ',flush=True)
        for M in cases(k):
            o=Market(k,ini,c,theta,M,**opts.get((k,M),{})).solve(tol)
            print('%d:%.8f'%(M,o.v()),end=' ',flush=True)
            out[k,M]=o.v()
            if 'mux' in k:
                masks[k,M]=dict(pairs=[j for j,x in zip(o.pairs,o.primal().sum(axis=(1,2))) if x>2.e-5])
        print(flush=True)
    return out,masks
def check_grad(z,a):
    sc,gr=single(z,a,1e-9)
    gr2=np.array([(single(z+dt,a,1.e-9)[0]-single(z-dt,a,1.e-9)[0])/2.e-5 for dt in np.eye(len(z))*1.e-5])
    print(a,gr,gr2,flush=True)
if __name__=='__main__':
    np.set_printoptions(precision=8)
    ini=json.loads(open('profiles.out').read().strip().splitlines()[-1])
    z=pack(ini,[.001,.00045,.00012,0.],.4)
    check_grad(z,('AND',1))
    table(z,names[1:-2])
    active=[('0',0),('AND',0),('AND',1),('AND',3),('P',1),('andnot',1),('nor',3)]
    opts={}
    for i in range(3):
        z=runmark(z,active,opts,stp=30)
        scores,opts=table(z)
        new=[nm for nm,val in scores.items() if val<np.min([scores.get(a,1) for a in active])-1.e-6 and nm not in active]
        print('new',new,flush=True)
        if not new:break
        active+=new
    print('done',json.dumps(list(z)))

