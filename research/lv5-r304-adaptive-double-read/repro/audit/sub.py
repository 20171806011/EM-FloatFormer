"""Raise variational bounds with simultaneous projections. Only final rational inequalities trusted."""
import power as pw
from power import *
from itertools import combinations
class Sub(Pow):
    def __init__(self,f):
        super().__init__(f)
        Y=self.y;pc=self.pc
        ls=[(s,y) for s in range(1,self.n-1) for y in Y if (y&s)==y]
        self.tot=o=len(ls)
        if o:
            self.Hit=np.asarray([(Y&s)==y for s,y in ls],dtype=float)
            self.Card=np.asarray([pc[s] for s,y in ls],dtype=float)
            self.Wt=np.asarray([pc[y] for s,y in ls],dtype=float)
            self.Dist=np.asarray([pc[(Y&s)^y] for s,y in ls]).T
    def seed(self,z):
        w=super().seed(z)
        return np.r_[w,np.zeros(self.tot)]
    def val(self,glob,spec,provide=False):
        if self.m==0: return super().val(glob,spec)
        A,B,k,l,P,R,gamma=glob
        d=1-A-B
        n=self.n;m=self.m
        a,b=expit(-P/(1-A)),expit(-R/(1-B))
        ha,hb=entropy(a),entropy(b)
        J=(1-A)*np.logaddexp(0,-P/(1-A))+(1-B)*np.logaddexp(0,-R/(1-B))
        tgt=(k+P)*(d0+gamma)+(l+R)*gamma+J-np.log(2)
        tg=np.array([-ha,-hb,d0+gamma,gamma,d0+gamma-a,gamma-b,k+P+l+R])
        s=spec[:n];h=spec[n:2*n]; w=spec[2*n:4*n].reshape(2,n);ks=spec[4*n:4*n+2]
        o=self.tot
        hs=spec[4*n+2:]
        xx=(ks-k*np.arange(2))/A
        xxw=norm(xx)
        score=-A*L(xx)-h.sum()-hs.sum()
        grad=np.array([-H(xxw),0,xxw[1],0,0,0,0])
        local=np.r_[np.zeros(n),-np.ones(n),np.zeros(2*n),-xxw,-np.ones(o)]
        v=-B*np.logaddexp(0,(1-2*self.x)*s/B)+l*self.err
        Lh=np.log(h)+P*self.pc+m*J+np.log1p(d)+R*self.cv
        if o:
            rr=self.rr
            Or=self.Card;W=self.Wt;E=self.Dist
            lr=np.log(np.maximum(rr,1.e-100))
            H0=np.exp((W*P+Or*J+E*R)[None,:,:]+d*lr)
            W0=hs*H0
            add=(1+d)*(W0@self.Hit)
            sub=d*(W0*rr).sum(axis=2)
        else:
            add=sub=0.
        diff=np.maximum(0,w[:,:,None]-v[:,None,:]-add)
        lp=(np.log(np.maximum(1.e-120,diff))-Lh)/d
        pr=np.exp(np.minimum(80,lp))*(diff>0)
        mb=pr*diff/(1+d)
        gb=mb.sum(axis=2)
        mp=(mb*lp).sum(axis=2)
        z=ks[:,None]+w-d*gb-sub
        if provide: return pr,z
        grad1=np.zeros((2,n,7))
        grad1[:,:,0]=-mp-m*ha*gb
        grad1[:,:,1]=-mp-m*hb*gb-pr@entropy(expit(s/B))
        grad1[:,:,3]=(pr*self.err[:,None,:]).sum(axis=2)
        grad1[:,:,4]=mb@(self.pc-m*a)
        grad1[:,:,5]=(mb*(self.cv-m*b)[None,:,:]).sum(axis=2)
        local1=np.zeros((2,n,4*n+2+o))
        local1[:,:,:n]=pr*(self.x-expit(s/B))[:,None,:]
        local1[:,:,n:2*n]=mb/h
        local1[:, :, 2*n:4*n]=np.diag((1-pr.sum(axis=2)).ravel()).reshape(2,n,2*n)
        local1[0,:,4*n]=local1[1,:,4*n+1]=1
        if o:
            ss=pr@self.Hit.T
            L0=(1+d)*ss-d*rr
            M0=W0*L0
            der=(W0*(ss-rr+L0*lr)).sum(axis=2)
            grad1[:,:,0]-=der+ha*(M0@Or)
            grad1[:,:,1]-=der+hb*(M0@Or)
            grad1[:,:,4]+=M0@(W-a*Or)
            grad1[:,:,5]+=(M0*(E-b*Or)[None,:,:]).sum(axis=2)
            local1[:,:,4*n+2:]=L0*H0
        return np.r_[score-tgt,z.ravel()],np.vstack([grad-tg,grad1.reshape(2*n,7)]),np.vstack([local,local1.reshape(2*n,-1)])
    def improve(self,ini,z,lr=.25):
        if self.tot:
            n=self.n
            pr,q=self.val(ini,z,True)
            p=pr/np.maximum(1e-15,pr.sum(axis=2,keepdims=True))
            pn=p@self.Hit.T
            self.rr=np.maximum(1.e-10,pn*lr+(1-lr)*self.rr)
    def recalc(self,ini,z):
        n=self.n
        if self.m==0: return self.val(ini,z)[0][0]
        pr,q=self.val(ini,z,True)
        z[4*n:4*n+2]-=q.min(axis=1)
        return self.val(ini,z)[0][0]
    def bounds(self):
        return [(-4.,4.)]*self.n+[(1.e-10,9.)]*self.n+[(-3.,9.)]*(2*self.n+2)+[(0.,4.)]*self.tot if self.m else []
def solve_sub(spec,ini,vals,verbose=0,ftol=2.e-10,freeze=False,zero=True,imax=300,custom=None):
    z=list(ini)
    bounds=[(.0001,.2),(.001,.68),((0.,0.) if zero else (-1.,1.)),(.0001,2.),(.3,3),(.3,5),(.05,.07)]
    if freeze:
        bounds=[(x,x) for x in ini[:6]]+[(.002,.15)]
    if custom: bounds=custom
    cols={}
    for k,f in spec.items():
        w=vals[k]
        cols[k]=slice(len(z),len(z)+len(w))
        z+=list(w)
        bounds+=f.bounds()
    def allc(z):
        cs=[]
        js=[]
        for k,f in spec.items():
            v,g,s=f.val(z[:7],z[cols[k]])
            j=np.zeros((len(v),len(z)))
            j[:,:7]=g
            j[:,cols[k]]=s
            cs.append(v);js.append(j)
        return np.concatenate(cs),np.vstack(js)
    def objective(z): return -3*z[6],np.r_[np.zeros(6),-3.,np.zeros(len(z)-7)]
    if verbose>1:
        from scipy.optimize._numdiff import approx_derivative
        comb=approx_derivative(lambda x:allc(x)[0],z,rel_step=1e-6)-allc(np.asarray(z))[1]
        print(abs(comb).max(),np.unravel_index(abs(comb).argmax(),comb.shape))
    o=minimize(objective,np.array(z),method='SLSQP',jac=True,bounds=bounds,
        constraints=[dict(type="ineq",fun=lambda z:allc(z)[0],jac=lambda z:allc(z)[1])],
        options=dict(maxiter=imax,ftol=ftol,disp=verbose>0))
    if verbose: print(o.x[:7],o.message,'min_slack',allc(o.x)[0].min())
    return o.x[:7],{k:o.x[cols[k]] for k in spec}
def load0(path='power.json',cls=Sub):
    r=json.load(open(path))
    ini=np.array(r['glob'])
    spec={k:cls(funcs()[k]) for k in r['certs']}
    vals={k:np.array(w) for k,w in r['certs'].items()}
    for k,f in spec.items():
        if f.tot:
            if 'rr' in r:
                f.rr=np.array(r['rr'][k])
            else:
                vals[k]=np.r_[vals[k],np.zeros(f.tot)]
                f.rr=np.full((2,f.n,f.tot),.3)
                f.improve(ini,vals[k],lr=1.)
    return ini,vals,spec
def save(path,ini,vals,spec):
    with open(path,'w') as f:
        json.dump(dict(glob=list(ini),certs={k:list(v) for k,v in vals.items()},rr={k:q.rr.tolist() for k,q in spec.items() if q.tot}),f,indent=1)
def do(ini,vals,spec,path='sub.json',names=['AND','mux00'],niter=18):
    for i in range(niter):
        ini,w=solve_sub({k:spec[k] for k in names},ini,vals,verbose=1 if i in [0,niter-1] else 0,ftol=(3e-10 if i<niter-1 else 1e-12),imax=160)
        vals.update(w)
        mm=1.
        for k,f in spec.items():
            s=f.recalc(ini,vals[k])
            if k not in names and (s < -1e-6 or i==niter-1):
                _,c=solve_sub({k:f},ini,vals,freeze=True,imax=85)
                vals.update(c)
                s=f.recalc(ini,vals[k])
                if s < -1e-6:
                    names.append(k)
            if i in [0,niter-1]: print(k,s,'t=',vals[k][4*f.n+2:])
            if i < niter-1: f.improve(ini,vals[k],lr=.35)
            mm=min(s,mm)
        print(i,ini,mm,names,flush=True)
        save(path,ini,vals,spec)
    return ini,vals,spec
if __name__=='__main__':
    np.set_printoptions(precision=10)
    do(*load0(),niter=12)

