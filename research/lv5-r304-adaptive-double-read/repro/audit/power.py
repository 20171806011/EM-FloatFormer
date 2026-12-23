"""Local proof by comparing one conditioned assignment to global minimizing y-blocks."""
import joint as j
from joint import *
import json
_base=j.Spec
class Pow(_base):
    def seed(self,z):
        A,B,k,l,P,R,gamma=z
        if self.m==0: return []
        n=self.n;m=self.m
        d=1-A-B
        a,b=expit(-P/(1-A)),expit(-R/(1-B))
        J=(1-A)*np.logaddexp(0,-P/(1-A))+(1-B)*np.logaddexp(0,-R/(1-B))
        s=(self.err[0]-self.err[1])*l*.91
        t=.4
        h=t*np.exp(-P*self.pc-m*J-R*b*m+d*((m-self.pc)*np.log(1-a)+self.pc*np.log(a)))
        v=-B*np.logaddexp(0,(1-2*self.x)*s/B)+l*self.err
        Lh=np.log(h)+P*self.pc+m*J+np.log1p(d)+R*self.cv
        aa=np.full((2,n),-5.);bb=np.full((2,n),40.)
        for i in range(45):
            w=(aa+bb)*.5
            p=np.exp((np.log(np.maximum(1.e-30,w[:,:,None]-v[:,None,:]))-Lh)/d)
            big=p.sum(axis=2)>1
            aa=np.where(big,aa,w)
            bb=np.where(big,w,bb)
        win=w-d/(1+d)*(p*(w[:,:,None]-v[:,None,:])).sum(axis=2)
        return np.r_[s,h,w.ravel(),-win.min(axis=1)]
    def val(self,glob,spec):
        if self.m==0:
            if glob[0]+glob[1] > 0: return super().val(glob,spec)
        A,B,k,l,P,R,gamma=glob
        d=1-A-B
        n=self.n;m=self.m
        a,b=expit(-P/(1-A)),expit(-R/(1-B))
        ha,hb=entropy(a),entropy(b)
        J=(1-A)*np.logaddexp(0,-P/(1-A))+(1-B)*np.logaddexp(0,-R/(1-B))
        tgt=(k+P)*(d0+gamma)+(l+R)*gamma+J-np.log(2)
        tg=np.array([-ha,-hb,d0+gamma,gamma,d0+gamma-a,gamma-b,k+P+l+R])
        s=spec[:n];h=spec[n:2*n]; w=spec[2*n:-2].reshape(2,n);ks=spec[-2:]
        xx=(ks-k*np.arange(2))/A
        xxw=norm(xx)
        score=-A*L(xx)-h.sum()
        grad=np.array([-H(xxw),0,xxw[1],0,0,0,0])
        local=np.r_[np.zeros(n),-np.ones(n),np.zeros(2*n),-xxw]
        v=-B*np.logaddexp(0,(1-2*self.x)*s/B)+l*self.err
        Lh=np.log(h)+P*self.pc+m*J+np.log1p(d)+R*self.cv
        diff=np.maximum(0,w[:,:,None]-v[:,None,:])
        lp=(np.log(np.maximum(1.e-120,diff))-Lh)/d
        pr=np.exp(np.minimum(80,lp))*(diff>0)
        mb=pr*diff/(1+d)
        gb=mb.sum(axis=2)
        mp=(mb*lp).sum(axis=2)
        z=ks[:,None]+w-d*gb
        grad1=np.zeros((2,n,7))
        grad1[:,:,0]=-mp-m*ha*gb
        grad1[:,:,1]=-mp-m*hb*gb-pr@entropy(expit(s/B))
        grad1[:,:,3]=(pr*self.err[:,None,:]).sum(axis=2)
        grad1[:,:,4]=mb@(self.pc-m*a)
        grad1[:,:,5]=(mb*(self.cv-m*b)[None,:,:]).sum(axis=2)
        local1=np.zeros((2,n,4*n+2))
        local1[:,:,:n]=pr*(self.x-expit(s/B))[:,None,:]
        local1[:,:,n:2*n]=mb/h
        local1[:, :, 2*n:-2]=np.diag((1-pr.sum(axis=2)).ravel()).reshape(2,n,2*n)
        local1[0,:,-2]=local1[1,:,-1]=1
        return np.r_[score-tgt,z.ravel()],np.vstack([grad-tg,grad1.reshape(2*n,7)]),np.vstack([local,local1.reshape(2*n,-1)])
def solve(names,ini=None,vals=None,verbose=0,ftol=2.e-11,freeze=False,zero=True):
    if ini is None: ini=start()
    spec={k:Pow(funcs()[k]) for k in names}
    z=list(ini)
    bounds=[(.0001,.2),(.001,.65),((0.,0.) if zero else (-1.,1.)),(.0001,2.),(.3,3),(.3,5),(.05,.07)]
    if freeze:
        bounds=[(x,x) for x in ini[:6]]+[(.01,.09)]
    cols={}
    for k,f in spec.items():
        w=f.seed(ini) if vals is None or k not in vals else vals[k]
        cols[k]=slice(len(z),len(z)+len(w))
        z+=list(w)
        if len(w):
            bounds+=[(-3.,3.)]*f.n+[(1e-9,5.)]*f.n+[(-3.,5.)]*(2*f.n+2)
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
    def objective(z): return -2*z[6],np.r_[np.zeros(6),-2.,np.zeros(len(z)-7)]
    if verbose>1:
        from scipy.optimize._numdiff import approx_derivative
        comb=approx_derivative(lambda x:allc(x)[0],z,rel_step=1e-6)-allc(np.asarray(z))[1]
        print(abs(comb).max(),np.unravel_index(abs(comb).argmax(),comb.shape))
    o=minimize(objective,np.array(z),method='SLSQP',jac=True,bounds=bounds,
        constraints=[dict(type="ineq",fun=lambda z:allc(z)[0],jac=lambda z:allc(z)[1])],
        options=dict(maxiter=600,ftol=ftol,disp=verbose>0))
    if verbose: print(o.x[:7],o.message,'min_slack',allc(o.x)[0].min())
    return o.x[:7],{k:o.x[cols[k]] for k in spec}
def check(ini,vals,k,verbose=0):
    f=Pow(funcs()[k])
    if f.m==0: return f.val(ini,[])[0][0],[]
    _,d=solve([k],ini,vals,verbose,freeze=True)
    z=d[k].copy()
    z[-2:]-=f.val(ini,z)[0][1:].reshape(2,f.n).min(axis=1)
    return f.val(ini,z)[0][0],z

if __name__=='__main__':
    names=['AND','andnot','mux00','P','0']
    np.set_printoptions(precision=12)
    ini=start(.035,.25)
    ini[2]=0.
    vals={}
    classes=['0','P','AND','andnot','nor','xor','mux00','mux01']
    for k in classes:
        s,z=check(ini,vals,k)
        print('init',k,s,flush=True)
        vals[k]=z
    for _ in range(6):
        ini,vals=solve(names,ini,vals,verbose=2)
        new=[]
        for k in classes:
            s,z=check(ini,vals,k)
            print(k,'%.11f'%s, 't='+'%.7f'%sum(z[len(funcs()[k]):2*len(funcs()[k])]) if len(z) else '',flush=True)
            if s < -1e-8 and k not in names: new.append(k)
            vals[k]=z
        if not new: break
        names+=new
    with open("power.json","w") as f:
        json.dump(dict(glob=list(ini),certs={k:list(v) for k,v in vals.items()}),f,indent=2)

