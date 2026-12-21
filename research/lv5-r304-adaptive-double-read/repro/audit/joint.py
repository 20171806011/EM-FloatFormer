"""探索寻找方向性对偶证书。浮点优化不参与不等式验算。"""
from opt import *
from scipy.special import xlogy
import sys
d0=.11002786443836
class Spec:
    def __init__(self,f):
        self.n=n=len(f)
        self.m=m=n.bit_length()-1
        self.x=np.arange(2)[:,None]
        self.y=Y=np.arange(n)
        self.err=(self.x!=np.array(f)[None,:]).astype(float)
        self.pc=pc=np.array([v.bit_count() for v in Y])
        self.cv=pc[Y[:,None]^Y[None,:]]
        self.f=f
    def seed(self,z):
        A,B,k,l,P,R,gamma=z
        if self.m==0: return []
        a,b=expit(-P/(1-A)),expit(-R/(1-B))
        opt,w=lp(self.f,A,B,a,b)
        w[-2:]+=self.m*w[-3]*(1-B)*np.log(1+np.exp(-R/(1-B)))+B*np.log(1+np.exp(-l/B))
        return w
    def val(self,glob,spec):
        A,B,k,l,P,R,gamma=glob
        d=1-A-B
        n=self.n;m=self.m
        a,b=expit(-P/(1-A)),expit(-R/(1-B))
        ha,hb=entropy(a),entropy(b)
        j=(1-A)*np.logaddexp(0,-P/(1-A))+(1-B)*np.logaddexp(0,-R/(1-B))
        tgt=(k+P)*(d0+gamma)+(l+R)*gamma+j-np.log(2)
        tg=np.array([-ha,-hb,d0+gamma,gamma,d0+gamma-a,gamma-b,k+P+l+R])
        if m==0:
            vals=-(k*self.x[:,0]+l*self.err[:,0])/(A+B)
            r=norm(vals)
            h=H(r)
            score=-(A+B)*L(vals)
            grad=np.array([-h,-h,r[1],r@self.err[:,0],0,0,0])
            return np.array([score-tgt]),(grad-tg)[None,:],np.empty((1,0))
        s=spec[:n];w=np.r_[0,spec[n:2*n-1]]; t=spec[-3];ks=spec[-2:]
        xx=(ks-k*np.arange(2))/A
        yy=w/t-P*self.pc
        xxw=norm(xx);yyw=norm(yy)
        score=-A*L(xx)-t*L(yy)+t*m*j
        grad=np.array([-H(xxw)-t*m*ha,-t*m*hb,xxw[1],0,t*(yyw@self.pc-m*a),-t*m*b,0])
        local=np.r_[np.zeros(n),-yyw[1:],-H(yyw)+P*(yyw@self.pc)+m*j,-xxw]
        v=-B*np.logaddexp(0,(1-2*self.x)*s/B)+l*self.err
        xr=-((v+w)[:,None,:]+t*R*self.cv[None,:,:])/(t*d)
        pr=norm(xr)
        E=H(pr)
        D=(pr*self.cv[None,:,:]).sum(axis=2)
        z=ks[:,None]-t*d*L(xr)
        grad1=np.zeros((2,n,7))
        grad1[:,:,0]=t*E
        grad1[:,:,1]=t*E-pr@entropy(expit(s/B))
        grad1[:,:,3]=(pr*self.err[:,None,:]).sum(axis=2)
        grad1[:,:,5]=t*D
        local1=np.zeros((2,n,2*n+2))
        local1[:,:,:n]=pr*(self.x-expit(s/B))[:,None,:]
        local1[:,:,n:2*n-1]=pr[:,:,1:]
        local1[:,:,-3]=-d*E+R*D
        local1[0,:,-2]=local1[1,:,-1]=1
        return np.r_[score-tgt,z.ravel()],np.vstack([grad-tg,grad1.reshape(2*n,7)]),np.vstack([local,local1.reshape(2*n,-1)])
def norm(v):
    p=np.exp(v-v.max(axis=-1,keepdims=True))
    return p/p.sum(axis=-1,keepdims=True)
def L(v):
    a=v.max(axis=-1)
    return a+np.log(np.exp(v-a[...,None]).sum(axis=-1))
def H(p): return -xlogy(p,p).sum(axis=-1)
def entropy(p): return -xlogy(p,p)-xlogy(1-p,1-p)
def start(A=.015,B=.2):
    h=np.log(1/a0-1)
    l=np.log(1/b0-1)
    return np.array([A,B,A*h,B*l,(1-A)*h,(1-B)*l,.0624])
def solve(names,ini=None,vals=None,verbose=0,ftol=2.e-12):
    if ini is None: ini=start()
    spec={k:Spec(funcs()[k]) for k in names}
    z=list(ini)
    bounds=[(.00001,.55),(.00001,.438),(-1,1.1),(.00001,1.8),(.3,3),(.3,5),(.05,.07)]
    cols={}
    for k,f in spec.items():
        w=f.seed(ini) if vals is None or k not in vals else vals[k]
        cols[k]=slice(len(z),len(z)+len(w))
        z+=list(w)
        if len(w):
            bounds+=[(None,None)]*(len(w)-3)+[(1e-6,15.)]+[(None,None)]*2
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
    def objective(z): return -10*z[6],np.r_[np.zeros(6),-10.,np.zeros(len(z)-7)]
    if verbose>1:
        from scipy.optimize._numdiff import approx_derivative
        comb=approx_derivative(lambda x:allc(x)[0],z,abs_step=1e-7)-allc(np.asarray(z))[1]
        print(abs(comb).max(),np.unravel_index(abs(comb).argmax(),comb.shape))
    o=minimize(objective,np.array(z),method='SLSQP',jac=True,bounds=bounds,
        constraints=[dict(type="ineq",fun=lambda z:allc(z)[0],jac=lambda z:allc(z)[1])],
        options=dict(maxiter=500,ftol=ftol,disp=verbose>0))
    if verbose: print(o.x[:7],o.message,'min_slack',allc(o.x)[0].min())
    return o.x[:7],{k:o.x[cols[k]] for k in spec}
def check(ini,vals,k):
    f=Spec(funcs()[k])
    if f.m==0: return f.val(ini,[])[0][0],[]
    z=vals[k].copy() if k in vals else f.seed(ini)
    # Fixed global. 
    def obj(z):
        v,g,s=f.val(ini,z)
        return -v[0],-s[0]
    def con(z):
        v,g,s=f.val(ini,z)
        return v[1:],s[1:]
    o=minimize(obj,z,method="SLSQP",jac=True,bounds=[(None,None)]*(len(z)-3)+[(1e-7,10.)]+[(None,None)]*2,
               constraints=[dict(type='ineq',fun=lambda z:con(z)[0],jac=lambda z:con(z)[1])],options=dict(maxiter=350,ftol=2e-12))
    z=o.x.copy()
    z[-2:]-=con(z)[0].reshape(2,f.n).min(axis=1)
    return -obj(z)[0],z

if __name__=='__main__':
    names=['P','AND','andnot','mux00','0','1']
    np.set_printoptions(precision=12)
    ini=None;vals={}
    for _ in range(4):
        ini,vals=solve(names,ini,vals,verbose=2)
        new=[]
        for k in funcs():
            s,z=check(ini,vals,k)
            print(k,'%.11f'%s, 't='+'%.7f'%z[-3] if len(z) else '',flush=True)
            if s < -1e-8 and k not in names: new.append(k)
            vals[k]=z
        if not new: break
        names+=new
    import json
    with open("joint.json","w") as f:
        json.dump(dict(glob=list(ini),certs={k:list(v) for k,v in vals.items()}),f,indent=2)

