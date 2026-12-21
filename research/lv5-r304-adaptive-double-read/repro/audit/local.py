"""Floating experiments, cluster entropy."""
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp as LS
from opt import funcs
from joint import entropy, H
q=.452635694307432
r=.283617917258345
a=-np.log(q);b=-np.log(r)
c=np.log(1+q*q+2*q*r*r)/2
def loc(f,m,w,A,dual=None):
    n=1<<m
    k=len(f);s=k.bit_length()-1
    y=np.arange(k)
    x=np.arange(n)
    wt=np.array([i.bit_count() for i in range(max(k,n))])
    t=1-A;u=A*w
    E=a*wt[x,None]+w*a*wt[y][None,:]+b*wt[x[:,None]^np.array(f)[None,:]]
    D=b*w*wt[y[:,None]^y[None,:]]
    rat=t+u
    l=wt[x][:,None]
    def obj(z):
        z=z.reshape(n,k,k)
        p=z.sum(axis=1)
        xx=p.sum(axis=1,keepdims=True)
        yy=p.sum(axis=0)
        gg=z.sum(axis=2,keepdims=True)
        lg=lambda a:np.log(np.maximum(a,1e-50))
        der=(A*lg(xx)+t*lg(p/yy)+w*t*lg(yy)+E)[:,None,:]+D[None,:,:]+u*lg(z/gg)
        return (der*z).sum(),der.ravel()
    z=np.exp(-E[:,None,:]-D[None,:,:])
    z/=z.sum()
    o=minimize(obj,z.ravel(),method='SLSQP',jac=True,bounds=[(1e-16,1)]*z.size,
               constraints=dict(type='eq',fun=lambda z:z.sum()-1,jac=lambda z:np.ones_like(z)),options=dict(ftol=2e-10,maxiter=250))
    return -o.fun-(m+w*s)*c,o.x.reshape(n,k,k),o.message
if __name__=='__main__':
    for f in ['P','AND','andnot','or','xor','mux00']:
        t=funcs()[f]
        w=1/(len(t).bit_length()-1)
        print(f,*('%.7f'%loc(t,1,w,A)[0] for A in [.15,.3,.5,.65,.73,.8,.95]))

