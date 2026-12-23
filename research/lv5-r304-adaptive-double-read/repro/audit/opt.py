"""Explore local certificates for two-probe overlap. Not the trusted verifier."""
import numpy as np
from scipy.optimize import minimize
from scipy.special import logsumexp,expit
import itertools
import os
a0=.17240713777656
b0=.06237927333825
def funcs():
    fs = { '0':[0], '1':[1], 'P':[0,1], 'not':[1,0], 
          'AND':[0,0,0,1], 'andnot':[0,1,0,0], 'nor':[1,0,0,0],
          'or':[0,1,1,1], 'imp':[1,0,1,1], 'nand':[1,1,1,0], 
          'xor':[0,1,1,0], 'xnor':[1,0,0,1] }
    for p,q in itertools.product([0,1],repeat=2):
        fs['mux%d%d'%(p,q)]=[(i>>1&1)^p if i&1==0 else (i>>2&1)^q for i in range(8)]
    return fs
def lp(f,A,B,a=a0,b=b0,ini=None,eps=5e-13, verbose=0, extra=False):
    n=len(f)
    m=n.bit_length()-1
    us=np.arange(2)[:,None]
    f=np.asarray(f)[None,:]
    Y=np.arange(n)
    pc=np.array([i.bit_count() for i in Y])
    lq=np.log([1-a,a])
    lr=np.log(np.where(f==us,1-b,b))
    ly=(m-pc)*lq[0]+pc*lq[1]
    cv=pc[Y[:,None]^Y[None,:]]
    lg=cv*np.log(b)+(m-cv)*np.log(1-b)
    d=1-A-B
    if m==0:
        return -float((A+B)*logsumexp((A*lq+B*lr[:,0])/(A+B))),None
    assert d>0
    # Variables z = [s_k, w_1,..w_n-1, t,k0,k1] = B*logit H(1|y), t times log potential, t and epigraph.
    def parts(z):
        w=np.r_[0,z[n:2*n-1]]
        t=z[-3]
        k=z[-2:]
        return z[:n],w,t,k
    def obj(z):
        s,w,t,k=parts(z)
        ot=lq+k/A
        oh=(1-A)*ly+w/t
        oy=logsumexp(oh)
        ox=logsumexp(ot)
        M=np.exp(oh-oy)
        grad=np.r_[np.zeros(n),M[1:],oy-M@w/t,np.exp(ot-ox)]
        return (A*ox+t*oy),grad
    def con(z):
        s,w,t,k=parts(z)
        v=-(np.logaddexp(0,(1-2*us)*s/B)+lr)*B
        r=(1-B)/d*lg[None,:,:]-(v+w)[:,None,:]/(d*t)
        wn=logsumexp(r,axis=2)
        p=np.exp(r-wn[:,:,None])
        gv=np.einsum('igy,iy->ig',p,v+w)/t
        j=np.zeros((2,n,2*n+2))
        j[:,:,:n]=p*(us-expit(s/B))[:,None,:]
        j[:,:,n:2*n-1]=p[:,:,1:]
        j[:,:,-3]=-d*wn-gv
        j[0,:,-2]=j[1,:,-1]=1.
        return (k[:,None]-d*t*wn).ravel(),j.reshape(2*n,-1)
    if ini is None:
        z=np.zeros(2*n+2)
        z[:n]=B*(lr[1]-lr[0])
        z[-3]=.15
        z[-2:]=.2
    else:
        z=ini.copy()
    o=minimize(obj,z,method="SLSQP",jac=True,constraints=[dict(type="ineq",fun=lambda z:con(z)[0],jac=lambda z:con(z)[1])],
               bounds=[(None,None)]*(2*n-1)+[(1.e-8,3.)]+[(None,None)]*2,
               options=dict(maxiter=300,ftol=eps,disp=verbose>1))
    z=o.x.copy()
    z[-2:] -= con(z)[0].reshape(2,n).min(axis=1)
    result=-obj(z)[0]
    if verbose: print(result,o.message,z)
    return result,z
if __name__=="__main__":
    np.set_printoptions(precision=7)
    for A,B in [(.05,.4),(.2,.5),(.1,.8),(.03,.2),(.01,.3),(.15,.2),(.3,.3)]:
        print(A,B)
        for k,f in funcs().items():
            ans,z=lp(f,A,B)
            print('%7s %13.9f t=%.5f'%(k,ans,z[-3] if z is not None else 0))

