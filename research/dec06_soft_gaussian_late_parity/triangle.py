"""Numerical Gaussian triangle-risk equalizer, not a formal integration check."""
import json
from math import erfc, pi, sqrt
import numpy as np

def Q(x):
    return erfc(x/sqrt(2))/2

def stage(nodes):
    z,w=np.polynomial.legendre.leggauss(nodes)
    def low_event(a,l,mu,nu):
        # Standard deviation 1; integrate all u for which e^(-2 a u) < e^l.
        h=max(mu-12,-l/(2*a)); j=mu+12
        if h>=j:
            return 0.
        u=(z+1)*(j-h)/2+h
        # e^(-2 a u-l) < 1 at interior quadrature nodes.
        v=-(l+np.log(-np.expm1(-2*a*u-l)))/(2*a)
        density=np.exp(-.5*(u-mu)**2)/sqrt(2*pi)
        py=np.asarray([Q(x-nu) for x in v])
        return float(w@(density*py)*(j-h)/2)
    def solve(a):
        lo,hi=-100.,100.
        for _ in range(64):
            middle=(lo+hi)/2
            r0=1-low_event(a,middle,a,a)
            r1=low_event(a,middle,-a,a)
            if r0>r1:lo=middle
            else:hi=middle
        c=(lo+hi)/2
        r0,r1=1-low_event(a,c,a,a),low_event(a,c,-a,a)
        assert abs(r0-r1)<1.e-11
        return r1,c
    return solve

def run():
    low,hi=map(stage,(384,768))
    rows={}
    for a in (0.2,0.5,1.,1.2815515655446004,2.,3.):
        p=Q(a); full=2*p*(1-p); affine=Q(a/sqrt(2))
        r,c=hi(a); r_lo,_=low(a)
        assert abs(r-r_lo)<5.e-8
        assert p<=r<full and r<=affine
        rows[str(round(a,8))]={"p_one_sign":round(p,8),"triangle_unrestricted":round(r,8),
            "triangle_affine":round(affine,8),"square_unrestricted":round(full,8),
            "log_triangle_threshold":round(c,8),"quadrature_difference":round(abs(r-r_lo),10)}
    return dict(points=rows,quadrature_orders=[384,768],standard_normal_integration_span=12)
if __name__=="__main__":
    print(json.dumps(run(),sort_keys=True,indent=2))
