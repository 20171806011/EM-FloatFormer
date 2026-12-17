from math import sin,cos,pi,sqrt,exp,erfc,hypot,isclose
from cmath import exp as cexp
import json

def Phi(x):return erfc(-x/sqrt(2))/2
def fixed(K,W,d):
    e=sum(W); k0=min(K)
    moments=sum(w*cexp(2j*pi*(k-k0)*d) for k,w in zip(K,W))
    return 2*(e-abs(moments))
def weightedvar(K,W):
    e=sum(W);use=[k-min(K) for k in K]
    center=sum(w*k for k,w in zip(use,W))/e
    return sum(w*(k-center)**2 for k,w in zip(use,W))/e
def mixerr(C,S):
    # Conditional error P[Re(U*V)<0|U]; deterministic midpoint quadrature.
    step=.06
    total=0.0
    for i in range(280):
        z1=-8.4+(i+.5)*step
        for j in range(280):
            z2=-8.4+(j+.5)*step
            u1=C+z1
            c=u1/hypot(u1,z2)
            total+=exp(-(z1*z1+z2*z2)/2)/(2*pi)*step*step*Phi(-S*c)
    return total

checks=0; ratios=[];L=12
for K,W in [([11,13,23],[2,4,3]),([0,2,12],[5,1,2]),([6,18],[2,2]),([123],[9])]:
    d=1e-5;B=fixed(K,W,d)
    assert abs(B-fixed([k+100000 for k in K],W,d))<1e-12
    Freq=weightedvar(K,W)
    if Freq:
        v=4*pi*pi*sum(W)*Freq*d*d
        assert abs(B/v-1)<1e-5
        ratios.append(B/v)
    else:assert B==0
    checks+=1
rows=[]
for u in [.5,.25,.125,.03125,.0078125]:
    d=u/L
    e=(1.5/sin(pi*u/2))**2
    assert isclose(fixed([-6,6],[e/2,e/2],d),4*e*sin(pi*u/2)**2,rel_tol=1e-10)
    C=sqrt(e)*cos(pi*u/2);S=sqrt(e)*sin(pi*u/2)
    err=mixerr(C,S)
    lower=Phi(-S);upper=Phi(-sqrt(3)*S/2)+exp(-C*C/8)
    assert lower-1e-8<=err<=upper+1e-8
    rows.append(dict(Ldelta=u,E_over_sigma2=e,oracle_error=lower,
         invariant_error_numerical=err,comparison_upper=upper))
assert rows[-1]["invariant_error_numerical"]-rows[-1]["oracle_error"]<1e-5
print(json.dumps(dict(variance_fixtures=checks,variance_ratios=ratios,
   numeric_endpoint_integrals=rows,single_unknown_phase_distance=0),indent=2))
