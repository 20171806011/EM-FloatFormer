from math import cos,sin,pi,exp,sqrt,log1p,factorial
import json

def h(x):
    # I0(sqrt(x)); x stays bounded in this quadrature.
    t=1.;out=t
    for k in range(1,20):
        t*=x/(4*k*k)
        out+=t
    return out

def carrier_gap(a,b,omega):
    E=a+b; d=4*a*b*sin(omega/2)**2
    s=E**2;t=max(0,s-d)
    return 2*d*sum(sum(s**i*t**(j-1-i) for i in range(j))/(4**j*factorial(j)**2)
                   for j in range(1,15))

def kl_numeric(a,b,omega):
    e=a+b
    R=64;P=48;step=16/R;out=0.
    cs=[(cos(2*pi*(i+.5)/P),cos(2*pi*(i+.5)/P+omega)) for i in range(P)]
    for i in range(R):
        x=(i+.5)*step
        for j in range(R):
            y=(j+.5)*step
            a0=2*(a*x+b*y);d=4*sqrt(a*b*x*y)
            weight=exp(-x-y)*step*step/P
            for ct,st in cs:
                u=exp(-e/2)*h(a0+d*ct); v=exp(-e/2)*h(a0+d*st)
                q=(u-v)/v
                f=(.5-q/6+q*q/12) if abs(q)<1e-4 else ((1+q)*log1p(q)-q)/(q*q)
                out+=weight*v*q*q*f
    return out

rows=[]
for e,split,omega in [(.25,.5,.7),(.0625,.5,.7),(.00390625,.5,.7),
                       (.00390625,.1,.007),(.00390625,.5,.007)]:
    a=e*split;b=e-a
    lead=a*b*sin(omega/2)**2
    g=carrier_gap(a,b,omega)
    kl=kl_numeric(a,b,omega)
    assert 1<=g/(2*lead)<1.02
    assert .88<kl/lead<1.04
    rows.append(dict(e=e,split=split,phase_gap=omega,l2_ratio=g/(2*lead),
                     kl_ratio_numerical=kl/lead))
assert all(abs(z["kl_ratio_numerical"]-1)<.01 for z in rows[-3:])
assert carrier_gap(.25,0,.5)==0
assert [sum([4**2,4**2,1]),sum([3**2]*3)]==[33,27]
print(json.dumps(dict(quadrature_rows=rows,one_endpoint_gap=0,
   allocation_fixture=dict(full_then_remainder_squares=33,equal_three_squares=27)),indent=2))
