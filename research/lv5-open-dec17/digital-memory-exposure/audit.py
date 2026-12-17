from math import erf,exp,sqrt,cos,sin,pi,log1p
from fractions import Fraction as F
import json

def norm_cdf(t):return (1+erf(t/sqrt(2)))/2
def binary_objective(t):
    p=norm_cdf(t)
    return exp(-t*t)/(2*pi*p*(1-p))
thresholds=[(x,binary_objective(x)) for x in [0,.25,.5,1,2,3]]
assert abs(thresholds[0][1]-2/pi)<1e-15
assert all(j<2/pi for _,j in thresholds[1:])

# Symmetric sector angular integrals, moments of radius under baseline.
# E|U|^2=2; Re exp(2i phi) integrated over two intervals of length pi/2.
sector_integral=(sin(pi/2)-sin(-pi/2))  # both intervals together
conditional_harmonic=2*sector_integral/pi
assert abs(conditional_harmonic-4/pi)<1e-15
# Finite midpoint quadrature of the true compressed one-bit likelihood.
def kl_sign(a,b,gap):
    T=40;P=36;R=72;step=16/R
    ph=[2*pi*(j+.5)/T for j in range(T)]
    yes=[norm_cdf(sqrt(a)*cos(t)) for t in ph]
    angle_rows=[]
    for j in range(P):
        ψ=2*pi*(j+.5)/P
        angle_rows.append([(cos(ψ-t),cos(ψ-t-gap),q) for t,q in zip(ph,yes)])
    total=0
    for r in range(R):
        u=(r+.5)*step
        x=sqrt(2*b*u)
        g=exp(-u)*step/P
        for cs in angle_rows:
            p=2*exp(-b/2)*sum(q*exp(x*c) for c,_,q in cs)/T
            q=2*exp(-b/2)*sum(v*exp(x*d) for _,d,v in cs)/T
            δ=(p-q)/q
            f=(.5-δ/6+δ*δ/12) if abs(δ)<1e-4 else (
              ((1+δ)*log1p(δ)-δ)/(δ*δ))
            total+=g*q*δ*δ*f
    return total
rows=[]
for a,b,w in [(0.0625,0.0625,.8),(.0078125,.0078125,.8),(.00390625,.0078125,.04)]:
    leading=a*b*sin(w/2)**2/pi
    got=kl_sign(a,b,w)
    assert .93<got/leading<1.04
    rows.append(dict(a=a,b=b,omega=w,kl_numerical=got,leading=leading,ratio=got/leading))
# Squared conditional means and exact factors in the projected likelihood.
# The ratio of quartic coefficients sector-vs-full-sign-coupled is J2/8.
j2=conditional_harmonic**2
assert abs(j2/8-2/(pi*pi))<1e-14
print(json.dumps(dict(threshold_objective=thresholds,J_B1=2/pi,
    retained_leading_fraction=1/pi,J_antipodal=0,J2_antipodal=j2,
    numerical_compressed_KL=rows),indent=2))
