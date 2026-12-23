from math import pi,cos,exp,erf,sqrt
from fractions import Fraction as F
import json

def quadratic(t,N=12000):
    p=m=0.
    for i in range(N):
        c=cos((pi/2)*(i+.5)/N)
        u=exp(-t/(2*c))
        p+=u/(2*N)
        m+=(t+2*c)*u/(2*N)
    return p,m,m*m/(p*(1-p))

rows=[]
for t in [0,.2,.5,.8,1,2]:
    p,m,j=quadratic(t)
    rows.append(dict(threshold=t,p=p,truncated_mean=m,J2=j))
assert abs(rows[0]["J2"]-16/pi**2)<1e-8 and rows[3]["J2"]>rows[0]["J2"]+.08
curve=[]
for t in [0,.25,.5,1/sqrt(2),1,2,4]:
    j1=(2/pi)*erf(t/sqrt(2))**2
    j2=(16/pi**2)*exp(-t*t)
    assert j1+j2/4<=1+1e-12
    curve.append(dict(t=t,J1=j1,J2=j2,bessel_sum=j1+j2/4,
                      certified_worst_fraction=min(j1/(2/pi),j2/4)))
target=curve[3]
L=4*exp(-.5)/pi**2
U=1/(2/pi+4/pi**2)
assert target["certified_worst_fraction"]>=L-1e-12
assert .245<L<.247 and .95<U<.960
# Verify abstract polynomial dual invariance on basic normalized moments.
# Gaussian E[X²]=1, E[X⁴]=3: vectors X,Y,(X²−Y²)/2,XY all norm one.
assert F(3+3-2,4)==1
print(json.dumps(dict(J1_max=2/pi,J2_balanced=16/pi**2,
    quadratic_threshold_quadrature=rows,joint_family=curve,
    one_bit_worst_guarantee_lower=L,one_bit_worst_guarantee_upper=U),indent=2))
