from fractions import Fraction as F
from itertools import product
from math import acos,asin,cos,sin,hypot,pi,log2,isclose
import json

def add(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return (a[0],-a[1])
def dot(r,x):
    z=(F(0),F(0))
    for a,b in zip(r,x):z=add(z,mul(conj(a),b))
    return z
def norm2(z):return z[0]**2+z[1]**2
def phase(v,p):return [mul(a,p) for a in v]
R=[(F(3,5),0),(0,F(4,5))]
S=[R[0],conj(R[1])]
X=[(F(4,5),0),(0,F(3,5))]
Y=[X[0],conj(X[1])]
assert norm2(dot(R,R))==norm2(dot(X,X))==1
ph=[(1,0),(-1,0),(0,1),(0,-1)]
tests=0
for px,p0,p1 in product(ph,repeat=3):
    assert [norm2(dot(phase(r,p),phase(X,px))) for r,p in ((R,p0),(S,p1))]==[F(24,25)**2,0]
    assert [norm2(dot(phase(r,p),phase(Y,px))) for r,p in ((R,p0),(S,p1))]==[0,F(24,25)**2]
    tests+=2
# A phase-sensitive quadrature is not determined by its S^1 orbit.
P=[(F(1),0),(0,0)]
U=phase(P,(0,1));V=phase(P,(0,-1))
assert phase(U,(0,-1))==phase(V,(0,1))==P
assert [dot(U,U)[0],dot(U,V)[0]]==[1,-1]
assert norm2(dot(U,U))==norm2(dot(U,V))==1

def v(t):return (cos(t),sin(t))
def sc(t,a):return tuple(a*x for x in v(t))
def distance(x,y):return hypot(x[0]-y[0],x[1]-y[1])

rows=[]
for g in [0.01,0.0625,0.125]:
    alpha=acos(.5+g); beta=acos(.5-g)
    m=(alpha+beta)/2; k=(beta-alpha)/2
    for ratio in [0,.5,1]:
        a=k*ratio;b=k-a
        obs=[sc(0,cos(a)),sc(m,cos(b)),sc(-m,cos(b))]
        alternatives=[(a,m-b,-m-b),(-a,m+b,-m+b)]
        for t,(x,r,s) in enumerate(alternatives):
            assert isclose(distance(v(x),obs[0]),sin(a),abs_tol=1e-12)
            for q,j in [(r,1),(s,2)]:
                assert isclose(distance(v(q),obs[j]),sin(b),abs_tol=1e-12)
            vals=[abs(cos(x-r)),abs(cos(x-s))]
            expected=[.5+g,.5-g] if t==0 else [.5-g,.5+g]
            assert all(isclose(o,e,abs_tol=1e-12) for o,e in zip(vals,expected))
            assert abs(cos(x-pi/2))<.5-g
    rows.append(dict(gamma=g,angle_gap_half=k,zero_ref_noise_raw_ceiling=sin(k)))
# Near-ceiling positive-slack packing witness at equal fixed ticket radii.
g=.04; alpha=acos(.5+g);beta=acos(.5-g)
m=(alpha+beta)/2;k=(beta-alpha)/2
a=.48*k;b=.49*k;slack=k-a-b
h=slack
for sign in [-1,1]:
    x=sign*(h+a)
    assert isclose(distance(v(x),sc(sign*h,cos(a))),sin(a),abs_tol=1e-12)
    r=m-sign*b
    assert isclose(abs(cos(x-r)),.5+sign*g,abs_tol=1e-12)
    assert isclose(distance(v(r),sc(m,cos(b))),sin(b),abs_tol=1e-12)
assert isclose(asin(sin(a))+asin(sin(b))+slack,k,abs_tol=1e-12)
print(json.dumps(dict(exact_independent_phase_checks=tests,signed_fixture=[1,-1],
   numerical_ceiling_cases=9,angular_ceiling=rows,near_ceiling_residual=slack,
   d3_cap_volume_exponent=4),indent=2))
