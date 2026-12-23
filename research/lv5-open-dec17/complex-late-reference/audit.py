from fractions import Fraction as F
from itertools import product
from math import erfc,sqrt,log2
import json

def cc(a=0,b=0):return (F(a),F(b))
def mul(z,w):return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def conj(z):return (z[0],-z[1])
def dot(r,x):return sum(mul(conj(u),v)[0] for u,v in zip(r,x))
def norm2(x):return sum(z[0]**2+z[1]**2 for z in x)
tau=F(1,4)
G=F(1,100)
def ans(x,rs,g=G):
    scores=[dot(r,x) for r in rs]
    above=[j for j,s in enumerate(scores) if s>=tau+g]
    if len(above)==1 and scores[1-above[0]]<=tau-g:return above[0]
    if all(s<=tau-g for s in scores):return "NO_MATCH"
    return "OUTSIDE_CONTRACT"

def coord(d,k,a):
    z=[cc() for _ in range(d)]
    i=1+k//2
    z[i]=cc(a,0) if k%2==0 else cc(0,a)
    return z

checks=0
for d in [2,3,7]:
    blank=[cc()]*d
    for k,s in product(range(2*(d-1)),(-1,1)):
        x0=coord(d,k,s*2*G);x1=coord(d,k,-s*2*G)
        x0[0]=x1[0]=cc(F(1,2))
        r0=coord(d,k,s*F(1,2));r1=coord(d,k,-s*F(1,2))
        r0[0]=r1[0]=cc(F(1,2))
        assert dot(r0,x0)==dot(r1,x1)==tau+G
        assert dot(r0,x1)==dot(r1,x0)==tau-G
        assert ans(x0,[r0,r1])==0 and ans(x1,[r0,r1])==1
        assert ans(x0,[r0,blank])==0 and ans(x1,[r0,blank])=="NO_MATCH"
        midpoint=[cc(F(1,2))]+blank[1:]
        for x in (x0,x1):
            diff=[(u[0]-v[0],u[1]-v[1]) for u,v in zip(x,midpoint)]
            assert norm2(diff)==(2*G)**2
        checks+=1

u0=cc(F(12,13),F(5,13));u1=conj(u0)
x0=[mul(cc(F(1,2)),u0),cc()];x1=[mul(cc(F(1,2)),u1),cc()]
assert [mul(conj(u0),z) for z in x0]==[mul(conj(u1),z) for z in x1]
rs=[[cc(F(13,24),F(1,2)),cc()],[cc(F(13,24),F(-1,2)),cc()]]
assert ans(x0,rs)==0 and ans(x1,rs)==1
assert norm2(rs[0])==norm2(rs[1])<1

x=[cc(F(3,10),F(2,5)),cc(F(1,4))]
r0=[cc(F(3,4)),cc(F(1,10)+4*G)]
r1=[cc(F(3,4)),cc(F(1,10)-4*G)]
mid=[cc(F(3,4)),cc(F(1,10))]
dummy=[cc(),cc()]
assert ans(x,[r0,dummy])==0 and ans(x,[r1,dummy])=="NO_MATCH"
assert dot(mid,x)==tau
assert norm2(x)==F(5,16) and norm2(r0)<1 and norm2(r1)<1

# Audit exact reachable endpoint errors for a conservative scalar precision contract.
# Compare against analytic vector error bound with B≤3/5, s+q≤γ/4, δ≤γ/4.
assert G/4+(G/4)*(F(3,5)+G/4)<G
res=[dict(sigma_over_gamma=k,error=erfc((2/k)/sqrt(2))/2) for k in [1,2,4]]
assert abs(res[1]["error"]-.1586552539)<1e-9
print(json.dumps(dict(payload_pair_checks=checks,phase_scores=list(map(str,[dot(r,x0) for r in rs])),
   reference_scores=list(map(str,[dot(r0,x),dot(r1,x)])),
   gaussian_two_point=res),indent=2))
