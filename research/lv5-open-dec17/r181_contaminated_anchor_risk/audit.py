from fractions import Fraction as F
from math import comb
import json
q=F(11,100); H=F(1,40); pi=F(17,50); eps=F(1,5)
p=[F(9,100),F(11,100)]
z=[(q-(1-H)*v)/H for v in p]
assert z==[F(89,100),F(11,100)]
def r(p):return (pi-2*p*p)/(2*(1-2*p))
def theta(p):return (pi-2*p*(1-p))/(1-2*p)**2
B=[(q-H)/(1-H),q/(1-H)]
T=[q-H,q+H]
assert B==[F(17,195),F(22,195)] and T==[F(17,200),F(27,200)]
assert all(0<=theta(v)<=F(1,2) for v in B+T)
assert r(p[0])<eps<r(p[1]) and p[1]<eps
assert r(B[1])<F(23,100) and p[1]<F(23,100) and B[1]>F(8,100)
def decide(I,e):
    a,b=I
    return ('ONE' if r(b)<=e else 'NO_COVERAGE' if b>e else
            'TWO_REQUIRED' if r(a)>e else 'TWO_CONSERVATIVE')
assert [decide(B,k) for k in [eps,F(23,100),F(8,100)]]==['TWO_CONSERVATIVE','ONE','NO_COVERAGE']
assert decide([q,q],eps)=='TWO_REQUIRED'
N=40;cap=N*H
u=F(1,50)
tail=sum(F(comb(N,j))*u**j*(1-u)**(N-j) for j in range(int(cap)+1,N+1))
assert tail==1-(1-u)**N-N*u*(1-u)**(N-1)
print(json.dumps(dict(huber_p=list(map(str,B)),replacement_p=list(map(str,T)),
    huber_risks=list(map(str,map(r,B))),replacement_risks=list(map(str,map(r,T))),
    common_report=str(q),iso_world_risks=list(map(str,map(r,p))),
    positive_eta=[decide(B,k) for k in [eps,F(23,100),F(8,100)]],
    uncontaminated=decide([q,q],eps),finite_coupling_tv_upper_decimal=round(float(tail),12)),indent=2))
