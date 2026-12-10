"""Exact Gaussian-rational check separate from empirical DICHASUS packets."""
from fractions import Fraction as F
from itertools import product
import json

ONE=F(1),F(0)
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def inv(a):
    norm=a[0]**2+a[1]**2
    return a[0]/norm,-a[1]/norm
def div(a,b):return mul(a,inv(b))
def prod(xs):
    z=ONE
    for x in xs:z=mul(z,x)
    return z
def cube(h,a,t,k):
    ij=[(a,t,k),(a,t,0),(a,0,k),(0,t,k),(a,0,0),(0,t,0),(0,0,k),(0,0,0)]
    return div(prod(h[ij[i]] for i in (0,4,5,6)),prod(h[ij[i]] for i in (1,2,3,7)))
A,T,K=range(3),range(4),range(5)
ids=list(product(A,T,K))
for run in range(12):
    h={(a,t,k):(F(1+run+a+3*t),F(1+(k+t)**2,a+3)) for a,t,k in ids}
    g={(a,k):(F(2+a*(k+1)),F(1,k+1)) for a,k in product(A,K)}
    x={(t,k):(F(1+t*k),F(1+run+k,t+2)) for t,k in product(T,K)}
    b={(a,t):(F(2+t),F(-1-a*t)) for a,t in product(A,T)}
    y={(a,t,k):prod((h[a,t,k],g[a,k],x[t,k],b[a,t])) for a,t,k in ids}
    ratio={j:div(y[j],h[j]) for j in ids}
    for a,t,k in ids:
        assert cube(h,a,t,k)==cube(y,a,t,k)
        R=ratio
        assert R[a,t,k]==prod((R[a,0,k],div(R[0,t,k],R[0,0,k]),
                              div(mul(R[a,t,0],R[0,0,0]),mul(R[a,0,0],R[0,t,0]))))
flat={j:ONE for j in product(range(2),repeat=3)}
drift=dict(flat)
drift[1,1,1]=(-ONE[0],ONE[1])
assert cube(flat,1,1,1)==ONE
assert cube(drift,1,1,1)==(-ONE[0],ONE[1])
assert all(mul(v,inv(v))==ONE for v in drift.values())
assert all(drift[j]==ONE for j in drift if j[1]==0 or j[2]==0)
print(json.dumps({"exact_complex_cube_comparisons":len(ids)*12,"flat_target_phase_quarter_turn":0,
                  "alias_target_phase_quarter_turn":2,"one_anchor_same":True,
                  "all_old_times_same":True},indent=2,sort_keys=True))
