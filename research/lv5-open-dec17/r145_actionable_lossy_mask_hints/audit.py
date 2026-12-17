from fractions import Fraction as F
from itertools import combinations
from math import comb
import json
def Ln(x,n=28):
    z=(x-1)/(x+1)
    lo=2*sum(z**(2*i+1)/F(2*i+1) for i in range(n))
    return lo,lo+2*z**(2*n+1)/F(2*n+1)/(1-z*z)
L2,U2=Ln(F(2))
def lg(x):
    n=0
    while x<1: x*=2;n-=1
    while x>=2: x/=2;n+=1
    a,b=Ln(x)
    return n+a/U2,n+b/L2
def r(x):
    if not x: return F(1),F(1)
    a,b=lg(x);c,d=lg(1-x)
    return 1+x*a+(1-x)*c,1+x*b+(1-x)*d
def plus(a,b,q=F(1,2),s=F(1)):
    return q*a[0]+s*b[0],q*a[1]+s*b[1]
x=F(1,10); y=F(1,4)
E0=plus(r(x),r(y))
G=(r(x)[0]-E0[1],r(x)[1]-E0[0])
L9,U9=lg(F(9))
lo,hi=L9*L2,U9*U2
nu=(4*G[0]/hi**2,4*G[1]/lo**2)
assert nu[0]>F(63615,10**6) and nu[1]<F(63616,10**6)
a=F(14142,10000)
assert a*a<2<F(14143,10000)**2
dual=1-F(1,4)-(lg(1+1/(2*a))[1]+lg(1+1/(8*a))[1])/2
feas=plus(r(F(15,100)),r(F(25,1000)),F(3,5),F(1,5))
assert F(3,5)*F(1,2)*F(15,100)+F(1,5)*F(25,1000)==F(1,20)
assert dual>F(4705,10000)>E0[1] and feas[1]<F(4004,10000)
n=20;k=n//2
NO=[(set(range(10))-set(a))|set(b) for a in combinations(range(10),3) for b in combinations(range(10,20),3)]
RE=[set(range(4))|set(b) for b in combinations(range(8,20),6)]
def posterior(gs):return [F(sum(i in s for s in gs),len(gs)) for i in range(n)]
P,Q=posterior(NO),posterior(RE)
assert P==[F(7,10)]*10+[F(3,10)]*10
assert Q==[F(1)]*4+[F(0)]*4+[F(1,2)]*12
assert sum(max(q,1-q) for q in P)/n==sum(max(q,1-q) for q in Q)/n==F(7,10)
assert (sum(p>0 for p in P),sum(p>0 for p in Q))==(20,16)
mi=[lg(F(comb(n,k),len(v))) for v in (NO,RE)]
e=F(1,500);yy=y-F(2,5)*e
upper=plus(r(x),r(yy)); lower=r(F(1,8))
assert upper[1]<lower[0] and ((1-e)*x+e/2+yy)/2==F(7,40)
def mid(a): return round(float(sum(a)/2),10)
print(json.dumps({'required_asymptotic_hint_MI_at_E0':mid(nu),
     'full_mask_archive_rate':mid(E0),'same_MAP_hamming_overlap':'7/10',
     'same_overlap_hint_fiber_cardinalities':[len(NO),len(RE)],
     'finite_20_hint_MI_bits':[mid(x) for x in mi],
     'flipped_hint_dual_lower_cert':round(float(dual),10),
     'revealed_hint_feasible_J_upper':round(float(feas[1]),10),
     'certified_marked_only_archive_counts':[20,16],
     'lossy_predictor_002_pooled_rate_upper':mid(upper),
     'no_hint_certified_pooled_lower':mid(lower),
     'strong_predictor_asymptotic_hint_MI':mid(r(e))},indent=2))
