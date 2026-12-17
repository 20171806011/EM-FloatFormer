from fractions import Fraction as F
from itertools import combinations,product
from functools import lru_cache
from math import comb,exp
import json
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def sets(n,k):return [sum(1<<i for i in s) for s in combinations(range(n),k)]
def formula(n,g,b,r):
  m=n-b
  return sum((F(C(m,h)*C(b,g-h),C(n,g))*F(C(min(m,r-g+h),h),C(m,h)) for h in range(g+1) if C(m,h) and C(b,g-h)),F(0))
def brute(n,g,b,r):
  R=sets(n,r)
  @lru_cache(None)
  def sol(f,exam,left):
    best=max(sum(s&~w==0 for s in f) for w in R)
    if left:
      for j in range(n):
        bit=1<<j
        if exam&bit:continue
        best=max(best,sum(sol(u, exam|bit,left-1) for u in [tuple(s for s in f if (s&bit)>0),tuple(s for s in f if (s&bit)==0)] if u))
    return best
  S=tuple(sets(n,g))
  return F(sol(S,0,b),len(S))
rows=[]
for n,r in product((4,5),(2,3)):
  row=[formula(n,2,b,r) for b in range(n+1)]
  assert row==[brute(n,2,b,r) for b in range(n+1)]
  rows.append(dict(n=n,r=r,values=list(map(str,row))))
def onepass():
  n=12;d=4;p=F(1,4);g=3
  bins=[15<<(i*d) for i in range(3)]
  signs=lambda s:tuple((s&u).bit_count()%2 for u in bins)
  def dist(s):
    w=s.bit_count();return p**w*(1-p)**(n-w)
  S=list(range(1<<n))
  Rs=sets(n,6)
  iid=F(0); fixed=0
  p0=sum(C(d,j)*p**j*(1-p)**(d-j) for j in [0,2,4])
  eta=min(C(d,2)*p*p*(1-p)**(d-2)/p0,d*p*(1-p)**(d-1)/(1-p0))
  for bit in (0,1):
    same=[s for s in range(16) if s.bit_count()%2==bit]
    for O in range(16):
      def wt(s): return p**s.bit_count()*(1-p)**(d-s.bit_count())
      assert sum(wt(s) for s in same if s&O)>=sum(map(wt,same))*eta*F(O.bit_count(),d)
  for y in product((0,1),repeat=3):
    grp=[s for s in S if signs(s)==y];W={s:dist(s) for s in grp}
    iid+=max(sum(W[s] for s in grp if s&~R==0) for R in Rs)
    fixed+=max(sum(s&~R==0 and s.bit_count()==g for s in grp) for R in Rs)
  assert float(iid)<=exp(-float(eta)*6/d)
  return dict(iid=str(iid),fixed=str(F(fixed,C(n,g))),eta=str(eta))
qt=[]
for q in (32,64,128,256):
  n=q*(q-1);g=q-1;r=n//2
  p=1/q; z=(1-2*p)**q
  eta=min(q*p*(1-p)**(q-1)/((1-z)/2), C(q,2)*p*p*(1-p)**(q-2)/((1+z)/2))
  from math import lgamma,log,log1p
  prob=exp(lgamma(n+1)-lgamma(g+1)-lgamma(n-g+1)+g*log(p)+(n-g)*log1p(-p))
  v=float(formula(n,g,n-r,r))
  if q>=128:assert abs(v-exp(-.5))<.03
  qt.append(dict(q=q,grant=v,installed_disjoint_upper=min(1,exp(-eta*(n-r)/q)/prob)))
assert qt[0]['installed_disjoint_upper']>qt[1]['installed_disjoint_upper']>qt[2]['installed_disjoint_upper']
print(json.dumps(dict(exact_membership=rows,small_partition=onepass(),qrows=qt),sort_keys=True))
