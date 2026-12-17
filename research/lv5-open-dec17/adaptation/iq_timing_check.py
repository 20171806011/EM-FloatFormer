from decimal import Decimal as D, getcontext
from itertools import product
import json
getcontext().prec=50
C=D("0.39894228040143267793994605993438186847585863116493")
def Phi(x):
 assert abs(x)<=4
 term=x;s=term
 for n in range(1,100):
  term*=-(x*x)/D(2*n)
  s+=term/D(2*n+1)
 return D(".5")+C*s
def late(mask,d):
 s=D(0)
 for j,l in product(range(2),repeat=2):
  a,b=[sum(w for x in range(4) for k,w in [(0,1-d),(3,d)]
       if ((x>>j)&1)==z and ((mask>>(x^k))&1)==l) for z in (0,1)]
  if a and b:
   t=(a/b).ln()/2
   s+=a*Phi(-1-t)+b*Phi(-1+t)
 return s/8
d=D(".04");p=Phi(D(-1));q=Phi(D(-4))
early=(q+p+d*(1-2*p))/2+q
genie=min(late(c,d) for c in range(16))
ahi=p+q
pad=D("1e-24")
assert early+pad<D(".0931") and genie-pad>D(".0960") and ahi+pad<D(".1587")
assert genie-early-2*pad>D(".002")
print(json.dumps(dict(p=str(p),pilot_and_old_error=str(q),early_low_upper=str(early),
  late_low_genie=str(genie),late_high_upper=str(ahi),early_high_genie="1/4",
  low_interval=[".039",".041"],high_interval=[".49",".5"],maps_tested=16),indent=2))

