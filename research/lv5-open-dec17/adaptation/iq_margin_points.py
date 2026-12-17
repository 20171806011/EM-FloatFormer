from decimal import Decimal as D,getcontext
from itertools import product
import json
getcontext().prec=50
c=D("0.39894228040143267793994605993438186847585863116493")
def P(x):
 assert abs(x)<=4
 v=s=x
 for n in range(1,100):
  v*=-(x*x)/(2*n);s+=v/(2*n+1)
 return D(".5")+c*s
def check(A,d):
 A,d=D(A),D(d)
 p,q=P(-A),P(-4*A)
 E=(p+d*(1-2*p))/2+D("1.5")*q
 vals=[]
 for mask in range(16):
  z=0
  for i,l in product(range(2),repeat=2):
   a,b=[sum(w for x in range(4) for k,w in [(0,1-d),(3,d)] if (x>>i)&1==j and (mask>>(x^k))&1==l) for j in (0,1)]
   if a and b:
    t=(a/b).ln()/(2*A)
    z+=a*P(-A-t)+b*P(-A+t)
  vals.append(z/8)
 return dict(A=str(A),d=str(d),early=str(E),genie=str(min(vals)),low_gap=str(min(vals)-E),high_gap=str(D(".25")-p-q),
             optimal_masks=[i for i,z in enumerate(vals) if abs(z-min(vals))<D("1e-35")])
old,wide,bal=[check(*v) for v in [('1','.04'),('.7','.18'),('.8','.15')]]
pad=D("1e-24")
assert D(bal['low_gap'])-pad>D('.01428') and D(bal['high_gap'])-pad>D('.03745')
assert D(wide['low_gap'])-pad>D('.02343') and D(wide['high_gap'])-pad>D('.00548')
print(json.dumps(dict(old=old,low_grid_winner=wide,recommended=bal),indent=2))

