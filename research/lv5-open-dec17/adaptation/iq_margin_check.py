from itertools import product
from math import log,erfc,sqrt
import json
P=lambda x:erfc(-x/sqrt(2))/2
def bayes(A,d,mask):
 ans=0
 for i,l in product(range(2),repeat=2):
  a,b=[sum(w for x in range(4) for k,w in [(0,1-d),(3,d)] if (x>>i)&1==j and (mask>>(x^k))&1==l) for j in (0,1)]
  if a and b:
   t=log(a/b)/(2*A)
   ans+=a*P(-A-t)+b*P(-A+t)
 return ans/8
def row(A,d):
 p,q=P(-A),P(-4*A)
 early=(p+d*(1-2*p))/2+1.5*q
 genie=min(bayes(A,d,m) for m in range(16))
 return dict(A=A,d=d,early=early,genie=genie,low_gap=genie-early,late_high=p+q,high_gap=.25-p-q)
grid=[row(A,d) for A,d in product([.60,.70,.80,.90,1,1.05,1.10,1.20,1.30,1.40,1.50,1.60,1.80,2.00],[.02,.03,.04,.05,.06,.08,.10,.12,.15,.18])]
win=max((x for x in grid if x['high_gap']>0),key=lambda x:x['low_gap'])
print(json.dumps(dict(old=row(1,.04),winner=win,grid=grid),indent=2))

