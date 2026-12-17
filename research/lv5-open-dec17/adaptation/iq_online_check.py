from fractions import Fraction as F
from itertools import product
from math import erfc,sqrt
import json
def xor(*pairs):
 out=0
 for bits in product((0,1),repeat=len(pairs)):
  z=1
  for b,p in zip(bits,pairs):z*=p if b else 1-p
  if sum(bits)%2:out+=z
 return out
def formulas(p,q,d):
 e=xor(p,q);g=1-2*e;a=xor(q,q)
 old=q; new=p
 # Early payload is X xor old-noise xor pilot-noise.
 # Masking with known pilot sign restores raw old-noise alone.
 ev=err=0
 for h,dr,v,w,z in product(range(2),repeat=5):
  m=F(1,2)
  for b,r in [(dr,d),(v,old),(w,new),(z,q)]:m*=r if b else (1-r)
  ev+=m*(h and (dr^v^w))
  err+=m*((v^z) if h else (dr^w^z))
 assert ev==(e+g*d)/2 and err==(a+e+g*d)/2
 return a,e,(e-a)/g
for d in [F(0),F(1,25),F(1,2),F(1,5)]:
 formulas(F(3,20),F(1,30000),d)
p=erfc(1/sqrt(2))/2;q=erfc(4/sqrt(2))/2
a=2*q*(1-q);e=p+q-2*p*q;g=1-2*e
cross=(e-a)/g
assert .2323<cross<.2325
eta=F(1,3); steps=8; checks=0
for word in product((0,1),repeat=steps):
 u=F(1,2); s=0
 for d in word:
  v=F(d)-F(1,4)
  s+=u*v
  u=min(1,max(0,u-eta*v))
 for j in (0,1):
  assert s-j*(sum(word)-F(steps,4)) <= F(1,2)/eta+eta*sum((F(d)-F(1,4))**2 for d in word)/2
  checks+=1
print(json.dumps(dict(p=p,q=q,threshold=cross,threshold_bracket=[".2323",".2325"],sign_table_rows=128,projection_inequalities=checks),indent=2))

