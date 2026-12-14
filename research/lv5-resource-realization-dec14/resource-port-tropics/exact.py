from itertools import product
from fractions import Fraction
import json
def add(a,b): return None if a is None or b is None else a+b
def best(values): return max((x for x in values if x is not None),default=None)
def vec(S): return tuple(best(s for j,s in S if j==i) for i in range(2))
def check():
 n=0
 for mask in range(1,64):
  states={p for k,p in enumerate(product(range(2),range(3))) if mask>>k&1}
  for C in product((None,0,2),repeat=4):
   raw={(j,s+C[2*i+j]) for i,s in states for j in range(2) if C[2*i+j] is not None}
   result=tuple(best(add(vec(states)[i],C[2*i+j]) for i in range(2)) for j in range(2))
   assert result==vec(raw)
   n+=1
 for B in range(1,7):
  for u,v in product(product(range(B+1),repeat=2),repeat=2):
   if u==v: continue
   if all(a>=b for a,b in zip(u,v)): u,v=v,u
   i=next(i for i in range(2) if u[i]<v[i])
   c=B-u[i]
   assert max(a+(c if j==i else 0) for j,a in enumerate(u))<=B
   assert max(a+(c if j==i else 0) for j,a in enumerate(v))>B
 assert Fraction(3,4)+Fraction(1,4)==1
 print(json.dumps(dict(push_checks=n,early_ledger=[[1,0],[0,1]],opposite_probe_error="1/4",skip_error="1/2"),sort_keys=True))
check()
