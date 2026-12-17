from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter
import json
def dot(a,b):return (a&b).bit_count()&1
def mul(a,b):
 z=0
 while b:
  if b&1:z^=a
  b>>=1;a<<=1
  if a&8:a^=11
 return z
def wc(k):
 W=[w for w in range(1,8) if not(w&((1<<k)-1))]
 return max(sum(len({(A[x],dot(w,x)) for x in range(8)}) for w in W)
       for A in product(range(4),repeat=8)),len(W)
def certificates():
 checks=0
 for n in range(1,8):
  for W in combinations(range(1,8),n):
   anchor=W[0];D={anchor}
   for w in W:D|={v^w^anchor for v in D}
   assert (0 not in D)==any(all(dot(w,v)==1 for w in W) for v in range(8))
   checks+=1
 return checks
out={}
for k in range(3):
 v,N=wc(k)
 err=F(N,7)*(1-F(v,8*N))
 assert err==F((1<<(2-k))-1,14)
 for w,x in product(range(1,8),range(8)):
  success=F(0)
  for a in range(1,8):
   image=mul(w,a)
   h=next((1<<i for i in range(k) if image&(1<<i)),1<<k)
   # Physical kernel vector after applying transpose of multiplication.
   z=sum(dot(h,mul(1<<i,a))<<i for i in range(3))
   assert dot(w,z)==dot(image,h)
   fibre={x,x^z}
   count=sum(dot(w,u)==dot(w,x) for u in fibre)
   success+=F(1,count*7)
  assert 1-success==err
 out[k]=dict(avg_and_paid_worst_error=str(err),zero_leaf_optimal_correct=v,zero_leaf_worlds=N)
print(json.dumps(dict(frontier=out,affine_groups=certificates(),paid_seed_bits=3),sort_keys=True))
