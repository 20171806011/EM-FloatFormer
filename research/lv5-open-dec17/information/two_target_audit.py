from functools import lru_cache
from fractions import Fraction as F
from itertools import product
import json
pairs={u:[(x,x^u) for x in range(8) if x<(x^u)] for u in range(1,8)}
def rel(u,T):
 return [u!=1,u!=2,u!=0][T]
def conflicts(A,u):
 return sum(((A>>x)^(A>>y))&1==0 for x,y in pairs[u])
def world_errors(A,u,T):
 return conflicts(A,u)*(sum(rel(u,j) for j in (0,1)) if T==2 else rel(u,T))
mat={(T,A):tuple(world_errors(A,u,T) for u in range(1,8)) for T in range(3) for A in range(256)}
out={}
for T in range(3):
 base=min(sum(mat[T,A]) for A in range(256))
 cut=min(sum(min(i,j) for i,j in zip(mat[T,A],mat[T,B])) for A,B in product(range(256),repeat=2))
 @lru_cache(None)
 def ok(W):
  return any(all(mat[T,A][u]==0 for u in range(7) if W>>u&1) for A in range(256))
 @lru_cache(None)
 def ranks(W):
  if ok(W):return 0,0
  vals=[]
  A=(W-1)&W
  while A:
   B=W^A
   wa,ca=ranks(A);wb,cb=ranks(B)
   vals.append((1+max(wa,wb),W.bit_count()+ca+cb))
   A=(A-1)&W
  return min(a for a,b in vals),min(b for a,b in vals)
 w,c=ranks(127)
 out[T]=dict(no_question_errors=base,one_question_errors=cut,worst_zero_error_credits=w,uniform_zero_error_credits=str(F(c,7)))
 if T==2:
  for W in range(1,128):
   expect=any(all((u&v).bit_count()&1 for u in range(1,8) if W>>(u-1)&1) for v in range(1,8))
   assert ok(W)==expect
assert out[2]==dict(no_question_errors=16,one_question_errors=4,worst_zero_error_credits=2,uniform_zero_error_credits='10/7')
assert all(out[T]['worst_zero_error_credits']==1 and out[T]['uniform_zero_error_credits']=='1' for T in (0,1))
print(json.dumps(dict(tasks=out,joint_trials=112,joint_graphs_checked=127),sort_keys=True))
