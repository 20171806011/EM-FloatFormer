from fractions import Fraction as Q
from itertools import product,combinations
import json
def C(r):return r*(r+1)//2
V=sorted((sum(z+1 for z in (i,j) if z), C(i),C(j)) for i in range(3) for j in range(4-i))
score=lambda u:Q(8,5)*u[1]+u[2]
H=[(k,max(score(u) for u in V if u[0]<=k)) for k in range(9)]
def upper(k):return min(Q(8,5)*k,Q(24,5)+Q(6,5)*(k-3),Q(6))
assert all(y<=upper(k) for k,y in H)
assert all(H[k][1]==upper(k) for k in (0,3,4,8))
# Independent observability census for the eight-label block.
cells=[[] for _ in range(8)]
def p(z,i,j):
 return (0 if i==0 else z>>(i-1)&1)^(0 if j==0 else z>>(j-1)&1)
for x,y in product(range(4),range(16)):
 cells[(4+y) if y<4 else x].append((x,y))
def edges(l,g,n):
 return sum(len({p(z[g],i,j) for z in l})==1 for i,j in combinations(range(n),2))
N=tuple(sum(len(l)*edges(l,g,n) for l in cells)/Q(64) for g,n in [(0,3),(1,5)])
assert N==(Q(9,4),Q(5,2))
mix=tuple(Q(1,4)*a+Q(3,4)*b for a,b in zip(N,(0,6)))
assert mix==(Q(9,16),Q(41,8)) and score((5,*mix))==Q(241,40)>6
for phase in range(4):
 paid=0
 for t in range(1,513):
  paid+=8 if (phase+t)%4==0 else 4
  assert paid<=5*t+3
print(json.dumps(dict(linear_generators=V,integer_support=[[k,str(y)]for k,y in H],
 weighted_support_max="6",mixed_vector=list(map(str,mix)),mixed_weighted="241/40",
 hard_prefix_checks=2048),indent=2))

