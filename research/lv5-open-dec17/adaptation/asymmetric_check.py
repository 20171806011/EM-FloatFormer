from itertools import combinations,product
from fractions import Fraction as Q
import json
def C(i):return i*(i+1)//2
rare=set(range(4))
def tag(x,y):return (4+y) if y in rare else x
def edge(x,i,j):
 def bit(z):return (x>>(z-1))&1 if z else 0
 return bit(i)^bit(j)
rows=[]
for l in range(8):
 s=[z for z in product(range(4),range(16)) if tag(*z)==l]
 e=[sum(len({edge(z[g],i,j) for z in s})==1 for i,j in combinations(range(k),2)) for g,k in enumerate((3,5))]
 rows.append([len(s),*e])
assert rows==[[12,3,0]]*4+[[4,0,10]]*4
w=[sum(r[0]*r[1+g] for r in rows) for g in range(2)]
assert w==[144,160] and Q(8*w[0]+5*w[1],320)==Q(61,10)
def H(u,v,a,b,r):
 return max(a*C(i)+b*C(j) for i in range(u+1) for j in range(v+1) if i+j<=r)
h=[H(2,4,8,5,r) for r in range(7)]
assert h==[0,8,24,30,50,58,74] and h[4]-h[3]>2*(h[3]-h[2])
checks=0
for u,a,b in product(range(1,8),range(1,11),range(1,11)):
 v=[H(u,u,a,b,r) for r in range(2*u+1)]
 assert v==[max(a,b)*C(min(r,u))+min(a,b)*C(max(0,r-u)) for r in range(2*u+1)]
 assert all(v[r+1]-v[r]<=2*(v[r]-v[r-1]) for r in range(1,2*u))
 checks+=1
d={0:0}
for _ in range(8):
 e={}
 for t,z in d.items():
  for n in range(65-t):
   y=z+(n*h[(64//n).bit_length()-1] if n else 0)
   e[t+n]=max(e.get(t+n,-1),y)
 d=e
assert d[64]==2056
print(json.dumps(dict(cells=rows,weighted_H_times_five=h,nonlinear="61/10",linear="6",mass_upper="257/40",equal_capacity_checks=checks),indent=2))

