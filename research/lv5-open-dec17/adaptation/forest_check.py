from itertools import product
import json
def dp(n,E,w):
 adj=[[] for _ in range(n)]
 for (i,j),z in zip(E,w):
  adj[i].append((j,z));adj[j].append((i,z))
 def f(u,p,s):
  d={(0,0,s):0}
  for v,z in adj[u]:
   if v==p:continue
   e={}
   for q in (0,1):
    for (i,k,b),x in d.items():
     for (j,l),y in f(v,u,q).items():
      key=i+j+q,k+l,b|q
      e[key]=max(e.get(key,-1),x+y+q*z)
   d=e
  e={}
  for (i,k,b),x in d.items():e[i,k+b]=max(e.get((i,k+b),-1),x)
  return e
 return f(0,-1,0)
graphs=[[(0,1),(1,2),(2,3),(3,4)],[(0,i) for i in range(1,5)],[(0,1),(1,2),(1,3),(3,4)]]
checks=0
for E in graphs:
 for w in product(range(3),repeat=4):
  tab=dp(5,E,w); brute=[]
  for take in product((0,1),repeat=4):
   v={j for i,z in enumerate(take) if z for j in E[i]}
   brute.append((sum(take),len(v),sum(a*b for a,b in zip(take,w))))
  for B,K in product(range(5),range(6)):
   assert max(z for (i,k),z in tab.items() if i<=B and k<=K)==max(z for i,k,z in brute if i<=B and k<=K)
   checks+=1
F=[s for s in product((0,1),repeat=3) if len({j for i,a in enumerate(s) if a for j in (i,i+1)})<=3]
assert max(s[0]+s[2] for s in F)==1 and max(map(sum,F))==2
assert (1,1,0) in F and (0,1,1) in F
# Fixed probe arrays and two supported offsets differ only at vertex 3.
for y in range(16):
 for i,j in [(0,1),(1,2),(1,3)]:
  vals={(((y^e)>>i)^((y^e)>>j))&1 for e in (0,8)}
  assert len(vals)==(2 if j==3 else 1)
print(json.dumps(dict(dp_support_checks=checks,feasible_path_sets=F,
    fair_path='1/2',average_path='2/3',star_pair_probability='1/3',noise_checks=48),indent=2))

