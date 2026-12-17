from itertools import combinations,product
import json
def C(n):return list(combinations(range(n),2))
def cycle(n):return [(i,(i+1)%n) for i in range(n)]
def rank(n,E):
 p=list(range(n))
 for i,j in E:
  a,b=p[i],p[j]
  p=[a if z==b else z for z in p]
 return n-len(set(p))
g=[(n,[(i,i+1) for i in range(n-1)],[]) for n in range(2,9)]
g += [(n,cycle(n),[n-1]) for n in range(3,9)]
g += [(6,[(0,1),(1,2),(2,0),(0,3),(3,4),(4,5),(5,0)],[2,3])]
subs=0
for n,E,c in g:
 R=rank(n,E)
 h=[0]*(R+1)
 for s in product((0,1),repeat=len(E)):
  F=[e for e,i in zip(E,s) if i]
  h[rank(n,F)]=max(h[rank(n,F)],len(F));subs+=1
 for r in range(R+1):
  assert h[r]==r+sum(sum(c[:j])<=r for j in range(1,len(c)+1))
def partitions(n,c=()):
 if not n:
  yield c; return
 yield from partitions(n-1,c+((n-1,),))
 for j,b in enumerate(c):
  yield from partitions(n-1,c[:j]+(b+(n-1,),)+c[j+1:])
def best(n,E,B):
 N=1<<(n-1)
 def p(x,i):return (x>>(i-1))&1 if i else 0
 return max(sum(len(c)*sum(len({p(x,i)^p(x,j) for x in c})==1 for i,j in E) for c in part)
            for part in partitions(N) if len(part)<=1<<B)//N
assert [best(4,cycle(4),2),best(4,C(4),2),best(3,[(0,1),(1,2)],1),best(3,C(3),1)]==[2,3,1,1]
for y in range(4):
 for errors in [(0,3),(0,1,2)]:
  par={((y^e)&1)^((y^e)>>1) for e in errors}
  assert len(par)==(1 if len(errors)==2 else 2)
print(json.dumps(dict(edge_subsets=subs,partitions=2*4140+2*15,
    c4_vs_closure_at_B2=[2,3],path_vs_triangle_pair_rates=['1/2','1/3'],
    joint_support_checks=8),indent=2))

