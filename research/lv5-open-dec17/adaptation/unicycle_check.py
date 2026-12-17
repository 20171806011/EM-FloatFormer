from itertools import product
import json
def curve(g,W):
 C=sorted(W[:g],reverse=True);T=sorted(W[g:],reverse=True)
 pool=sorted(C[:-1]+T,reverse=True);d=g-1
 return [max(sum(pool[:r]),sum(C)+sum(T[:r-d]) if r>=d else 0) for r in range(len(W))]
checks=0
for g,t in [(3,0),(3,1),(3,2),(3,3),(3,4),(4,1),(4,2),(4,3)]:
 n=g+t; full=(1<<g)-1
 subs=[([i for i in range(n) if z>>i&1],z.bit_count()-int(z&full==full)) for z in range(1<<n)]
 for W in product((0,1,2,5),repeat=n):
  b=[0]*n
  for I,r in subs:b[r]=max(b[r],sum(W[i] for i in I))
  for r in range(1,n):b[r]=max(b[r],b[r-1])
  assert curve(g,W)==b
  assert all(b[r+1]-b[r]<=2*(b[r]-b[r-1]) for r in range(1,n-1))
  checks+=1
assert curve(3,(1,1,1,1))[2]==3 and curve(3,(1,1,1,3))[2]==4
E=[(0,1),(1,2),(2,0),(2,3)]
def par(x,i):return x>>(i-1)&1 if i else 0
masks=[sum(1<<x for x in range(8) if par(x,i)^par(x,j)) for i,j in E]
def partitions(n,c=()):
 if not n:yield c;return
 bit=1<<(n-1)
 yield from partitions(n-1,c+(bit,))
 for i,z in enumerate(c):yield from partitions(n-1,c[:i]+(z|bit,)+c[i+1:])
P=[]
for c in partitions(8):
 P.append((len(c),[sum(z.bit_count() for z in c if z&a in (0,z)) for a in masks]))
for W in product((0,1),repeat=4):
 for B in range(4):
  assert max(sum(a*b for a,b in zip(W,v)) for l,v in P if l<=2**B)==8*curve(3,W)[B]
# Offset difference flips vertex 1: two edges lose calibration, no ring.
assert [e for e in E if (1 in e)]==[(0,1),(1,2)]
print(json.dumps(dict(weighted_subset_profiles=checks,partitions=len(P),support_checks=64,
     triangle_equal=3,heavy_bridge=4,uncertified_ring_removed=True),indent=2))

