from fractions import Fraction as Q
from itertools import combinations,product
import json
def C(x):return x*(x-1)//2
def H(u,v,r):return C(min(r,u)+1)+C(min(max(r-u,0),v)+1)
def cells(k,edges):
    full=(1<<(1<<k))-1
    masks=[sum(1<<x for x in range(1<<k) if ((x>>i)^(x>>j))&1) for i,j in edges]
    def s(z):return z.bit_count()*sum((z&a) in (0,z) for a in masks)
    return max(s(z)+s(full^z) for z in range(1,full+1,2))
assert cells(4,[(0,1),(2,3)])==16
# All set partitions of eight words for the 2+1 case.
def part(n,blocks=()):
    if not n:yield blocks;return
    bit=1<<(n-1)
    yield from part(n-1,blocks+(bit,))
    for i,b in enumerate(blocks):yield from part(n-1,blocks[:i]+(b|bit,)+blocks[i+1:])
mask=sum(1<<x for x in range(8) if (x^(x>>1))&1)
p=list(part(8))
assert len(p)==4140
for B in range(4):
    assert max(sum(z.bit_count() for z in b if z&mask in (0,z)) for b in p if len(b)<=2**B)==8*min(1,B)
cnt=0
for u in range(7):
 for v in range(u+1):
  h=lambda r:H(u,v,r)
  s=lambda r:2*h(r)-h(r+1)
  for B in range(15):
   m=Q(s(B)+s(B-1),2) if B else s(0)
   q=Q(1,2**B)
   assert q*(h(B)-m)>=0
   for r in range(15):
    z=Q(1,2**r)
    assert z*h(r)<=q*h(B)+m*(z-q)
    cnt+=1
hulls=0
for m in range(2,11):
 for B in range(1,2*m+1):
  L=min(m,B+1); J=min(m,B-L+2)
  def upper(k):
   if k<=L:return Q(k*(L-1),2)
   return C(L)+Q(min(k-L,J)*(J-1),2)
  for k,j in product(range(m+1),repeat=2):
   u,v=sorted([max(0,k-1),max(0,j-1)],reverse=True)
   assert H(u,v,B)<=upper(k+j)
   hulls+=1
  assert upper(L)==C(L)
  if J>=2:assert L==m and upper(L+J)==H(L-1,J-1,B)
checks=0
# Price 4: alternate buying 3 and 5, with a prior credit reserve of 5.
for phase in (0,1):
 spent=0
 for t in range(1,257):
  joint=(phase+t)%2
  spent+=3+2*joint
  assert spent<=5+4*t
  for g,e in product(range(2),combinations(range(3),2)):
   total=0
   for main,omitted in product(range(2),range(3)):
    active=(g==main or joint and omitted not in e)
    total+=bool(active)
    for x,pads in product(range(64),range(4)):
     if active:
      i,j=[3*g+z for z in e]
      y=x^((7 if pads&1 else 0)|(56 if pads&2 else 0))
      assert ((y>>i)^(y>>j))&1==((x>>i)^(x>>j))&1
      checks+=1
   assert Q(total,6)==(Q(2,3) if joint else Q(1,2))
print(json.dumps(dict(partitions=32768+4140,support_checks=cnt,hull_checks=hulls,
                    paid_prefix_checks=512,masked_parity_checks=checks,coverage_at_4="7/12",coverage_at_5="2/3"),indent=2))

