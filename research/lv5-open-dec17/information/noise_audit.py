from itertools import product,combinations
from fractions import Fraction as F
from collections import Counter
import json
def par(x,h):return (x&h).bit_count()&1
def lin(rows,x):return sum(par(x,h)<<i for i,h in enumerate(rows))
def span(rows):
 S={0}
 for u in rows:S|={x^u for x in S}
 return S
def K(rows,n):
 M=(1<<n)-1
 return {w&M for w in span(rows) if w>>n==0}
def diff(rows,T,n):return len(span(T)).bit_length()-len(K(rows,n)&span(T)).bit_length()
def increments():
 ts=[(1,),(2,),(3,),(1,2),()]
 totals=Counter()
 for H in product(range(16),repeat=2):
  C=K(H,2); G=[u>>2 for u in H]
  for u in range(16):
   g=u>>2; h=u&3
   knew=K((*H,u),2)
   if g not in span(G):
    assert knew==C
    tag='new_noise'
   else:
    mask=next(m for m in range(4) if ((m&1)*G[0]^((m>>1)&1)*G[1])==g)
    w=h^((mask&1)*(H[0]&3))^(((mask>>1)&1)*(H[1]&3))
    assert knew=={x^z for x in C for z in (0,w)}
    tag='cancels'
   for T in ts:
    gain=diff(H,T,2)-diff((*H,u),T,2)
    expect=tag=='cancels' and w not in C and any((w^t) in C for t in span(T))
    assert gain==expect
    totals[tag]+=1; totals['gains']+=gain
 return dict(totals)
def block():
 E=[e for e in range(64) if par(e,7)==par(e,56)==0]
 checks=0
 for x in range(64):
  for width in range(3):
   for I in combinations([1<<j for j in range(6)],width):
    a=Counter(lin(I,x^e) for e in E)
    b=Counter(lin(I,x^e) for e in range(64))
    assert {y:v*4 for y,v in a.items()}==b
    checks+=1
 bases=[lin([7,56],e) for e in E]
 assert set(bases)=={0}
 return dict(local_checks=checks,full_independent_seal_bits=2,full_block_seal_bits=0)
def posterior():
 count=0
 P=[F(j,10) for j in [1,2,3,4]]
 for H1,H2 in product(product(range(4),repeat=2),repeat=2):
  H=list(H1); G=list(H2); T=[1,3]
  V={lin(T,x) for x in range(4) if lin(H,x)==0}
  IH={lin(H,x) for x in range(4)}
  for y in range(4):
   actual=Counter()
   for x,e in product(range(4),repeat=2):
    if lin(H,x)^lin(G,e)==y:actual[lin(T,x)]+=P[e]/4
   if not actual: continue
   reduced=Counter()
   for e in range(4):
    u=y^lin(G,e)
    if u in IH:
      t=next(lin(T,x) for x in range(4) if lin(H,x)==u)
      reduced[min(t^v for v in V)]+=P[e]
   assert max(actual.values())/sum(actual.values())==max(reduced.values())/sum(reduced.values())/len(V)
   count+=1
 return count
print(json.dumps(dict(increment=increments(),block=block(),nonuniform_posteriors=posterior()),sort_keys=True))
