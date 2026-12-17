from fractions import Fraction as F
from itertools import combinations,product
from functools import lru_cache
from collections import Counter
import json
def rank(rows):
 p={}
 for a in rows:
  while a:
   i=a.bit_length()-1
   if i not in p:p[i]=a;break
   a^=p[i]
 return len(p)
def edge(i,j):return (1<<i)|(1<<j)
def cycles(parts):
 out=[];i=0
 for n in parts:
  out.extend(edge(i+j,i+(j+1)%n) for j in range(n));i+=n
 return out
def parity(x,h):return (x&h).bit_count()%2
def cmp(parts):
 hs=cycles(parts);n=sum(parts)
 Ts=[tuple(1<<i for i in range(n)),tuple(edge(i,i+1) for i in range(n-1))]
 deficits=[[],[]]; cert=0; local=0
 for k in range(n+1):
  vals=[n,n]
  for H in combinations(hs,k):
   if k<=3:
    D=Counter(tuple(parity(x,h) for h in H) for x in range(1<<n))
    assert len(D)==1<<k and len(set(D.values()))==1
    local+=1
   c=list(range(n))
   for h in H:
    i=(h&-h).bit_length()-1;j=h.bit_length()-1; a,b=c[i],c[j]
    c=[a if x==b else x for x in c]
   C=tuple(sum(1<<j for j,x in enumerate(c) if x==a) for a in set(c))
   for i,T in enumerate(Ts):
    d=rank((*T,*H))-rank(H)
    z=rank(sum(parity(x,t)<<j for j,x in enumerate(C)) for t in T)
    assert d==z
    vals[i]=min(vals[i],d);cert+=1
  for i in range(2):deficits[i].append(vals[i])
 return dict(parts=parts,full=deficits[0],relative=deficits[1],local_subsets=local,component_rank_checks=cert)
def nonlinear():
 n=3;Hs=(3,5,6);T=(1,2,4);k=1
 @lru_cache(None)
 def score(points,k):
  if not points:return 0
  outputs={tuple(parity(x,t) for t in T) for x in points}
  base=max(sum(tuple(parity(x,t) for t in T)==z for x in points) for z in outputs)
  if not k:return base
  return max(base,max(sum(score(tuple(x for x in points if parity(x,h)==y),k-1) for y in [0,1]) for h in Hs))
 ret=[]
 d=min(rank((*T,h))-rank((h,)) for h in Hs)
 for b in [0,1,2]:
  scores=(sum(score(tuple(i for i in range(1<<n) if a[i]==j),k) for j in range(1<<b)) for a in product(range(1<<b),repeat=1<<n))
  best=F(max(scores),1<<n)
  assert best==min(F(1),F(2)**(b-d))
  ret.append(str(best))
 return ret
def unknown_menu():
 edges=list(combinations(range(4),2))
 assert min(sum(m[i]==m[j] for i,j in edges)
            for m in product((0,1),repeat=4))==2
 def v(e,f):
  return F(1,2)+F(f-e,2*max(e+f,80-e-f))
 out=max((min(v(u,w) for u,w in combinations([0,i,j,40],2)),i,j)
          for i in range(41) for j in range(i,41))
 assert .60<float(out[0])<.62
 return dict(grid_denominator=40,success=str(out[0]),inner_rates=list(out[1:]),
             public_tape_exact='5/6')
a,b=cmp([12]),cmp([4,4,4])
assert [a['full'][11],b['full'][11],a['relative'][11],b['relative'][11]]==[1,3,0,2]
print(json.dumps(dict(topologies=[a,b],nonlinear_exact_success=nonlinear(),unknown_menu=unknown_menu()),sort_keys=True))
