from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import combinations,product,permutations
from math import factorial,exp
import json,random
def par(S):
  return (tuple(sorted(x for x,z in Counter(x for x,y in S).items() if z%2)),
          tuple(sorted(y for y,z in Counter(y for x,y in S).items() if z%2)))
def enumerate_q(q):
  S0=list(combinations(list(product(range(q),range(q-1))),q-1))
  out=defaultdict(lambda:defaultdict(F)); pp=defaultdict(set)
  for S in S0:
    S=set(S); rows=defaultdict(list)
    for e in S: rows[e[0]].append(e)
    for W in product(*rows.values()):
      W=set(W); a=frozenset(S-W); cols=defaultdict(list)
      for e in W:cols[e[1]].append(e)
      den=factorial(0)
      for u in tuple(rows.values())+tuple(cols.values()): den*=len(u)
      for V in product(*cols.values()):
        V=frozenset(V); d=frozenset(W-V)
        key=(a,d,frozenset(x for x,y in V),frozenset(y for x,y in V))
        out[key][V]+=F(1,den*len(S0))
        pp[key].add(par(S))
  assert sum(sum(a.values()) for a in out.values())==1
  rejected=0
  for key,x in out.items():
    a,d,rr,cc=key
    legal={frozenset(zip(sorted(rr),p)) for p in permutations(cc) if not(a&frozenset(zip(sorted(rr),p)))}
    assert set(x)==legal and len(set(x.values()))==1
    rejected+=len(x)<factorial(len(rr))
    assert len(pp[key])==1
  return dict(q=q,supports=len(S0),genie_records=len(out),max_conditional_matchings=max(map(len,out.values())),original_factorial_failure_records=rejected)
def sample(q):
  rng=random.Random(200+q);n=q*(q-1); vals=[]
  for _ in range(400):
    S=rng.sample(range(n),q-1); rows=defaultdict(list)
    for e in S:rows[e//(q-1)].append(e%(q-1))
    vals.append(len({rng.choice(v) for v in rows.values()})/q)
  return dict(q=q,synthetic_mean=sum(vals)/len(vals))
qs=[sample(q) for q in [64,128,256]]
c=1-exp(-(1-exp(-1)))
assert abs(qs[-1]['synthetic_mean']-c)<.02
fixed=[[(i,j) for i,j in enumerate(p)] for p in permutations(range(5))]
assert len({par(s) for s in fixed})==1
print(json.dumps(dict(fixed_transcript_supports=len(fixed),genie=[enumerate_q(3),enumerate_q(4)],occupancy=qs,c=c,beta=c*c),sort_keys=True))
