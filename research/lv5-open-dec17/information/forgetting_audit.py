from itertools import product,combinations
import json
def span(rows):
 S={0}
 for u in rows:S|={x^u for x in S}
 return frozenset(S)
P=sorted({span(J) for k in range(4) for J in combinations(range(1,8),k)},key=len)
def dim(S):return len(S).bit_length()-1
def par(a,b):return (a&b).bit_count()%2
All=set(range(8)); Tally=0
def calc(U,T):
 C=[{u for u in Uj if all(not par(t,u) for t in T[j:])} for j,Uj in enumerate(U)]
 before=[{0},*U[:-1]]
 d=3-dim(U[-1])+sum(dim(Cj)-dim(Cj&Ui) for Cj,Ui in zip(C,before))
 bad={u for Uj,t in zip(U,T) for u in Uj if par(t,u)}
 return d,bad
maxpair={b for b in range(1,8)}
def best_free(bad):
 d=0
 for B in range(1,256):
  s=[i for i in range(8) if B>>i&1]
  if len(s)>d and all(x^y not in bad for x,y in combinations(s,2)):d=len(s)
 return d
memo={}
for l in [1,2,3]:
 for U in combinations(P,l):
  if not all(a<b for a,b in zip(U,U[1:])):continue
  for T in product(range(8),repeat=l):
   d,bad=calc(U,T)
   key=frozenset(bad)
   if key not in memo:memo[key]=best_free(bad)
   assert memo[key]==1<<d
   assert max(len(K) for K in P if not K&bad)==1<<d
   Tally+=1
assert calc((span([1]),span([1,2])),(1,2))[0]==1
assert calc((span([1]),span([1,2])),(2,2))[0]==2
def lin(x,H):return sum(par(x,h)<<i for i,h in enumerate(H))
# h1=x1+E, h2=x2+E: clean row x1+x2; the masked single read has no clean row.
Pull=[]
for H in [[1],[1,2]]:
 W={0,(1<<len(H))-1}
 U={x for x in All if lin(x,H) in W}
 K=span([H[0]^H[1]]) if len(H)==2 else {0}
 assert U=={x for x in All if all(not par(x,h) for h in K)}
 Pull.append(sorted(U))
print(json.dumps(dict(chains=Tally,distinct_graphs=len(memo),common_bits_different_targets=2,
                      common_bits_same_target=1,correlated_pullbacks=Pull),sort_keys=True))
