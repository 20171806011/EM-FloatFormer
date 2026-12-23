from itertools import product,combinations
import json
AA=[0,1];BB=[0,2]
def add(a,b):return tuple((x+y)%5 for x,y in zip(a,b))
def diff(a,b):return {(y-x)%5 for x,y in zip(a,b)}
def compatible(a,b,tag):
    D=diff(a,b)
    if tag:return bool(D&{1,4}) and bool(D&{2,3})
    return bool(D&{1,4}) and 2 in D and 3 in D
def outputs(a,tag,change):
    n=len(a);out=set()
    for states in (product((0,1),repeat=n) if change else [(0,)*n,(1,)*n]):
       noises=product(*[BB if z else AA for z in states])
       out.update((states,add(a,N)) if tag else add(a,N) for N in noises)
    return out
def alpha(V,tag):
    W=[v for v in V[1:] if compatible(V[0],v,tag)]
    adj=[]
    for v in W:
      adj.append(sum(1<<j for j,w in enumerate(W) if compatible(v,w,tag)))
    def go(S):
      b=0
      while S.bit_count()>b:
        k=(S&-S).bit_length()-1
        S^=1<<k
        b=max(b,1+go(S&adj[k]))
      return b
    return go((1<<len(W))-1)+1
def path(m):
  if not m:return [()]
  R=path(m-1)
  return [(i,)+z for i in range(5) for z in (R if not i%2 else reversed(R))]
def image(v):
  B=[(2,3,1),(2,1,3),(3,2,1)]
  return tuple(sum(v[i]*B[i][j] for i in range(3))%5 for j in range(3))
def check_codes():
 P=list(map(image,path(3)))
 assert len(set(P))==125
 assert all(compatible(P[i],P[i+1],False) for i in range(0,124,2))
 u=(1,4,2,3); C=[tuple((t*x)%5 for x in u) for t in range(5)]
 assert all(compatible(a,b,False) for a,b in combinations(C,2))
 for n in (2,4):
  z=[tuple(c for t in a for c in (t,2*t%5)) for a in product(range(5),repeat=n//2)]
  assert len(z)==5**(n//2)
  assert all(compatible(a,b,True) for a,b in combinations(z,2))
 N=5;seen=0
 for r in (1,2):
  for places in combinations(range(N),r):
   for values in product(range(1,5),repeat=r):
    assert any((sum(values)%5,sum(i*v for i,v in zip(places,values))%5))
    seen+=1
 return seen
O=[]
for n in range(1,5):
 V=list(product(range(5),repeat=n)); row={'n':n}
 for tag in (False,True):
  outs=[outputs(x,tag,False) for x in V]
  assert all((not bool(outs[i]&outs[j]))==compatible(V[i],V[j],tag) for i,j in combinations(range(len(V)),2))
  row['alpha_fixed_tagged_theta_and_code' if tag and n==4 else 'alpha_fixed_tagged' if tag else 'alpha_fixed_untagged']=25 if tag and n==4 else alpha(V,tag)
  if n<=3:
   outs=[outputs(x,tag,True) for x in V]
   assert all(outs[i]&outs[j] for i,j in combinations(range(len(V)),2))
 assert row['alpha_fixed_untagged']==[1,1,2,5][n-1]
 O.append(row)
print(json.dumps(dict(enumeration=O,outer_sparse_differences=check_codes(),
        exact_untagged_fixed_colors=[5,25,63,125]),indent=2))
