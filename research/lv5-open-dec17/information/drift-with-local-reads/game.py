from itertools import product
from functools import lru_cache
W=(1,2)
modes=list(product(range(2),repeat=2))
def S(d):
 return tuple((y,tuple(i for i,(a,b) in enumerate(modes)
                      if y in (0,W[a]) and (y-d)%5 in (0,W[b])))
                 for y in range(5)
                 if any(y in (0,W[a]) and (y-d)%5 in (0,W[b]) for a,b in modes))
T=[S(d) for d in range(5)]
@lru_cache(None)
def feasible(K):
 for path in product(*K):
  if all(sum(modes[a][i]!=modes[b][i] for a,b in zip(path,path[1:]))<=1 for i in range(2)):
   return True
 return False
@lru_cache(None)
def find(K,k):
 if not k:return None
 for d,p in product(range(5),range(len(K)+1)):
  C={}
  for y,A in T[d]:
   L=K[:p]+(A,)+K[p:]
   if not feasible(L):continue
   z=find(L,k-1)
   if z is None:break
   C[y]=z
  else:return (d,p,C)
 return None
if __name__=='__main__':
 print(T)
 print("whole",find((),3))
 for d in range(1,5):
  print("first",d,[find((A,),2) for y,A in T[d]])

# K list of outcome-dependent world-pair supports, with None for the target
# when it has not yet been read. Helpers can be inserted at any position.
# Once target has been read there is no marker; marker position encodes
# geometry that must remain consistent across all branches.
@lru_cache(None)
def find_target(K,dq,k):
 if not k:return None
 Q=K.index(None) if None in K else -1
 options=[(d,p,False) for d,p in product(range(5),range(len(K)+1))] if k>1 or Q<0 else []
 if Q>=0: options.append((dq,Q,True))
 for d,p,target in options:
  tree={}
  for y,A in T[d]:
   L=K[:p]+(A,)+K[p+(1 if target else 0):]
   if not feasible(tuple(a for a in L if a is not None)):continue
   z=find_target(L,dq,k-1)
   if z is None:break
   tree[y]=z
  else:return (d,p,target,tree)
 return None
if __name__=='__main__':
 print("mandatory", [find_target((None,),d,3) for d in range(1,5)])
