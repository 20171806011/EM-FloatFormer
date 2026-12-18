from itertools import combinations
import json
s0=[x for x in range(16) if x.bit_count()%2==0]
s1=[x for x in range(16) if (x>>1).bit_count()%2==0]
def project(s,inds):return {tuple(x>>i&1 for i in inds) for x in s}
rows=[(inds,len(project(s0,inds)),len(project(s1,inds)))
      for k in range(1,4) for inds in combinations(range(4),k)]
assert all(a==b==2**len(inds) for inds,a,b in rows if len(inds)<3)
cut=[[list(inds),a,b] for inds,a,b in rows if a!=b]
assert cut==[[[1,2,3],8,4]] and len(project(set(s0)&set(s1),(0,)))==1
print(json.dumps(cut))
