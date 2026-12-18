from itertools import combinations,product
import json
s0=[x for x in range(16) if x.bit_count()%2==0]
s1=[x for x in range(16) if (x>>1).bit_count()%2==0]
def projection(s,a):return {tuple(x>>i&1 for i in a) for x in s}
def shared(s,t,a):return projection(s,a)&projection(t,a)
def diff(s,t,a,i):return shared(s,t,a)-{p[:-1] for p in shared(s,t,a+(i,))}
assert all(not diff(s0,s1,a,i) for k in (0,1) for a in combinations(range(4),k) for i in range(4) if i not in a)
late=sorted(diff(s0,s1,(0,1,2),3))
small=sorted(diff([0,3],[0,1],(0,),1))
assert late==[(1,a,b) for a,b in product(range(2),repeat=2)] and small==[(1,)]
print(json.dumps(dict(late=late,small=small),sort_keys=True))
