from itertools import product
from math import comb
from collections import Counter
import json
def dot(a,b):return (a&b).bit_count()&1
def ev(a,x):
    y=0
    for j,v in enumerate(a):
        if x>>j&1:y^=v
    return y
n=4
L1=[(u,0,0,0) for u in range(1<<n)]
L2=[tuple(int(v>>j&1) for j in range(n)) for v in range(1<<n)]
branches=[]
for name,maps,out in [('shared_input',L1,n),('shared_output',L2,1)]:
    dirs={(x,ev(A,x)) for A in maps for x in range(1<<n)}
    rank=Counter(len({ev(A,x) for x in range(1<<n)}).bit_length()-1 for A in maps)
    assert rank=={0:1,1:15}
    lb=next(B for B in range(40) if 1+B+comb(B,2)>=len(dirs))
    a=(n+out)//2
    b=n+out-a
    c=(1<<a)-1
    ops=0
    for u in range(1<<(n+out)):
        for X in (0,1):
            full_u=u
            table=[X^dot(i,u&c) for i in range(1<<a)]
            table += [dot(i,u>>a) for i in range(1<<b)]
            for x,y in dirs:
                h=x|(y<<n)
                assert table[h&c]^table[(1<<a)+(h>>a)]==X^dot(h,full_u)
                ops+=1
    branches.append(dict(menu=name,rank=rank,q1=len(dirs),q2_lower=lb,q2_constructed=(1<<a)+(1<<b),
       reads=2*ops))
assert [(b['q1'],b['q2_lower'],b['q2_constructed']) for b in branches]==[(136,16,32),(31,8,12)]
profiles=[]
for j in range(3):
    allmaps=list(product(range(8),repeat=3))
    rem=[A for A in allmaps if all(A[i]==0 for i in range(j))]
    dirs={(x,ev(A,x)&3) for A in rem for x in range(4)}
    profiles.append(dict(operational_probes=j,full_map_completions=len(rem),safe_q1=len(dirs)))
assert [x['safe_q1'] for x in profiles]==[13,10,4]
assert all(len({ev(A,x) for A in L2})==2 for x in range(1,1<<n))
assert len({ev(A,1) for A in L1})==16
print(json.dumps(dict(shapes=branches,full_map_profiles=profiles),indent=2))
