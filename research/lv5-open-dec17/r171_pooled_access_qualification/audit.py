from itertools import combinations,product
from math import comb
from fractions import Fraction as F
from collections import Counter
import json
def dot(a,b):return (a&b).bit_count()&1
def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i,k-1):yield (i,*rest)
n=8;m=4
menu=list(combinations(range(n),m))
halves=[tuple(range(m)),tuple(range(m,n))]
def eprob(cs,k):
    return F(sum(comb(n-c,m) for c in cs),2*2**k*comb(n,m))
mins=[];profiles=0
for k in (1,2,3):
    p=list(compositions(n,2**k-1));profiles+=len(p)
    v=min(eprob(cs,k) for cs in p)
    base,extra=divmod(n,2**k-1)
    assert v==eprob([base+1]*extra+[base]*(2**k-1-extra),k)
    mins.append(str(v))
assert mins[:2]==['0','5/112']
def replay(Eset,cols):
    piv=[cols.index(1),cols.index(2)]
    offsets=[]
    for w in range(1<<n):
        z=sum((w>>j&1)<<i for i,j in enumerate(piv))
        offsets.append(w^sum(dot(z,g)<<j for j,g in enumerate(cols)))
    score=bad=0
    for E in Eset:
        omap={cols[i]:i for i in E}
        for a in range(1<<n):
            l=0
            for i,g in enumerate(cols):
                if a>>i&1:l^=g
            idx=omap.get(l)
            for w,off in enumerate(offsets):
                pred=dot(off,a)
                if l:
                    pred=(pred^((w^off)>>idx&1)) if idx is not None else 0
                bad+=pred!=dot(w,a)
                score+=1
    return F(bad,score),score
h1,s1=replay(menu,[1,1,1,2,2,2,3,3])
h0,s0=replay(halves,[1,2,3,0]*2)
assert h1==F(5,112) and not h0
flags=Counter((int(0 in E),int(1 in E),int(4 in E)) for E in menu)
assert all(sum(v for k,v in flags.items() if k[0]==z)==35 for z in (0,1))
gamma=F(sum(v for k,v in flags.items() if k[0]==k[1]),len(menu))
bad_cross=F(sum(v for k,v in flags.items() if k[0]!=k[2]),len(menu))
assert gamma==F(3,7) and bad_cross==F(4,7)
print(json.dumps(dict(profiles=profiles,linear_risks_k1_to_k3=mins,
    deployed_query_replays=s1+s0,error_halves=str(h0),error_all_halfsets=str(h1),
    same_pair_consistency=str(gamma),opposite_pair_consistency=str(bad_cross),
    four_matched_roots_miss=str(gamma**4),one_complete_eligible_set_miss=str(F(2,len(menu)))),indent=2))
