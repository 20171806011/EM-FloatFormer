from itertools import combinations
from math import comb
from fractions import Fraction as F
from functools import lru_cache
import json
n=6;m=3
A=[sum(1<<j for j in E) for E in combinations(range(1,n),m)]
edges=list(combinations(range(n),2))
pairs=[(i,j,sum((1<<a) for a,x in enumerate(A) if (((x>>i)^(x>>j))&1))) for i,j in edges]
root=(1<<len(A))-1
@lru_cache(None)
def perfect(S,open):
    if not open:return True
    i=(open&-open).bit_length()-1
    return any(a==i and (open>>b)&1 and S&mask==S and perfect(S,open^(1<<a)^(1<<b))
               for a,b,mask in pairs)
@lru_cache(None)
def opt(S,mode):
    if (perfect(S,(1<<n)-1) if mode=='pair' else S.bit_count()==1):return 0
    splits=[(Q,S^Q) for _,_,P in pairs if (Q:=S&P) and Q!=S]
    return 1+min(max(opt(a,mode),opt(b,mode)) for a,b in splits)
pair,identify=opt(root,'pair'),opt(root,'id')
opp={(i,j):S for i,j,S in pairs}
after=root&opp[0,1]&opp[2,3]
assert (pair,identify,after.bit_count(),perfect(after,(1<<n)-1))==(2,4,4,True)
cols=[1,1,2,2,3,3]
def err(E):
    C=set(E)
    risk=sum((F(1,2) for a in range(1,4) if all(cols[i]!=a for i in C)), F())/4
    return risk
split_pool=(err([0,1,2])+err([3,4,5]))/2
shuf_pool=sum(err(E) for E in combinations(range(6),3))/comb(6,3)
assert split_pool==F(1,8) and shuf_pool==F(3,40)
print(json.dumps(dict(minimax_partition_laws=len(A),robust_archive_pairs_worst=pair,
 exact_partition_pairs_worst=identify,ambiguous_laws_after_certificate=after.bit_count(),
 six_bit_fixed_layout_witness_risk=str(split_pool),six_bit_paid_shuffled_layout_risk=str(shuf_pool)),indent=2))
