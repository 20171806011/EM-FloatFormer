from itertools import product,combinations
from functools import lru_cache
import json
A=(0,1);B=(0,2)
def dif(x,y):return tuple((b-a)%5 for a,b in zip(x,y))
def outs(x):
    return {tuple((a+b)%5 for a,b in zip(x,z)) for W in (A,B) for z in product(W,repeat=len(x))}
def good_local(d):
    return len(d)==3 and {2,3}<=set(d) and bool(set(d)&{1,4})
count=0
for n in range(1,4):
    Z=outs((0,)*n)
    for d in product(range(5),repeat=n):
        if d[0]:
            assert (not bool(Z&outs(d)))==good_local(d)
            count+=1
def Good(d,table):
    return all(not d[q] or good_local(tuple(d[i] for i in N)) for q,N in enumerate(table))
@lru_cache(None)
def V(n):return list(product(range(5),repeat=n))
def alpha(tab):
    W=[d for d in V(len(tab))[1:] if Good(d,tab)]
    adj=[sum(1<<j for j,v in enumerate(W) if Good(dif(w,v),tab)) for w in W]
    def clique(S):
        best=0
        while S.bit_count()>best:
            j=(S&-S).bit_length()-1
            S^=1<<j;best=max(best,1+clique(S&adj[j]))
        return best
    return 1+clique((1<<len(W))-1)
records=[]
for n in (3,4):
    menu=[[(q,*P) for P in combinations((x for x in range(n) if x!=q),2)] for q in range(n)]
    hist={}
    for tb in product(*menu):
        a=alpha(tb)
        assert a<=2**(n//3)
        hist[a]=hist.get(a,0)+1
    records.append(dict(n=n,alpha_hist=hist))
dp=tuple((q,)+tuple(i for i in range(q//3*3,q//3*3+3) if i!=q) for q in range(6))
assert alpha(dp)==4
cyc={}
for n in (4,5,6,7):
    tb=tuple((q,(q+1)%n,(q+2)%n) for q in range(n))
    a=alpha(tb)
    assert a==(2 if n%3==0 else 1)
    cyc[n]=a
print(json.dumps(dict(literal_support_rows=count,all_small_address_schedules=records,
                      disjoint_triplet_n6_alpha=alpha(dp),overlapping_cycles=cyc),sort_keys=True,indent=2))
