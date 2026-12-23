import itertools as it, json
from fractions import Fraction as F
from collections import defaultdict
d,b,G = 2,4,2
delta=F(1,4)
n=b*G
xs=list(it.product((-1,1),repeat=n))
banks=[tuple(range(g*b,(g+1)*b)) for g in range(G)]
edges=[e for bank in banks for e in it.combinations(bank,d)]
def ch(x,s):
    return (-1)**sum(x[i]<0 for i in s)
def law(mask,e):
    out=defaultdict(F)
    for x in xs:
        out[tuple(x[i] for i in mask)]+=(1+delta*ch(x,e) if e is not None else 1)/F(len(xs))
    return out
masks=checks=0
for j in range(b+1):
    for mask in it.combinations(range(n),j):
        assert sum(len(set(mask)&set(bank))>=d for bank in banks)<=2
        null=law(mask,None)
        for e in edges:
            assert (law(mask,e)==null)==(not set(e)<=set(mask))
            checks+=1
        masks+=1
mask=banks[0]; null=law(mask,None)
test_edges=list(it.combinations(mask,d))
ews=[law(mask,e) for e in test_edges]
mix_checks=[]
for roots in (1,2,3):
    total=F(0)
    for stream in it.product(null,repeat=roots):
        def prod(dist):
            a=F(1)
            for x in stream:a*=dist[x]
            return a
        z=prod(null)
        a=sum(map(prod,ews))/len(ews)
        total+=(a-z)**2/z
    assert total==((1+delta*delta)**roots-1)/len(ews)
    mix_checks.append(str(total))
print(json.dumps(dict(masks=masks, marginal_checks=checks, mixture_chi_square=mix_checks),indent=2,sort_keys=True))
