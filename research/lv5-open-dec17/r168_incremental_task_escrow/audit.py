from itertools import product
from fractions import Fraction
import json
def dot(a,b):return (a&b).bit_count()&1
small=[]
for n in range(1,4):
    for mode in ('outside','drift'):
        F=[a for a in range(1<<n) if mode=='drift' or a&1]
        best=0
        for sub in range(1,1<<(1<<n)):
            S=[w for w in range(1<<n) if sub>>w&1]
            def sig(a):
                return tuple(dot(a,w^S[0]) for w in S)
            allowed={sig(0),*(sig(1<<i) for i in range(n))}
            if all(sig(a) in allowed for a in F):best=max(best,len(S))
        assert best==1<<((n+1).bit_length()-1)
        small.append([n,mode,best])
full=[]
for n,mode in [(7,'outside'),(6,'drift')]:
    k=(n+1).bit_length()-1
    cols=list(range(1,1<<k))+[0]*(n-(1<<k)+1)
    piv=[cols.index(1<<j) for j in range(k)]
    non=[i for i in range(n) if i not in piv]
    rc=bad=both=cases=0
    for w in range(1<<n):
        z=sum(((w>>i)&1)<<j for j,i in enumerate(piv))
        offset=sum((((w>>i)&1)^dot(cols[i],z))<<i for i in non)
        reconstructed=offset^sum(dot(g,z)<<i for i,g in enumerate(cols))
        assert reconstructed==w
        for a in range(1<<n):
            if mode=='outside' and not a&1:continue
            need=0
            for i,g in enumerate(cols):
                if a>>i&1:need^=g
            pred=dot(a,offset)
            if need:
                addr=cols.index(need)
                pred^=((w^offset)>>addr)&1
                rc+=1
                for stale in (0,1):
                    bad+=((dot(a,offset)^stale^((offset>>addr)&1))!=dot(w,a))
                    both+=1
            else:
                both+=2
            assert pred==dot(w,a)
            cases+=1
    full.append(dict(n=n,mode=mode,escrow=len(non),temporary_cases=cases,
                     temporary_raw_calls=rc,permanent_raw_calls=k,stale_pooled_error=str(Fraction(bad,both))))
assert full[0]['stale_pooled_error']=='7/16' and full[1]['stale_pooled_error']=='3/8'
print(json.dumps(dict(small_fiber_exhaustions=small,charged_fixtures=full),indent=2))
