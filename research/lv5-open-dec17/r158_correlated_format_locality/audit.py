from itertools import product
from collections import Counter
import json
rows=[]
for n in range(2,7):
    cases=0
    words=list(product(range(2), repeat=n+1))
    mask_free=set(product(range(2), repeat=2*n))
    assert len(mask_free)==2**(2*n)
    assert all(len({tuple(w[i+1]^w[0]*f for i in range(n)) for w in words})==2**n for f in range(2))
    widths={}
    for mark in product(range(2),repeat=n):
        k=sum(mark)
        a=mark.index(1) if k else None
        tables={}
        fibers=Counter()
        seals=set()
        for u,*x in words:
            seal={}
            if not k: seal['u']=u
            for i in range(n):
                if mark[i]:
                    seal[i,0]=x[i]
                    seal[i,1]=x[i]^u
                else:
                    seal[i]=x[i]^(x[a] if k else 0)
            seals.add(tuple(seal.values()))
            widths[k]=len(seal)
            assert len(seal)==n+max(1,k)
            fibers[tuple(x[i]^(f*u) for i in range(n) if mark[i] for f in range(2))]+=1
            for i,f in product(range(n),range(2)):
                if mark[i]:
                    calls=[(i,f)]
                    tables.setdefault((i,f),[]).append(x[i]^(u*f))
                elif k:
                    calls=[i,(a,f)]
                else:
                    calls=[i,'u'] if f else [i]
                got=0
                for addr in calls:
                    got ^= seal[addr]
                assert got == x[i]^(u*f)
                assert len(calls)==(1 if mark[i] or not(k or f) else 2)
                cases+=1
        assert len(seals)==2**(n+1)
        if k:
            normalized={tuple(z^v[0] for z in v) for v in tables.values()}
            assert len(normalized)==2*k and all(any(v) for v in normalized)
            assert len(fibers)==2**(k+1) and set(fibers.values())=={2**(n-k)}
    rows.append(dict(n=n,queries=cases,widths=widths,independent_control_width=2*n,known_format_width=n))
print(json.dumps(dict(fixtures=rows,queries=sum(r['queries'] for r in rows)),indent=2))
