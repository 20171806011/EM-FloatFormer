from fractions import Fraction as F
import json
n=4; N=1<<n
def dense(x):return x^((N-1) if x.bit_count()%2 else 0)
out={}
for name,c in (("identity",lambda z:z),("dense",dense)):
    assert all(c(c(x))==x for x in range(N))
    dist=set(); err=[set() for _ in range(n)]
    for x in range(N):
        for i in range(n):
            old=c(x); tar=x^(1<<i)
            dist.add((old^c(tar)).bit_count())
            for w in range(n):
                q=min((c(z)^tar).bit_count() for z in range(N) if (old^z).bit_count()<=w)
                err[w].add(str(F(q,n)))
    assert len(dist)==1 and all(len(s)==1 for s in err)
    out[name]={"exact_writes":next(iter(dist)),"uniform_error":[next(iter(s)) for s in err]}
print(json.dumps(out,separators=(",",":")))
