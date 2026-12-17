import json
from itertools import product

def dot(a,b):
    return (a&b).bit_count()&1

def width_lb(k):
    n=1
    while 1+n+n*(n-1)//2 < k:
        n+=1
    return n

out=[]
for d in range(1,7):
    # Truth effects after multiplying away common X and checking source orbits.
    assert sum((-1)**dot(a,u) for u in range(1<<d) for a in [1])==0
    for a in range(1,1<<d):
        assert sum((-1)**dot(a,u) for u in range(1<<d))==0
    # Unique independent augmented basis from 0/coordinate policies.
    basis=[1<<d]+[(1<<d)|(1<<i) for i in range(d)]
    assert len({sum(1<<i for i in range(d) if v>>i&1) | (((v&((1<<d)-1)).bit_count()&1)^(v>>d))<<d for v in range(1<<(d+1))})==1<<(d+1)
    assert all(c>>d for c in basis)
    for b in range(d+1):
        m=d-b
        l=m//2
        low=(1<<l)-1
        cap=1 if not m else (1<<l)+(1<<(m-l))
        num=0
        for x,u in product(range(2),range(1<<d)):
            for pref in range(1<<b):
                c=x^dot(u,pref)
                suffix=u>>b
                cells=[c^dot(v,suffix&low) for v in range(1<<l)]
                if m:
                    cells += [dot(v,suffix>>l) for v in range(1<<(m-l))]
                assert len(cells)==cap
                for a0 in range(1<<m):
                    addr=[a0&low,(1<<l)+(a0>>l)] if m else [0]
                    v=0
                    for i in addr:
                        v ^= cells[i]
                    assert v==x^dot((a0<<b)|pref,u) and len(addr)<=2
                    num+=1
        out.append(dict(d=d,paid_prefix=b,queries=num,one_read_exact=1<<m,
                        two_read_lower=width_lb(1<<m),two_read_constructed=cap))
pts=list(product((-1,1),repeat=3))
func=[[-1]*8,[1]*8]+[[sign*p[i] for p in pts] for i,sign in product(range(3),(-1,1))]
trials=0
for root,a,b in product(range(3),range(len(func)),range(len(func))):
    y=[(func[a] if p[root]>0 else func[b])[i] for i,p in enumerate(pts)]
    assert sum(v*p[0]*p[1]*p[2] for v,p in zip(y,pts))==0
    trials+=1
y=[p[1] if p[0]>0 else p[2] for p in pts]
assert sum(v*p[0]*p[1] for v,p in zip(y,pts))==4
print(json.dumps(dict(fixtures=out,queries=sum(z['queries'] for z in out),depth_two_trees=trials),indent=2))
