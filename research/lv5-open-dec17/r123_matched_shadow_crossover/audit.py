import itertools as it,json
from fractions import Fraction as F
from collections import defaultdict
N=4; lam=F(1,2)
def law(h,flip=None,shuffle=False):
    o=defaultdict(F)
    cases=list(it.product(range(N),repeat=3 if shuffle else 2))
    for case in cases:
        u,v=case[:2];src=case[2] if shuffle else u
        bias=lam*(-1 if v==flip else 1)*(u==v)
        for x in (-1,1):o[v,h[src],x]+=(1+x*bias)/F(2*len(cases))
    return o
def diag(P,Q):
    return sum(Q[z]**2/w for z,w in P.items())
def test(h):
    base=law(h); size={v:h.count(h[v]) for v in range(N)}
    ret=[]
    for v in range(N):
        alt=law(h,v);a=diag(base,alt)-1
        assert a==4*lam**2/(N*N*size[v]*(1-lam**2/size[v]**2))
        for j in range(v):
            other=law(h,j)
            assert sum(alt[z]*other[z]/w for z,w in base.items())==1
        ret.append(str(a))
    bad=law(h,shuffle=True)
    for v in range(N):
        for k in set(h):
            a,b=bad[v,k,1],bad[v,k,-1]
            assert (a-b)/(a+b)==lam/N
    return ret
checks={str(h):test(h) for h in ((0,0,0,0),(0,0,1,1),(0,0,0,1),(0,1,2,3))}
# Exact sparse audit at v=0 never sees the held-out flip on v=3.
base=law((0,0,1,1));hidden=law((0,0,1,1),3)
assert all(base[z]==hidden[z] for z in base if z[0]==0)
print(json.dumps(dict(per_flip_chi_square=checks,shuffled_conditional_bias=str(lam/N),
                      sparse_audit_blind_on_remote_flip=True),indent=2,sort_keys=True))
