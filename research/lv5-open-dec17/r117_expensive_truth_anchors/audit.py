from fractions import Fraction as F
from functools import cache
from itertools import product
import json
G=tuple(product((-1,1),repeat=2))
theta=F(1,4); beta=F(1,4)
def tables(eps):
    gam=max(0,theta*beta-eps)
    p={}
    for s in (-1,1):
        for x in (-1,1):
            p[s,x]=tuple((1+x*g*theta+x*s*h*beta+s*g*h*gam)/4 for g,h in G)
    return p
def finite(eps,n,k,selective):
    J=tables(eps)
    S={s:tuple(a+b for a,b in zip(J[s,-1],J[s,1])) for s in (-1,1)}
    def upd(w,v):return tuple(a*b for a,b in zip(w,v))
    @cache
    def dp(w,N,K):
        if N==0:return min(sum(w[:2]),sum(w[2:]))
        terms=[]
        for s in (-1,1):
            cheap=dp(upd(w,S[s]),N-1,min(K,N-1)) if (selective or not K) else None
            pair=sum(dp(upd(w,J[s,x]),N-1,K-1) for x in (-1,1)) if K else None
            terms.append(min(v for v in (cheap,pair) if v is not None))
        return sum(terms)
    return dp((F(1,4),)*4,n,k)
tests=[]
for eps in (F(0),F(1,32),F(1,16)):
    J=tables(eps)
    for s in (-1,1):
        for i,(g,h) in enumerate(G):
            observed=J[s,1][i]+J[s,-1][i]
            bias=(J[s,1][i]-J[s,-1][i])/observed
            assert bias==(g*theta+s*h*beta)/(1+s*g*h*(theta*beta-eps))
    for n,k in ((4,0),(4,1),(4,2),(4,4)):
        selected=finite(eps,n,k,True)
        fixed=finite(eps,n,k,False)
        assert selected<=fixed
        if k==0:assert selected==F(1,2)
        tests.append([str(eps),n,k,str(fixed),str(selected)])
assert tests[5-1][3]==F(1,2).__str__()
print(json.dumps(dict(fixtures=tests),indent=2))
