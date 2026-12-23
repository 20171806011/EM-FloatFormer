import itertools as it, json
from fractions import Fraction as F
p,d,rho = F(1,4),F(1,8),F(1,2)
K=4
def outcomes(bundle,i):
    yield None,1-rho
    for z in it.product((0,1), repeat=len(bundle)):
        w=rho
        for j,y in zip(bundle,z):
            a=p+d*(i==j)
            w*=a if y else 1-a
        yield z,w
def chi(plan):
    def law(i):
        return {tuple(row[0] for row in rows):prod(row[1] for row in rows)
                for rows in it.product(*(list(outcomes(b,i)) for b in plan))}
    null=law(-1)
    alt=[law(i) for i in range(K)]
    got=sum((sum(a[y] for a in alt)/K-null[y])**2/null[y] for y in null)
    factor=1+rho*d*d/(p*(1-p))
    ex=(sum(factor**sum(i in b for b in plan) for i in range(K))-K)/(K*K)
    assert got==ex
    return str(got)
def prod(xs):
    a=1
    for x in xs: a*=x
    return a
plans=[[(0,1),(2,3)],[(0,1),(0,1)],[(0,1,2,3)]*2]
cert={}
for b in range(1,5):
    for work in it.product(range(1,6),repeat=4):
        remaining=list(work); layers=0
        while any(remaining):
            for i in [i for i,x in enumerate(remaining) if x][:b]:
                remaining[i]-=1
            layers+=1
        assert layers<=F(sum(work),b)+max(work)
        cert[b]=cert.get(b,0)+1
print(json.dumps({'chi_square_independent_root_likelihoods':[chi(x) for x in plans],
                  'parallel_schedule_cases':sum(cert.values())},indent=2,sort_keys=True))
