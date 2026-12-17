from itertools import product, combinations
from fractions import Fraction as F

pairs=0
checks=0
for q in (2,3,5,7,11):
    states=list(product(range(q), repeat=2))
    def val(j,s):
        x,y=s
        return x if j==q else (y+j*x)%q
    for a,b in combinations(states,2):
        same=[j for j in range(q+1) if val(j,a)==val(j,b)]
        assert len(same)==1
        j=same[0]
        assert val((j+1)%(q+1),a)!=val((j+1)%(q+1),b)
        for omit in range(q+1):
            if j!=omit:
                assert val(omit,a)!=val(omit,b)
                checks+=1
        pairs+=1
    for j in range(q+1):
        assert all(sum(val(j,s)==z for s in states)==q for z in range(q))

support_checks=0
for k in range(1,5):
    allowed=False
    for rows in product(range(1,1<<k),repeat=4):
        feasible=all(a&b==0 for a,b in combinations(rows,2))
        if feasible:
            allowed=True
            assert k==4
        support_checks+=1
    assert allowed == (k==4)

weighted=0
for u,v,a,b in product(range(1,8),repeat=4):
    u,v,a,b=map(lambda p:F(p,13),[u,v,a,b])
    assert 2*u*v*(a+b)**2/(u+v) <= 2*(u*a*a+v*b*b)
    assert 2*u*v/(u+v)>=min(u,v)
    weighted+=1
print(pairs,"point pairs;",checks,"proper-subfamily color checks;",support_checks,"private support masks;",weighted,"exact weighted bounds")
