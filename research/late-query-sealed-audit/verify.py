from fractions import Fraction as F
from itertools import product, combinations
from math import log1p, ceil, prod

checks=0
for p in ((F(1,2),F(1,2)),(F(1,3),)*3,(F(1,8),F(3,8),F(1,2)),(F(0),F(1,4),F(3,4))):
    labels=range(len(p))
    atoms=tuple((j,e) for j,e in product(labels,(0,1)) if p[j])
    for n in range(4):
        for d in (F(1,8),F(1,4),F(1,2)):
            for m in range(1,len(p)+1):
                for sub in combinations(labels,m):
                    got=F(0)
                    for t in product(atoms,repeat=n):
                        q=sum(prod(1+2*d*(2*e-1) if a==j else 1 for a,e in t)
                              for j in sub)/F(m)
                        got+=prod(p[a]/2 for a,e in t)*(q-1)**2
                    should=sum((1+4*d*d*p[j])**n-1 for j in sub)/(m*m)
                    assert got==should
                    checks+=1
print(f"{checks} exact chi-square comparisons")
assert 5*501**1979 < 261*500**1979 and 5*501**1980 >= 261*500**1980
print(f"20 queries, gap 0.1, errors 0.1 each: necessary N >= {ceil(log1p(4*20*.8*.8)/log1p(4*.1*.1/20))}")
