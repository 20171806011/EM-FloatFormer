from fractions import Fraction as F
from math import isqrt
import json
def root(f):
    a,b=isqrt(f.numerator),isqrt(f.denominator)
    assert F(a,b)**2==f
    return F(a,b)
p0=[F(1,10),F(9,10)*F(4,5),F(9,10)*F(1,5)]
p1=[F(9,10),F(1,10)*F(1,5),F(1,10)*F(4,5)]
q=[F(1,2),F(1,4),F(1,4)]
a=[F(3,5),F(12,25),F(12,25)]
assert all(root(x*y)==z*v for x,y,z,v in zip(p0,p1,q,a))
risk=sum(map(min,zip(p0,p1)))/2
assert risk==F(1,10)
assert F(3,8)**2 < F(3,16)
print(json.dumps(dict(risk=str(risk),midpoint=[str(root(x*y)) for x,y in zip(p0,p1)]),sort_keys=True))
