import itertools,json
from fractions import Fraction as Q
p,z=Q(1,8),Q(1,4)
def risk(a):
    return sum(min((1-p)*z**sum(x)*(1-z)**(a-sum(x)),p*(1-z)**sum(x)*z**(a-sum(x)))
               for x in itertools.product(range(2),repeat=a))
r=[str(risk(a)) for a in range(3)]
assert r==["1/8","1/8","7/64"]
print(json.dumps(r))
