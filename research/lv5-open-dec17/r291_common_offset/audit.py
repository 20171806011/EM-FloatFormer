from fractions import Fraction as Q
from itertools import product
import json
p=Q(1,4)
eta=Q(1,8)
independent=sum(p**sum(x)*(1-p)**(5-sum(x)) for x in product(range(2),repeat=5) if sum(x)>2)
anchors=sum(min((1-p)*eta**sum(x)*(1-eta)**(3-sum(x)),p*(1-eta)**sum(x)*eta**(3-sum(x))) for x in product(range(2),repeat=3))
assert (independent,anchors)==(Q(53,512),Q(11,256))
print(json.dumps(dict(anchors=str(anchors),independent=str(independent),shared=str(p),wrong=str(p)),sort_keys=True))
