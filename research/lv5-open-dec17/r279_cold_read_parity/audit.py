from collections import Counter
from itertools import product
import json

def sign(n): return (-1)**n.bit_count()
table = [tuple(sum(sign(x & q)*sign((code>>x)&1) for x in range(8))
               for q in range(1,8)) for code in range(256)]
hist = Counter(min(max(abs(x),abs(y)) for x,y in zip(a,b))
               for a,b in product(table,repeat=2))
assert hist == {0:15488,2:49152,4:896}
print(json.dumps(hist,sort_keys=True))
