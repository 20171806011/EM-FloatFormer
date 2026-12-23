from collections import Counter
from itertools import product
import json
signs=[[(-1)**(x&q).bit_count() for x in range(8)] for q in range(1,8)]
hist=Counter()
for cells in product(range(4),repeat=8):
    scores=[]
    for row in signs:
        buckets=[0]*4
        for cell,v in zip(cells,row): buckets[cell]+=v
        scores.append(sum(map(abs,buckets)))
    hist[min(scores)]+=1
assert hist == {0:8320,2:49152,4:8064}
print(json.dumps(hist,sort_keys=True))
