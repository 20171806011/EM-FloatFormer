from collections import Counter, defaultdict
from itertools import product, combinations
import json

rows=[(raw,(raw[0],raw[2],raw[1]) if raw[0] else raw) for raw in product(range(2),repeat=3)]
fixed, adaptive, recoded = [], [], []
for t in (1,2):
    counts=[]
    for pair in combinations(range(3),2):
        bins=defaultdict(Counter)
        for raw,cold in rows:
            bins[tuple(cold[i] for i in pair)][raw[t]]+=1
        counts.append(sum(max(bucket.values()) for bucket in bins.values()))
    fixed.append(counts)
    adaptive.append(sum(cold[3-t if cold[0] else t]==raw[t] for raw,cold in rows))
    recoded.append(sum(list(raw)[t]==raw[t] for raw,cold in rows))
assert (fixed,adaptive,recoded)==([[6,6,6],[6,6,6]],[8,8],[8,8])
print(json.dumps(dict(fixed=fixed,adaptive=adaptive,recoded=recoded),sort_keys=True))
