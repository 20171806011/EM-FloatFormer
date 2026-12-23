from collections import Counter
from itertools import product
import json
blind=[Counter(),Counter()]
identified=[]
for g in range(2):
    for c0,c1,*x in product(range(2),repeat=5):
        c=(c0,c1)
        blind[g][(c,*[v^c[g] for v in x])]+=1
    good=0
    for c in product(range(2),repeat=2):
        for x in range(2):
            signed=x^(x^c[g])
            candidates=[i for i in range(2) if c[i]==signed]
            assert g in candidates
            good+=(len(candidates)==1)
    identified.append(good)
assert blind[0]==blind[1] and identified==[4,4]
print(json.dumps(dict(blind_atoms=len(blind[0]),certified=identified),sort_keys=True))
