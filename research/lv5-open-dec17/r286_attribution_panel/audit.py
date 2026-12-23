import json
from itertools import product
rows={}
for w in ('layout','reader','erased'):
    a=[0]*5
    for x,u,v,r,z in product(range(2),repeat=5):
        record=(u,v if w=='erased' else x)
        registry=int(w=='reader')
        native=lambda address: record[0 if w=='reader' else address]^r
        outputs=[x^r,native(registry),native(1),record[registry]^r,record[1]^z]
        a=[k+int(y==x^r) for k,y in zip(a,outputs)]
    rows[w]=a
assert rows==dict(layout=[32,16,32,16,16],reader=[32,16,16,32,16],erased=[32,16,16,16,16])
print(json.dumps(rows,sort_keys=True))
