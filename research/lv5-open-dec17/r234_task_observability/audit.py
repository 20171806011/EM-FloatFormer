from fractions import Fraction as F
from itertools import product
from collections import Counter
import json
def rank(rows):
    a = [list(map(F,row)) for row in rows]
    r = 0
    for c in range(len(a[0])):
        j = next((j for j in range(r,len(a)) if a[j][c]),None)
        if j is None:
            continue
        a[r],a[j] = a[j],a[r]
        z = a[r][c]
        a[r] = [x/z for x in a[r]]
        for j in range(r+1,len(a)):
            z = a[j][c]
            a[j] = [x-z*y for x,y in zip(a[j],a[r])]
        r += 1
    return r
def ranks(d,menu):
    atoms = list(product(range(d),(1,-1)))
    public = [[4 for h,x in atoms]]
    signed = [[4*x for h,x in atoms]]
    for cell in menu:
        for y in (False,True):
            row = [3 if (h in cell)==y else 1 for h,x in atoms]
            public.append(row)
            signed.append([v*x for v,(h,x) in zip(row,atoms)])
    return [rank(public),rank(public+signed)]
out={"ranks":{},"decisions":{}}
for d in (2,3,5):
    full,cells=ranks(d,[{i} for i in range(d)]),ranks(d,[{0},set(range(1,d))])
    assert full==[d,2*d] and cells==[2,4]
    out["ranks"][str(d)]={"full":full,"cells":cells}
for coupled in (True,False):
    c=Counter()
    for h,u,f in product((1,-1),(1,-1),range(4)):
        c[h*(-1 if f==0 else 1),h if coupled else u]+=1
    rec=[sum(c[y,x] for x in (1,-1)) for y in (1,-1)]
    prior=max(sum(c[y,x] for y in (1,-1)) for x in (1,-1))
    paid=sum(max(c[y,x] for x in (1,-1)) for y in (1,-1))
    assert rec==[8,8] and prior==8 and paid==(12 if coupled else 8)
    out["decisions"]["coupled" if coupled else "uncoupled"]={
        "receipts":rec,"prior":prior,"paid":paid,"buy":paid-prior>2}
print(json.dumps(out,separators=(",",":")))
