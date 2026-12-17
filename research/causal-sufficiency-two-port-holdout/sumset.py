from math import comb
import json
rows=[]
for d in range(1,9):
    for h in range(d+1):
        B=[x for x in range(1<<d) if x.bit_count()<=h]
        neighborhood={x:{y for y in range(1<<d) if (x^y).bit_count()<=h} for x in B}
        T=set.union(*neighborhood.values())
        assert T=={x^y for x in B for y in B}
        assert T=={t for t in range(1<<d) if t.bit_count()<=2*h}
        assert len(T)==sum(comb(d,k) for k in range(min(2*h,d)+1))
        assert all({x^y for y in B}==neighborhood[x] for x in B)
        rows.append([d,h,len(B),len(T)])
print(json.dumps(rows,separators=(',',':')))
