from collections import Counter,defaultdict
from itertools import product
from fractions import Fraction as F
from math import log2
import json
def ent(c):
    n=sum(c.values())
    return -sum((v/n)*log2(v/n) for v in c.values())
out={}; p=F(1,4)
for name in ("literal","majority"):
    e=F(0); L=0.
    for selection in product((0,1),repeat=3):
        frac=p**sum(selection)*(1-p)**(3-sum(selection))
        tab=defaultdict(Counter)
        for x in product((0,1),repeat=6):
            a,b=x[:3],x[3:]
            m=a[0] if name=="literal" else sum(a)>=2
            port=tuple(b[i] if c else a[i] for i,c in enumerate(selection))
            tab[m][port]+=1
            for i,c in enumerate(selection):
                e+=frac*F(int(m!=a[i]) if c and (name=="majority" or i==0) else F(1,2),64*3)
        L+=float(frac)*sum(sum(row.values())/64*ent(row) for row in tab.values())/3
    out[name]={"L":round(L,6),"e":str(e)}
print(json.dumps(out,separators=(",",":")))
