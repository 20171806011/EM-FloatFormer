from collections import Counter
from itertools import product
from math import log2
import json
def h(p):return -p*log2(p)-(1-p)*log2(1-p) if 0<p<1 else 0.
def d(u):
    if not 0<u<1:return .5*u
    a,b=0.,.5
    for _ in range(50):
        m=(a+b)/2
        if h(m)<u:a=m
        else:b=m
    return (a+b)/2
def val(p):
    return min((1-p)*u+p*(1-u)+p*d(u)+(1-p)*d(1-u)
               for u in (i/1000 for i in range(1001)))
all3=[]; shuffled=[]; marg=[]
for mode in ((1,1),(0,2)):
    tr=Counter(); sh=Counter()
    for g,t,z,u in product((0,1),(0,1),range(4),(0,1)):
        y=t^(z<mode[g])
        tr[g,t,y]+=1; sh[g,u,y]+=1
    all3.append(tr); shuffled.append(sh)
    marg.append([Counter({s:sum(v for k,v in tr.items() if tuple(k[i] for i in ij)==s)
                          for s in product((0,1),repeat=2)}) for ij in ((1,2),(0,2),(0,1))])
assert all3[0]!=all3[1] and shuffled[0]==shuffled[1] and marg[0]==marg[1]
v=val(.5); sh=v-val(.25); ss=(v-val(0))/2
assert sh<.085<ss
print(json.dumps({"same_pairwise_laws":True,"same_shuffled_triplet_law":True,
                  "homogeneous_saving_grid":round(sh,6),"stratified_saving_grid":round(ss,6),
                  "homogeneous_buys":False,"stratified_buys":True},separators=(",",":")))
