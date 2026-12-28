"""Restricted future-reference menu: no two future edges may coexist.
Runs with standard-library Python. Uses independent all-simple-cycles evaluation vs
a compressed graph construction and compares with the full-reference problem.
"""
from b_delayed import encode,decode,all_cycles,ncomp
from b_math import edges,circulation
from itertools import product
from collections import Counter
import json
def internal_edges(n,H,F):
    c=ncomp(n,H)
    return tuple(e for e in F if ncomp(n,tuple(H)+(e,))==c)

def run(n=4,q=4):
    E=edges(n);gap=Counter();cfg=0;tot=0;checks=0
    for colour in product(range(3),repeat=len(E)):
        H=tuple(e for t,e in zip(colour,E) if t==1);F=tuple(e for t,e in zip(colour,E) if t==2)
        Fi=internal_edges(n,H,F);D=len(H)-ncomp(n,Fi)+ncomp(n,H)
        A=len(H)-ncomp(n,F)+ncomp(n,H+F);assert D<=A
        cfg+=1;gap[A-D]+=1
        menu=[()]+[(e,) for e in F]
        cs=[list(all_cycles(n,set(H+S))) for S in menu];bins={};sigset=set()
        for v in product(range(q),repeat=len(H)):
            x=dict(zip(H,v));b=encode(n,x,Fi,q);y=decode(n,H,Fi,q,b);sig=[]
            for S,cc in zip(menu,cs):
                z={e:0 for e in S}
                v1=[circulation(x|z,c,q) for c in cc];v2=[circulation(y|z,c,q) for c in cc]
                assert v1==v2;checks+=len(v1);sig.extend(v1)
            sig=tuple(sig);sigset.add(sig)
            if b in bins:assert bins[b]==sig
            else:bins[b]=sig
            tot+=1
        assert len(bins)==len(sigset)==q**D
    print(json.dumps(dict(q=q,n=n,configurations=cfg,old_assignments=tot,
      single_menu_cycle_answers=checks,full_menu_minus_single_exponent_hist=dict(gap)),indent=2,sort_keys=True))
if __name__=="__main__":run()
