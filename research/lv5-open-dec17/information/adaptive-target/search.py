from functools import lru_cache
from itertools import product,combinations
def sep(C,q,k, forcefirst=False, wantcert=False):
    n=len(C[0]); hyp=tuple((j,s) for j in range(len(C)) for s in [1,2])
    masks=[[[sum(1<<i for i,(j,s) in enumerate(hyp) if z in (C[j][a],(C[j][a]+s)%5))
             for z in range(5)] for a in range(n)]][0]
    values=[C[j][q] for j,s in hyp]
    @lru_cache(None)
    def go(P,V,L):
        if not P:return ()
        vals=set(values[i] for i in range(len(hyp)) if (P>>i)&1)
        if len(vals)==1 and V>>q&1:return next(iter(vals)),
        if not L:return None
        opts=[q] if (forcefirst and V==0 or L==1 and not(V>>q&1)) else range(n)
        for a in opts:
            if V>>a&1:continue
            children=[]
            for z in range(5):
                Q=P&masks[a][z]
                r=go(Q,V|1<<a,L-1)
                if r is None:break
                children.append(r)
            if len(children)==5:return (a,children)
        return None
    return go((1<<len(hyp))-1,0,k)
def explore(n):
    origin=(0,)*n
    nz=list(product(range(5),repeat=n))[1:]
    def ok(C,k):return all(sep(C,q,k) is not None for q in range(n))
    assert all(not ok((origin,x),2) for x in nz)
    W=[a for a in nz if ok((origin,a),3)]
    exists=None;safe_pairs=0
    D=set(W)
    for a,b in combinations(W,2):
        if tuple((y-x)%5 for x,y in zip(a,b)) not in D:continue
        safe_pairs+=1
        if ok((origin,a,b),3):
            exists=(origin,a,b)
            break
    return n,len(W),safe_pairs,exists
if __name__=='__main__':
 for n in [3,4,5]:print(explore(n),flush=True)
