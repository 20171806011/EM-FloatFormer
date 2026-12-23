from itertools import combinations
from functools import cache
from fractions import Fraction as F
import json
def masks(n,k):return [sum(1<<i for i in z) for z in combinations(range(n),k)]
def cover(n,l,k):
    states=masks(n,k)
    candidates=masks(n,l)
    covers=[sum(1<<i for i,x in enumerate(states) if not x&~y) for y in candidates]
    by=[[j for j,p in enumerate(covers) if p>>i&1] for i in range(len(states))]
    @cache
    def go(U,h):
        if not U:return ()
        if h<=0:return None
        i=(U&-U).bit_length()-1
        for j in by[i]:
            tail=go(U&~covers[j],h-1)
            if tail is not None:return (candidates[j],)+tail
        return None
    for h in range(1,len(states)+1):
        out=go((1<<len(states))-1,h)
        if out is not None:return out
def validate(hot,protected,n,D,A):
    # Actual cumulative unavailable checked for every lane and stage-boundary drift.
    lanes=[j for j in range(n) for _ in range(D) if hot>>j&1]+list(range(n))
    phases=[0]*(D*hot.bit_count())+[1]*n
    spent=0; actions=[]
    for i,j in enumerate(lanes):
        a='cheap'
        if phases[i] and (protected>>j&1):
            a='audit' if spent<A else 'backup'
            spent+=a=='audit'
        actions.append(a)
    for j in range(n):
        for tau in range(len(lanes)+1):
            misses=0; informed=False
            for i,(ell,a) in enumerate(zip(lanes,actions)):
                if ell==j and i>=tau:
                    informed|=a=='audit'
                    misses+=(a=='cheap' and not informed)
            assert misses<=D
    assert actions.count('audit')==min(A,protected.bit_count())
    assert actions.count('backup')==max(0,protected.bit_count()-A)
    return actions.count('backup')
main={}
for n,l,k in [(5,4,2),(6,3,2),(7,3,2)]:
    C=cover(n,l,k)
    main[str((n,l,k))]=len(C)
    for x in masks(n,k):
        y=next(y for y in C if not x&~y)
        assert validate(x,y,n,2,1)==l-1
assert list(main.values())==[3,6,7]
replay=0; protect=0
for x in masks(8,4):
    y=0
    for i in range(2):
        z=(x>>(4*i))&15
        w=z.bit_count(); ell=w+(4-w+1)//2
        ci=cover(4,ell,w)
        label=next(j for j,a in enumerate(ci) if not z&~a)
        y|=ci[label]<<(4*i)
    protect=max(protect,y.bit_count())
    validate(x,y,8,2,3)
    replay+=1
print(json.dumps(dict(exact_cover_numbers=main, streamed_hot_histories=replay,
                      maximum_streamed_protected=protect),indent=2,sort_keys=True))
