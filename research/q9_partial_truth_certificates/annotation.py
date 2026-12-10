from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from collections import Counter
from math import inf
from pathlib import Path
import numpy as np
import audit as a

def crit(c, k=3):
    return frozenset(i for i,v in enumerate(c)
                     if (v>0 and (i==0 or c[i-1]<v)) or
                        (v<k-1 and (i+1==len(c) or c[i+1]>v)))

def post_static(a,b,k=3):
    return 0 if a==b else len(crit(a,k)|crit(b,k))

def post_adapt(a,b,k=3):
    if a==b:return 0
    return min(max(len(crit(a,k)|{i}),len(crit(b,k)|{i}))
               for i,(v,w) in enumerate(zip(a,b)) if v!=w)

def pre_static(candidates,k=3):
    return 0 if len(candidates)<=1 else len(set.union(set(),*(set(crit(c,k)) for c in candidates)))

def brute_depth(candidates,k=3):
    # Membership/identity amongst the candidates; distinguishes nonmembership
    # as needed for the eventual old-vs-new differential score.
    if len(candidates)<=1: return 0
    n=len(candidates[0]); truths=tuple(combinations_with_replacement(range(k),n))
    types=[candidates.index(truth) if truth in candidates else -1 for truth in truths]
    @lru_cache(None)
    def depth(S):
        if len({types[i] for i in S})<=1:return 0
        best=n
        for j in range(n):
            children=[tuple(i for i in S if truths[i][j]==v) for v in range(k)]
            nonempty=[C for C in children if C]
            if len(nonempty)>1:best=min(best,1+max(depth(C) for C in nonempty))
        return best
    return depth(tuple(range(len(truths))))

def gain_menu(magnitudes,thresholds,lower=F(0),upper=None):
    # Exact ideal scalar gain on the pinned rational binary64 constants.
    def grade(v):return sum(v>=q for q in thresholds)
    m=tuple(sorted(magnitudes)) # sorted after applying any nonnegative gain
    lo=tuple(grade(lower*v) for v in m)
    path={lo}
    events=sorted({q/v for q,v in product(thresholds,m)
                   if v and lower<q/v and (upper is None or q/v<=upper)})
    for g in events:path.add(tuple(grade(g*v) for v in m))
    return tuple(sorted(path))

def final_replay(data):
    frames=list(a.records(data)); keep=np.delete(np.arange(30),a.ANCHOR)
    idx=np.array([np.roll(a.ORDER,-i)[:6] for i in range(29)])
    seats=Counter(); prest=Counter(); pre_d=Counter(); post=Counter(); limited=Counter()
    only_changed=0; pairs=Counter(); packet_bounds={}
    windows=[(None,None),(F(4,5),F(5,4)),(F(9,10),F(11,10))]
    for mode in (1,2,3):
        group=[r for r in frames if r[1]==mode]; _,_,z=group[0]
        thr=np.quantile(np.abs(z[keep]),[1/3,2/3],method='linear'); q=tuple(F(t) for t in thr)
        def cls(v):return np.searchsorted(thr,np.abs(v),side='right')
        old=np.sort(cls(z)[idx],axis=1)
        schemas=[]
        for j,I in enumerate(idx):
            x=tuple(F(k) for k in np.abs(z[I]))
            c=tuple(int(v) for v in old[j])
            menu=[]
            for lo,up in windows:
                s=set(gain_menu(x,q,lo or F(0),up)); s.add(c); menu.append(tuple(sorted(s)))
            schemas.append(menu)
        for seq,_,future in group[1:]:
            g=future[a.ANCHOR]/z[a.ANCHOR]; new=np.sort(cls(z*g)[idx],axis=1)
            b0=cls(future)
            assert np.array_equal(new,np.sort(np.searchsorted(thr,np.abs(z)*abs(g),side='right')[idx],axis=1))
            for panel,(u,v,t) in enumerate(zip(old,new,np.sort(b0[idx],axis=1))):
                u=tuple(u); v=tuple(v); t=tuple(t)
                assert v in schemas[panel][0]
                p,q=post_static(u,v),post_adapt(u,v)
                post[p,q]+=1
                if u!=v:
                    only_changed+=1
                    d=(t==v)-(t==u)
                    pairs[seq,mode,d]+=1
                for iw,(lo,up) in enumerate(windows):
                    if (lo is not None and abs(g)<float(lo)) or (up is not None and abs(g)>float(up)):continue
                    s=schemas[panel][iw]
                    assert v in s
                    prest[iw,pre_static(s)]+=1
                    pre_d[iw,brute_depth(s)]+=1
    return post,prest,pre_d,only_changed,pairs

def verify_small():
    pair_count=0
    for k,n in [(2,6),(3,6),(4,4)]:
        truths=tuple(combinations_with_replacement(range(k),n))
        for x in truths:
            wits={i for i in range(n) if any(tuple(j==v for j,v in zip(x,y)).count(False)==1 and x[i]!=y[i] for y in truths)}
            assert wits == crit(x,k)
            assert all(y==x for y in truths if all(y[i]==x[i] for i in wits))
        for a,b in combinations_with_replacement(truths,2):
            assert brute_depth(tuple(sorted({a,b})),k)==post_adapt(a,b,k)
            pair_count+=1
    return pair_count

if __name__=='__main__':
    print('Exact exhaustive adaptive-pair checks:',verify_small())
    post,prest,pred,changed,pairs=final_replay(Path('csi.bin').read_bytes())
    print('Changed panels:',changed,'post-candidate nonadaptive/adaptive depth joint histogram', sorted(post.items()))
    print('Pre-gain static',sorted(prest.items()))
    print('Pre-gain adaptive',sorted(pred.items()))
