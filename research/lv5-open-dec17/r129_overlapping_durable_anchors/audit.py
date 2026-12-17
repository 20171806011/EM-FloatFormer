from itertools import combinations
from functools import cache
from fractions import Fraction as F
import json

def rank(xs):
    a={}
    for x in xs:
        while x:
            u=x.bit_length()
            if u not in a:
                a[u]=x
                break
            x^=a[u]
    return len(a)
def policy(n,edges,target,R,p=F(1,2),first=None):
    es=tuple((1<<i)|(1<<j) for i,j in edges)
    @cache
    def v(live,failed,rows,left):
        Q=[1<<i for i in range(n) if live>>i&1]
        Q += [es[i] for i in range(len(es)) if rows>>i&1]
        if rank(Q)==rank(Q+[1<<target]): return F(1)
        if not left: return F(0)
        a=[F(0)]
        for i in range(n):
            w=1<<i
            if (live|failed)&w: continue
            a += [(1-p)*v(live|w,failed,rows,left-1)+p*v(live,failed|w,rows,left-1)]
        for i in range(len(es)):
            if rows>>i&1==0:
                a += [v(live,failed,rows|1<<i,left-1)]
        return max(a)
    bad=1<<target
    if first is None: return v(0,bad,0,R-1)
    w=1<<first
    return (1-p)*v(w,bad,0,R-2)+p*v(0,bad|w,0,R-2)

def sizes(n,e):
    groups=[{i} for i in range(n)]
    for a,b in e:
        h=next(s for s in groups if a in s)
        j=next(s for s in groups if b in s)
        if h is not j:
            groups=[s for s in groups if s is not h and s is not j]+[h|j]
    return [len(s) for s in groups]
def score(m,R,p): return 1-p**min(m-1,R-2)
@cache
def pack(n,k,R,p):
    return max([F(0)]+[m*score(m,R,p)+pack(n-m,k-m+1,R,p)
                              for m in range(2,min(n,k+1)+1)])
sizes_checked=0
for n in range(1,6):
    all_e=list(combinations(range(n),2))
    for R in range(3,8):
        best=[F(0)]*(len(all_e)+1); p=F(1,2)
        for mask in range(1<<len(all_e)):
            e=[edge for i,edge in enumerate(all_e) if mask>>i&1]
            z=sum(m*score(m,R,p) for m in sizes(n,e))
            best[len(e)]=max(best[len(e)],z)
            sizes_checked+=1
        for k,w in enumerate(best):
            assert max(best[:k+1])==pack(n,k,R,p)
rp=0
for n in range(2,6):
    e=tuple((0,j) for j in range(1,n))
    for R in range(3,8):
        for i in range(n):
            for p in (F(1,4),F(1,2),F(2,3)):
                assert policy(n,e,i,R,p)==score(n,R,p)
                rp+=1
path=((0,1),(1,2))
assert policy(3,path,2,4,first=0)==F(3,4)
assert policy(3,path,2,4,first=1)==F(1,2)
assert rank([3,6,5])!=rank([3,6,5,4]) # connected component fully erased
forward=[F(1,2)+pack(n,k,R,F(1,2))/(2*n) for n,k,R in [(3,2,4),(5,4,6)]]
assert forward==[F(7,8),F(31,32)]
ratios=[max(F(m,m-1)*score(m,R,F(1,2)) for m in range(2,40)) for R in range(3,9)]
assert ratios==[F(1),F(9,8),F(7,6),F(75,64),F(75,64),F(75,64)]
print(json.dumps({'exhaustive_graph_pack_comparisons':sizes_checked,
                  'rank_adaptive_star_checks':rp,
                  'per_edge_R3_to_R8':list(map(str,ratios)),
                  'path_far_first_vs_center_first':['3/4','1/2'],
                  'overlap_success':list(map(str,forward)),
                  'disjoint_success':['5/6','9/10']},indent=2))
