from functools import cache
from itertools import combinations
from fractions import Fraction as F
import json

def universe(h):
    paths=[]
    for q in range(2**h,2**(h+1)):
        m=0
        while q>1:
            m|=1<<(q-2)
            q//=2
        paths.append(m)
    U=(1<<len(paths))-1
    probes=[sum(1<<l for l,p in enumerate(paths) if p>>j&1)
                 for j in range(2**(h+1)-2)]
    @cache
    def width(s):
        z=0
        while s:
            b=s&-s
            z|=paths[b.bit_length()-1]
            s^=b
        return z.bit_count()
    return U,probes,width
def adapt(h,K):
    U,Q,W=universe(h)
    @cache
    def go(S,k):
        if not k:return W(S)
        opts=[W(S)]
        for a in Q:
            l=S&a
            if l and l!=S:
                opts.append(max(go(l,k-1),go(S^l,k-1)))
        return min(opts)
    return go(U,K)

def static(h,K):
    U,Q,W=universe(h)
    out=W(U)
    for probes in combinations(Q,K):
        groups=[U]
        for a in probes:
            groups=[z for s in groups for z in (s&a,s&~a) if z]
        assert len(groups)<=K+1
        out=min(out,max(W(s) for s in groups))
    return out
@cache
def cuts(h,W):
    @cache
    def dp(d):
        if d==h:return {1:0}
        Q=[]
        for a,c in dp(d+1).items():
            Q.append((a,c))
            if not a or d+a<=W: Q.append((0,c+1))
        P={}
        for a,c in Q:
            for b,f in Q:
                z=a+b+bool(a+b)
                P[z]=min(P.get(z,10**9),c+f)
        return P
    return min((c for a,c in dp(0).items() if not a or a-1<=W),default=10**9)
def exact_cut(h,K):
    lo=h-1;hi=2**(h+1)-2
    while hi-lo>1:
        mid=(hi+lo)//2
        if cuts(h,mid)<=K: hi=mid
        else: lo=mid
    return hi
checks=0
A={}
for h in range(1,5):
    A[h]=[]
    for K in range(h+1):
        a=adapt(h,K)
        assert a==K+2**(h-K+1)-2
        A[h].append(a)
S={}
for h in range(1,5):
    S[h]=[]
    for K in range(min(2**(h+1)-2,h+1)+1):
        z=static(h,K)
        assert z==exact_cut(h,K)
        S[h].append(z); checks+=1
for h in range(1,8):
    for d in range(h+1):
        assert exact_cut(h,2**d-1)==d+2**(h-d+1)-2
    assert cuts(h,h)==2**h-1
all_K_checks=0
for h in range(1,7):
    for K in range(2**h):
        q=(K+1).bit_length()-1
        assert exact_cut(h,K)==q+2**(h-q+1)-2
        all_K_checks+=1
assert (A[4][4],S[4][4])==(4,8)
assert (A[3][2],S[3][2])==(4,7)
print(json.dumps({'adaptive_widths_h1_to_h4':A,'static_widths_small_schedules':S,
    'static_explicit_vs_tree_cut_checks':checks,'all_K_closed_form_vs_tree_cut_checks':all_K_checks,
    'h4_K4_adaptive_static':[4,8],'h3_K2_adaptive_static':[4,7],
    'pooled_common_anchor_example_error_h12_L120':str(F(12,2*(120+12))),
    'same_example_zero_error_static_lower_with_12_probes':120+sum(
        ((2**12+12)//13 +2**(12-d)-1)//2**(12-d) for d in range(1,13))},indent=2))
