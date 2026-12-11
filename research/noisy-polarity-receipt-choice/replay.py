"""Exact unit-price receipts on two old polarity bits. Standard library only."""
from functools import cache
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb
import json

def parity(x, action):
    return (x & action).bit_count() % 2

def add(a,b): return tuple(x+y for x,y in zip(a,b,strict=True))

def dominant(rows):
    # Require a SINGLE attainable polynomial to dominate every competitor,
    # coefficient by coefficient. Raise, never take coefficients of different policies.
    for r in rows:
        if all(all(x >= y for x,y in zip(r,a,strict=True)) for a in rows): return r
    raise AssertionError('crossing or uncertified polynomial envelopes')

def symbolic(menu,n):
    @cache
    def bell(w,remaining,fixed):
        if remaining == 0:
            return tuple(comb(max(w),i) for i in range(n+1))
        opts=menu if fixed is None else fixed[:1]
        plans=None if fixed is None else fixed[1:]
        return dominant([
            add(*(bell(tuple(h+(parity(x,a)==y) for x,h in enumerate(w)),
                       remaining-1,plans) for y in (0,1))) for a in opts])
    z=(0,0,0,0)
    A=bell(z,n,None)
    words=list(combinations_with_replacement(menu,n))
    scores=[bell(z,n,w) for w in words]
    B=dominant(scores)
    return A,B,words[scores.index(B)],bell.cache_info().currsize

def numeric(menu,n,bad,den,target=None):
    good=den-bad
    def leaf(L):
        if target is None:return max(L)
        return max(sum(v for x,v in enumerate(L) if parity(x,target)==b) for b in (0,1))
    @cache
    def ap(L,h):
        if not h:return leaf(L)
        return max(sum(ap(tuple(v*(good if parity(x,a)==r else bad)
                                for x,v in enumerate(L)),h-1) for r in (0,1))
                   for a in menu)
    def brute(w):
        t=0
        for out in product((0,1),repeat=n):
            errs=[sum(parity(x,a)!=y for a,y in zip(w,out,strict=True)) for x in range(4)]
            t+=leaf([good**(n-e)*bad**e for e in errs])
        return t
    scale=4*den**n
    return F(ap((1,1,1,1),n),scale),F(max(brute(w) for w in combinations_with_replacement(menu,n)),scale)

def ev(C,s):
    return sum(c*s**i for i,c in enumerate(C))

def main():
    checks=singles=states=0; tables={}
    for name,menu in [('tree',(1,2)),('triangle',(1,2,3))]:
        t=[]
        for n in range(8):
            A,B,word,z=symbolic(menu,n); states+=z
            diff=tuple(x-y for x,y in zip(A,B,strict=True))
            if n<=4 or n==6 or (name=='triangle' and n==5): expected=(0,)*(n+1)
            elif n==5: expected=(0,4,12,12,4,0)
            elif n==7:
                l=20 if name=='tree' else 8
                expected=(0,l,4*l,6*l,4*l,l,0,0)
            assert diff==expected
            for b,d in [(1,6),(1,4),(1,3),(2,5)]:
                p=F(b,d); s=(1-2*p)/p
                P,Q=numeric(menu,n,b,d)
                assert P==p**n*ev(A,s)/4 and Q==p**n*ev(B,s)/4; checks+=1
                P1,Q1=numeric(menu,n,b,d,target=1)
                q=1-p
                maj=sum(F(comb(n,i))*q**i*p**(n-i) for i in range(n//2+1,n+1))
                if n%2==0: maj+=F(comb(n,n//2),2)*q**(n//2)*p**(n//2)
                assert P1==Q1==maj;singles+=1
            t.append(dict(n=n,adaptive_coeff=A,fixed_coeff=B,best_fixed_word=word,
                          quarter_success=[str(ev(C,F(2))/(4*4**n)) for C in (A,B)]))
        tables[name]=t
    out=dict(menu={'1':'A','2':'B','3':'A XOR B'},loss='whole-vector 0-1',
             result='exact probability of success, not error',
             certified_subproblems=states,independent_rational_joint_checks=checks,
             independent_named_mode_checks=singles,table=tables)
    print(json.dumps(out,sort_keys=True,indent=2))
if __name__=='__main__': main()
