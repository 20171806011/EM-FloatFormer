"""Small exact nonlinear partition audit and block-product replay."""
from functools import lru_cache
from math import comb
import json

def parity(x):
    return x.bit_count()&1

def bound(n,k):
    return n-(sum(comb(n,j) for j in range(k+1)).bit_length()-1)

def exact(n):
    N=1<<n
    ALL=(1<<N)-1
    chars=[sum(parity(x&q)<<x for x in range(N)) for q in range(N)]
    reads=[chars[1<<i] for i in range(n)]

    @lru_cache(None)
    def fits(s,q,k):
        a=s&chars[q]
        if a in (0,s):
            return True
        return k>0 and any(
            0<(u:=s&r)<s and fits(u,q,k-1) and fits(s^u,q,k-1) for r in reads)

    outs={}
    for k in range(n+1):
        feasible=[[] for _ in range(N)]
        for s in range(1,ALL+1):
            if all(fits(s,q,k) for q in range(1,N)):
                feasible[(s&-s).bit_length()-1].append(s)
        for l in feasible:
            l.sort(key=int.bit_count,reverse=True)
        @lru_cache(None)
        def cover(s):
            if not s: return 0
            i=(s&-s).bit_length()-1
            return min(1+cover(s^r) for r in feasible[i] if s&r==r)
        m=cover(ALL)
        b=(m-1).bit_length()
        assert b>=bound(n,k)
        if k==1:
            assert b==n-((n+1).bit_length()-1)
        if k<n:
            assert b>=1 and (b==1)==(k>=n//2)
        else:
            assert b==0
        outs[k]=dict(exact_min_messages=m,exact_min_bits=b,degree_lower=bound(n,k))
    return outs

def baseline(n,k):
    s,r=divmod(n,k)
    sizes=[s+1]*r+[s]*(k-r)
    sites=[]
    for l in sizes:
        d=(l+1).bit_length()-1
        c=[*range(1,1<<d),*[0]*(l-((1<<d)-1))]
        sites.append((l,d,c,{v:i for i,v in enumerate(c) if v}))

    def encode(x):
        c=[]
        for l,d,col,ix in sites:
            u=x&((1<<l)-1); x>>=l
            t=sum(((u>>ix[1<<j])&1)<<j for j in range(d))
            im=sum(parity(w&t)<<i for i,w in enumerate(col))
            c.append(u^im)
        return tuple(c)

    def answer(x,q,m):
        ans,reads=0,0
        for a,(l,d,col,ix) in zip(m,sites):
            w=q&((1<<l)-1)
            z=0
            for i,c in enumerate(col):
                if w>>i&1: z^=c
            ans^=parity(a&w)
            if z:
                i=ix[z]
                ans^=((x^a)>>i)&1
                reads+=1
            x>>=l; q>>=l
        return ans,reads

    N=1<<n
    cache={encode(x) for x in range(N)}
    actual=n-sum(d for _,d,_,_ in sites)
    assert len(cache)==(1<<actual)
    for x in range(N):
        m=encode(x)
        for q in range(N):
            a,t=answer(x,q,m)
            assert a==parity(x&q) and t<=k
    return dict(bits=actual,checks=N*N,degree_lower=bound(n,k))

print(json.dumps(dict(
    arbitrary={n:exact(n) for n in range(1,5)},
    block={f'{n}/{k}':baseline(n,k) for n in range(1,9) for k in range(1,n+1)},
    intervals={f'{n}/{k}':[bound(n,k),n-k*((n//k+1).bit_length()-1)]
               for n,k in [(1023,1),(1023,4),(1023,16),(1023,64),(1023,128)]}),
    sort_keys=True,indent=2))
