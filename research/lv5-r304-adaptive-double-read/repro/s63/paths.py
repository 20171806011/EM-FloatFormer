"""R304 supplement 63. Directed uses may overlap at the two outer ports.
Verify signed polynomials after clearing the common positive path sum.
Run with Python 3.10 or later. No numerical dependencies.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import json
import loops

if not __debug__:
    raise RuntimeError('run without -O')

S = 10**11
Q,R,C = loops.Q,loops.R,loops.C
bit = loops.bit
# Queried path bit is always slot zero. All other slots use the listed order.
ROLE = {'P': (1,2), 'B': (2,2), 'M': (3,226), 'N': (3,46), 'D': (3,184),
        'R': (2,4), 'T': (3,228), 'I': (3,116)}
# p_low,p_high,s_low,s_high,e_low,e_high,(p+s+e)_high in thousandths.
BND = dict(P=(188,203,133,190,56,113,476),
           B=(126,201,23,169,0,113,469),
           T=(128,236,26,227,0,113,566),
           U=(184,280,115,310,0,113,690))
for names in ('BR','TMD','UNI'):
    for ch in names[1:]:
        BND[ch]=BND[names[0]]


def catalogue():
    for a,b in product('PBMND','RTDI'):
        l,r = ROLE[a][0]-1,ROLE[b][0]-1
        for ext in permutations(range(l+r),r):
            fresh = [j for j in ext if j>=l]
            if fresh==list(range(l,l+len(fresh))):
                yield a+b,ext


REMAIN = {('MR',(1,)),('MR',(2,)),('MI',(1,2)),('MI',(2,1)),('MI',(2,3))}


def pack(v):
    return sum(t<<i for i,t in enumerate(v))


@lru_cache(None)
def legal(d):
    full=(1<<(1<<d))-1
    inp=[pack([bit(i,j) for i in range(1<<d)]) for j in range(d)]
    leaves=[0,full]+inp+[full^x for x in inp]
    return set(leaves)|{(x&t)|((x^full)&s) for x,s,t in product(inp,leaves,leaves)}


@lru_cache(None)
def monomial(i,j,k,upper):
    return Q[upper^(i<0)]**i * R[upper^(j<0)]**j * C[upper^(k<0)]**k


def old(a,b,L,H,ext,roles):
    left,right=(ROLE[s][1] for s in roles)
    for u,v,w in product(range(2),repeat=3):
        bits=(a,b)+ext+(u,v,w)
        known=([a^bit(left,u+2*L),b^bit(right,w+2*H)] + [0]*len(ext)
               + [u^bit(2,a+2*v),v^bit(4,u+2*w),w^bit(2,v+2*b)])
        yield (u+v+w,sum(known),-3),bits,known


def port(action,z,other,role,code,near):
    # Changes to q,r,c exponents relative to the common exterior.
    name,k,*flip=action
    if name=='d':
        assert k in range(4) and not flip
        if z!=(k if k<2 else other^(k-2)):
            return None
        return -z,0,1
    h,=flip
    assert h in (0,1)
    d,m = ROLE[role]
    if name=='w':
        assert k in (0,2,3,6) and near is not None
        signal={0:near,2:0,3:1,6:1-near}[k]
        f=bit(m,signal+2*code)
    else:
        assert name=='k' and k in legal(d-int(near is None))
        f=bit(k,code if near is None else near+2*code)
    return h*(1-2*z),z^f,0


def rewrite(row,a,b,L,H,ext,roles):
    typ,code,left,right=row
    assert not all(act[0]=='d' and act[1]>=2 for act in (left,right))
    qi=ci=0
    if typ=='pro2':
        subs=dict(code)
        assert len(subs)==len(code)
        for j,val in subs.items():
            assert 0<=j<len(ext) and 0<=val<2+2*len(ext)
            if val>=2:
                t=val//2-1
                assert t not in subs
                val=ext[t]^(val&1)
            if ext[j]!=val:
                return
            qi-=val
            ci+=1
        code=-1
    if typ=='tr':
        masks=tuple(code)
        assert len(masks) in (1,3) and all(m in legal(2) for m in masks)
        assert left[0] in ('w','d') and right[0] in ('w','d')
    else:
        assert typ in ('pro2','o') and left[0] in ('k','d') and right[0] in ('k','d')
        assert code==-1 or code in legal(2)
        masks=() if code==-1 else (code,)
    for y in product(range(2),repeat=len(masks)):
        z=(a,)+y+(b,)
        A=port(left,a,b,roles[0],L,y[0] if y else None)
        B=port(right,b,a,roles[1],H,y[-1] if y else None)
        if A is not None and B is not None:
            err=sum(y[j]^bit(m,z[j]+2*z[j+2]) for j,m in enumerate(masks))
            yield (qi+sum(y)+A[0]+B[0],err+A[1]+B[1],ci-len(y)+A[2]+B[2])


def column(roles,shared,n,state,terms):
    a,b,*outer=state
    ext=tuple(outer)
    L=pack(ext[:ROLE[roles[0]][0]-1])
    H=pack([ext[i] for i in shared])
    original=list(old(a,b,L,H,ext,roles))
    poly=Counter()
    base=0
    for row,coef in terms:
        assert type(coef)==int and coef>0
        if row[0]=='b':
            _,idx,j=row
            assert idx in range(n) and j in range(2)
            base+=coef*(1000*ext[idx]-283 if j else 115-1000*ext[idx])
            continue
        if row[0]=='c':
            _,idx,k=row
            assert idx in range(2) and k in range(7)
            bound=BND[roles[idx]][k]
            for power,bits,known in original:
                t=bits[idx]
                e=known[idx]
                f=t^e
                v=(t,f,e,t+f+e)[k//2]
                poly[power]+=coef*((1000*v-bound) if (k==6 or k%2) else (bound-1000*v))
            continue
        base-=coef*1000
        if row[0]=='const':
            _,loc,code=row
            assert len(set(loc))==len(loc) and 0<=code<1<<len(loc)
            assert all(i in range(n+5) for i in loc)
            for (u,v,w),bits,known in original:
                if pack([bits[i] for i in loc])==code:
                    poly[u-code.bit_count(),v-sum(known[i] for i in loc),w+len(loc)]+=1000*coef
        elif row[0]=='y':
            _,j=row
            assert j in range(4)
            if a+2*b==j:
                poly[-a-b,0,2]+=1000*coef
        else:
            for power in rewrite(row,a,b,L,H,ext,roles):
                poly[power]+=1000*coef
    for power,_,_ in original:
        poly[power]+=base
    return sum(c*monomial(i,j,k,int(c<0)) for (i,j,k),c in poly.items())/(1000*S)


def verify(records):
    full=set(catalogue())
    assert len(full)==87 and REMAIN<=full
    todo=full-REMAIN
    count=used=0
    worst=F(1)
    for roles,shared,terms in records:
        todo.remove((roles,tuple(shared)))
        n=max([ROLE[roles[0]][0]-2]+list(shared))+1
        for state in product(range(2),repeat=n+2):
            lower=column(roles,shared,n,state,terms)
            assert lower>0,(roles,shared,state,float(lower))
            count+=1
            worst=min(worst,lower)
        used+=len(terms)
    assert not todo
    print('PASS',len(records),used,count,worst*10**12//1)


if __name__=='__main__':
    loops.check()
    verify(json.loads(Path(__file__).with_name('paths.json').read_text(encoding='utf-8')))
