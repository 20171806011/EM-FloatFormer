#!/usr/bin/env python3
"""No external packages. All counts, checks and bounds use integers."""
from collections import Counter
from itertools import combinations, product
from math import comb
import json

def direction(L, a):
    if a == 0:
        return 0
    return (1 << (a-1)) if a <= L else ((a-L) << 1) + 1

def toggle(j):
    return 0 if not j else 1 << (j-1)

def readbank(reg, start, width):
    s = 0
    block = (reg >> start) & ((1 << width)-1)
    while block:
        s ^= (block & -block).bit_length()
        block &= block-1
    return s

def packed(d,k,reg,t):
    x = 0
    for i in range(k):
        x = d*x + readbank(reg, ((t+i)%k)*(d-1), d-1)
    return x

def cycle(d,k,reg,t,a):
    off = (t%k)*(d-1)
    col = readbank(reg,off,d-1) ^ a
    return reg ^ (toggle(col) << off)

def walk(L,reg):
    v = 0
    while reg:
        v ^= direction(L,(reg&-reg).bit_length())
        reg &= reg-1
    return v

def witness(r,k):
    d,L,Q = 1<<r,r*k,1<<(r*k)
    full=Q<=4096
    xs = range(Q) if full else sorted({0,1,2,3,Q//2-1,Q//2,Q-1,Q//3,Q//5})
    assert d-1>=L
    directions = [direction(L,a) for a in range(d)]
    assert len(set(directions))==d and min(directions)==0 and max(directions)<Q
    assert set(1<<j for j in range(L)) <= set(directions)
    controls = range(Q) if Q<=256 else [0,1,Q//3,Q//2,Q-1]
    for x,y in product(controls,repeat=2):
        masses=[2*Q+x,2*Q+y,2*Q-x,2*Q-y]
        assert min(masses)>Q and max(masses)<3*Q and sum(masses)+(d-4)*2*Q==2*d*Q
        assert len({d*x%Q+a for a in range(d)})==len({y^g for g in directions})==d
    for z in xs:
        xreg=yreg=x=y=0
        for t in range(L):
            a=z>>(r*(L-1-t)) & (d-1)
            c=t+1 if z >> t & 1 else 0
            xx=cycle(d,k,xreg,t,a)
            yy=yreg^toggle(c)
            assert (xx^xreg).bit_count()<=1 and (yy^yreg).bit_count()<=1
            assert xx.bit_length()<=k*(d-1) and yy.bit_length()<=d-1
            x=(d*x+a)%Q
            y^=directions[c]
            if L<=64 or t==L-1:
                assert x==packed(d,k,xx,t+1) and y==walk(L,yy)
            xreg,yreg=xx,yy
        assert x==y==z
    return dict(full_reach=full,reach_each=len(xs),mass_and_symbol_rows=len(controls)**2)

def local_construction(d):
    # Only two ticks, k=2: a cyclic orientation for the internal moves.
    width=3*d//2
    first=range(d)
    external=list(range(d,width+1))
    decode0={0:0}
    decode1={toggle(a):a for a in first}
    decode2={}
    assert decode0[0]==0 and len(decode1)==d
    for a in first:
        assert decode1[toggle(a)]==a and toggle(a).bit_count()<=1
        row=external+[(a+j)%d for j in range(1,d//2)]
        assert len(row)==len(set(row))==d and a not in row
        for c,x in enumerate(row):
            v=toggle(a)^toggle(x)
            assert v not in decode2 and v.bit_length()<=width
            assert (v^toggle(a)).bit_count()<=1
            decode2[v]=d*a+c
    assert sorted(decode2.values())==list(range(d*d))
    assert d*(width-1)+1-comb(d,2)<d*d<=d*width+1-comb(d,2)
    return dict(d=d,two_tick=width,full=2*(d-1),endpoints=len(decode2))

def ball(b,h):
    return sum(comb(b,j) for j in range(h+1))

def first_union(b,h,d):
    return ball(b,h)-comb(b+1-d,h)

def neighborhoods():
    done=0
    for b in range(1,9):
        seq=[toggle(i) for i in range(b+1)]
        for d in range(1,b+2):
            for centers in combinations(seq,d):
                ctr=Counter(min((p^q).bit_count() for q in centers) for p in range(1<<b))
                for h in range(1,b+2):
                    assert sum(ctr[i] for i in range(h))==first_union(b,h,d)
                    done+=1
    return done

def binary(lo,hi,ok):
    assert ok(hi)
    while lo<hi:
        mid=(lo+hi)//2
        if ok(mid): hi=mid
        else: lo=mid+1
    assert ok(lo)
    return lo

def sample(r,k,run):
    d=1<<r
    assert k*r<=d-1
    Q=d**k
    hi=k*(d-1)
    naive=binary(d-1,hi,lambda b:ball(b,k)>=Q)
    local=binary(d-1,hi,lambda b:first_union(b,k,d)>=Q)
    def passes(b):
        vol=0
        for h in range(k+1):
            vol+=comb(b,h)
            if h and vol<2*d**h-d**max(0,2*h-k):
                return False
        return True
    allh=binary(d-1,hi,passes)
    assert allh>=2*(d-1)
    lower=max(local,allh)
    assert d*k<3*lower
    for t in (2,6,16,256):
        assert d*k*(t-1)**t<=lower*t**t
    if lower<=10000:
        assert d**k*lower**lower*k**k<=lower**k*(lower+k)**lower
    if k==2:
        assert local==3*d//2 and allh==hi
    if r==k and r>=5:
        assert lower>((r-5)//3)*(d-1)
    result=dict(r=r,k=k,d=d,abstract_bits=r*k,labels=str(Q),Y=d-1,
                X_lower=lower,X_upper=hi,plain_ball=naive,first_union=local,
                all_reverse_blocks=allh)
    if run: result.update(witness(r,k))
    return result

def whole_cube():
    d,k,L=8,2,6
    ret={}
    for name,b in [('X',14),('Y',7)]:
        phase=range(k) if name=='X' else [0]
        def report(p,t):
            return packed(d,k,p,t) if name=='X' else walk(L,p)
        def next_reg(p,t,a):
            return cycle(d,k,p,t,a) if name=='X' else p^toggle(a)
        edges=0
        for p in range(1<<b):
            for t in phase:
                z=report(p,t)
                assert 0<=z<64
                kids=set()
                for a in range(d):
                    q=next_reg(p,t,a)
                    assert (q^p).bit_count()<=1 and q.bit_length()<=b
                    y=report(q,t+1)
                    assert y==((z*d+a)%64 if name=='X' else z^direction(L,a))
                    kids.add(y)
                    edges+=1
                assert len(kids)==d
        # Growth on the actual selected reachable sets; no private state.
        R={0}; sizes=[1]; doubled=[]
        for t in range(2*(d-1)):
            layer={p:{next_reg(p,t,a) for a in range(d)} for p in R}
            S=set().union(*layer.values())
            dest={q:{next_reg(q,t+1,a) for a in range(d)} for q in S}
            returns=[sum(p in dest[q] for q in layer[p]) for p in R]
            if name=='X':
                assert set(returns)=={1}
                assert (d-1)*len(R)+d*len(S)<=(b+1)*len(S)
            else:
                assert set(returns)=={d}  # deliberate negative control
            doubled.append(max(returns))
            sizes.append(len(S))
            R=S
        if name=="X": assert sizes[8] != 1<<b  # failed short-horizon control
        assert len(R)==1<<b
        ret[name]=dict(edges=edges,layer_sizes=sizes,max_immediate_returns=doubled)
    return ret

def block_returns(d,k,h):
    # Fix an old logical word; for each h-block, collect the possible
    # target of a further h-block. Incidence of any one returning target
    # counts how many distinct first blocks can lead to it.
    Q=d**k
    ctr=Counter()
    for a in range(d**h):
        for b in range(d**h):
            ctr[(a*d**h+b)%Q]+=1
    assert max(ctr.values())==d**max(0,2*h-k)
    return [d,k,h,max(ctr.values())]

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    runs=[(3,2),(4,2),(4,3),(5,4),(5,5),(6,6),(8,8),(8,31),(10,10),(10,100)]
    cases=[sample(r,k,True) for r,k in runs]+[sample(17,17,False)]
    print(json.dumps(dict(cases=cases,local_k2=[local_construction(1<<r) for r in range(3,9)],
        first_union_tests=neighborhoods(),whole=whole_cube(),
        block_counts=[block_returns(d,k,h) for d,k in [(8,2),(16,3),(32,5)]
                      for h in range(1,k+1) if d**(2*h)<=2_000_000]),
        sort_keys=True,indent=2))
