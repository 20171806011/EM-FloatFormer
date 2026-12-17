"""Offline, deterministic and exact. No model files, external packages or calls."""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from itertools import product

BITS=(0,1)


def alphabet(r,n,i):
    if i==0:
        return tuple(product(BITS,range(1<<n),BITS))
    return tuple(product(BITS,range(n),BITS))


def routing(raw, kept, mode):
    routes=[]
    for i in range(1,len(raw)):
        if mode=='blind':
            routes.append(i % 2)
        elif i-1 in kept:
            routes.append(raw[i-1][2])
        else:
            routes.append(sum(raw[j][0] for j in kept if j<i) % 2)
    return tuple(routes)


def signed_projections(R,n,kept,mode):
    """Integer numerator of difference of two controlled marginals.
    Physical hidden beacon values are included in the comparison key."""
    total=Counter()
    visits=0
    unit=8*4**(R-1)
    cold=3*unit//4-3**(R-1)
    for raw in product(*(alphabet(R,n,i) for i in range(R))):
        p=sum(x[0] for x in raw) % 2
        j=sum(x[1] for x in raw[1:]) % n
        if not (raw[0][1]>>j)&1:
            continue
        routes=routing(raw,kept,mode)
        selected=tuple(raw[i] for i in kept)
        for hidden in product(BITS,repeat=R-1):
            weight=3**sum(hidden[i]==raw[i][2] for i in range(R-1))
            vq=cold+(unit//8 if hidden==routes else 0)
            for u,v in product(BITS,repeat=2):
                udelta=2 if u==p else -2
                vv=vq if raw[-1][2]==v else unit-vq
                total[hidden,u,v,selected,routes]+=weight*udelta*vv
                visits+=1
    return sum(a!=0 for a in total.values()),visits


def audit_marginals():
    cases=visits=0
    for R in (2,3,4):
        for mask in range((1<<R)-1):
            kept=tuple(i for i in range(R) if (mask>>i)&1)
            for mode in ('blind','local'):
                err,c=signed_projections(R,2,kept,mode)
                assert err==0,(R,kept,mode,err)
                cases+=1
                visits+=c
        assert signed_projections(R,2,tuple(range(R)),'local')[0]>0
    print('Controlled proper projections, including both targets and all hidden beacons:',
          cases,'exact equality checks;',visits,'integer path contributions.')


def audit_noisy_routes():
    cases=0
    for R in range(2,11):
        beta=F(3,4)**(R-1)
        for m in range(R):
            z=(0,)*(R-1)
            a=(1,)*m+(0,)*(R-1-m)
            vec=[]
            for w in product(BITS,repeat=R-1):
                post=3**sum(zz==ww for zz,ww in zip(z,w))
                vv=F(3,4)-beta/8+F(w==a,8)
                assert F(5,8)<=vv<=F(7,8)
                vec.append((post,vv))
            assert sum(p for p,_ in vec)==4**(R-1)
            success=sum(p*v for p,v in vec)/4**(R-1)
            assert success==F(3,4)-beta*(1-F(1,3)**m)/8
            assert (success==F(3,4))==(m==0)
            if m:
                assert F(3,4)-success>=beta/12
            cases+=1
    print('Noisy beacon posterior: all',cases,'explicit route budgets, R=2..10.')


def twirl(x,g,p,n):
    """Integer little-endian payload: result coordinate j is x[g+j] XOR p."""
    return sum(((((x>>((g+j)%n))&1)^p)<<j) for j in range(n))


def audit_signatures():
    cases=0
    deepest=0
    for n in range(1,8):
        ids={}
        @cache
        def stamp(rem,z,d):
            if not rem:
                raise ValueError('A stage-one residual still has a next read')
            if rem==1:
                sub=tuple(2*(((d>>j)&1)^p)+w for p,j,w in product(BITS,range(n),BITS))
            else:
                sub=tuple(stamp(rem-1,w,twirl(d,j,p,n)) for p,j,w in product(BITS,range(n),BITS))
            k=rem,z,sub
            return ids.setdefault(k,len(ids)+4)
        for R in range(2,11):
            for rem in range(1,R):
                for z in BITS:
                    full={stamp(rem,z,d) for d in range(1<<n)}
                    easy={stamp(rem,z,0),stamp(rem,z,(1<<n)-1)}
                    assert len(full)==1<<n and len(easy)==2
                    assert {stamp(rem,1-z,d) for d in range(1<<n)}.isdisjoint(full)
                    cases+=2
                    deepest=max(deepest,rem)
    print('Canonical residual cards:',cases,'per-route fiber checks; depth up to',deepest)


def greedy(n,r):
    size=1<<n
    masks=[sum(1<<y for y in range(size) if (x^y).bit_count()<=r) for x in range(size)]
    unseen=(1<<size)-1
    chosen=[]
    while unseen:
        x=max(range(size), key=lambda z:(masks[z]&unseen).bit_count())
        target=unseen&~masks[x]
        assert target<unseen
        chosen.append(x)
        unseen=target
    return tuple(chosen)


def audit_cover():
    tables=cases=0
    for n in range(1,9):
        for r in range(n//2+1):
            seed=greedy(n,r)
            closed={twirl(x,j,b,n) for x in seed for j in range(n) for b in BITS}
            assert len(closed)<=2*n*len(seed)
            for x in range(1<<n):
                y=min(closed,key=lambda y:((x^y).bit_count(),y))
                d=(x^y).bit_count()
                assert d<=r
                for g,p in product(range(n),BITS):
                    xx,yy=twirl(x,g,p,n),twirl(y,g,p,n)
                    assert yy in closed and (xx^yy).bit_count()==d
                    cases+=1
            tables+=1
    print('Orbit-closed deterministic covers:',tables,'tables,',cases,'exact transitions preserve distortion.')


if __name__=='__main__':
    audit_marginals()
    audit_noisy_routes()
    audit_signatures()
    audit_cover()
