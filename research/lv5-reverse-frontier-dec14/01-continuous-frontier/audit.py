#!/usr/bin/env python3
"""Exact rational synthetic check. No physical inputs, external packages or fit."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod

Z, O = Q(), Q(1)
P = (7,31,5,3,11,13,17,19,23,29,37,41)


def denom(p):
    assert p>=3 and p%2 and all(p%q for q in range(3,isqrt(p)+1,2))
    return 2**(p.bit_length()-2)


def noise(p):
    return Q(denom(p),denom(p)+p)


PS = tuple(map(noise,P))
assert all(Q(1,5)<p<Q(1,3) for p in PS)


def compress(rows):
    out=[]
    for a,b,c in rows:
        if a==b or not c:
            continue
        if out and out[-1][1]==a and out[-1][2]==c:
            out[-1]=(out[-1][0],b,c)
        else:
            out.append((a,b,c))
    return tuple(out)


def interval(a,b):
    return ((Q(a),Q(b),1/(Q(b)-Q(a))),)


def integral(d):
    return sum(((b-a)*c for a,b,c in d),Z)


def quantile(d,q):
    if q==0:
        return d[0][0]
    for a,b,c in d:
        v=(b-a)*c
        if q<=v:
            return a+q/c
        q-=v
    raise ValueError("missing quantile")


def splits(d, win):
    for a,b,c in d:
        cuts=sorted({a,b,*[t for w in win for t in w if a<t<b]})
        for l,h in zip(cuts,cuts[1:]):
            yield l,h,c,any(v<=l and h<=w for v,w in win)


def update(d,w,y,p):
    raw = [(a,b,c*(1-p if y==inside else p)) for a,b,c,inside in splits(d,w)]
    norm=integral(raw)
    return norm,compress((a,b,c/norm) for a,b,c in raw)


def win_for(d, middle):
    return ((quantile(d,Q(1,4)),quantile(d,Q(3,4))),) if middle else ((Q(),quantile(d,Q(1,2))),)


def init(n,b):
    assert all(0<=b0<=n0 for b0,n0 in zip(b,n,strict=True))
    return [(z,tuple(interval(Q(k,1<<r),Q(k+1,1<<r)) for k,r in zip(z,b,strict=True)))
            for z in product(*(range(1<<r) for r in b))]


def levels(n,T):
    nm=max(n)
    D=2**(nm+T.bit_length())
    out=[D]
    for t in range(T):
        s=2**(nm+t)*prod(P[:t])
        q=prod(j+denom(j) for j in P[:t])
        D*=4*s*q
        out.append(D)
    return out


def construct(n,b,T,choose,tally):
    cur=[(z,(),d) for z,d in init(n,b)]
    grid=levels(n,T)
    for t in range(T):
        nxt=[]
        for z,h,d in cur:
            axis,mid=choose(z,h,t)
            w=win_for(d[axis],mid)
            tally["probe_nodes"]+=1
            tally["middle"]+=bool(mid)
            for a,c in w:
                assert grid[t+1]%a.denominator==0 and grid[t+1]%c.denominator==0
            for y in (False,True):
                norm,fit=update(d[axis],w,y,PS[t])
                assert norm==Q(1,2) and integral(fit)==1
                nxt.append((z,h+(y,),d[:axis]+(fit,)+d[axis+1:]))
                tally["branches"]+=1
        assert len({d for _,_,d in nxt})==len(nxt)
        tally["strict_at_depth"]+=len(nxt)
        cur=nxt
    return cur


def check_policy_grid():
    tally=Counter()
    for n,b,T in [((1,),(1,),10),((2,1),(1,1),7),((2,0,1),(1,0,0),8),((0,)*4,(0,)*4,9)]:
        def choose(z,h,t):
            m=sum(j*int(q) for j,q in enumerate(h,1))+sum(z)
            return (m+t)%len(n), (m+t)%3==1
        c=Counter()
        out=construct(n,b,T,choose,c)
        assert len(out)==1<<(sum(b)+T)
        print(f"online d={len(n)} b={sum(b)} T={T} terminal={len(out)} grid_denominator_bits={levels(n,T)[-1].bit_length()}",
              dict(sorted(c.items())))
        tally.update(c)
    # All 2^7 deterministic coordinate choices in the depth-3 seedless tree.
    # Both quantile families are used at independently frozen node parities.
    def node(h):
        ans=(1<<len(h))-1
        for j,q in enumerate(h):
            ans+=(1<<j)*q
        return ans
    gains=set()
    for tab in product(range(2),repeat=7):
        def choose(_z,h,_t):
            k=node(h)
            return tab[k],k%2
        out=construct((0,0),(0,0),3,choose,tally)
        assert len(out)==8
        gain=(tab[:1].count(0),tab[1:3].count(0),tab[3:].count(0))
        gains.add(gain)
    assert len(gains)==2*3*5
    print("seedless coordinate tables=128 and exact stage-count vectors=30; cumulatives",dict(sorted(tally.items())))


def check_ratios():
    for t in range(1,len(P)+1):
        codes=sorted(prod(j if s else denom(j) for j,s in zip(P[:t],profile,strict=True))
                     for profile in product(range(2),repeat=t))
        assert len(set(codes))==1<<t and codes[-1]==prod(P[:t])
        mu=min(Q(b-a,b) for a,b in zip(codes,codes[1:]))
        assert mu>=Q(1,prod(P[:t]))
        if t in (1,3,6,9,12):
            print(f"prime-path T={t}, distinct={len(codes)}, exact ratio separation={mu}")


def resonance():
    A=((Z,Q(1,2)),)
    a=((Q(1,4),Q(5,12)),(Q(1,2),O))
    b=((Z,Q(1,4)),(Q(7,12),O))
    d=((Z,Q(1,2)),(Q(5,6),O))
    e=((Z,Q(5,12)),(Q(7,12),Q(5,6)))
    cur={():interval(Z,O)}
    for t in range(3):
        nxt={}
        for h,p in cur.items():
            w=({():A,(True,):a,(False,):d,(True,True):b,(False,True):e}).get(h,win_for(p,False))
            assert len(w)<=2
            for y in (False,True):
                norm,f=update(p,w,y,Q(1,4))
                assert norm==Q(1,2)
                nxt[h+(y,)]=f
        cur=nxt
    assert cur[(True,True,True)]==cur[(False,True,True)]
    keys=set(cur.values())
    assert len(keys)==7
    print("resonant 3-read two-window model: 8 equiprobable paths, 7 distinct posterior labels,",
      "match=",cur[(True,True,True)])


def triplet(d0,p):
    lam=(1-p)/p
    a=(lam-1)/(4*lam)
    q=(lam*lam+4*lam-1)/(16*lam)
    if q>Q(1,2):
        return None
    def W(*rows):
        return tuple((quantile(d0,u),quantile(d0,v)) for u,v in rows if u<v)
    special={():W((Z,Q(1,2))),
             (True,):W((q-a,q),(Q(1,2),O)),
             (False,):W((Z,Q(1,2)),(O-a,O)),
             (True,True):W((Z,q-a),(O-q,O)),
             (False,True):W((Z,q),(O-q,O-a))}
    prev={():d0}
    widths=[]
    for _ in range(3):
        now={}
        for h,d in prev.items():
            w=special.get(h,win_for(d,False))
            for y in (False,True):
                pn,nd=update(d,w,y,p)
                assert pn==Q(1,2)
                now[h+(y,)]=nd
        prev=now
        widths.append(len(set(now.values())))
    assert widths==[2,4,7] and prev[True,True,True]==prev[False,True,True]
    return set(prev.values())


def block_clock():
    p_near=[Q(1,m) for m in (3,4,5,7,11)] + [Q(n,83) for n in range(17,41)]
    near=Counter()
    for p in p_near:
        lam=(1-p)/p
        result=triplet(interval(0,1),p)
        assert (lam**2-4*lam-1<=0)==bool(result)
        near["seven" if result else "above_threshold"]+=1
    print("rational resonance phase candidates",dict(sorted(near.items())))
    for d,b,m in [(1,1,4),(2,1,3)]:
        geometries=[ds for _,ds in init((1,)+(0,)*(d-1),(b,)+(0,)*(d-1))]
        widths=[len(geometries)]
        for t in range(m):
            axis=t%d
            next_stage=[]
            for p in geometries:
                nxt=triplet(p[axis],PS[t])
                assert len(nxt)==7
                next_stage.extend(p[:axis]+(q,)+p[axis+1:] for q in sorted(nxt))
            assert len(next_stage)==len(set(next_stage))
            assert next_stage[0] != geometries[0]
            widths.append(len(next_stage))
            geometries=next_stage
        assert widths==[2**b*7**i for i in range(m+1)]
        print(f"live merged posterior composition d={d} triplets={m}: {widths}; cross-parent collisions=0")


def log1_unit(q,N=28):
    assert Q(1,2)<=q<=2
    a=(q-1)/(q+1)
    val=2*sum((a**(2*i+1)/Q(2*i+1) for i in range(N)),Z)
    err=2*abs(a)**(2*N+1)/(Q(2*N+1)*(1-a*a))
    return val-err,val+err


L2=log1_unit(Q(2))


def log2_bounds(q):
    q=Q(q)
    assert q>0
    k=0
    while q>2:
        k+=1
        q/=2
    while q<Q(1,2):
        k-=1
        q*=2
    a,b=log1_unit(q)
    return k+min(a/t for t in L2),k+max(b/t for t in L2)


def self_log(d):
    lo=hi=Z
    for a,b,c in d:
        v,u=log2_bounds(c)
        lo+=(b-a)*c*v
        hi+=(b-a)*c*u
    return lo,hi


def binary_entropy(p):
    lp,up=log2_bounds(p)
    lq,uq=log2_bounds(1-p)
    return -p*up-(1-p)*uq, -p*lp-(1-p)*lq


def exact_bracket(x,den=10**8):
    a,b=x
    lo=a*den//1
    hi=-((-b*den)//1)
    return (str(Q(lo,den)),str(Q(hi,den)))


def forecasts():
    _,L=update(interval(0,1),((Z,Q(1,2)),),True,PS[0])
    _,R=update(interval(0,1),((Z,Q(1,2)),),False,PS[0])
    assert (quantile(L,Q(1,2)),quantile(R,Q(1,2)))==(Q(9,28),Q(19,28))
    lp,_=update(L,win_for(R,False),True,PS[1])
    rp,_=update(R,win_for(L,False),True,PS[1])
    assert (lp,rp)==(Q(194,273),Q(79,273))
    a,b=binary_entropy(lp)
    assert 1-b>Q(8,100)
    h0,h1=binary_entropy(Q(1,4))
    assert h0>Q(8,10)
    print("frozen prospective forecast: honest Y2=1/2, wrong=194/273 or 79/273;",
          "feedback-minus-wrong bit bracket",exact_bracket((1-b,1-a)),
          "rectangular-minus-XOR bracket",exact_bracket((h0,h1)))


def finite_old_screen():
    # All binary old compressors of a 2x2 atom table. Check supports of their
    # blind and one-probe posteriors by exact enumeration, not a Lean substitute.
    atoms=list(product(range(2),repeat=2))
    counts=Counter()
    for tab in product(range(2),repeat=4):
        maps=[set(z for i,z in enumerate(atoms) if tab[i]==v) for v in (0,1)]
        bal=len(maps[0])==len(maps[1])==2
        if not bal:
            counts["unbalanced"]+=1
            continue
        rect=all(len(c)==prod(len(set(z[j] for z in c)) for j in range(2)) for c in maps)
        counts["rectangular" if rect else "XOR"]+=1
        for j in range(2):
            for side in (0,1):
                for m in (0,1):
                    for y in (0,1):
                        post = {z:Q(3,4) if (z[j]==side)==y else Q(1,4) for z in maps[m]}
                        assert all(post.values()) and set(post)==maps[m]
        if not rect:
            assert all(all(len(set(z[j] for z in c))==2 for j in range(2)) for c in maps)
    assert dict(counts)=={"unbalanced":10,"rectangular":4,"XOR":2}
    print("old 2x2 cache tables=16",dict(sorted(counts.items())))


def static_and_scan():
    candidates=list(combinations(range(9),2))
    counts=Counter()
    for windows in product(candidates,repeat=3):
        sig={tuple(l<=x<r for l,r in windows) for x in range(8)}
        assert len(sig)<=7
        counts[len(sig)]+=1
    print("static three intervals on eight atom centers",dict(sorted(counts.items())))
    m=10
    small=Counter()
    for k in range(m+1):
        errs=defaultdict(Q)
        tot=Z
        for y in product((False,True),repeat=m):
            pr=prod((1-p if r==(j<k) else p) for j,(r,p) in enumerate(zip(y,PS[:m],strict=True)))
            t=M=ans=0
            for j,r in enumerate(y,1):
                t+=2*r-1
                if t>M:
                    M,ans=t,j
            direct=[sum(q==(j<s) for j,q in enumerate(y)) for s in range(m+1)]
            assert ans==direct.index(max(direct))
            errs[abs(k-ans)]+=pr
            tot+=pr
            small["prefix_scan"]+=1
        assert tot==1
        for r in range(1,m+1):
            err=sum(v for d,v in errs.items() if d>=r)
            assert err<=min(O,2*Q(19,20)**r)
            small["exact_tails"]+=1
        small["true_cells"]+=1
    print("scan checks",dict(sorted(small.items())))


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    check_policy_grid()
    check_ratios()
    resonance()
    block_clock()
    forecasts()
    finite_old_screen()
    static_and_scan()
    print("PASS exact probabilities, exact log brackets and finite arithmetic; no real data.")


if __name__=="__main__":
    main()

