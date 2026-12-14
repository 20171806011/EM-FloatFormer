"""Replay the late-mode certificates using only Python integers/Fractions.
No LP solver, compiler, network, randomness, or external data required.
All coefficient checks are exact, simultaneously in every BSC parameter.
"""
from itertools import combinations, permutations, product
from fractions import Fraction
from functools import lru_cache
from collections import Counter
import json

from controllers import (AFF, AFF2, CERT, H, KINDS, MODES, PART, V, Y,
                         act, automorphisms, compile_key, distribution, dot, lock, max_size,
                         eval_homogeneous, patterns, pullmask, pulltree,
                         q, quad, to_full, view)

if not __debug__:
    raise RuntimeError("Run without -O")


def add(*polys):
    return tuple(sum(p[i] for p in polys if i < len(p))
                 for i in range(max(map(len,polys))))


def scale(c,p):
    return tuple(c*x for x in p)


def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)


def diff(a,b):
    return add(a,scale(-1,b))


def equal(a,b):
    assert not any(diff(a,b)),(a,b)


def allowed(tree,kind):
    a,b,c,d = tree
    return ((kind == 'adaptive' or b == c)
            and (kind != 'one' or (a == 0 and d%4 == d//4)))


def trees(kind):
    return (t for t in product(V,V,V,range(16)) if allowed(t,kind))


def per_cost(t,z,y):
    """Numerator as a polynomial in w, correct receipt weight 1+w, flip weight 1."""
    a,b,c,d = (act(t,z,i,j)^y for i,j in product(range(2),repeat=2))
    return (a+b+c+d,2*a+b+c,a)


def exact_risk(k,kind,n,w):
    if k == 4:  # four-bit old linear construction; not the AND game
        return Fraction(n,2*n+w)
    if k == 5:
        k = 4
    if k == 7 and kind != "parallel":
        k = 8
    prior,_,R = CERT[k,kind]
    D = add(*prior)
    return Fraction(eval_homogeneous(R,len(D)+1,n,w),
                    (2*n+w)**2*eval_homogeneous(D,len(D)-1,n,w))


def orbit_cert(k,kind):
    """Check mixed strategy and adversary polynomial witnesses, incl. all trees."""
    prior,recipes,R = CERT[k,kind]
    y = Y[k]
    group = automorphisms(k)
    orbits = sorted({tuple(sorted({g[z] for g,_ in group})) for z in range(k)})
    D = add(*prior)
    assert len(orbits)==len(prior)
    assert min(x for p in prior for x in p)>=0 and D[0]>0 and D[-1]>0
    assert len(R)<=len(D)+2
    # Multiply all prior probabilities by 24*D; 24 clears 1,2,3,4,8.
    wt = {z:scale(24//len(O),p) for O,p in zip(orbits,prior) for z in O}
    assert all(24%len(O)==0 for O in orbits)
    equal(add(*wt.values()),scale(24,D))
    count = tight = 0
    for t in trees(kind):
        count += 1
        pay = add(*(mul(wt[z],per_cost(t,z,y[z])) for z in range(k)))
        gap = diff(pay,scale(24,R))
        assert min(gap)>=0,(k,kind,t,gap)
        tight += int(not any(gap))
    assert count == {"adaptive":8192,"parallel":1024,"one":32}[kind]
    if recipes:
        equal(add(*(p for _,p in recipes)),D)
        assert all(allowed(t,kind) and min(p)>=0 for t,p in recipes)
        for z in range(k):
            pay = add(*(mul(p,per_cost(pulltree(t,g,b),z,y[z]))
                        for t,p in recipes for g,b in group))
            equal(pay,scale(len(group),R))
    return {"orbits":orbits,"group_order":len(group),"polynomial_lower_tests":count,
            "identically_tight_trees":tight,"equalizing_orbit_mixture":bool(recipes)}


def normalized(k,kind):
    if k == 4:
        return (1,),(2,1)
    if k == 5:
        k = 4
    if k == 7 and kind != "parallel":
        k = 8
    prior,_,R = CERT[k,kind]
    return R,mul(add(*prior),(4,4,1))



def formulas(k,kind,p):
    """Independently transcribed p-domain table (argument p is a Fraction)."""
    if k==4:
        return p
    if k==5:
        if kind=="one":
            return (1+p)/(4-2*p)
        if kind=="parallel":
            return (2*p-p*p)*(1+4*p-4*p*p)/(1+8*p-8*p*p)
        return (4*p-2*p*p)/3
    if kind=="adaptive":
        return 3*p/2-p*p
    if kind=="one" or k==8:
        return Fraction(1,4)+p/2
    if k==6:
        return (1+4*p-4*p*p)/(6-4*p)
    return (1+2*p)*(2+6*p-9*p*p+2*p**3)/(11+10*p-16*p*p)


def circuit_check():
    """Auxiliary sanity checks for the written general one-probe lemma."""
    count=0
    for p in (Fraction(0), Fraction(1,8), Fraction(1,4), Fraction(2,5),
              Fraction(49,100), Fraction(1,2)):
        last=Fraction(1,2)
        for c in range(4,26,2):
            peak=0
            for m in range(1,c//2+1,2):
                q0=c-m
                a=p+(1-2*p)/c
                b=(1+(q0-2)*p)/(q0+1-2*p)
                lam=Fraction(q0)/(q0+1-2*p)
                assert lam*(p+(1-2*p)/q0)==1-lam*(1-p)==b
                if a<b:
                    assert Fraction(m,c)>=a
                else:
                    assert (1-b)/q0<=b/m
                    assert p+(1-2*p)*(1-b)/q0==b
                peak=max(peak,min(a,b))
                count+=1
            assert peak==min(a,b) and peak<=last
            if c==4:
                assert peak==formulas(5,"one",p)
            last=peak
    return count

def order_cert():
    """Risk is nondecreasing in maximal cell size. Also check 1/2 endpoint."""
    for kind in KINDS:
        for k in range(4,9):
            # Degrees after cross multiplication in homogeneous weights
            # are at most 10. Also explicitly check the no-flip endpoint.
            for n,w in [(0,1)]+[(1,i) for i in range(13)]:
                assert formulas(k,kind,Fraction(n,2*n+w))==exact_risk(k,kind,n,w)
        prev,den = normalized(4,kind)
        for k in range(5,9):
            nxt,new = normalized(k,kind)
            assert min(diff(mul(nxt,den),mul(prev,new)))>=0
            assert min(diff(new,scale(2,nxt)))>=0
            prev,den = nxt,new


def old_geometry():
    # Duplicated row coordinates or opposite answers detect collisions.
    for z in range(1,64):
        assert (not any(view(r,z)==0 for r in MODES))==bool(q(z))
    for r in MODES:
        assert len({view(r,z) for z in H}) == 8
    # Normalize any linear 3-bit safe code by its invertible y component.
    # Check all 512 x→y maps, including the matrices omitting just one mode.
    def apply(cols,x):
        return (cols[0] if x&1 else 0)^(cols[1] if x&2 else 0)^(cols[2] if x&4 else 0)
    tab = Counter()
    for cols in product(V,repeat=3):
        key = tuple(x for x in MODES if dot(x,apply(cols,x)))
        tab[key]+=1
    assert len(tab)==64 and all(len(k)%2==0 and c==8 for k,c in tab.items())
    assert all(tuple(x for x in MODES if x!=d) in tab for d in MODES)
    # Every eight-clique is a translate of an origin graph. Independent
    # check by permutations, not using the polynomial formula for Q.
    origin = []
    for perm in permutations(MODES):
        f = (0,)+perm
        if all(dot(x^t,f[x]^f[t]) for x,t in combinations(V,2)):
            origin.append(f)
    assert len(origin)==8 and tuple(map(quad,V)) in origin
    for f in origin:
        twist = tuple(f[i]^quad(i) for i in V)
        assert all(twist[i^j]==(twist[i]^twist[j]) for i,j in product(V,repeat=2))
        assert all(dot(i,twist[i])==0 for i in V)
    # Lower cert for all sizes: exact clique enumeration, affine rank
    # via parity restriction, and all four punctured packings.
    count = Counter()
    def all_origin(state,candidates):
        count[len(state)]+=1
        if 5<=len(state)<=7:
            # Attain every truth table up to global complementation.
            assert len({tuple(dot(s,t) for s in state) for t in H})==1<<(len(state)-1)
        for j,s in enumerate(candidates):
            all_origin(state+(s,),[t for t in candidates[j+1:] if q(t^s)])
    all_origin((0,),[s for s in H if q(s)])
    assert max(count)==8 and count[8]==8 and count[7]==56
    assert all(64*c%k==0 for k,c in count.items())
    assert [len(PART[k]) for k in range(4,9)]==[16,13,11,10,8]
    for k,part in PART.items():
        assert sorted(s for cell in part for s in cell)==list(H)
        assert max(map(len,part))==k
        assert all(q(s^t) for cell in part for s,t in combinations(cell,2))
    for budget in range(1,65):
        assert max_size(budget)==next(k for m,k in ((7,None),(9,8),(10,7),
               (12,6),(15,5),(63,4),(64,1)) if budget<=m)
        for s in H:
            index=lock(s,budget)
            assert 0<=index<budget
            if budget<8:
                assert index==0
            elif budget<64:
                assert s in PART[max_size(budget)][index]
            else:
                assert s==index
    return {"linear_matrices":512,"different_good_mode_sets":len(tab),
            "origin_permutations_checked":5040,"safe_origin_permutations":len(origin),
            "all_cliques_by_size":{k:64*c//k for k,c in sorted(count.items())},
            "partitions_by_max_size":{k:len(v) for k,v in PART.items()}}


def affine_transport():
    """Check every conjugated active prototype, noisy branches included.
    The 4-point AND prototypes use only low masks, so the third bit is free.
    Composition transports all orbit mixtures too.
    """
    proto=set()
    for (k,kind),(_,entries,_) in CERT.items():
        for t,_ in entries:
            if k==4:
                assert max(t[:3])<4
            proto.add((kind,t))
    count=0
    for g,b in product(AFF,range(2)):
        for kind,t in proto:
            s=pulltree(t,g,b)
            assert allowed(s,kind)
            for z,i,j in product(V,range(2),range(2)):
                assert act(s,z,i,j)==(act(t,g[z],i,j)^b)
                count+=1
    return count


def catalog():
    """Exhaust every partial truth table; eight-view feasible tables have even weight."""
    assert len(AFF)==1344 and len(AFF2)==24
    for g in AFF:
        for a in V:
            l,b=pullmask(g,a)
            assert all(dot(a,g[z])==(dot(l,z)^b) for z in V)
    used = Counter()
    for vals in product((-1,0,1),repeat=8):
        key=tuple((z,y) for z,y in enumerate(vals) if y>=0)
        if not key or (len(key)==8 and sum(vals)%2):
            assert key not in patterns()
            continue
        k,g,b=patterns()[key]
        used[(len(key),str(k))]+=1
        if k=="lin":
            assert all(dot(z,g)^b==y for z,y in key)
        else:
            assert k==4 or k<=len(key)
            if k in (6,7):
                h,c=to_full(key)
                assert all((Y[8][h[z]]^c)==y for z,y in key)
            assert all((k==4 or g[z]<k) and (Y[k][g[z]%k]^b)==y for z,y in key)
    assert len(patterns())==sum(used.values())==6432
    return {str(s):{k:v for (t,k),v in sorted(used.items()) if s==t} for s in range(1,9)}


@lru_cache(None)
def checks(key,n,w,kind):
    tlist=compile_key(key,kind,n,w)
    assert all(allowed(t,kind) and v>0 for t,v in tlist)
    D=sum(v for _,v in tlist)*(2*n+w)**2
    result=[]
    for z,y in key:
        num=sum(v*((n+w if not i else n)*(n+w if not j else n))*(act(t,z,i,j)^y)
                for t,v in tlist for i,j in product((0,1),repeat=2))
        result.append(Fraction(num,D))
    return max(result)


def point_replay(n,w):
    results={}
    for k,part in PART.items():
        row={}
        for kind in KINDS:
            bound = exact_risk(k,kind,n,w)
            worst=Fraction(0)
            covered=0
            for (idx,cell),r,t in product(enumerate(part),MODES,H):
                key=tuple(sorted((view(r,s),dot(s,t)) for s in cell))
                assert distribution(idx,len(part),r,t,kind,n,w)==compile_key(key,kind,n,w)
                risk=checks(key,n,w,kind)
                worst=max(worst,risk)
                covered+=len(cell)
            assert worst==bound,(k,kind,n,w,worst,bound)
            assert covered==64*7*64
            row[kind]=str(worst)
        results[len(part)]=row
    return results


def replay():
    return {"noisy_affine_transport_checks":affine_transport(),
            "circuit_lemma_spot_checks":circuit_check(),"geometry":old_geometry(),"catalog":catalog(),
            "certificates":{str(k)+"_"+r:orbit_cert(k,r) for k,r in CERT},
            "risk_order":("PASS" if order_cert() is None else "FAIL"),
            "per_partition_kind_rate_denominator":64*7*64,
            "history_mode_query_kind_partition_rate_checks":64*7*64*3*5*3,
            "pointwise_worst_by_rate_and_label_count":{
                str(Fraction(n,2*n+w)):point_replay(n,w) for n,w in ((0,1),(1,6),(1,0))}}


if __name__=="__main__":
    print(json.dumps(replay(),indent=2,sort_keys=True))
