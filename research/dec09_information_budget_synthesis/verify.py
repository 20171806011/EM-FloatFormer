#!/usr/bin/env python3
"""Exact independent small old-cell, adaptive-read and rank-budget oracle."""
from functools import lru_cache


def par(x):
    return x.bit_count()%2


def dual(U,n):
    return frozenset(q for q in range(1<<n) if all(not par(q&u) for u in U))


def span(rows):
    U={0}
    for q in rows: U|={u^q for u in U}
    return frozenset(U)


def dim(U):
    assert len(U)&(len(U)-1)==0
    return len(U).bit_length()-1


def all_spaces(n):
    allU=[frozenset({0})]
    seen=set(allU)
    for U in allU:
        for x in range(1,1<<n):
            if x in U:
                continue
            V=frozenset(U | {u^x for u in U})
            if V not in seen:
                seen.add(V)
                allU.append(V)
    return allU


def C(U,q,n):
    perp=dual(U,n)
    r=min((q^v).bit_count() for v in perp)
    return r,frozenset(v for v in perp if (q^v).bit_count()==r)


def old_cell_decodable(n):
    writes=[sum(1<<v for v in range(1<<n) if (v>>i)&1) for i in range(n)]
    values=[sum(1<<v for v in range(1<<n) if par(v&q)) for q in range(1<<n)]
    @lru_cache(None)
    def run(Y,q,r):
        match=Y&values[q]
        if match==0 or match==Y:
            return True
        if r==0:
            return False
        return any(run(Y&x,q,r-1) and run(Y&~x,q,r-1) for x in writes)
    return run


def affine_support(E,U,a=0):
    return sum(1<<y for y in {x^u^a for x in E for u in U})


def nonlinear_atlas():
    n=3
    universe=tuple(range(1<<n))
    allU=all_spaces(n)
    asks=tuple(range(1,1<<n))
    dec=old_cell_decodable(n)
    checks=families=0
    for U in allU:
        usable=[(q,C(U,q,n)) for q in asks]
        y0=affine_support([0],U)
        for q,(r,helpers) in usable:
            assert dec(y0,q,r)
            assert not r or not dec(y0,q,r-1)
        options=[]
        for e in range(1,1<<len(universe),2):
            E=tuple(x for x in universe if (e>>x)&1)
            state=affine_support(E,U)
            D=span(E)
            annihilator=dual(D,n)
            good=0
            for q,(r,helpers) in usable:
                observed=dec(state,q,r)
                assert observed==bool(helpers&annihilator)
                good|=observed<<(q-1)
                checks+=1
            options.append((len(E),good))
        candidate_codes=[V for V in allU if V<=dual(U,n)]
        for sq in range(1,1<<len(asks)):
            b=min(dim(V) for V in candidate_codes
                if all((sq>>(q-1))&1==0 or bool(helpers&V)
                       for q,(_,helpers) in usable))
            size=max(size for size,good in options if (sq&good)==sq)
            assert size==1<<(n-b)
            # A feasible maximal cell can be translated to partition
            # the cube because a matching linear code is present.
            families+=1
    print(f"three-mode nonlinear atlas: {len(allU)} innovation spaces, {checks} direct arbitrary-cell/late-query comparisons; {families} exact shared budget families")


def larger_atlas():
    n=4
    allU=all_spaces(n)
    dec=old_cell_decodable(n)
    direct=shift_controls=fixed_full_range=0
    for U in allU:
        questions=[C(U,q,n) for q in range(1<<n)]
        allY=affine_support(range(1<<n),U)
        for q in range(1<<n):
            w=q.bit_count()
            assert dec(allY,q,w)
            assert not w or not dec(allY,q,w-1)
        for D in allU:
            Y=affine_support(D,U)
            S=dual(D,n)
            for q,(r,helpers) in enumerate(questions):
                eff=S&dual(U,n)
                true_min=min((q^w).bit_count() for w in eff)
                assert dec(Y,q,true_min)
                assert not true_min or not dec(Y,q,true_min-1)
                fixed_full_range+=1
                certified=bool(S&helpers)
                assert dec(Y,q,r)==certified
                direct+=1
                if (q+len(U)+len(D))%7==0:
                    Yoffset=affine_support(D,U,9)
                    assert dec(Yoffset,q,r)==certified
                    shift_controls+=1
    print(f"four-mode atlas: {len(allU)} spaces, {direct} true-min subspace/leaf tests, "
          f"{fixed_full_range} arbitrary-budget linear cost checks, {shift_controls} affine offset controls")


def mixed_decoder(n):
    @lru_cache(None)
    def can(worlds,p,q,k):
        labels={par((x&p)^(y&q)) for x,y in worlds}
        if len(labels)<=1: return True
        if k==0: return False
        for i in range(n):
            A=tuple((x,y) for x,y in worlds if (y>>i)&1)
            B=tuple((x,y) for x,y in worlds if not ((y>>i)&1))
            if A and B and can(A,p,q,k-1) and can(B,p,q,k-1):
                return True
        return False
    return can


def mixed_atlas():
    checks=impossible=0
    n=3
    axes=tuple(range(1<<n))
    allU=all_spaces(n)
    direct=mixed_decoder(n)
    for U in allU:
        J=dual(U,n)
        for D in allU:
            V=dual(D,n)
            worlds=tuple(sorted((x,x^h^3) for x in D for h in U))
            for p in axes:
                valid_offsets=tuple(e for e in J if (e^p) in V)
                if not valid_offsets:
                    for q in axes:
                        assert not direct(worlds,p,q,n)
                        impossible+=1
                else:
                    for q in axes:
                        best=min((q^e).bit_count() for e in valid_offsets)
                        assert direct(worlds,p,q,best)
                        assert not best or not direct(worlds,p,q,best-1)
                        checks+=1
    print(f"mixed current/old questions: {checks} exact linear-code true-read minima, "
          f"{impossible} even-complete-current impossibilities checked directly")

    n=2
    U=span([3])
    allX=range(1<<n)
    worlds=tuple(sorted((x,x^h) for x in allX for h in U))
    dec=mixed_decoder(n)
    assert dec(worlds,0,1,1) and not dec(worlds,1,1,2)
    codeZero=tuple((x,y) for x,y in worlds if not (x&1))
    codeOne=tuple((x,y) for x,y in worlds if (x&1))
    assert dec(codeZero,1,1,1) and dec(codeOne,1,1,1)
    print("same two-sign meter: current bit 0 old+1 read; change bit 1 old+1 read, impossible with no old even at full current acquisition")


def exact_budget(U,n,qs):
    allU=all_spaces(n) if n<7 else None
    if allU is None: raise ValueError
    CC=[C(U,q,n)[1] for q in qs]
    return min(dim(V) for V in allU if all(V&c for c in CC))


def examples():
    U=span([11,12])
    n=4
    assert dual(U,n)=={0,3,13,14}
    assert C(U,12,n)==C(U,15,n)==(1,{13,14})
    assert exact_budget(U,n,[12,15])==1
    assert exact_budget(U,n,[3,12,15])==2
    assert dim(span([12^1,15^1]))==2
    assert dim(span([12^1,15^2]))==1
    a=4
    verify_roundtrips=0
    for q,p in ((12,1),(15,2)):
        c=q^p
        assert c==13
        for x in range(1<<n):
            for h in U:
                y=x^a^h
                baseline=par(c&x)
                correction_on_offset=par(c&a)
                report=par(p&y)
                assert correction_on_offset==1
                assert par(q&y)==report^baseline^correction_on_offset
                verify_roundtrips+=1
    print(f"coupled staggered pilots: b=1 with q-dependent 1 read, 2 with same pilot, 2 after adding zero-read stable query; {verify_roundtrips} affine round trips")

    n=6
    S=[(1,0),(1,0),(0,1),(0,1),(1,1),(1,1)]
    U=span([sum(1<<j for j,s in enumerate(S) if s[k]) for k in range(2)])
    D=span(set(U)|{0b101010})
    V=dual(D,n)
    qs=tuple(q for q in range(1<<n) if q not in dual(U,n))
    assert len(qs)==48
    assert all(C(U,q,n)[0]==1 for q in qs)
    assert exact_budget(U,n,qs)==dim(V)==3
    assert all(V&C(U,q,n)[1] for q in qs)
    print("three coupled signatures a,b,a+b with two ports each: 48 complete late queries, exact 3 old bits + 1 current bit")

    n=2
    U=span([3])
    q=3
    dec=old_cell_decodable(n)
    assert C(U,q,n)==(0,{3})
    assert exact_budget(U,n,[q])==1
    Y=affine_support(range(1<<n),U)
    assert not dec(Y,q,0) and not dec(Y,q,1) and dec(Y,q,2)
    print("surplus outside exact-minimum theorem: stable 2-sign contrast 1 old bit at 0/1 reads, 0 old bits at 2 reads")


if __name__=="__main__":
    nonlinear_atlas()
    larger_atlas()
    mixed_atlas()
    examples()

