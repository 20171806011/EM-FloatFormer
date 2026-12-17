#!/usr/bin/env python3
"""Independent exact finite support and archive-identification fixtures."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations


def parity(w):
    return w.bit_count() % 2


def span(rows):
    H={0}
    for v in rows:
        H|={h^v for h in H}
    return frozenset(H)


def all_spaces(g):
    H=[frozenset({0})]
    seen=set(H)
    for group in H:
        for v in range(1,1<<g):
            if v not in group:
                ext=frozenset(group|{x^v for x in group})
                if ext not in seen:
                    H.append(ext)
                    seen.add(ext)
    return H


def signed_dual(O,g):
    a=min(O)
    H=frozenset(z^a for z in O)
    return {m:parity(a&m) for m in range(1<<g) if all(not parity(m&h) for h in H)}


def exact_decoder(g):
    @lru_cache(maxsize=None)
    def solve(points,tests):
        if len({tuple(parity(z&q) for q in tests) for z in points})<=1:
            return 0
        best=g+1
        for j in range(g):
            rest=tuple(z for z in points if (z>>j)&1)
            head=tuple(z for z in points if not (z>>j)&1)
            if head and rest:
                best=min(best,1+max(solve(head,tests),solve(rest,tests)))
        return best
    return solve


def aperture_works(points, tests, mask):
    lookup={}
    for z in points:
        val=tuple(parity(z&q) for q in tests)
        if (z&mask) in lookup and lookup[z&mask]!=val:
            return False
        lookup[z&mask]=val
    return True


def dist(u,K):
    return min((u^v).bit_count() for v in K)


def marg_signature(O,apertures):
    # Uniform law on an affine support has uniform projected law on
    # distinct outcomes in each projection.
    return tuple(tuple(sorted({z&mask for z in O})) for mask in apertures)


def observable_masks(aps,g):
    return frozenset(q for q in range(1<<g) if any(q&mask==q for mask in aps))


def atlas():
    spaces_count=affine_count=indiv=sharing=menus=robust=0
    for g in range(1,5):
        N=1<<g
        lin=all_spaces(g)
        spaces_count+=len(lin)
        affine={tuple(sorted(a^z for z in H)) for H in lin for a in range(N)}
        affine_count+=len(affine)
        duals={O:signed_dual(O,g) for O in affine}
        decoder=exact_decoder(g)
        masks=tuple(range(N))
        test_families=((0,1),tuple(1<<j for j in range(g)),tuple(masks[1::2]))
        for O in affine:
            J=duals[O]
            for q in masks:
                fixed=min(p.bit_count() for p in masks if aperture_works(O,(q,),p))
                assert fixed==dist(q,J)==decoder(O,(q,))
                indiv+=1
            for Q in test_families:
                expected=min(p.bit_count() for p in masks
                             if all(any((q^v)&p==q^v for v in J) for q in Q))
                fixed=min(p.bit_count() for p in masks if aperture_works(O,Q,p))
                assert expected==fixed==decoder(O,Q)
                sharing+=1
        menu_families={tuple(q for q in masks if q.bit_count()<=r) for r in range(g+1)}
        menu_families.add(tuple(1<<j | 1<<((j+1)%g) for j in range(g)))
        menu_families.add(tuple((N-1)^(1<<j) for j in range(0,g,2)))
        menu_families.add((1,N-2))
        for aps in sorted(menu_families):
            menus+=1
            B=observable_masks(aps,g)
            panel=defaultdict(list)
            reverse={}
            for O,J in duals.items():
                full=marg_signature(O,aps)
                signed=tuple(sorted((v,J[v]) for v in J if v in B))
                if full in panel:
                    assert panel[full][0][1]==signed
                if signed in reverse:
                    assert full==reverse[signed]
                reverse[signed]=full
                panel[full].append((O,signed))
            for frames in panel.values():
                signed=frames[0][1]
                K=span(v for v,_ in signed)
                one=min(frames[0][0])
                largest=tuple(z for z in masks if all(parity((one^z)&k)==0 for k in K))
                assert largest in [O for O,_ in frames]
                assert set(largest)==set.union(*(set(O) for O,_ in frames))
                assert set(v for v in K if v in B)=={v for v,_ in signed}
                legal_more={v for v in masks if v in K or not any(v^k in B for k in K)}
                for u in masks:
                    costs={dist(u,duals[O]) for O,_ in frames}
                    predicted_min=min((u^v).bit_count() for v in legal_more)
                    assert min(costs)==predicted_min
                    assert max(costs)==dist(u,K)
                    robust+=1
    print(f"affine atlas: {spaces_count} linear spaces, {affine_count} affine supports; {indiv} single-query and {sharing} shared-query exact decoder checks")
    print(f"{menus} archive menus (full and incomplete); {robust} sharp compatible cost bounds vs exhaustive affine laws")


def simplex(width):
    g=(1<<width)-1
    O=tuple(sorted(sum(parity(a&i)<<(i-1) for i in range(1,g+1)) for a in range(1<<width)))
    assert len(set(O))==1<<width
    return g,O


def examples():
    g=8
    A=tuple(z for z in range(1<<g) if not parity(z&15))
    B=tuple(z for z in range(1<<g) if not parity(z&240))
    assert len(A)==len(B)==128
    same=tuple(m for m in range(1<<g) if m.bit_count()<=3)
    assert marg_signature(A,same)==marg_signature(B,same)
    assert dist(15,signed_dual(A,g))==0 and dist(15,signed_dual(B,g))==4
    assert {parity(z&15) for z in A}=={0} and {parity(z&15) for z in B}=={0,1}
    assert len({z for z in B if parity(z&15)})*2==len(B)
    print("8-block equal-rank couplings: same ≤3-read archive, trusted fresh cost 0 vs 4")
    g,O=simplex(4)
    indep=tuple(range(1<<g))
    # Direct read counts at pairs instead of constructing all 32768x121 projections.
    masks=(0,)+tuple(1<<i for i in range(g))+tuple((1<<i)|(1<<j) for i,j in combinations(range(g),2))
    for aperture in masks:
        projections={z&aperture for z in O}
        assert len(projections)==1<<aperture.bit_count()
    tests=tuple(1<<i for i in range(g))
    for q in range(1<<g):
        s=0
        for i in range(g):
            if q>>i&1: s^=i+1
        if s==0:
            assert all(not parity(z&q) for z in O)
        else:
            assert all(parity(z&q)==((z>>(s-1))&1) for z in O)
    q=(1<<g)-2
    assert all(parity(z&q)==z&1 for z in O)
    assert q.bit_count()==14
    assert len(O)==16 and len(indep)==1<<15
    assert len(tests)==15
    print("15-block rank-four simplex: all 121 pair-or-smaller apertures uniform, all 32768 parity masks need at most one read; shared pre-reveal cost four")


def address_case():
    for m in range(1,4):
        N=1<<m
        g=m+N
        O=tuple(sorted([a for a in range(N)]+[a|(1<<(m+a)) for a in range(N)]))
        q=((1<<N)-1)<<m
        exact=exact_decoder(g)(O,(q,))
        minfixed=min(mask.bit_count() for mask in range(1<<g) if aperture_works(O,(q,),mask))
        zero_min=min(k+2**(m-k) for k in range(m+1))
        assert exact==m+1==zero_min and minfixed==N
        print(f"nonaffine address residual: m={m}, exact true reads {exact} adaptive vs {minfixed} fixed")


if __name__=="__main__":
    atlas()
    examples()
    address_case()

