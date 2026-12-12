"""Exact finite geometry, independent of the Lean proofs (standard library only)."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
import json

if not __debug__:
    raise RuntimeError("Do not strip assertions")


def active(C):
    a = 0
    for w in C:
        a |= w ^ C[0]
    return a


def spanned(C, bits):
    # C is sorted; no designated origins assumed.
    return any((w ^ bits) in C for w in C)


@lru_cache(maxsize=None)
def binary(C):
    # All subsets, not just the three/four-element characterization.
    if len(C) <= 2:
        return True
    mask = active(C)
    if mask.bit_count() < 4:
        return True
    if not spanned(C, mask):
        return False
    return all(binary(C[:i]+C[i+1:]) for i in range(len(C)))


@lru_cache(maxsize=None)
def rich(C):
    # Separate test: each triple's majority is one of its words.
    for a, b, c in combinations(C, 3):
        if ((a & b) | (a & c) | (b & c)) not in (a, b, c):
            return False
    return True


def leading(C):
    # Detect inclusion chains after changing the origin, without a prescribed order.
    for x in C:
        translated = sorted((x ^ w for w in C), key=int.bit_count)
        if all(a & b == a for a,b in zip(translated, translated[1:])):
            return True
    return False


def rectangle(C):
    if len(C) != 4:
        return False
    D = active(C)
    return all((v ^ D) in C for v in C)


def scan(m, accepts):
    """Visit every accepted set; only prune supersets of a failed test.
    A failed next word w accounts for all 2^(n-w-1) ways to append larger words.
    """
    n = 1 << m
    found = set()
    pruned = rejected = 0
    def visit(P, lo):
        nonlocal pruned, rejected
        for w in range(lo, n):
            S = P + (w,)
            if accepts(S):
                found.add(S)
                visit(S, w+1)
            else:
                rejected += 1
                pruned += 1 << (n-w-1)
    visit((), 0)
    assert len(found)+pruned == (1 << n)-1
    return found, dict(accepted=len(found), first_rejections=rejected,
                       disqualified_including_supersets=pruned)


def bcap(d):
    return 1 << d if d <= 3 else 6 if d == 4 else d+1


def tcap(d):
    return min(1 << d, max(d+1, 4))


def orbit(C):
    images = set()
    for perm in permutations(range(4)):
        for flip in range(16):
            def transform(w):
                return flip ^ sum(((w >> j) & 1) << perm[j] for j in range(4))
            images.add(tuple(sorted(transform(w) for w in C)))
    return images


def model(m):
    B, b = scan(m, binary)
    H, h = scan(m, rich)
    assert H <= B
    if m <= 4:
        # Cold, independent full-support accounting against the prefix traversal.
        def words(s):
            return tuple(i for i in range(1 << m) if s >> i & 1)
        for s in range(1, 1 << (1 << m)):
            C = words(s)
            assert binary(C) == (C in B) and rich(C) == (C in H)
    assert max(map(len, B)) == min(1 << m, max(8, m+1))
    assert max(map(len, H)) == tcap(m)
    summary = []
    total_views = 0
    for d in range(m+1):
        bd = [C for C in B if active(C).bit_count() == d]
        hd = [C for C in bd if C in H]
        assert max(map(len, bd)) == bcap(d)
        assert max(map(len, hd)) == tcap(d)
        assert (len(bd) != len(hd)) == (d in (3, 4))
        vari = Counter()
        vari3 = Counter()
        for C in bd:
            is3 = C in H
            line = leading(C)
            assert is3 == (line or rectangle(C))
            if d >= 5:
                assert is3
            shat = 0
            for mask in range(1 << m):
                view = tuple(sorted({w & mask for w in C}))
                total_views += 1
                assert view in B
                if is3:
                    assert view in H
                if len(view) == 1 << mask.bit_count():
                    shat = max(shat, mask.bit_count())
            assert shat <= 3
            assert (shat == 3) == (d == 3 and len(C) == 8)
            if is3:
                assert shat <= 2
                vari3[shat] += 1
            if line:
                assert shat <= 1
            if spanned(C, active(C)):
                assert (shat >= 2) == (not line)
            if d == 4 and len(C) == 6:
                assert shat == 2
            if d >= 5 and len(C) == d+1:
                assert line and shat == 1
            vari[shat] += 1
        assert max(vari) == (d if d <= 3 else 2)
        assert max(vari3) == min(d, 2)
        summary.append(dict(active=d, binary=len(bd), ternary=len(hd),
            max_binary=bcap(d), max_ternary=tcap(d),
            binary_optimizers=sum(len(C)==bcap(d) for C in bd),
            ternary_optimizers=sum(len(C)==tcap(d) for C in hd),
            vc_binary=dict(vari), vc_ternary=dict(vari3)))
    rec = dict(ambient=m, nonempty_accounted=(1 << (1 << m))-1, binary=b, ternary=h,
               views_of_binary_books_including_empty_coordinate_set=total_views,
               by_active_width=summary)
    if m == 4:
        F = (0, 1, 3, 5, 7, 15)
        P = (0, 3, 5, 10, 12, 15)
        f, p = orbit(F), orbit(P)
        opt = {C for C in B if active(C) == 15 and len(C) == 6}
        assert not f & p and opt == f | p and len(f) == 96 and len(p) == 8
        for C in opt:
            dias = sum((z ^ 15) in C for z in C)//2
            assert dias == (1 if C in f else 3)
            if C in p:
                parity = C[0].bit_count() & 1
                other = [w for w in range(16) if w.bit_count() & 1 == parity and w not in C]
                assert len(other) == 2 and other[0] ^ other[1] == 15
        assert {w & 9 for w in F} == {0, 1, 9}
        rec['orbits'] = dict(group_size=384, slab=len(f), three_diagonals=len(p),
                             total=len(opt), slab_two_coordinate_image_size=3)
    binary.cache_clear()
    rich.cache_clear()
    return rec


def main():
    all_sizes = [model(m) for m in range(6)]
    cube = tuple(range(8))
    repeated = tuple((w << 1) | (w & 1) for w in cube)
    assert binary(cube) and not binary(repeated)
    assert set([3, 4, 8]) <= set(repeated) and not binary((3, 4, 8))
    print(json.dumps(dict(scans=all_sizes, repeated_row_image=repeated), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
