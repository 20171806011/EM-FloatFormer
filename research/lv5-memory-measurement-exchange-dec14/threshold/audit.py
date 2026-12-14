"""Small independent exact oracles and end-to-end controller checks.

No networks, random sampling, floats, or scientific datasets. Run unoptimized.
"""
from collections import Counter
from functools import cache
from itertools import product

from threshold import (advance, ask, calendar, capacity, clock, cut,
                       decode, initial, min_labels, reset, quick, three, two_stored)


@cache
def game(n, d, q, a, b):
    """Full minimax search on masks. No count/spacing lemmas or volume pruning.

    a = exact zero-mismatch possibilities, b = minimum one mismatch so far.
    A truth-compatible answer dominates spending the lie unnecessarily.
    """
    if (a | b).bit_count() <= 1:
        return True
    if not q:
        return False
    for t in range(n + d + 1):
        y, z = 0, 0
        for x in range(n):
            if x < t:
                y |= 1 << x
            if x + d >= t:
                z |= 1 << x
        if (game(n, d, q-1, a & y, (b & y) | (a & ~y)) and
                game(n, d, q-1, a & z, (b & z) | (a & ~z))):
            return True
    return False


def local():
    counts = Counter()
    caps = [capacity(q) for q in range(12)]
    assert caps == [1, 1, 1, 2, 2, 4, 7, 12, 22, 40, 76, 142]
    print("adaptive capacities q=0..11", caps)
    for n in range(10):
        for l in range(n+1):
            for h in range(n-l+1):
                r = n - l - h
                a = ((1 << h)-1) << l
                b = ((1 << n)-1) ^ a
                for q in range(8):
                    assert (cut(l,h,r,q) is not None) == game(n,0,q,a,b)
                    counts["compressed_states"] += 1
    for n in range(1,9):
        for mask in range(1 << n):
            xs = [x for x in range(n) if mask >> x & 1]
            for d in range(n):
                for q in range(8):
                    expected = (len(xs) <= caps[q] and
                                all(y > x+d for x,y in zip(xs,xs[1:])))
                    assert game(n,d,q,mask,0) == expected
                    counts["offset_subsets"] += 1
    assert 5*3 <= 16 and not game(3,0,4,7,0)
    assert 7*8 <= 64 and not game(8,0,6,255,0)
    words = [(a,b,c,a^b,b^c,a^c) for a,b,c in product(range(2),repeat=3)]
    dist = min(sum(i != j for i,j in zip(u,v)) for u in words for v in words if u != v)
    assert dist == 3
    print("q=6,n=8: volume=56/64; ordered=FAIL; unrestricted code distance",dist)
    print("raw-mask oracle comparisons",dict(counts))


def rgs(n, limit=None):
    """Every unlabeled set partition as one restricted-growth string."""
    if n == 0:
        yield ()
        return
    for w in rgs(n-1, limit):
        for tag in range(min(max(w, default=-1)+2, limit or n)):
            yield w + (tag,)


def masks(word, w):
    """All nonempty receipt-local label masks in all rotations."""
    n = len(word)
    out = set()
    for a in range(n):
        cells = {}
        for j in range(w):
            t = word[(a+j) % n]
            cells[t] = cells.get(t,0) + (1 << j)
        out.update(cells.values())
    return out


def cyclic():
    counts = Counter()
    for n in range(1,9):
        # d >= w-1 aliases all distinct points in the receipt, so only
        # d=0..w-1 are needed. Keep q=0..7 even when outcomes coincide.
        modes = [(w,d,q) for w in range(1,n+1) for d in range(w) for q in range(8)]
        all_bits = (1 << len(modes))-1
        @cache
        def allowed(w, mask):
            return sum(1 << j for j,(u,d,q) in enumerate(modes)
                       if u != w or game(w,d,q,mask,0))
        def accepts(word):
            flags = all_bits
            for w in range(1,n+1):
                for b in masks(word,w):
                    flags &= allowed(w,b)
            return flags
        good = [0]*len(modes)
        sizes = []
        words = sorted(rgs(n), key=max)
        for h, word in enumerate(words):
            counts["partitions"] += 1
            sizes.append(max(word)+1)
            bits = accepts(word)
            while bits:
                mask = bits & -bits
                good[mask.bit_length()-1] |= 1 << h
                bits -= mask
        def first(bits):
            assert bits
            return sizes[(bits & -bits).bit_length()-1]
        for j,m in enumerate(modes):
            assert first(good[j]) == min_labels(n,[m])
            counts["single_modes"] += 1
            for i in range(j):
                assert first(good[j] & good[i]) == min_labels(n,[m,modes[i]])
                counts["mode_pairs"] += 1
        for k in range(1,n+1):
            for word, budget in [(calendar(n,k),k), (clock(n,k),k+n%k)]:
                allowed_flags = accepts(word)
                assert max(word) < budget
                for j,_ in enumerate(modes):
                    if first(good[j]) <= k:
                        assert (allowed_flags >> j) & 1
                        counts["uniform_code_checks"] += 1
        allowed.cache_clear()
    assert min_labels(5,[(4,0,3)]) == 3
    print("cyclic oracle",dict(counts))


def autonomous():
    results = {}
    for q,w,max_m in [(3,7,7), (5,15,8)]:
        assert w+1 == 4*capacity(q)
        n = 2*w
        tests = winners4 = low4 = 0
        min_m4, min_m8 = None, None
        for m in range(1,max_m+1):
            for mu in range(m):
                for out in rgs(m,4):
                    tests += 1
                    word = tuple(out[i if i < m else mu + (i-m)%(m-mu)] for i in range(n))
                    if all(game(w,2,q,b,0) for b in sorted(masks(word,w))):
                        assert m >= w
                        winners4 += 1
                        assert max(out)+1 == 4
                        if min_m4 is None:
                            min_m4 = m
                # Giving each state its own tag maximally refines every
                # smaller output partition. This loop has m<=8.
                word = tuple(i if i < m else mu + (i-m)%(m-mu) for i in range(n))
                if all(game(w,2,q,b,0) for b in sorted(masks(word,w))):
                    assert m >= 5
                    if min_m8 is None:
                        min_m8 = m
                if m <= 4:
                    low4 += 1
        assert min_m4 == (w if max_m >= w else None)
        assert min_m8 == 5
        results[q] = (max_m, tests, winners4, min_m4, min_m8, low4)
        game.cache_clear()
    print("autonomous: q -> (max_states, tests_4tag, wins_4tag, first4, first8, low_state_shapes)",results)


def traverse(labels, q):
    """Explore all reachable histories; check each update from raw inequalities."""
    w, d = len(labels)//2, 2
    nodes, leaves = 0, 0
    def walk(state, costs, budget):
        nonlocal nodes, leaves
        nodes += 1
        assert tuple((x, v == 0) for x,v in costs if v <= 1) == state
        if not state:
            return
        if not budget:
            assert len(state) == 1
            leaves += 1
            return
        t = ask(state,w,d,budget)
        for bit in [False,True]:
            new = tuple((x, v + int(x >= t if bit else x+d < t)) for x,v in costs)
            walk(advance(state,d,t,bit),new,budget-1)
    for a in range(len(labels)):
        for tag in sorted(set(labels)):
            state = initial(labels,a,w,d,q,tag)
            candidates = tuple((j,0) for j in range(w) if labels[(a+j)%len(labels)] == tag)
            walk(state,candidates,q)
    assert leaves == len(labels)*w*(q+1)
    return nodes, leaves


def controllers():
    totals = Counter()
    for q in [3,5,6,7,8]:
        c = capacity(q)
        w, n = 4*c-1, 8*c-2
        mode = (w,2,q)
        assert min_labels(n,[mode]) == 4
        for word in [calendar(n,4), reset(w), clock(n,4)]:
            nodes, leaves = traverse(word,q)
            totals["nodes_including_empty"] += nodes
            totals["nonempty_terminal"] += leaves
            if q <= 6:
                for a in range(n):
                    for j in range(w):
                        x = (a+j) % n
                        for lie in range(-1,q):
                            ticks = iter(range(q))
                            def read(t):
                                s = next(ticks)
                                offset = (j + s + a) % 3
                                return (j + offset < t) ^ (s == lie)
                            assert decode(word,a,mode,word[x],read) == x
                            totals["decoder_calls"] += 1
    assert min_labels(30,[(15,2,5)],lambda q: q//3+1) == 8
    print("end-to-end controllers",dict(totals))
    print("q W N static_tags static_bits working_with_2bits working_with_3bits")
    for q in range(3,12):
        c = capacity(q)
        w, n = 4*c-1, 8*c-2
        k = min_labels(n,[(w,2,q)])
        assert k == 4
        print(q,w,n,k,(k-1).bit_length(),(w-1).bit_length(),3)



def strata():
    """Exhaustive four-or-fewer-state check; direct extra-read trajectories."""
    spectra = []
    checks = 0
    # Every deterministic source has one transient and one cycle. The
    # unrestricted injection of its <=4 states into four tags can only help.
    for c in range(2,25):
        w, n = 4*c-1, 8*c-2
        signatures = []
        for m in range(1,5):
            for mu in range(m):
                word = tuple(i if i < m else mu + (i-m)%(m-mu) for i in range(n))
                cells = masks(word,w)
                separated = not any(b & ((b<<1) | (b<<2)) for b in cells)
                signatures.append((m,separated,max(b.bit_count() for b in cells)))
        for q in range(12):
            b = capacity(q)
            m2 = two_stored(w,q)
            assert (m2==2) == any(ok and M<=4 and cnt<=b for M,ok,cnt in signatures)
            assert all(M>2 or not ok for M,ok,cnt in signatures)
            assert (m2 is None) == (min_labels(n,[(w,2,q)])>4)
            if m2 is not None:
                word = three(w) if m2==2 else (quick(w) if b>c else reset(w))
                cells = masks(word,w)
                assert all(z.bit_count()<=b and not z & ((z<<1)|(z<<2)) for z in cells)
                assert max(word)<4
            checks += 1
    for q0 in [3,5,6,7,8]:
        w = 4*capacity(q0)-1
        work = [two_stored(w,q) for q in range(q0,q0+4)]
        assert work[0] == (w-1).bit_length() and work[3] <= 3
        spectra.append((w,q0,work))
    transitions = 0
    for q0 in [3,5,6]:
        w = 4*capacity(q0)-1
        for q in range(q0+1,q0+4):
            if capacity(q)>capacity(q0):
                transitions += traverse(quick(w),q)[1]
            if two_stored(w,q)==2:
                transitions += traverse(three(w),q)[1]
    print("two-bit regimes: checked (w,q)",checks,"extra-read nonempty leaves",transitions)
    print("two-bit fixed w,q0 -> optimal work for q0..q0+3",spectra)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    local()
    cyclic()
    game.cache_clear()
    autonomous()
    controllers()
    strata()
    print("PASS")
