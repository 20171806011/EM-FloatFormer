"""Public finite algebra only. Bare Python >= 3.10. No fitted models or data."""
from collections import Counter
from json import dumps

if not __debug__:
    raise SystemExit("Assertions must be enabled")

A = (24, 32, 33, 48, 49, 16, 17, 5, 10, 11, 13, 7, 14, 6, 9, 15)
B = (24, 5, 10, 11, 13, 9, 14, 15, 6, 7, 17, 33, 49, 16, 32, 48)
G = tuple(sorted(A))


def parity(x):
    return x.bit_count() % 2


def add(basis, x):
    for u in basis:
        x = min(x, u ^ x)
    return basis if not x else basis + (x,)


def rank(cols):
    # Earlier pivots are absent from all later vectors; no sort required.
    basis = ()
    for g in cols:
        basis = add(basis, g)
    return len(basis)


def names(i, j, q, r=6, m=3):
    return (1 << (m*(r-q)+i-q)) * ((1 << j) + ((1 << q)-1)*(1 << m))


def rows():
    assert len(set(A)) == len(set(B)) == len(G) == 16
    assert set(A) == set(B) and min(A) > 0 and A[0] == B[0] == 24
    assert rank(G) == rank(A[1:]) == rank(B[1:]) == 6
    assert sum(x != y for x, y in zip(A, B, strict=True)) == 15
    out = []
    for t in range(20):
        i, j = min(t, 16), max(0, t-16)
        row = [t]
        for order, drops in [(A, (5,7,11,13,15,16)), (B, (5,8,10,13,15,16))]:
            q = 6-rank(order[i:])
            assert q == sum(i >= u for u in drops)
            n = names(i, j, q)
            assert n % 2 == 0
            row.extend([q, n])
        row.append((row[2]+row[4])//2)
        out.append(row)
    assert max(r[2] for r in out) == 26214400
    assert max(r[4] for r in out) == 18874368
    assert max(r[5] for r in out) == out[10][5] == 14974976
    assert out[10][2]//2 == 13107200 > (1 << 23)
    assert all(max(v[2], v[4], v[5]) * (1 << (v[0]-16)) <= (1 << 22) for v in out[16:])
    return out


def flat_audit():
    # 651 distinct 4-flats in F_2^6 from independent pairs of linear forms.
    spaces = {frozenset(v for v in range(64) if not (parity(v&x) or parity(v&y)))
              for x in range(1,64) for y in range(x+1,64)}
    H = frozenset(range(16))
    assert len(spaces) == 651 and all(len(s) == 16 for s in spaces)
    assert {s for s in spaces if len(s.intersection(G)) >= 9} == {H}
    inside = [sum(g in H and not parity(h & g) for g in G) for h in range(1,16)]
    assert max(inside) == 5
    return {"four_flats": len(spaces), "outside_H_max": max(
        len(s.intersection(G)) for s in spaces if s != H), "hyperplanes_in_H": inside}


def all_cuts():
    # All 16 anchor subsets times j=0,1,2,3. Pair addresses are symmetric.
    # Each state considers every legal last anchor and a possible last pair.
    n = 1 << len(G)
    bases = [()] * n
    for s in range(1, n):
        v = s & -s
        bases[s] = add(bases[s ^ v], G[v.bit_length()-1])
    ranks = [len(x) for x in bases]
    assert ranks[-1] == 6
    assert all(ranks[n-1 ^ (1 << j)] == 6 for j in range(16))
    dp = [0] * n
    edges = 0
    for j in range(4):
        for s in range(n):
            i = s.bit_count()
            q = 6-ranks[n-1-s]
            cost = names(i, j, q)
            prev = dp[s] if j else (1 << 40 if s else 0)
            k = s
            while k:
                v = k & -k
                candidate = dp[s ^ v]
                if candidate < prev:
                    prev = candidate
                k ^= v
            edges += i + int(j > 0)
            dp[s] = max(cost, prev)
    assert dp[-1] == 18874368 and edges == 2293760
    live = 8*sum(1 << (3*t) for t in ranks)
    assert live < (1 << 37)
    return dict(cuts=4*n, edges=edges, rank_histogram=sorted(Counter(ranks).items()),
                fixed_names=dp[-1], live_names=live, live_bits=(live-1).bit_length(),
                all_flip_names=1 << 37)


def physical_tiny():
    # d=3, r=2, m=1. Query is a mask on (A0,A1,A2,V,W).
    # A realized packet y is indexed by address (not by transmission time).
    cols = (1, 2, 3)
    reports = {}
    traces = {}
    transitions = {}
    cut_sets = [set() for _ in range(5)]
    full, live = set(), set()
    positive, posteriors = 0, 0
    for u in range(4):
        row = sum(parity(u & g) << i for i,g in enumerate(cols))
        for y in range(16):
            a, b = y & 7, y >> 3
            p = a & 1
            order = (0,2,1,3) if p else (0,1,2,3)
            zz = a | ((b ^ parity(a & row)) << 3)
            rows = [0]*32
            norm = 0
            for w in range(32):
                pkg = (w & 7) | (parity(w & (24 | row)) << 3)
                likelihood = 1 + 16*int(pkg == y)
                positive += int(likelihood > 0)
                norm += likelihood
                for q in range(32):
                    rows[q] += likelihood*parity(w & q)
            assert norm == 64
            for q in range(32):
                pair = q >> 3
                target = 0 if not q else 2 if pair in (1,2) else (
                    1+2*parity(zz & ((q & 7) | ((pair == 3) << 3))))
                assert 4*rows[q] == target*norm
                posteriors += 1
            full.add((zz,row))
            live.add((zz,a & row))
            reports[u,y] = rows
            traces[u,y] = order
            # Check representation-only transition reuse across all 64 histories.
            seen = 0
            for t in range(5):
                low = seen & a
                tag = (None if t == 0 else p, low, row & (7 ^ (seen&7)),
                       ((seen & y) >> 3) ^ parity(low & row))
                cut_sets[t].add(tag)
                if t:
                    value = (y >> order[t-1]) & 1
                    key = (t-1, prev, value)
                    assert transitions.setdefault(key,(order[t-1],tag)) == (order[t-1],tag)
                if t < 4:
                    seen |= 1 << order[t]
                prev = tag
    flips, zeros = 0, 0
    for (u,y), row_probs in reports.items():
        row = sum(parity(u & g) << i for i,g in enumerate(cols))
        for q, val in enumerate(row_probs):
            mask = (q & 7) if q >> 3 == 0 else 0 if q >> 3 != 3 else (q & 7) ^ (8 | row)
            for i in range(4):
                bit = 1 << i
                assert (val != reports[u,y ^ bit][q]) == bool(mask & bit)
                assert (val != reports[u,y & ~bit][q]) == bool(mask & y & bit)
                flips += 1
                zeros += 1
    assert positive == 2048 and posteriors == 2048
    assert len(full) == 64 and len(live) == 2*(1+3*2+4*4) == 46
    assert traces[0,0] != traces[0,1]
    for t in range(5):
        i = min(t,3)
        q = 2-rank(cols[i:])
        assert len(cut_sets[t]) == names(i, t-i, q, 2, 1)
    return dict(histories=len(reports), positive_latent=positive, posterior_checks=posteriors,
                support_flip_checks=flips, support_reset_checks=zeros, live_names=len(live),
                flip_names=len(full), transitions=len(transitions), states=list(map(len,cut_sets)))


def first_drop_tiny():
    # A different adaptive adversary: route may also depend on u and the b bit.
    cols = (1,2,3)
    def trace(u,y):
        todo = [0,1,2,3]
        s, seen, z = 0, 0, 0
        pivot = None
        path = []
        while todo:
            h = todo.pop((u + 3*(seen & y) + 7*s) % len(todo))
            path.append(h)
            seen |= (1 << h)
            if h < 3 and (y >> h) & 1:
                z ^= cols[h]
            s += 1
            rem = [cols[j] for j in todo if j < 3]
            if rank(rem) < 2:
                nonzero = rank(rem + [z]) > rank(rem)
                if pivot is None:
                    pivot = h, nonzero
                if pivot[1]:
                    assert nonzero
        return pivot, tuple(path)
    paths = set()
    heavy = 0
    for u in range(4):
        for y in range(16):
            (h,b), path = trace(u,y)
            paths.add(path)
            heavy += int(b)
            assert trace(u,y ^ (1 << h))[0] == (h,not b)
    assert heavy == 32
    return dict(actual_orders=len(paths), heavy=heavy, total=64)


if __name__ == "__main__":
    data = dict(fork=flat_audit(), profiles=rows(), inventory=all_cuts(),
                physical=physical_tiny(), pivot=first_drop_tiny())
    print(dumps(data,indent=2,sort_keys=True))
