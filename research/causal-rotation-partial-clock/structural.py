#!/usr/bin/env python3
"""Additional structural tests. No machine witnesses from the other solvers."""
from collections import Counter
from itertools import product
import json


def generated_profiles(base, horizon):
    """All autonomous label generators, initial name 0. No normal form."""
    profile, tables = {}, 0
    for states in range(1, horizon + 1):
        for step in product(range(states), repeat=states):
            path, s = [], 0
            for _ in range(horizon):
                path.append(s)
                s = step[s]
            for emit in product(range(base), repeat=states):
                seq = tuple(emit[s] for s in path)
                profile.setdefault(seq, states)
                tables += 1
    return profile, tables


def selector(seq, names):
    """Literal date selection via partial deterministic rows, labelled states."""
    used = set()

    def search(i, s):
        if i == len(seq):
            return True
        key = s, seq[i]
        if key in used:
            # Same physical name and tag cannot emit two distinct dates.
            return False
        used.add(key)
        ok = any(search(i+1, t) for t in range(names))
        used.remove(key)
        return ok
    return search(0, 0)


def general_schedules():
    result = []
    for base, stop in ((2, 5), (3, 4)):
        cases = tables = 0
        for T in range(1, stop+1):
            autonomous, size = generated_profiles(base, T)
            assert len(autonomous) == base**T
            tables += size
            for seq in product(range(base), repeat=T):
                cases += 1
                D, j = next((d, i) for d in range(1, T+1) for i in range(d)
                            if seq[d:] == seq[i:i+T-d])
                assert D == autonomous[seq]
                cursor = 0
                for label in seq:
                    assert seq[cursor] == label
                    cursor = cursor+1 if cursor+1 < D else j
                F = max(Counter(seq).values())
                cost = next(k for k in range(1, T+1) if selector(seq, k))
                assert F == cost and T <= D*F
                # Construct a joint date/next-name table and replay literally.
                occ = [seq[:t].count(seq[t]) for t in range(T)] + [0]
                table = {(occ[t], seq[t]): (t+1, occ[t+1]) for t in range(T)}
                assert len(table) == T
                s = 0
                for i, r in enumerate(seq, 1):
                    out, s = table[s, r]
                    assert out == i and 0 <= s < F
        result.append(dict(alphabet=base, through=stop, sequences=cases, all_clocks=tables))
    return result


def letters(T, w):
    return tuple((w >> (T-i-1)) & 1 for i in range(T))


def conflicts(T, alphabet, words):
    """Integer complex dynamics by composition of rational 2 x 2 matrices."""
    num, den = alphabet
    z = []
    for stream in words:
        x, y, d = 0, 0, den
        for b in stream:
            x, y, d = 3*x-4*y+5*d*num*b//den, 4*x+3*y, 5*d
        z.append((x, y))
    D = T*d
    edges = []
    for i in range(len(words)):
        for j in range(i):
            sq = [(v-w)**2 for v, w in zip(z[i], z[j])]
            bad = any(T**3*x > 4*D**2 for x in sq)
            if bad and all(T*x <= 4*D**2 for x in sq):
                # Even the best probe has a common receipt for a bad target.
                edges.append((i,j))
            else:
                # A common direct policy suffices on every independent set.
                assert all(T**3*x <= 4*D**2 or T*x > 4*D**2 for x in sq)
    return edges


def linear_count(m, rows):
    """Bit-packed Gaussian elimination for equations with initial right side 1."""
    pivots = {}
    for equation in rows:
        x, b = equation, 1
        while x:
            p = x.bit_length()-1
            if p not in pivots:
                pivots[p] = (x,b)
                break
            y, c = pivots[p]
            x, b = x ^ y, b ^ c
        else:
            if b:
                return 0
    return 2**(m-len(pivots))


def two_state_profile(T, p, words, edges):
    # key=(current phase,current bit). Initial name is fixed to 0.
    m = 2*p
    data = [[2*((i+1)%p)+b for i,b in enumerate(w)] for w in words]
    mandatory = set()
    for i,j in edges:
        for a,b in zip(reversed(data[i]), reversed(data[j])):
            if a != b:
                break
            mandatory.add(a)
    free = sorted(set(range(m))-mandatory)
    total = consistent = 0
    for subset in range(1 << len(free)):
        reset = {k for n, k in enumerate(free) if subset >> n & 1}
        features = []
        for w in data:
            mask = 0
            for k in w:
                mask = (0 if k in reset else mask) ^ (1 << k)
            features.append(mask)
        choices = linear_count(m, [features[i]^features[j] for i,j in edges])
        consistent += choices > 0
        total += choices
    return dict(p=p, forced_sorted=sorted(mandatory), reset_cases=2**len(free),
                consistent_cases=consistent, legal_tables=total, total_tables=4**m)


def raw_parallel(T, p, words, edges):
    """Exhaust every two-state table in bit-parallel batches of <= 65536.
    Each bit is one complete table. No reset analysis, pruning or rank.
    The lines for each key store the outputs for old name 0, then old name 1.
    """
    m = 2*p
    slice_size = min(8,m)
    batch = 1 << (2*slice_size)
    full = (1 << batch) - 1
    lines = []
    for j in range(2*slice_size):
        stride = 1 << j
        mask = ((1 << stride) - 1) << stride
        repeat = 2*stride
        while repeat < batch:
            mask |= mask << repeat
            repeat *= 2
        lines.append(mask)
    literal = list(zip(lines[0::2],lines[1::2]))
    constants = ((0,0),(0,full),(full,0),(full,full))
    relevant = sorted({w for e in edges for w in e})
    keys = {i: [2*((j+1)%p)+b for j,b in enumerate(words[i])] for i in relevant}
    count = 0
    seen = 0
    for fixed in product(constants, repeat=m-slice_size):
        rows = literal + list(fixed)
        ends = {}
        for i in relevant:
            s = 0
            for k in keys[i]:
                low,high = rows[k]
                s = ((~s) & low) | (s & high)
            ends[i] = s
        good = full
        for i,j in edges:
            good &= ends[i] ^ ends[j]
        count += good.bit_count()
        seen += batch
    assert seen == 4**m
    return count


def affine():
    out = {}
    cases = [("T6",6,(131,500),range(64),6),
             ("T6_lag",6,(5,6),[0,4,32,36],6),
             ("T14",14,(1,1),[7996,8675,127,236,288],7)]
    for name,T,alphabet,values,maxp in cases:
        words = [letters(T,w) for w in values]
        edges = conflicts(T,alphabet,words)
        profiles = [two_state_profile(T,p,words,edges) for p in range(1,maxp+1)]
        counts = [rec["legal_tables"] for rec in profiles]
        brute = [raw_parallel(T,p,words,edges) for p in range(1,maxp+1)]
        assert counts == brute
        if name == "T6":
            assert len(edges) == 27 and counts[:4] == [0]*4 and min(counts[4:]) > 0
        elif name == "T6_lag":
            assert len(edges) >= 3 and [int(x > 0) for x in counts] == [0,1,0,1,1,1]
        else:
            assert len(edges) == 6 and counts[:3] == [0,4,0] and min(counts[3:]) > 0
            assert profiles[2]["forced_sorted"] == [1,2,3,4,5]
        out[name] = dict(conflicts=len(edges), profiles=profiles, raw_two_state_counts=brute)
    return out



def power(n):
    """Compute (3+4i)^n by binary powering in the Gaussian integers."""
    x, y, a, b = 1, 0, 3, 4
    while n:
        if n & 1:
            x, y = x*a-y*b, x*b+y*a
        a, b = a*a-b*b, 2*a*b
        n >>= 1
    return x, y


def lag_sample(q, d, candidates):
    # Large record amplitudes: units of epsilon, so sigma = T and error = 1.
    T = 2*q
    D = 31*5**(T-1)
    A = tuple(80*v for v in power(T-1))
    adjust = 80*5**d
    B = tuple(adjust*v for v in power(T-d-1))
    assert max(map(abs,A)) > 2*D >= max(map(abs,B))
    pairs = list(product((0,1), repeat=2))
    points = [tuple(b*x+c*y for x,y in zip(A,B)) for b,c in pairs]
    assert all(max(z)-min(z) <= 2*T*D for z in zip(*points))
    edges = [(i,j) for i in range(4) for j in range(i)
             if any(abs(u-v)>2*D for u,v in zip(points[i], points[j]))]
    assert len(edges) >= 3 and all(pairs[i][0]!=pairs[j][0] for i,j in edges)

    # Relax ALL middle rows to an arbitrary function. The suffix after
    # the second pulse is common and can never separate a merged pair.
    funcs = list(product((0,1), repeat=2))
    viable = 0
    for F0,F1,H in product(funcs, repeat=3):
        F = F0,F1
        states = [F[c][H[F[b][0]]] for b,c in pairs]
        viable += all(states[i] != states[j] for i,j in edges)
    assert viable == 0

    # Real single-write tables at selected neighboring periods.
    widths = {}
    for p in sorted(set(candidates)):
        cap = 3 if d%p == 0 else 2
        states, visited = [], {0}
        for b,c in pairs:
            s = 0
            for i in range(T):
                x = b if i == 0 else c if i == d else 0
                r = (i+1)%p
                if cap == 3:
                    s = 1+x if s == 0 else s
                elif r == 1%p and x:
                    s = 1
                visited.add(s)
            states.append(s)
        assert len(visited) == cap and all(states[i] != states[j] for i,j in edges)
        widths[p] = cap
    return dict(d=d, conflict_edges=len(edges), relaxed_successes_of_64=viable, widths=widths)


def large_lag():
    from math import gcd
    result = []
    for q in (1345,13843,15188,29031):
        T = 2*q
        p1 = q + (14 if q%2 else 7)
        p2 = T-7
        assert q < p1 < p2 < T
        assert all(gcd(p1,n)==gcd(p2,n) for n in (q,T))
        early = lag_sample(q,5,(1,4,5,6,T))
        late = lag_sample(q,T-7,(1,p1,p2-1,p2,p2+1,T))
        result.append(dict(q=q, paired_periods=[p1,p2], early=early, late=late))
    return result


if __name__ == "__main__":
    print(json.dumps({"signals": general_schedules(), "affine": affine(), "large_lag": large_lag()}, indent=2))
