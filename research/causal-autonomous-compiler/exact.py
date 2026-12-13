#!/usr/bin/env python3
"""Integer-only clockless compiler. Counters and reference paths are external."""
import json
from collections import deque
from itertools import product


def bit(x, i):
    return (x >> i) & 1


def transitions(q, d, f):
    return tuple(tuple(f(z, a) for a in range(d)) for z in range(q))


def predecessor(table, seed, L):
    """All design states, not only states seen on one sample stream."""
    q = len(table)
    pred = {z: (z, ()) for z in range(q)}
    for _ in range(L):
        nxt = {}
        for z, (origin, word) in pred.items():
            for a, y in enumerate(table[z]):
                nxt.setdefault(y, (origin, word+(a,)))
        pred = nxt
    if seed in pred:
        return False, *pred[seed]
    return True, seed, (0,)*L


def xor_value(chunk):
    v = 0
    while chunk:
        low = chunk & -chunk
        v ^= low.bit_length()-1  # zero is the first real wire
        chunk -= low
    return v


def decoder(table, seed):
    """Return static descriptions and pure functions write(word,a), read(word).

    No changing state is closed over. Each pure function also returns a trace
    (address/phase, number of old transitions), used only by the harness.
    """
    q, d = len(table), len(table[0])
    L, M = (q-1).bit_length(), 2 << (d-1).bit_length()
    assert q == 1 << L and 0 <= seed < q and d
    assert all(len(line) == d and all(0 <= x < q for x in line) for line in table)
    virgin, z, pre = predecessor(table, seed, L)
    key = tuple(2*a + bit(z, i) for i, a in enumerate(pre))
    if not L:
        return dict(width=0, virgin=False, z=z, key=key), (
            lambda w, a: (0, None, 0)), (lambda w: (seed, 0, 0))

    def piece(w, j):
        return (w >> (j*M)) & ((1 << M)-1)

    def cell(w, j):
        return xor_value(piece(w, j)) ^ key[j % L]

    def locate(w):
        parity = [piece(w, j).bit_count() & 1 for j in range(2*L)]
        phase = sum(p != parity[-1] for p in parity)
        assert phase < 2*L
        assert all((p != parity[-1]) == (j < phase) for j, p in enumerate(parity))
        return phase

    def play(w, base, count, start):
        z = start
        for j in range(count):
            z = table[z][(cell(w, base+j)//2) % d]
        return z

    def origin(w, base):
        other = L-base
        prev = sum((cell(w, other+j) & 1) << j for j in range(L))
        if base == 0 and virgin and prev == seed:
            return seed, 0
        return play(w, other, L, prev), L

    def write(w, a):
        c = locate(w)
        i = c % L
        x, calls = origin(w, c-i)
        wanted = 2*a+bit(x, i)
        delta = cell(w, c) ^ wanted
        address = c*M+delta
        return w ^ (1 << address), address, calls

    def read(w):
        c = locate(w)
        base = c-c % L
        x, calls = origin(w, base)
        return play(w, base, c-base, x), c, calls+c-base

    return dict(width=2*L*M, virgin=virgin, z=z, key=key), write, read


def run(table, seed, exhaustive=True, length=0):
    meta, write, read = decoder(table, seed)
    q, d = len(table), len(table[0])
    L, M = (q-1).bit_length(), 2 << (d-1).bit_length()
    edges = swaps = zero_moves = peak = 0
    assert meta['width'] == 2*M*L
    assert read(0)[:2] == (seed, 0)
    if d**L*q <= 512:
        def ends_at_seed(z, word):
            for a in word:
                z = table[z][a]
            return z == seed
        any_pre = any(ends_at_seed(z, u) for z in range(q)
                      for u in product(range(d), repeat=L))
        assert any_pre != meta['virgin']

    def edge(w, z, phase, a):
        nonlocal edges, swaps, zero_moves, peak
        assert read(w)[:2] == (z, phase)
        v, index, writer_calls = write(w, a)
        assert 0 <= v < 1 << meta['width']
        state, fresh, reader_calls = read(v)
        assert state == table[z][a]
        if L:
            assert (v ^ w).bit_count() == 1 and index//M == phase
            assert fresh == (phase+1) % (2*L)
            assert writer_calls <= L and reader_calls < 2*L
            swaps += fresh % L == 0
            zero_moves += index % M == 0
        else:
            assert w == v == fresh == 0 and index is None
        edges += 1
        peak = max(peak, writer_calls+reader_calls)
        return v, state, fresh

    if exhaustive:
        # Traverse the reachable product, not a prespecified horizon.
        # Each physical word must pin a single oracle state and phase.
        fifo = deque([(0, seed, 0)])
        seen = {0: (seed, 0)}
        while fifo:
            node = fifo.popleft()
            for a in range(d):
                v, z, phase = edge(*node, a)
                if v not in seen:
                    seen[v] = (z, phase)
                    fifo.append((v, z, phase))
                assert seen[v] == (z, phase)
        nodes = len(seen)
    else:
        node = (0, seed, 0)
        r = 901
        for _ in range(length):
            r = (1664525*r + 1013904223) & ((1 << 32)-1)
            node = edge(*node, (r >> 7) % d)
        nodes = None
    return dict(L=L, D=d, width=meta['width'], no_pre=meta['virgin'], nodes=nodes,
                edges=edges, swaps=swaps, zero_column_toggles=zero_moves,
                peak_old_transition_calls=peak)


def summarize(cases):
    rows = [run(table, seed) for table, seed in cases]
    return dict(machines=len(rows), no_pre=sum(r['no_pre'] for r in rows),
                maximum_peak=max(r['peak_old_transition_calls'] for r in rows),
                **{field: sum(r[field] for r in rows)
                   for field in ('edges', 'nodes', 'swaps', 'zero_column_toggles')})


def controls():
    # Skipping a "no data change" write loses state information at the third tick.
    tab = transitions(2, 2, lambda z, a: a)
    meta, write, read = decoder(tab, 0)
    assert meta['key'] == (0,)
    w = 0
    for a in (1, 0):
        w = write(w, a)[0]
    v, i, _ = write(w, 1)
    assert i == 0 and read(v)[0] == 1 and read(w)[0] == 0
    # Always assuming snapshot=seed is virgin would reset genuine later data.
    tab = transitions(4, 2, lambda z, a: (z+1) % 4 if a else 0)
    meta, write, read = decoder(tab, 0)
    w = 0
    for a in (0, 0, 1, 1):
        w = write(w, a)[0]
    assert not meta['virgin'] and meta['key'] == (0, 0)
    prev = [xor_value((w >> (4*j)) & 15) for j in (2, 3)]
    assert prev == [2, 2] and read(w)[:2] == (2, 0)
    # Seed 2 has a length-two predecessor from state 1, not from the seed's
    # reachable set. No real prehistory is queried.
    tab = ((0, 0), (1, 2), (0, 0), (3, 3))
    meta, _, read = decoder(tab, 2)
    assert not meta['virgin'] and meta['z'] == 1 and read(0)[0] == 2
    # Seed 1 has an incoming edge, but no length-two path to it.
    tab = ((1,), (2,), (2,), (3,))
    meta, _, read = decoder(tab, 1)
    assert meta['virgin'] and read(0)[0] == 1 and tab[tab[1][0]][0] == 2
    # A real zero letter is not a guaranteed identity.
    tab = transitions(4, 1, lambda z, a: (z+1) % 4)
    meta, _, read = decoder(tab, 1)
    assert not meta['virgin'] and read(0)[0] == 1 and tab[tab[0][0]][0] == 2
    return dict(skip_zero_wire_101=dict(expected=1, wrong=0),
                always_restart_0011=dict(expected=2, wrong=0),
                unreachable_predecessor=dict(seed=2, predecessor=1),
                incoming_edge_without_L_predecessor=dict(seed=1, L=2),
                literal_zero_block=dict(expected=1, wrong=2))


def cells():
    out = {}
    for M in (2, 4, 8):
        for old in range(1 << M):
            v = xor_value(old)
            for target in range(M):
                new = old ^ (1 << (v ^ target))
                assert xor_value(new) == target
                assert (new.bit_count() ^ old.bit_count()) & 1
        out[M] = M << M
    return out


def main():
    if not __debug__:
        raise RuntimeError('Use assertions')
    binary = summarize(((t[:2], t[2:]), seed)
                       for t in product(range(2), repeat=4) for seed in range(2))
    unary = summarize((tuple((x,) for x in t), seed)
                      for t in product(range(4), repeat=4) for seed in range(4))
    other = [run(*case) for case in [
        (((0, 0, 0),), 0),
        (((0, 0), (1, 2), (0, 0), (3, 3)), 2),
        (((1,), (2,), (2,), (3,)), 1),
        (transitions(4, 2, lambda z, a: ((z << 1) | a) % 4), 0),
        (transitions(4, 2, lambda z, a: (z+1) % 4 if a else 0), 0),
        (transitions(4, 2, lambda z, a: (3*z+a+1) % 4), 2),
        (transitions(2, 3, lambda z, a: (z+a) % 2), 1),
    ]]
    traces = []
    for L, d in [(3, 3), (5, 5), (6, 8), (9, 2)]:
        q = 1 << L
        for seed, off in [(0, 1), (q//2, 0)]:
            table = transitions(q, d, lambda z, a: off + (z*3+a*7+1) % (q-off))
            traces.append(run(table, seed, exhaustive=False, length=2048))
    print(json.dumps(dict(two_state_binary=binary, four_state_unary=unary,
                          closed_graphs=other, sampled_streams=traces,
                          controls=controls(), cell_commands=cells()), sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
