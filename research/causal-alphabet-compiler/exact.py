#!/usr/bin/env python3
"""Exact sanity checks, standard library only. No network, training or random state."""
from fractions import Fraction as F
from itertools import product
from math import comb
import json


def bit(x, i):
    return (x >> i) & 1


def rot(x, n, j=1):
    j %= n
    return ((x >> j) | (x << (n-j))) & ((1 << n)-1)


def syndrome(p, columns):
    total = 0
    while p:
        low = p & -p
        total ^= columns[low.bit_length()-1]
        p -= low
    return total


def legal(before, after, width):
    assert 0 <= after < 1 << width and (before ^ after).bit_count() <= 1


def stream(q, length):
    u = 29
    for _ in range(length):
        u = (1664525*u + 1013904223) % (1 << 32)
        yield (u >> 11) % q


class Replay:
    """Only reg (an int) is persistent. Public time and logic are inputs."""
    def __init__(self, q, d, start, step):
        self.L = (q-1).bit_length()
        self.h = (2 << (d-1).bit_length())-1
        self.columns = list(range(1, self.h+1))
        self.width = 2*self.h*self.L
        self.start = start
        self.step = step
        self.calls = 0  # instrumentation only, never read by the controller

    def cell(self, reg, i):
        x = (reg >> (self.h*(i % (2*self.L)))) & ((1 << self.h)-1)
        return syndrome(x, self.columns)

    def play(self, reg, j, x, count):
        for t in range(j, j+count):
            x = self.step(t, x, self.cell(reg, t) >> 1)
            self.calls += 1
        return x

    def origin(self, reg, base):
        if not base:
            return self.start
        prev = base-self.L
        x = sum((self.cell(reg, prev+j) & 1) << j for j in range(self.L))
        return self.play(reg, prev, x, self.L)

    def write(self, reg, t, a):
        if not self.L:
            return 0
        origin = self.origin(reg, t-t%self.L)
        value = 2*a + bit(origin, t%self.L)
        delta = value ^ self.cell(reg, t)
        if not delta:
            return reg
        return reg ^ (1 << (self.h*(t % (2*self.L)) + delta-1))

    def read(self, reg, t):
        if not self.L:
            return 0
        j = t-t%self.L
        return self.play(reg, j, self.origin(reg, j), t-j)


def run_compiler():
    stats = dict(edges=0, toggles=0, stays=0, swaps=0, recycled=0, machines=0)
    examples = []

    def check(c, paths, title):
        stats['machines'] += 1
        peak = 0
        for path in paths:
            reg, x = 0, c.start
            assert c.read(reg, 0) == x
            for t, a in enumerate(path):
                c.calls = 0
                old = reg
                reg = c.write(reg, t, a)
                legal(old, reg, c.width)
                x = c.step(t, x, a)
                assert c.read(reg, t+1) == x
                assert c.calls <= max(0, 3*c.L-1)
                peak = max(peak, c.calls)
                stats['edges'] += 1
                stats['stays' if old == reg else 'toggles'] += 1
                if c.L:
                    stats['swaps'] += int((t+1) % c.L == 0)
                    stats['recycled'] += int(t >= 2*c.L)
        if title:
            examples.append(dict(tag=title, L=c.L, width=c.width, peak_old_steps=peak))

    # Complete words for every binary two-state time-independent rule, both starts.
    for table in product(range(2), repeat=4):
        for start in range(2):
            c = Replay(2, 2, start, lambda t, x, a: table[2*x+a])
            check(c, product((0, 1), repeat=7), '')
    # Time-inhomogeneous, including state count not a power of two, nonidentity zero.
    for q, d, depth in [(1, 3, 5), (5, 2, 11), (3, 3, 7), (8, 1, 23)]:
        step = lambda t, x, a: (1 + 3*x + a*(x+1) + t*t + t//3) % q
        c = Replay(q, d, q-1, step)
        check(c, product(range(d), repeat=depth), 'q=%d D=%d' % (q, d))
    for q, d in [(19, 5), (64, 8), (257, 2)]:
        c = Replay(q, d, q-1, lambda t, x, a: (x*x + 17*a + t*t + 11) % q)
        check(c, [stream(d, 2048)], 'q=%d D=%d' % (q, d))
    # If we replayed a fictitious zero before the first real input, this would fail.
    step = lambda t, x, a: (1 + x + a) % 5
    c = Replay(5, 2, 2, step)
    assert c.read(0, 0) == 2 and step(0, 2, 0) != 2
    stats.update(samples=examples, fictitious_zero_changes_start=True)
    return stats


def old_cols(n):
    mask = (1 << n)-1
    return [((1 << (i-1)) if i else 0) ^ (mask if j ^ (i == 1) else 0)
            for i in range(n+1) for j in (0, 1)]


def packet(r):
    d = 1 << r
    n = (d-2)//2
    k, rem = divmod(n, r)
    assert not rem and k >= 2 and r >= 3
    mask = (1 << n)-1
    cols = old_cols(n)
    index = {val: i for i, val in enumerate(cols)}
    assert len(index) == d and all((v & 1) == (a & 1) for a, v in enumerate(cols))
    half = [cols[4*u] ^ cols[4*u+2] for u in range(d//4)]
    assert half == [mask ^ 1] + [3 << (2*u-1) for u in range(1, d//4)]
    assert len(set(half)) == d//4
    assert all((cols[2*u] ^ cols[2*u+1]) == mask for u in range(d//2))
    # Literal serialization at the empty history: probability of bit 1 after r-2 zeros.
    p = [F(1, 8), F(1, 8)] + [F(3, 4*(d-2))]*(d-2)
    conditional = sum(p[2:4])/sum(p[:4])
    assert sum(p) == 1 and conditional == F(6, d+4)
    # Packet wrapper. Physical words px and py do not read each other or the full
    # history. x,y are independent full-history oracles used only in assertions.
    px = py = x = y = abstract = 0
    prefix_mask = (1 << (r-1))-1
    count = 0

    def view_x(z, t):
        # t complete packets. Newest block is at physical (t-1) mod k.
        out = 0
        for pos in range(k):
            last = t-1-pos
            i = last % k
            block = (z >> (i*r)) & (d-1)
            out |= rot(block, r, last//k+1) << (r*pos)
        return out

    def write_x(z, tick, a):
        t, j = divmod(tick, r)
        physical_index = (t % k)*r + (r-1-j+t//k+1) % r
        return z ^ (a << physical_index)

    def write_y(z, tick, a):
        t, j = divmod(tick, r)
        if j < r-1:
            return z ^ ((a ^ bit(z, r-2-j)) << (r-2-j))
        col = cols[2*(z & prefix_mask)+a]
        address = index[rot(col, n, -(t+1))]
        return z if not address else z ^ (1 << (r-1+address-1))

    def logical_y(z, tick, a):
        # Ambiguous prefixes of length r-1 fold into a pending state plus old bit.
        j = tick % r
        if j == r-1:
            return (z >> 1) ^ (mask if a else 0)
        old, pre = z >> j, z & ((1 << j)-1)
        if j == r-2:
            return ((rot(old, n) ^ cols[4*pre+2*a]) << 1) + (old & 1)
        return (z << 1) + a

    for t, letter in enumerate(list(range(d)) + list(stream(d, 4*n))):
        for j in range(r):
            tick = t*r+j
            a = bit(letter, r-1-j)
            nx, ny = write_x(px, tick, a), write_y(py, tick, a)
            legal(px, nx, n)
            legal(py, ny, d+r-2)
            px, py = nx, ny
            abstract = logical_y(abstract, tick, a)
            assert abstract < 1 << (n+r-2)
            if j == r-1:
                x = ((x << r) & mask) | (rot(x >> (n-r), r) ^ letter)
                y = rot(y, n) ^ cols[letter]
            s, rem = divmod(tick+1, r)
            xb = view_x(px, s)
            assert (xb & 1) == (x & 1)
            if not rem:
                assert xb == x
            assert rot(syndrome(py >> (r-1), cols[1:]), n, s) == y
            assert bit(abstract, 0 if rem == r-1 else rem) == bit(y, 0)
            if not rem:
                assert abstract == y
            count += 1
    return dict(r=r, k=k, L=n, D=d, conditional_one=str(conditional),
                unique_two_bit_tests=len(set(half)), checked_ticks_each=count,
                X_unrestricted_and_physical=n, Y_unrestricted=n+r-2, Y_physical_upper=d+r-2)

def fixed(k):
    n = 3*k
    assert k % 5 == 4
    hard = [sum(bit(a, i) << (i*k) for i in range(3)) for a in range(8)]
    v = sum(rot(1, n, i) for i in range(5))
    easy = [0] + [rot(v, n, j) for j in [0, 1, -1, 2, -2, 3, -3]]
    frame_x = [rot(hard[a], n, j) for j in range(k) for a in range(1, 8)]
    frame_y = [rot(v, n, j) for j in range(n)]
    assert (5*(6*(k//5)+5)) == 2*n+1
    assert len(set(frame_y)) == n and len(set(frame_x)) == 7*k

    def words(cols, count, choices):
        s = {0}
        for _ in range(count):
            s = {rot(x, n) ^ cols[a] for x in s for a in choices}
        return s

    def test(cols, wires):
        index = {v: i for i, v in enumerate(wires)}
        assert 0 not in index and len(set(cols)) == 8
        assert all((z & 1) == (a & 1) for a, z in enumerate(cols))

        def put(reg, t, a):
            vec = rot(cols[a], n, -(t+1))
            new = reg if not vec else reg ^ (1 << index[vec])
            legal(reg, new, len(wires))
            return new

        # Complete movement table is register independent.
        for t in range(n):
            for a in range(8):
                reg = put(0, t, a)
                assert rot(syndrome(reg, wires), n, t+1) == cols[a]
        reg = x = 0
        for t, a in enumerate(stream(8, 12*n)):
            reg = put(reg, t, a)
            x = rot(x, n) ^ cols[a]
            assert rot(syndrome(reg, wires), n, t+1) == x
        if n != 12:
            return
        # Equality with the explicit coordinate law at every previous state and
        # every letter is a composable edge certificate, not all-pairs enumeration.
        for x in range(1 << n):
            R = sum(bit(x, (i+1) % n) << i for i in range(n))
            ys = [rot(x, n) ^ a for a in cols]
            assert len(set(ys)) == 8
            for a, y in enumerate(ys):
                assert (y ^ cols[a]) == R
                assert bit(y, 0) == (bit(x, 1) ^ (a & 1))

    test(hard, frame_x)
    test(easy, frame_y)
    row = dict(k=k, L=n, total_frame_moves=2*n*8, physical_stream_checks=2*12*n,
               easy_width=n, hard_width_upper=7*k, hard_slope_lower=41*k//12+1)
    if n == 12:
        fast = words(hard, k, range(8))
        slow = words(easy, k, range(8))
        full = words(easy, n, range(2))
        assert len(fast) == len(full) == 1 << n and len(slow) < 1 << n
        # Negative control: the same two raw histories need not match.
        assert bit(rot(hard[1], n), 0) == bit(rot(easy[1], n), 0) == 0
        assert bit(rot(hard[3], n), 0) == 0 and bit(rot(easy[3], n), 0) == 1
        row.update(edges=2*8*(1 << n), reachable_at_k=[len(fast), len(slow)],
                   reachable_easy_binary_at_L=len(full), failed_control_10_vs_00=[0, 0], corrected_30_vs_00_quarters=[0, 1])
    ball = next(b for b in range(n, 7*k+1) if sum(comb(b, i) for i in range(k+1)) >= 8**k)
    weighted = next(b for b in range(n, 7*k+1) if 4**k*2**b <= 3**b)
    assert 41*k < 12*weighted and ball >= weighted
    row.update(hard_weighted_lower=weighted, hard_ball_lower=ball)
    return row


def main():
    if not __debug__:
        raise RuntimeError('Assertions are required')
    for u, v in product((1, 3), repeat=2):
        law = [6*u, 6*v] + [8-u-v]*6
        assert sum(law) == 48 and min(law) >= 2
        wrapper = [2*u, 2*v] + [8-u-v]*2
        assert sum(wrapper) == 16 and min(wrapper) >= 2
    assert 3**41 < 4**12*2**41
    print(json.dumps(dict(replay=run_compiler(), packet=[packet(r) for r in (5, 7)],
                          fixed=[fixed(k) for k in (4, 9, 14, 49)],
                          source_mass_units_out_of_48=2,
                          slope_checkpoint=[3**41, 4**12*2**41]),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
