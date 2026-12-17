"""Build tables for the arbitrary-delay bank. Runtime labels are bare integers."""
from fractions import Fraction as Q
from typing import NamedTuple


class Tables(NamedTuple):
    # State and input zero at start, most recent letter processed last.
    move: tuple       # [m][input] -> m'
    hand: tuple       # [m][Z bit] -> j. First command always axis.
    second: tuple     # [j] -> exact panel, first entry c
    save: tuple       # [j][Y bit] -> l
    answer: tuple     # [l][query bit] -> report (W reports e_0 times scalar)
    before: int       # number of states
    terminal: int     # number of distinct stop rows, with no update obligation


def fields(word, widths):
    out = []
    for n in widths:
        out.append(word % (1 << n))
        word >>= n
    assert not word
    return tuple(out)


def pack(values, widths):
    word = 0
    for v, width in reversed(list(zip(values, widths, strict=True))):
        assert 0 <= v < 1 << width
        word = (word << width)+v
    return word


def midpoint(index, bits):
    return Q(2*index+1, 2 << bits)


def build(g, delay, k, hidden):
    """Exhaustive table builder for small sizes. The proof does not need enumeration."""
    d, m = len(g), delay+1
    assert all(0 <= q <= 1 for q in g)
    levels = [next(n for n in range(k+1) if q*(1 << k) <= 1 << n) for q in g]
    widths = [max(0, n-i) for n in levels for i in range(m)]+[k*hidden]
    front = levels+[k*hidden]
    count, stop = 1 << sum(widths), 1 << sum(front)

    def step(s, a):
        tail = [s[j*m+(i+1) % m] for j in range(d) for i in range(m)]+[s[-1]]
        old = [widths[j*m+(i+1) % m] for j in range(d) for i in range(m)]+[widths[-1]]
        # Append at the high end and discard least significant bits.
        return pack([(((a >> t & 1) << n)+v) >> (n+1-b)
                     for t, (n, v, b) in enumerate(zip(old, tail, widths, strict=True))], widths)

    move, hand = [], []
    for code in range(count):
        s = fields(code, widths)
        move.append(tuple(step(s, a) for a in range(2 << (d*m))))
        current = pack([s[j*m] for j in range(d)]+[s[-1]], front)
        hand.append((2*current, 2*current+1))
    second, save = [], []
    for j in range(2*stop):
        s = fields(j >> 1, front)
        z = 2*(j & 1)-1
        p = tuple(g[i]*midpoint(s[i], levels[i])/(d+1) for i in range(d))
        r = sum((t*t for t in p), Q())
        stem = ((1-r)/(1+r),)+tuple(2*t/(1+r) for t in p)
        par = (2+midpoint(s[-1], widths[-1]))/10
        rate = 8*par/(3*(1-par**2)) if hidden else Q(1)
        amp = 4*(1+par**2)/(1-par**2) if hidden else Q(5)
        second.append((4/amp,)+tuple(3*z*rate*t/amp for t in stem))
        save.append(tuple(4*s[-1]+2*(j & 1)+h for h in (0, 1)))
    answer = []
    for l in range(4 << widths[-1]):
        par = (2+midpoint(l >> 2, widths[-1]))/10
        amp = 4*(1+par**2)/(1-par**2) if hidden else Q(5)
        answer.append((8*(2*((l >> 1) & 1)-1), (2*(l & 1)-1)*amp))
    return Tables(tuple(move), tuple(hand), tuple(second), tuple(save), tuple(answer), count, stop)


def transcript(table, state):
    """All four leaves. At the next probe only j is used. After saving only l is used."""
    panels, reports = {}, {}
    for z in (-1, 1):
        j = table.hand[state][z > 0]
        panels[z] = table.second[j]
        for y in (-1, 1):
            l = table.save[j][y > 0]
            reports[z, y] = (table.answer[l][0], table.answer[l][1])
    return panels, reports
