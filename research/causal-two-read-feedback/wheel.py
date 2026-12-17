"""Finite online feedback controller for the delayed analytic family.

The instrument decodes an integer bearing to a Pythagorean unit vector.
The only retained data types at the three cuts are Pre, Mid and Last.
All routines accept oldest-to-newest input. There is no calibration history.
"""
import argparse
from fractions import Fraction as Q
import json
from typing import NamedTuple


class Pre(NamedTuple):
    method: int
    delay: tuple
    up: int
    down: int


class Mid(NamedTuple):
    method: int
    receipt: int
    up: int
    down: int


class Last(NamedTuple):
    receipt: int
    second: int
    bin: int


class Bearing(NamedTuple):
    xsign: int
    ysign: int
    j: int


def floor_index(top, passes):
    """Largest passing point of an initial segment of {0,...,top}."""
    lo, hi = 0, top + 1
    while lo+1 < hi:
        m = (lo+hi)//2
        if passes(m):
            lo = m
        else:
            hi = m
    return lo


def decode(code, k):
    """The common angular denominator is 2^(k+8)."""
    q, j = 1 << (k+8), code.j
    d = q*q + j*j
    return (Q(code.xsign*(q*q-j*j), d), Q(code.ysign*2*q*j, d))


class Wheel:
    def __init__(self, r, k, split):
        if r < 0 or k < 0:
            raise ValueError("r and k must be nonnegative")
        self.r, self.k, self.split = r, k, split
        self.n, self.q = 1 << k, 1 << (k+8)
        if not hasattr(self, 'down_n'):
            self.down_n = self.n
        self.depths = tuple(max(k-i, 0) for i in range(r+1))

    def widths(self):
        return ((1 << (sum(self.depths)+2*self.k+int(self.split))),
                (1 << (2*self.k+1+int(self.split))), 4*self.n)

    def start(self):
        return Pre(1, (0,)*(self.r+1), 0, 0)

    def advance(self, name, word):
        if len(word) != self.r+4 or any(b not in "01" for b in word):
            raise ValueError("each pulse must have r+4 binary digits")
        bits = tuple(map(int, word))
        delay = []
        for i, want in enumerate(self.depths):
            src = (i+1) % (self.r+1)
            have = self.depths[src]
            delay.append(((bits[i] << have) + name.delay[src]) >> (have+1-want))
        return Pre(2*bits[-1]-1 if self.split else 1, tuple(delay),
                   (bits[-3]*self.n+name.up)//2, (bits[-2]*self.down_n+name.down)//2)

    def first(self, name):
        p, q = 2*name.delay[0]+1, self.q
        j = floor_index(q, lambda j: 8*self.n*j*q <= p*(q*q+j*j))
        return Bearing(1, 1, j)

    @staticmethod
    def hand(name, z):
        return Mid(name.method, z, name.up, name.down)

    def components(self, tag):
        return 8*self.n+2*tag.up+1, 4*self.n+2*tag.down+1

    def second(self, tag):
        x, y = self.components(tag)
        q = self.q
        j = floor_index(q, lambda j: 2*j*q*x <= (q*q-j*j)*y)
        return Bearing(1, tag.method*tag.receipt, j)

    def save(self, tag, y):
        u, v = self.components(tag)
        index = floor_index(self.n-1, lambda j: (8*self.n+4*j)**2 <= u*u+v*v)
        return Last(tag.receipt, y, index)

    def reply(self, name, query):
        if query == "U":
            return Q(name.receipt, 4)
        if query == "V":
            return Q(name.second*(4*self.n+2*name.bin+1), 32*self.n)
        raise ValueError("late query must be U or V")


def demonstrate(r, k, split, pulses, z, y, query):
    """External trace recorder. Each line records a separate interface event."""
    machine = Wheel(r, k, split)
    pre = machine.start()
    for pulse in pulses:
        pre = machine.advance(pre, pulse)
    c = machine.first(pre)
    trace = {"widths": machine.widths(), "pre": pre, "command_1": c,
             "unit_1": tuple(map(str, decode(c, k)))}
    tag = machine.hand(pre, z)
    del pre, c
    d = machine.second(tag)
    trace.update(mid=tag, command_2=d, unit_2=tuple(map(str, decode(d, k))))
    last = machine.save(tag, y)
    del tag, d
    trace.update(last=last, question=query, answer=str(machine.reply(last, query)))
    return trace


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--r", type=int, default=2)
    p.add_argument("--bits", type=int, default=4)
    p.add_argument("--split", action="store_true")
    p.add_argument("--pulses", help="oldest first, comma separated. p0 ... pr, up, down, method")
    p.add_argument("--z", type=int, choices=(-1, 1), default=1)
    p.add_argument("--y", type=int, choices=(-1, 1), default=-1)
    p.add_argument("--query", choices=("U", "V"), default="V")
    a = p.parse_args()
    stream = a.pulses.split(",") if a.pulses else []
    print(json.dumps(demonstrate(a.r, a.bits, a.split, stream, a.z, a.y, a.query),
                     sort_keys=True, indent=2))
