"""Exact finite rank writer on a sharp direct-model boundary.

A signed amplitude is represented by its sign and its rational square.
This module stores only integer names between observations.
"""
import argparse
from bisect import bisect_right
from fractions import Fraction as Q
import json


def boundary(n):
    if n < 1:
        raise ValueError("at least one tile is required")
    odd = n % 2
    d = n*n+odd
    knots = tuple(Q(2*i*n+odd*(1+(-1)**i), d)-1 for i in range(n+1))
    seams = tuple(Q(i*n+odd*(i % 2), d) for i in range(1, n))
    return knots, seams, Q(2, d)


def doubling_closure(cuts):
    """For rational cuts, the numerator has a finite orbit at fixed denominator."""
    known = {Q(0)}
    for start in cuts:
        x = start
        while x not in known:
            known.add(x)
            x = (2*x) % 1
    return tuple(sorted(known))


def floor_slot(cuts, x):
    return bisect_right(cuts, x)-1


def edges(cuts):
    return tuple(tuple(floor_slot(cuts, (x+b)/2) for b in (0, 1)) for x in cuts)


class RankWriter:
    def __init__(self, n, split):
        self.knots, self.seams, self.floor = boundary(n)
        self.labels = doubling_closure(self.seams)
        self.table = edges(self.labels)
        self.pick = tuple(bisect_right(self.seams, x) for x in self.labels)
        self.split = split

    def widths(self):
        copies = 2 if self.split else 1
        return len(self.labels)*copies, len(self.knots)*copies, 2*len(self.knots)

    def advance(self, pre, digit, method):
        return (method if self.split else 1, self.table[pre[1]][digit])

    def hand(self, pre, z):
        i = self.pick[pre[1]]
        return pre[0], (i if (-1)**(i+1) == z else i+1)

    def direction(self, mid):
        e, j = mid
        dy = e*(-1)**(j+1)*(3+self.knots[j])
        return {"numerator": [4, str(dy)], "divide_by_sqrt": str(16+dy*dy)}

    @staticmethod
    def save(mid, y):
        return mid[1], y

    def reply(self, last, query):
        j, y = last
        if query == "U":
            return str(Q((-1)**(j+1), 4))
        if query == "V":
            return {"sign": y, "squared_magnitude": str((16+(3+self.knots[j])**2)/1024)}
        raise ValueError("question must be U or V")


def demo(n, split, digits, modes, z, y, query):
    w = RankWriter(n, split)
    if len(digits) != len(modes) or set(digits+modes)-set("01"):
        raise ValueError("digits and modes must be binary words of the same length")
    pre = (1, 0)
    for bit, mode in zip(digits, modes):
        pre = w.advance(pre, int(bit), 2*int(mode)-1)
    out = {"widths": w.widths(), "normalized_floor": str(w.floor),
           "cut_points": list(map(str, w.labels)), "updates": w.table,
           "pre": pre, "first": [1, 0]}
    mid = w.hand(pre, z)
    del pre
    out.update(tag=mid, second=w.direction(mid))
    last = w.save(mid, y)
    del mid
    out.update(final=last, query=query, response=w.reply(last, query))
    return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--n", type=int, default=3)
    p.add_argument("--split", action="store_true")
    p.add_argument("--digits", default="01011")
    p.add_argument("--modes", default="10010")
    p.add_argument("--z", type=int, choices=(-1, 1), default=-1)
    p.add_argument("--y", type=int, choices=(-1, 1), default=1)
    p.add_argument("--query", choices=("U", "V"), default="V")
    a = p.parse_args()
    print(json.dumps(demo(a.n, a.split, a.digits, a.modes, a.z, a.y, a.query),
                     sort_keys=True, indent=2))
