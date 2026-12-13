"""Exact finite causal covers for the eight-state active experiment.

The arcs are contained in one open hemisphere.  Their worst pair realizes
the squared Chebyshev radius.  Positive and negative receipts share just
two signed amplitudes per threshold, as proved in EIGHT.md.
"""
from fractions import Fraction as Q
from functools import lru_cache
import json

V = ((Q(3, 5), -Q(4, 5)), (Q(1), Q(0)), (Q(3, 5), Q(4, 5)))
CLASS = (0, 0, 2, 2, 1, 1, 2, 2)
UNIV = (1 << 8) - 1
THRESHOLDS = Q(0), Q(1, 40), Q(2, 25)
MEMBERS = {m: tuple(i for i in range(8) if m & (1 << i)) for m in range(256)}


def image(m, b):
    return sum(1 << z for z in {(2*x+b) % 8 for x in MEMBERS[m]})


def radius(m):
    # Euclidean squared radius times the task weight (1/2)^2 / 2.
    types = {CLASS[x] for x in MEMBERS[m]}
    return max(sum((a-b)**2 for a, b in zip(V[i], V[j])) / 32
               for i in types for j in types)


SUCCESSOR = {m: (image(m, 0), image(m, 1)) for m in range(1, 256)}
LOCAL = {m: radius(m) for m in range(1, 256)}


def valid_cells(e):
    valid = {m for m in LOCAL if LOCAL[m] <= e}
    while True:
        nxt = {m for m in valid if set(SUCCESSOR[m]) <= valid}
        if valid == nxt:
            return sorted(valid)
        valid = nxt


def partition(cells):
    @lru_cache(None)
    def solve(left):
        if not left:
            return ()
        bit = left & -left
        return min(((c,) + solve(left ^ c) for c in cells if (c & bit) and
                    (c & left) == c), key=lambda ans: (len(ans), ans))
    return solve(UNIV)


def causal(cells, cap):
    """Search support families. They may overlap and need not be maximal."""
    options = {m: sorted((c for c in cells if not m & ~c),
                         key=lambda c: (-c.bit_count(), c)) for m in cells}
    @lru_cache(None)
    def visit(current):
        jobs = {1 << i for i in range(8)}
        for m in current:
            jobs.update(SUCCESSOR[m])
        missing = [m for m in jobs if not any(not m & ~c for c in current)]
        if not missing:
            return current
        if len(current) >= cap:
            return None
        pick = min(missing, key=lambda m: (len(options[m]), -m.bit_count(), m))
        for c in options[pick]:
            ans = visit(tuple(sorted((*current, c))))
            if ans is not None:
                return ans
        return None
    witness = visit(())
    return witness, visit.cache_info().currsize


def policy(cells):
    def carrier(m):
        return next(i for i, c in enumerate(cells) if not m & ~c)
    return {"start": carrier(1), "cells": [list(MEMBERS[m]) for m in cells],
            "step": [[carrier(s) for s in SUCCESSOR[m]] for m in cells]}


def compute():
    assert set(LOCAL.values()) == set(THRESHOLDS)
    result = {}
    for e in THRESHOLDS:
        cut = valid_cells(e)
        terminal = partition([m for m in LOCAL if LOCAL[m] <= e])
        one = partition(cut)
        decisions = []
        for cap in range(len(one), 9):
            witness, visited = causal(cut, cap)
            decisions.append([cap, visited, witness is not None])
            if witness:
                break
        assert witness
        out = policy(witness)
        out.update(widths=[len(terminal), len(one), len(witness)], cut_cells=len(cut),
                   terminal=[list(MEMBERS[m]) for m in terminal],
                   isolated=[list(MEMBERS[m]) for m in one], cover_search=decisions)
        result[str(e)] = out
    return result


if __name__ == "__main__":
    print(json.dumps(compute(), indent=2, sort_keys=True))
