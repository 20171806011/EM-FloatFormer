#!/usr/bin/env python3
"""Independently enumerate all labelled simple paths on the three-register line."""
from collections import Counter
from fractions import Fraction
from math import isqrt


def check(ok, message):
    if not ok:
        raise ValueError(message)


def visit(state, seen, program=(), levels=()):
    if state == 4:
        yield (program, tuple(levels.count(k) for k in (1, 3, 5)))
        return
    for j in range(3):
        bit = 1 << j
        target = state ^ bit
        if target in seen:
            continue
        present = bool(state & bit)
        labels = []
        if j == 0 or state & (1 << (j - 1)):
            labels.append(("-" if present else "+") + str(j+1))
        if present:
            labels.append("e" + str(j+1))
        for label in labels:
            level = state.bit_count() + target.bit_count()
            yield from visit(target, seen | {target}, program + (label,), levels + (level,))


def sqrt_bounds(x):
    scale = 10**13
    f = isqrt(x * scale**2)
    check(f*f <= x*scale**2 < (f+1)**2, "sqrt enclosure")
    return Fraction(f, scale), Fraction(f+1, scale)


def main():
    direct, selective, longer = (1, 2, 2), (1, 4, 0), (1, 4, 2)
    short_path = ("+1", "+2", "+3", "-2", "-1")
    selective_path = ("+1", "+2", "-1", "+3", "e2")
    redundant_erase = ("+1", "+2", "e1", "+3", "e2")
    table = Counter()
    programs = {}
    for program, hist in visit(0, {0}):
        check(len(program) <= 7 and sum(hist) == len(program), "simple path length")
        key = (sum(op.startswith("e") for op in program), hist)
        table[key] += 1
        programs.setdefault(key, []).append(program)
    expected = {
        (0, direct): 1, (0, longer): 1,
        (1, direct): 3, (1, selective): 1, (1, longer): 3,
        (2, direct): 2, (2, selective): 1, (2, longer): 3,
        (3, longer): 1,
    }
    check(table == expected, "incomplete or changed path profiles")
    check(programs[0,direct] == [short_path], "direct witness")
    check(programs[1,selective] == [selective_path], "one-erase witness")
    check(programs[2,selective] == [redundant_erase], "zero-price tie witness")
    check(7**2 * 2 < 12**2, "uniform upper bound on free-clock time")
    ten, six = sqrt_bounds(10), sqrt_bounds(6)
    lo, hi = 2*(ten[0]-six[1]), 2*(ten[1]-six[0])
    check(Fraction("1.4255758347") < lo <= hi < Fraction("1.4255758348"), "switch interval")
    print("M8 N=3 M=3 D=12: 16 labelled simple paths. Histogram columns for m=1/2,3/2,5/2:")
    for (k, hist), number in sorted(table.items()):
        print(f"  erasures={k} histogram={hist} count={number}")
    print("Unique one-erase program below switch for positive toll; unique zero-erase above.")
    print("Two optimal labelled programs at kappa=0; two at the positive switch.")
    print("1.4255758347 < kappa* = 2(sqrt(10)-sqrt(6)) < 1.4255758348.")


if __name__ == "__main__":
    main()
