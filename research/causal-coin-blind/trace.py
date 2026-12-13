"""Trace a declared horizon and prefix. Full counts only feed the independent reference column."""
from argparse import ArgumentParser
from fractions import Fraction as Q
import constructions as m
import learning as learn


def trace(T, word):
    w = m.width(T)
    i, j, s, y, k = 0, 0, 1, 1, 0
    print(f"T={T}   width={w}   input={word or '(empty)'}")
    print(" t   truth      pack  clip-read   cover  cover-read  mean  mean-read  learn  learn-read")
    for t in range(len(word) + 1):
        r = T - t
        truth = m.h(2 * k - t)
        u = m.display(r, 2 * (i + m.shave(t, r)) - t)
        v = m.read(w, t, j)
        a = m.short_read(t, s)
        z = learn.read(t, y)
        assert abs(u - truth) <= Q(1, 16) and abs(v - truth) <= Q(1, 16)
        print(f"{t:2d}  {str(truth):>8}  {i:6d}  {str(u):>9}  {j:6d}  {str(v):>10}  "
              f"{'LMH'[s]:>4}  {str(a):>9}  {'LMH'[y]:>5}  {str(z):>10}")
        if t == len(word):
            break
        b = int(word[t])
        # No truth, head count or previous report enters any of the four writes.
        i = m.advance(t, r, i, 1, b)
        j = m.update(w, t, j, b)
        s = m.short(t, s, b)
        y = learn.write(t, y, b)
        k += b


if __name__ == "__main__":
    parser = ArgumentParser(description="Four exact-rational machine traces on the same observed word.")
    parser.add_argument("T", type=int, help="known deadline, in bits")
    parser.add_argument("words", nargs="+", help="one or more prefixes, using 0 and 1")
    args = parser.parse_args()
    for x in args.words:
        if not set(x) <= set("01") or len(x) > args.T:
            parser.error("every prefix must contain only bits and be no longer than T")
        trace(args.T, x)
