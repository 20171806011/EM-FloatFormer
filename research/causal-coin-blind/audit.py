"""Cross-check independent exact routes and the raw records. No project imports."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run verification with assertions enabled.")

ROOT = Path(__file__).resolve().parent / "records"
c = json.loads((ROOT / "constructions.json").read_text())
o = json.loads((ROOT / "oracle.json").read_text())
s = json.loads((ROOT / "symmetry.json").read_text())
cap = Q(1, 16)


@cache
def target(t, k):
    return Q(3 ** (t - k) + 3 ** (k + 1), 4 * (3 ** (t - k) + 3 ** k))


@cache
def partitions(n, w):
    # All assignments to at most w names up to relabeling the destinations.
    def expand(a, used):
        if len(a) == n:
            yield a
        else:
            for i in range(min(w, used + 1)):
                yield from expand(a + (i,), max(used, i + 1))
    return tuple(expand((), 0))


def raw_counts(w, T):
    # Unlike the interval oracle, these are exact sets of reachable head
    # counts. They may be disconnected, repeated or properly included.
    live = {(1,): Q(0)}
    sizes = [1]
    for t in range(1, T + 1):
        best = {}
        for masks, old in live.items():
            items = [m << bit for m in masks for bit in (0, 1)]
            for a in partitions(len(items), w):
                dest = [0] * (max(a) + 1)
                for group, mask in zip(a, items):
                    dest[group] |= mask
                node = tuple(sorted(dest))
                if node not in best or old < best[node]:
                    best[node] = old
        live = {}
        for masks, old in best.items():
            fees = [(target(t, m.bit_length() - 1) - target(t, (m & -m).bit_length() - 1)) / 2
                    for m in masks]
            live[masks] = max([old] + fees)
        claimed = o["finite"][t]["all_width_prices"][min(w, t + 1) - 1]
        assert min(live.values()) == Q(claimed)
        sizes.append(len(live))
    return sizes


def bridge_checks():
    for r in o["finite"]:
        t = r["T"]
        assert r["slots"] == c["ports"]["slots"][str(t)]
        assert r["pathwise"] == (1 if not t else t // 2 + 2)
        assert r["snapshot"] == (1 if not t else 3 - t % 2)
        row = next(e for e in c["counter"]["rows"] if e["T"] == t)
        assert row["width"] == r["pathwise"]
        for w, (d, price) in enumerate(zip(row["prices"], r["all_width_prices"]), 1):
            if d is None:
                assert Q(price) >= Q(1, 8)
            else:
                assert d == price
            full = s["saturation_t0_to_8"][t][w - 1]
            assert full == r["forced_symmetric_terminal"][w - 1]
            assert Q(full) >= Q(price)
    exact = o["finite"][5]
    assert Q(exact["all_width_prices"][3]) == Q(3, 56)
    assert Q(exact["forced_symmetric_terminal"][3]) > Q(3, 56)


def incremental(x):
    # Update unnormalized prior weights by a single observed bit.
    lo = hi = Q(1, 2)
    for b in x:
        lo *= Q(1 if b else 3, 4)
        hi *= Q(3 if b else 1, 4)
    return lo + hi, (lo + 3 * hi) / (4 * (lo + hi))


def mean_checks():
    assert c["mean"]["two"][2:] == [o["binary"][k] for k in ("two_state_second", "third_min")]
    assert o["binary"]["first_two_within_cap"] > 0 and Q(o["binary"]["third_min"]) > cap
    # A second implementation of the witness, by direct functions of the word.
    for t, expected in enumerate(c["mean"]["three_first_six"]):
        risk = Q(0)
        for x in product((0, 1), repeat=t):
            prob, truth = incremental(x)
            assert truth == target(t, sum(x))
            if t < 3:
                pred = truth
            else:
                j = min(2, sum(x[:3]))
                if t == 3:
                    pred = [Q(15, 56), Q(3, 8), Q(5, 8)][j]
                else:
                    k = max(0, j + x[3] - 1)
                    pred = ([Q(3, 10), Q(1, 2), Q(7, 10)][k] if t == 4 else
                            Q(3 if k + x[4] >= 2 else 1, 4))
            risk += prob * abs(pred - truth)
        assert risk == Q(expected) < cap
    for key in ("mean_split", "tighter_uniform_split"):
        first, second, true = c["mean"][key]
        assert first[1] != second[1] and sorted(first[0]) == sorted(second[0])
        assert incremental(tuple(map(int, first[0])))[1] == Q(true)


def learning_checks():
    # Explicit early word function. The first 8-bit refresh can only take
    # effect at cut 13, and then only for eight consecutive heads.
    r = json.loads((ROOT / "learning.json").read_text())
    initial = [Q(s) for s in r["first_six"]]
    sums = [Q(0)] * 6

    def score(x, tune):
        n, k = len(x), sum(x)
        if n < 3:
            return Q(0)
        t3 = min(2, sum(x[:3]))
        if n == 3:
            a = [Q(15, 56), Q(3, 8), Q(7, 10) if tune else Q(5, 8)][t3]
        else:
            t4 = max(0, t3 + x[3] - 1)
            if n == 4:
                a = ([Q(1, 4), Q(3, 5), Q(3, 4)] if tune else [Q(3, 10), Q(1, 2), Q(7, 10)])[t4]
            else:
                high = t4 + x[4] >= 2 or (n == 13 and all(x[5:]))
                a = Q(3 if high else 1, 4)
        return Q(3 ** k + 3 ** (n-k), 2 * 4 ** n) * abs(a - target(n, k))

    def tree(x, deadline, tune, fixed_rule=False):
        v = score(x, tune)
        if tune and len(x) <= 5:
            sums[len(x)] += v
        if len(x) == deadline or (fixed_rule and x == (1, 1, 1)):
            return v
        cont = sum(tree(x+(b,), deadline, tune, fixed_rule) for b in (0, 1))
        return cont if fixed_rule else max(v, cont)

    assert tree((), 5, False) == Q(r["old_envelope_t5"])
    assert tree((), 5, False, True) == Q(r["old_triple_stop"]) > cap
    adaptive = {row["t"]: row for row in r["adaptive"]}
    assert tree((), 13, True) == Q(adaptive[13]["stopping"])
    assert sums == initial
    # Independent end-of-block posterior error calculation under each hidden coin.
    low_wrong = Q(97, 1024)
    high_wrong = Q(133, 1024)
    for j in range(13):
        t = 5 + 8 * j
        if t in adaptive:
            assert (low_wrong + high_wrong) / 4 == Q(adaptive[t]["fixed"])
        if j % 2 == 0:
            low_wrong += (1 - low_wrong) * Q(1, 4) ** 8
            high_wrong *= 1 - Q(3, 4) ** 8
        else:
            high_wrong += (1 - high_wrong) * Q(1, 4) ** 8
            low_wrong *= 1 - Q(3, 4) ** 8


def markov_checks():
    def prob(x):
        v = Q(1, 2) if x else Q(1)
        for a, b in zip(x, x[1:]):
            v *= Q(1 + 2 * (a == b), 4)
        return v
    n = 0
    for t in range(11):
        for x in product((0, 1), repeat=t):
            p = prob(x)
            assert prob((0,) + x) + prob((1,) + x) == p
            truth = prob(x + (1,)) / p
            assert truth == (Q(1, 2) if not x else Q(1 + 2 * x[-1], 4))
            n += 1
    return n


if __name__ == "__main__":
    bridge_checks()
    print("Uniform minimax, forced terminal price, widths and slots agree for every T=0..8.")
    for width, last in [(1, 8), (2, 8), (3, 6), (4, 4)]:
        sizes = raw_counts(width, last)
        print(f"Raw reachable-set search agrees through T={last}, w={width}, layer sizes {sizes}.")
    mean_checks()
    print("Binary optima and independent word-based risk checks agree.")
    learning_checks()
    print("Full-tree stopping tests through 13 bits and separate endpoint laws through 101 bits agree.")
    print(f"Stationarity and last-bit prediction hold on {markov_checks()} Markov histories.")
