"""Independent finite checks. Python 3.10+, no dependencies or network."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json

if not __debug__:
    raise RuntimeError("Checks require Python assertions; disable optimization.")

FAIR = Q(1, 2), Q(1, 2)
H, W, CUT, STAR = Q(1, 16), Q(3, 8), Q(57, 512), Q(3, 32)
DUR = {"S": 2, "L": 3}
PRICE = {c: Q(1, t) + t for c, t in DUR.items()}
MENU = "SL"


def calibrated(grades):
    # Grade, frequency, short and long crossover. Reports give grade and sign.
    a = {c: {} for c in MENU}
    for g, weight, s, l in grades:
        assert 0 < l <= s < Q(1, 2)
        for clock, f in (("S", s), ("L", l)):
            a[clock][g+"0"] = (weight*(1-f), weight*f)
            a[clock][g+"1"] = (weight*f, weight*(1-f))
        flip = (s-l)/(1-2*l)
        assert 0 <= flip <= 1
        for u, v in (("0", "1"), ("1", "0")):
            for y in (0, 1):
                w = (1-flip)*a["L"][g+u][y] + flip*a["L"][g+v][y]
                assert w == a["S"][g+u][y]
    for k in a.values():
        assert tuple(map(sum, zip(*k.values()))) == (1, 1)
        assert all(x > 0 and y > 0 and x != y for x, y in k.values())
    return a


def family(q):
    return calibrated([("H", Q(2, 3), H, H), ("W", Q(1, 3), W, q)])


def old():
    return calibrated([("H", Q(1, 3), H, H), ("M", Q(1, 3), Q(1, 6), Q(1, 6)),
                       ("W", Q(1, 3), W, Q(3, 10))])


def combine(v, w):
    return v[0]*w[0], v[1]*w[1]


def terminal(v):
    # Ties prefer a bit to abstention; risk is invariant.
    return min((v[1], "0"), (v[0], "1"), (sum(v)/3, "A"))


def posterior_law(k, word):
    # Histogram of signed posterior probabilities, NOT folded confidence pairs.
    law = defaultdict(Q)
    for letters in product(*(k[c].values() for c in word)):
        v = FAIR
        for likelihood in letters:
            v = combine(v, likelihood)
        law[v[1]/sum(v)] += sum(v)
    assert sum(law.values()) == 1
    assert all(law[1-t] == law[t] for t in law)
    return law


def fold(law):
    out = defaultdict(Q)
    for z, p in law.items():
        out[max(z, 1-z)] += p
    return out


def spread(a, b, extra=()):
    def call(law, strike):
        return sum((z-strike)*p for z, p in law.items() if z > strike)
    return {t: call(a, t)-call(b, t) for t in sorted(set(a)|set(b)|set(extra))}


def block_test(k, j):
    a = posterior_law(k, "S"*(j+1))
    b = posterior_law(k, "L"*j)
    direct = spread(a, b)
    gaps = spread(fold(a), fold(b), [FAIR[1]])
    assert all(gaps[t] == 2*direct[t] for t in gaps if t in direct)
    assert (min(direct.values()) >= 0) == (min(gaps.values()) >= 0)
    return {"ordered": min(direct.values()) >= 0,
            "words": ["S"*(j+1), "L"*j],
            "posterior_knots": len(direct), "confidence_knots": len(gaps),
            "minimum_signed_spread": min(direct.values()),
            "confidence_call_spreads": {str(t): v for t, v in gaps.items()}}


def meter(word):
    return sum(DUR[u] for u in word), sum(PRICE[u] for u in word)


def scores(k):
    @cache
    def settled(word, v):
        # No truncation here: all obtained reports are used at a terminal Bayes rule.
        if not word:
            return terminal(v)[0]
        return sum(settled(word[1:], combine(v, row)) for row in k[word[0]].values())

    @cache
    def booked(word, v):
        # Now allow early stopping everywhere, including the root.
        stop = terminal(v)[0]
        if not word:
            return stop
        z = sum(booked(word[1:], combine(v, row)) for row in k[word[0]].values())
        assert z <= stop
        return min(z, stop)

    @cache
    def causal(n, t, e, v):
        actions = [terminal(v)[0]]
        if n:
            for u in MENU:
                if DUR[u] <= t and PRICE[u] <= e:
                    actions.append(sum(causal(n-1, t-DUR[u], e-PRICE[u], combine(v, row))
                                       for row in k[u].values()))
        return min(actions)

    @cache
    def word_list(n):
        costs = {}
        for size in range(n+1):
            for word in map("".join, product(MENU, repeat=size)):
                assert settled(word, FAIR) == booked(word, FAIR)
                costs[word] = (meter(word), booked(word, FAIR))
        return costs

    def root(n, t, e):
        legal = {w: loss for w, ((time, bill), loss) in word_list(n).items()
                 if time <= t and bill <= e}
        longest = max(legal, key=lambda w: (len(w), w.count("L")))
        pre = min(legal.values())
        fb = causal(n, t, e, FAIR)
        assert fb <= pre
        return {"pre": pre, "feedback": fb, "gap": pre-fb,
                "longest": legal[longest], "best_words": sorted(w for w in legal if legal[w] == pre)}

    return root, settled


def policy(k, mode):
    # Account for every leaf on both hidden bits, including abstention.
    leaves = []
    def visit(v, seq, history):
        next_word = mode
        if mode == "adapt":
            next_word = "SSS" if not history or history[0][0] == "H" else "SL"
        if len(seq) == len(next_word):
            answer = terminal(v)[1]
            leaves.append((v, seq, answer))
            return
        u = next_word[len(seq)]
        for letter, row in k[u].items():
            visit(combine(v, row), seq+u, history+[letter])
    visit(FAIR, "", [])
    assert sum(sum(v) for v, _, _ in leaves) == 1
    wrong = [sum(2*v[y] for v, _, a in leaves if a == str(1-y)) for y in (0, 1)]
    abstain = [sum(2*v[y] for v, _, a in leaves if a == "A") for y in (0, 1)]
    assert wrong[0] == wrong[1] and abstain[0] == abstain[1]
    ans = {"wrong": wrong[0], "abstain": abstain[0], "loss": wrong[0]+abstain[0]/3,
           "leaves": len(leaves),
           "word_probabilities": {w: sum(sum(v) for v, z, _ in leaves if w == z)
                                  for w in sorted(set(z for _, z, _ in leaves))}}
    for name, f in (("time", lambda w: meter(w)[0]), ("energy", lambda w: meter(w)[1]),
                    ("reads", len)):
        ans["max_"+name] = max(f(w) for _, w, _ in leaves)
        ans["mean_"+name] = sum(sum(v)*f(w) for v, w, _ in leaves)
    return ans


def phase(q):
    k = family(q)
    root, settled = scores(k)
    gaps = []
    # All integer budget thresholds after saturation at the cost of LLL.
    for d in range(10):
        for i in range(13):
            e = i*Q(5, 6)
            r = root(3, d, e)
            predicted = q < CUT and d >= 6 and e >= PRICE["S"]*3 and (
                d < 7 or e < PRICE["S"]*2 + PRICE["L"])
            assert (r["gap"] > 0) == predicted
            if predicted:
                gaps.append([d, e])
    r = root(3, 7, Q(15, 2))
    if q <= CUT:
        m = (2*H+q)/3
        assert r["feedback"] == (2*Q(143, 4608)+m)/3
        assert r["gap"] == min((CUT-q)/9, (m*m+m-Q(143, 2304))/3)
    assert settled("LSS", FAIR) < settled("LL", FAIR)
    return {"weak_L": q, "strict_budgets": gaps, "at_7_and_15_over_2": r}


def main():
    previous = old()
    blocks = [block_test(previous, i) for i in [1, 2, 3]]
    assert [b["confidence_knots"] for b in blocks] == [11, 24, 45]
    assert all(b["ordered"] for b in blocks)
    original, _ = scores(previous)
    checked = 0
    for d in range(13):
        for i in range(17):
            r = original(4, d, i*Q(5, 6))
            assert r["longest"] == r["feedback"] == r["pre"]
            checked += 1

    k = family(STAR)
    root, risk = scores(k)
    bad = block_test(k, 1)
    assert not bad["ordered"]
    star = root(3, 7, Q(15, 2))
    assert star["pre"] == Q(649, 13824) and star["feedback"] == Q(311, 6912)
    assert star["gap"] == Q(1, 512)
    paths = {m: policy(k, m) for m in ("adapt", "SSS", "LL", "SSL")}
    assert paths["adapt"]["loss"] == star["feedback"]
    assert paths["adapt"]["max_energy"] == Q(15, 2)
    assert paths["SSS"]["loss"] == star["pre"]
    assert paths["SSL"]["loss"] == Q(175, 5184)
    floors = {mode: min(e for e in (Q(5, 6)*j for j in range(13))
                        if root(3, 7, e)[mode] <= star["feedback"])
              for mode in ("pre", "feedback")}
    assert floors == {"pre": Q(25, 3), "feedback": Q(15, 2)}

    post = {}
    for c in MENU:
        for msg, row in k[c].items():
            v = combine(FAIR, row)
            post[c+":"+msg] = dict(probability=sum(v), p1=v[1]/sum(v),
                                    stop=risk("", v)/sum(v), SS=risk("SS", v)/sum(v),
                                    L=risk("L", v)/sum(v))
    assert post["S:H0"]["SS"] == Q(143, 4608)
    assert post["S:W0"]["SS"] == Q(121, 1536)
    assert post["S:W0"]["L"] == Q(7, 96)

    qs = [H, Q(5, 64), STAR, CUT-Q(1, 4096), CUT, CUT+Q(1, 4096), Q(1, 8), W]
    out = {"R13_graded": {"blocks": blocks, "horizon_4_budget_cells": checked},
           "counterexample": {"q": STAR, "failed_block": bad, "risk": star,
                              "posterior_table": post, "policies": paths, "energy_floors": floors},
           "phase_grid_cells": 10*13*len(qs), "phase": [phase(q) for q in qs]}
    print(json.dumps(out, indent=2, sort_keys=True, default=str))


if __name__ == "__main__":
    main()
