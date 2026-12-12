"""Independent finite tests. Only Python integers and the standard library."""
from collections import Counter
from itertools import combinations, product
import json

if not __debug__:
    raise RuntimeError("assertions are required")


def bit(i):
    return 1 << i


def places(mask):
    while mask:
        p = mask & -mask
        yield p.bit_length()-1
        mask ^= p


def majority(a, b, c):
    return (a & b) | (b & c) | (a & c)


def bad(a, b, c):
    return majority(a, b, c) not in (a, b, c)


def varying(C):
    mask = 0
    for w in C:
        mask |= w ^ C[0]
    return mask


def spans(C):
    D = varying(C)
    return any((a ^ D) in C for a in C)


def shape(C):
    D = varying(C)
    for origin in C:
        words = sorted((w ^ origin for w in C), key=int.bit_count)
        if all(a & b == a for a, b in zip(words, words[1:])):
            return "chain"
        if len(C) == 4 and D in words:
            a, b = [x for x in words if x != 0 and x != D]
            if not a & b and a | b == D:
                return "rectangle"
    return "neither"


def classify(m):
    n = bit(m)
    count = Counter()
    certified = bytearray(bit(n))
    certified[0] = 1
    maximum = 0
    tested = 0
    # Removing one word recursively covers every proper nonempty support.
    for book in range(1, bit(n)):
        C = tuple(places(book))
        any_support = spans(C) and all(certified[book ^ bit(w)] for w in C)
        certified[book] = any_support
        local = not any(bad(*abc) for abc in combinations(C, 3))
        kind = shape(C)
        assert local == any_support == (kind != "neither")
        count[kind] += 1
        if local:
            maximum = max(maximum, len(C))
        tested += 1
    assert maximum == min(bit(m), max(m+1, 4))
    return dict(m=m, tested=tested, maximum=maximum, **dict(count))


def ideal(m, w):
    return sum(bit(2*j+((w >> j) & 1)) for j in range(m))


def harm(q, y):
    return (q & ~y).bit_count()


def solver(m):
    # Start with all physical 2m-bit boards: both bits on a job may be set.
    boards = range(bit(2*m))
    neighborhood = [set([q]+[q ^ bit(k) for k in range(2*m)]) for q in boards]
    targets = [ideal(m, w) for w in range(bit(m))]
    losses = [[harm(q, v) for q in boards] for v in targets]
    tail = {}
    for w, y in enumerate(targets):
        for h in sorted({0, 1, m}):
            distance = [10**5]*len(boards)
            distance[y] = 0
            frontier = {y}
            while frontier:
                nxt = set()
                for q in frontier:
                    for p in neighborhood[q]:
                        if losses[w][p] <= h and distance[p] > distance[q]+1:
                            distance[p] = distance[q]+1
                            nxt.add(p)
                frontier = nxt
            tail[w, h] = distance

    def run(C, h):
        # One shared signal on the first m ticks, then full disclosure.
        # Propagate every physically possible action, not a target radius formula.
        reachable = {0}
        allowed = {q for q in boards if all(losses[w][q] <= h for w in C)}
        for _ in range(m):
            reachable = allowed & set().union(*(neighborhood[q] for q in reachable))
        return m+min(max(tail[w, h][q] for w in C) for q in reachable)

    return run


def construction(m, abc, h):
    D = varying(abc)
    majority_word = majority(*abc)
    common = ideal(m, abc[0]) & ideal(m, abc[1]) & ideal(m, abc[2])
    nominal = common
    if h:
        choice = [min(places(w ^ majority_word)) for w in abc]
        assert len(set(choice)) == 3
        for j in choice:
            nominal |= bit(2*j + ((majority_word >> j) & 1))
    finish = m+D.bit_count()-h
    views = {}
    for w in range(bit(m)):
        truth = ideal(m, w)
        middle = nominal if w in abc else truth
        actions = list(places(middle))
        assert len(actions) <= m
        actions += [None]*(m-len(actions))
        actions += list(places(middle & ~truth)) + list(places(truth & ~middle))
        actions += [None]*(finish-len(actions))
        assert len(actions) == finish
        q, obs = 0, ()
        for t, flip in enumerate(actions, start=1):
            obs += (None if w in abc and t <= m else w,)
            if flip is not None:
                q ^= bit(flip)
            assert views.setdefault(obs, q) == q
            assert harm(q, truth) <= h
        assert q == truth
    return bit(m)*(finish+1)


def all_triples(m):
    run = solver(m)
    counts = Counter()
    ages = 0
    for abc in combinations(range(bit(m)), 3):
        if not bad(*abc):
            continue
        d = varying(abc).bit_count()
        strict, one, end = [run(abc, h) for h in (0, 1, m)]
        assert strict == m+d and one == m+d-1
        assert end <= one
        ages += construction(m, abc, 0) + construction(m, abc, 1)
        counts[f"{strict}/{one}/{end}"] += 1
    return dict(m=m, bad_triples=sum(counts.values()),
                deadlines=dict(counts), replay_age_checks=ages)


def overlap():
    # For 3 jobs, the first hint may come from either of two overlapping
    # support cells. Repeat it for 3 ticks, then reveal the target.
    # The same target may generate two distinct coherent traces.
    run = solver(3)
    support = range(1, 256)
    deadlines = {}
    good = {}
    for subset in support:
        C = tuple(places(subset))
        deadlines[subset] = tuple(run(C, h) for h in (0, 1, 3))
        good[subset] = not any(bad(*abc) for abc in combinations(C, 3))
    counts = Counter()
    for u, v in product(support, repeat=2):
        prices = [max(a, b) for a, b in zip(deadlines[u], deadlines[v])]
        counts['processes'] += 1
        if u & v:
            counts['overlap'] += 1
        if good[u | v]:
            assert prices[0] == prices[2]
            counts['universal_book'] += 1
        if prices[0] != prices[2]:
            counts['endpoint_advantage'] += 1
        if prices[0] != prices[1]:
            counts['one_harm_advantage'] += 1
    return dict(counts)


if __name__ == "__main__":
    summary = dict(codebooks=[classify(m) for m in range(5)],
                   planted=[all_triples(m) for m in (3, 4)],
                   two_hint_relation=overlap())
    print(json.dumps(summary, indent=2, sort_keys=True))
