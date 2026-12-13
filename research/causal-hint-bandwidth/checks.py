"""Independent integer DP. No package imports; physical boards, not majority ansatz."""
from collections import Counter
import json

if not __debug__:
    raise RuntimeError("Do not strip assertions")


def bit(i):
    return 1 << i


def indices(mask):
    while mask:
        i = mask & -mask
        yield i.bit_length() - 1
        mask -= i


def ideal(m, w):
    return sum(bit(2*j+((w >> j) & 1)) for j in range(m))


def widths(m):
    """One mask bit per word; no restriction to a canonical ordering of C."""
    n = bit(m)
    size = bit(n)
    lo, hi = [n-1]*size, [0]*size
    d, wide, rich = bytearray(size), bytearray(size), bytearray(size)
    minimal = [Counter(), Counter()]
    for S in range(1, size):
        v = S & -S
        w = v.bit_length()-1
        lo[S], hi[S] = lo[S-v] & w, hi[S-v] | w
        active = hi[S] ^ lo[S]
        d[S] = active.bit_count()
        # The pair must differ in all and only the active coordinates.
        fail = not any(S & bit(x ^ active) for x in indices(S))
        sub = [S ^ bit(x) for x in indices(S)]
        for pred, cutoff, hist in [(wide, 4, minimal[0]), (rich, 1, minimal[1])]:
            if any(pred[H] for H in sub):
                pred[S] = 1
            elif fail and d[S] >= cutoff:
                pred[S] = 1
                hist[S.bit_count()] += 1
    assert set(minimal[0]) <= {3, 4} and set(minimal[1]) <= {3}
    return d, wide, rich, minimal


class Physics:
    def __init__(self, m):
        self.m, self.n = m, bit(m)
        self.boards = range(bit(2*m))
        self.full = bit(len(self.boards))-1
        self.ideal = [ideal(m, w) for w in range(self.n)]
        self.step = [bit(q) | sum(bit(q ^ bit(i)) for i in range(2*m))
                     for q in self.boards]

    def masks(self, h):
        # allowed[S] is a bitset on the 2^(2m) actual boards. A pair with
        # both bits installed is allowed if it passes the stated harm cap.
        single = [sum(bit(q) for q in self.boards if (q & ~y).bit_count() <= h)
                  for y in self.ideal]
        allowed = [self.full]*bit(self.n)
        for S in range(1, len(allowed)):
            w = S & -S
            allowed[S] = allowed[S-w] & single[w.bit_length()-1]
        return allowed

    def predecessor(self, boards):
        if boards == self.full:
            return self.full
        ans = 0
        for q in indices(boards):
            ans |= self.step[q]
        return ans

    def possible(self, k, h, d):
        """Existential suffixes of r ticks. One support may have many boards;
        a different witnessing tree is allowed for each incoming board.
        Multiple trajectories of the same word can enter distinct branches.
        Empty branch means no restriction, NOT an additional observation.
        """
        allowed = self.masks(h)
        bad = bytearray(bit(self.n))
        tables = {0: self.full}
        tables.update({bit(w): bit(y) for w, y in enumerate(self.ideal)})
        rows = []
        for r in range(self.m):
            if r == 0:
                candidates = intersections = 0
            else:
                # Merge k labelled children by distributivity, pruning empty
                # intersections. Supports combine by union, not disjoint union.
                choices = {S: self.predecessor(b) for S, b in tables.items()}
                candidates, intersections = len(choices)**k, 0
                combined = choices.copy()
                for _ in range(1, k):
                    new = {}
                    for U, a in combined.items():
                        for V, b in choices.items():
                            intersections += 1
                            if a & b:
                                W = U | V
                                new[W] = new.get(W, 0) | (a & b)
                    combined = new
                tables = {S: b & allowed[S] for S, b in combined.items() if b & allowed[S]}
                assert tables[0] == self.full
            gaps = 0
            for S, boards in tables.items():
                assert boards and boards & allowed[S] == boards
                if d[S] > r:
                    assert S
                    bad[S] = 1
                    gaps += 1
            rows.append(dict(r=r, live_supports=len(tables)-1,
                             labelled_viable_child_tuples_including_empty=candidates,
                             actual_mask_intersections=intersections,
                             width_exceeds_remaining=gaps))
        # Upward closure over all full books including extra, easier trajectories.
        for S in range(1, len(bad)):
            if not bad[S]:
                bad[S] = any(bad[S ^ bit(w)] for w in indices(S))
        return bad, rows

    def fixed(self, words, T, h):
        """A separate backward solver for one concrete, finite wire."""
        allowed = self.masks(h)
        cache = {}
        def visit(S, t):
            if (S, t) in cache:
                return cache[S, t]
            if t == T:
                value = bit(self.ideal[S.bit_length()-1]) if S.bit_count()==1 else 0
            else:
                groups = {}
                for w in indices(S):
                    o = words[w][t]
                    groups[o] = groups.get(o, 0) | bit(w)
                value = allowed[S]
                for child in groups.values():
                    value &= self.predecessor(visit(child, t+1))
            cache[S, t] = value
            return value
        return bool(visit(bit(self.n)-1, 0) & bit(0))


def all_books(m):
    d, wide, rich, minimal = widths(m)
    model = Physics(m)
    rows = []
    for k, pred, hist in [(2, wide, minimal[0]), (3, rich, minimal[1])]:
        tests = []
        for label, h in [('strict', 0), ('one', 1), ('terminal', m)]:
            actual, log = model.possible(k, h, d)
            if label == 'strict':
                assert not any(actual)
            else:
                assert actual == pred
            tests.append(dict(level=label, layers=log, full_books_with_cut=sum(actual)))
        rows.append(dict(k=k, universal_books=len(pred)-1-sum(pred),
                         minimal_bad_size=dict(hist), checks=tests))
    return dict(m=m, nonempty=bit(bit(m))-1, alphabets=rows)


def demonstration(m, k, group, pair, expected):
    # Complete codebook: no promise, all 2^m words receive a legal tape.
    D = 2*m+1
    end = D+m+1
    words = {}
    for w in range(bit(m)):
        tape = [0]*end
        if w in group:
            tape[0] = 1
            tape[D], tape[D+1] = pair[group.index(w)]
        else:
            for i in range(m):
                tape[1+i] = (w >> i) & 1
        assert all(0 <= z < k for z in tape)
        words[w] = tape
    assert len(words) == bit(m)
    assert len({tuple(words[w][:D]) for w in group}) == 1
    assert len({tuple(words[w][:D+2]) for w in words}) == bit(m)
    engine = Physics(m)
    out = {}
    for label, h in [('strict', 0), ('one', 1), ('terminal', m)]:
        feasible = [engine.fixed(words, T, h) for T in range(end+1)]
        first = feasible.index(True)
        assert feasible == [False]*first + [True]*(end+1-first)
        out[label] = first
    assert [out['strict'], out['one'], out['terminal']] == expected
    return dict(m=m, k=k, group=group, signals=pair, common_prefix=D,
                complete_words=len(words), min_deadlines=out)


def main():
    audit = [all_books(m) for m in range(5)]
    assert sum(x['nonempty'] for x in audit) == 65809
    # Integer word v has bit j equal to (v >> j) & 1.
    demo = [
        demonstration(3, 3, [1,2,4], [(0,0),(1,0),(2,0)], [10,9,9]),
        demonstration(4, 2, [1,2,4,8], [(1,1),(1,0),(0,1),(0,0)], [13,12,12]),
        demonstration(4, 2, [3,4,8], [(1,1),(0,1),(0,0)], [13,12,12]),
    ]
    print(json.dumps(dict(all_books=audit, wires=demo), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
