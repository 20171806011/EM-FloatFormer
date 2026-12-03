"""Finite cross-checks of cyclic covers, parallel threshold ROMs and S&H rails."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from check_thresholds import minimum_rectangle_cover, state_partitions


def ceildiv(d, c):
    return -(-d // c)


def covers():
    cases = strict = 0
    for d in range(1, 65):
        for c in range(1, d + 2):
            q = ceildiv(d, c)
            n = ceildiv(d * q, c)
            rows = [set() for _ in range(n)]
            columns = [{(m*q*d//n + j) % d for j in range(c)} for m in range(n)]
            for x in range(d):
                ids = [(x*q+i) % n for i in range(q)]
                assert set.union(*(columns[m] for m in ids)) == set(range(d))
                for m in ids:
                    rows[m].add(x)
            assert max(map(len, rows)) <= c
            assert max(map(len, columns)) <= c
            strict += n > ceildiv(d*d, c*c)
            if d <= 4 and c <= d:
                assert n == len(minimum_rectangle_cover(d, c))
            if c < d <= 2*c:
                assert n == (3 if 2*d <= 3*c else 4)
            cases += 1
    print(f"Cyclic witnesses: {cases} parameter pairs, {strict} strict area improvements")


def accepts(n, k, h, t, bank):
    """Enumerate threshold subsets and arbitrary live-state mergers."""
    @lru_cache(None)
    def splits(mask):
        out = set()
        for length in range(min(k, len(bank)) + 1):
            for pins in combinations(bank, length):
                blocks = [0] * (length + 1)
                for x in range(n):
                    if mask >> x & 1:
                        blocks[sum(c <= x for c in pins)] |= 1 << x
                out.add(tuple(b for b in blocks if b.bit_count() > 1))
        return out

    @lru_cache(None)
    def possible(layer, left):
        if not layer:
            return True
        if not left or any(b.bit_count() > (k+1)**left for b in layer):
            return False
        for choices in product(*(splits(b) for b in layer)):
            pieces = tuple(b for group in choices for b in group)
            for successor in state_partitions(pieces, h):
                if possible(successor, left-1):
                    return True
        return False

    return n <= 1 or possible(((1 << n)-1,), t)


def parallel_rom():
    cases = 0
    for k, h, t in product((1, 2, 3), (1, 2, 4), range(3)):
        cap = 1 + k*sum(min((k+1)**j, h) for j in range(t))
        for n in range(1, min(8, cap+2) + 1):
            for r in range(min(n, 4) + 1):
                for w in (1, 2, 3):
                    # Every arbitrary dictionary has the same behaviour as some
                    # subset of internal, representable rank cuts of size <= r.
                    legal = range(1, min(n, 2**w))
                    found = any(accepts(n, k, h, t, bank)
                                for bank in combinations(legal, min(r, len(legal))))
                    assert found == (n <= min(cap, 2**w, r+1)), (k, h, t, n, r, w)
                    cases += 1
        # Unlimited ROM, check the boundary including partial saturation.
        for n in (cap, cap+1):
            assert accepts(n, k, h, t, tuple(range(1, n))) == (n == cap)
    print(f"Parallel finite-word ROM: {cases} exhaustive settings plus 54 boundary checks")


def slopes():
    cases = 0
    for w in range(7):
        n = 2**w
        levels = [Fraction(2*i+1, n) - 1 for i in range(n)]
        for j in range(8*n + 1):
            a = Fraction(j, 4*n)-1
            aq = min(levels, key=lambda q: abs(q-a))
            for u, e in product((Fraction(-3, 4), 0, Fraction(3, 4)),
                                (Fraction(-1, 16), 0, Fraction(1, 16))):
                assert abs((a-aq)*u+e) <= Fraction(3, 4*n)+Fraction(1, 16)
                cases += 1
        assert abs((-1-levels[0])*Fraction(3, 4)-Fraction(1, 16)) == Fraction(3, 4*n)+Fraction(1, 16)
    print(f"Signed DAC and per-tick uncertainty: {cases} exact rational checks and 7 sharp rails")


def hybrid_programs():
    """Build forward control trees, label leaves in order, execute every rank."""
    trials = 0
    for k, s, t in product(range(1, 5), range(5), range(5)):
        root = []
        live = [root]
        for _ in range(t):
            children = []
            for node in live:
                node.extend([] for _ in range(k + 1))
                children.extend(node)
            live = children[:2**s]
        count = 0
        def label(node):
            nonlocal count
            if not node:
                rank = count
                count += 1
                return rank, rank
            children = [label(child) for child in node]
            return children[0][0], ([q[0] for q in children[1:]], [q[1] for q in children])
        _, reader = label(root)
        assert count == 1 + k*sum(min((k+1)**j, 2**s) for j in range(t))
        for x in range(count):
            node = reader
            while isinstance(node, tuple):
                cuts, children = node
                node = children[sum(c <= x for c in cuts)]
            assert node == x
            trials += 1
        if (k, s, t) == (2, 2, 3):
            assert count == 17
    print(f"Parallel search, partially saturated layers and ramps: 100 programs, {trials} ranks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    covers()
    parallel_rom()
    hybrid_programs()
    slopes()

