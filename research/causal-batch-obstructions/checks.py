"""Exact board and information tree checks. Standard library; no solver dependency."""
from collections import Counter
from itertools import product, combinations
import json

if not __debug__:
    raise RuntimeError("assertions disabled")


def bit(i):
    return 1 << i


def ceiling(n, b):
    return (n+b-1)//b


def members(S):
    while S:
        i = S & -S
        yield i.bit_length()-1
        S -= i


def width(S):
    active = 0
    w0 = (S & -S).bit_length()-1
    for w in members(S):
        active |= w ^ w0
    return active.bit_count()


def ideal(m, w):
    return sum(bit(2*i+((w >> i) & 1)) for i in range(m))


class Boards:
    """One bit per physical board, including both-on and both-off rows."""
    def __init__(self, m):
        self.m = m
        self.size = bit(2*m)
        self.all = bit(self.size)-1
        self.lo = [(bit(i), self.all//(bit(bit(i))+1)) for i in range(2*m)]
        self.strict = {}

    def pred(self, states, b):
        # Dilate b times by one physical flip. Starting with states also
        # permits idle slots. Each iteration reads the previous set only.
        for _ in range(b):
            if states in (0, self.all):
                return states
            nxt = states
            for step, mask in self.lo:
                nxt |= ((states & mask) << step) | ((states >> step) & mask)
            states = nxt
        return states

    def protected(self, S):
        if S not in self.strict:
            allowed = self.all
            for w in members(S):
                allowed &= ideal(self.m, w)
            assert S
            # Enumerate all subboards of the intersection.
            states = 1
            q = allowed
            while q:
                states |= bit(q)
                q = (q-1) & allowed
            self.strict[S] = states
        return self.strict[S]


def oracle(engine, tapes, T, b):
    """Return terminal-only, protected, and independent prefix test.
    At depth t, each possible next symbol is received BEFORE selecting
    that edge's next board. Repeated goals and overlapping supports allowed.
    """
    m = engine.m
    def recurse(items, t):
        S = 0
        for w, _ in items:
            S |= bit(w)
        width_ok = width(S) <= b*(T-t)
        if t == T:
            ans = bit(ideal(m, items[0][0])) if S.bit_count() == 1 else 0
            return ans, ans, width_ok
        branches = {}
        for item in items:
            branches.setdefault(item[1][t], []).append(item)
        loose = engine.all
        safe = engine.protected(S)
        for group in branches.values():
            end, keep, small = recurse(group, t+1)
            loose &= engine.pred(end, b)
            safe &= engine.pred(keep, b)
            width_ok &= small
        assert (safe & ~loose) == 0
        return loose, safe, width_ok
    a, c, d = recurse(tapes, 0)
    result = bool(a & 1), bool(c & 1), d and m <= b*T
    assert result[1] == result[2]
    return result


def physical(engine, words):
    """Direct XOR to every board (not only direction words); cumulative balls.
    The second implementation expands by one flip to check the entire mask.
    """
    m = engine.m
    balls = {}
    for w in words:
        f = ideal(m, w)
        # bytearray buckets avoid repeated large-int additions in dimension 9.
        cells = [bytearray((engine.size+7)//8) for _ in range(m+1)]
        for q in range(engine.size):
            h = (q ^ f).bit_count()
            if h <= m:
                cells[h][q//8] |= bit(q%8)
        row = []
        mask, check = 0, bit(f)
        for level, bucket in enumerate(cells):
            mask |= int.from_bytes(bucket, "little")
            if level:
                check = engine.pred(check, 1)
            assert mask == check
            row.append(mask)
        balls[w] = row
    return balls


def common(engine, balls, words, r):
    mask = engine.all
    for w in words:
        mask &= balls[w][r]
    return mask


def radius(engine, balls, words):
    lo, hi = -1, engine.m
    while hi-lo > 1:
        mid = (lo+hi)//2
        if common(engine, balls, words, mid):
            hi = mid
        else:
            lo = mid
    assert common(engine, balls, words, hi)
    return hi


def boundary(engine, balls, words, b, d):
    """Reconstruct a critical equality plan from private rows, test every
    eligible merge pair at the first unused row against the physical DP.
    """
    assert len(words) == b+2 and d % b == 1 and d >= 2*b+1
    rem = (d-1)//b
    assert rem >= 2
    common_lights = bit(2*engine.m)-1
    for w in words:
        common_lights &= ideal(engine.m, w)
    q = common_lights
    multiplicity = []
    for w in words:
        others = bit(2*engine.m)-1
        for v in words:
            if v != w:
                others &= ideal(engine.m, v)
        extra = others & ~ideal(engine.m, w)
        assert extra and (extra & q) == 0
        multiplicity.append(extra.bit_count())
        q |= extra & -extra
    assert min(multiplicity) == 1
    assert q.bit_count() == engine.m-d+len(words) < engine.m
    t = b*(rem-1)
    assert all((q ^ ideal(engine.m, w)).bit_count() <= t+1 for w in words)
    row = next(j for j in range(engine.m) if q & (3 << (2*j)) == 0)
    mid = {w:q | bit(2*row+((w>>row)&1)) for w in words}
    assert all((q^mid[w]).bit_count()==1 and
               (mid[w]^ideal(engine.m,w)).bit_count() <= t for w in words)
    # From an exact second label, each word can finish within t flips.
    # A first merged label must reach a *single* board serving its two leaves.
    tested = 0
    for x,y in combinations(words,2):
        if mid[x] != mid[y]:
            continue
        tested += 1
        after_first = balls[x][t] & balls[y][t]
        assert bit(mid[x]) & after_first
        starts = engine.pred(after_first,b)
        for w in words:
            if w not in (x,y):
                starts &= engine.pred(balls[w][t],b)
        assert bit(q) & starts
    assert tested > 0
    return tested


def scan(m, max_size, batches, pool=None):
    """No cardinal cutoff in the minimization or in the deletion recurrence:
    visit every nonempty subset of the pool through the advertised size."""
    engine = Boards(m)
    if pool is None:
        pool = tuple(range(bit(m)))
    assert len(set(pool)) == len(pool) and all(0<=w<bit(m) for w in pool)
    balls = physical(engine,pool)
    counts = {b:Counter() for b in batches}
    lengths = {b:Counter() for b in batches}
    # least number of words in *any* bad subfamily, or inf.
    inf = len(pool)+1
    best = {b:{0:inf} for b in batches}
    shallow = {b:Counter() for b in batches}
    seen = 0
    for k in range(1,1+min(max_size,len(pool))):
        for words in combinations(pool,k):
            seen += 1
            S = sum(bit(w) for w in words)
            d = width(S)
            rad = radius(engine,balls,words)
            assert rad <= d
            drops = tuple(S^bit(w) for w in words)
            for b in batches:
                stats = counts[b]
                small = min(best[b][A] for A in drops)
                bad = ceiling(rad,b) < ceiling(d,b)
                best[b][S] = min(k if bad else inf,small)
                assert best[b][S] == inf or best[b][S] <= b+2
                if d <= 2*b:
                    # Compare rounding against a one-tick terminal test on every support.
                    if d > b:
                        assert bad == bool(common(engine,balls,words,b))
                    else:
                        assert not bad
                    shallow[b]['subsets'] += 1
                    if best[b][S] < inf:
                        assert best[b][S] <= b+1
                        shallow[b]['first_q_'+str(best[b][S])] += 1
                if best[b][S] < inf:
                    stats['contains_failure'] += 1
                if not bad:
                    continue
                stats['self_failure'] += 1
                if small < inf:
                    continue
                lengths[b][k] += 1
                assert all(width(A) < d for A in drops) and 3 <= k <= b+2
                if k == b+2:
                    stats['legal_merges_tested'] += boundary(engine,balls,words,b,d)
    return dict(m=m, physical_boards=engine.size, pool=len(pool), tested=seen,
                max_size=min(max_size,len(pool)), full_cube=bool(len(pool)==bit(m)),
                batches={b:dict(counts[b],critical_by_size=dict(lengths[b]),
                                shallow=dict(shallow[b])) for b in batches})


def timer(m,b,words,labels,full,expected):
    """A full trace per target with the two labels received *before* writing."""
    D, k = 3*m+1,b+1
    tapes = []
    engine = Boards(m)
    for w in (range(bit(m)) if full else words):
        obs = [0]*(D+4)
        if w in words:
            obs[0] = 1
            obs[D],obs[D+1] = labels[words.index(w)]
        else:
            obs[1:m+1] = [(w>>j)&1 for j in range(m)]
        assert all(0 <= a < k for a in obs)
        tapes.append((w,obs))
    assert len({tuple(obs[:D]) for w, obs in tapes if w in words}) == 1
    assert len({tuple(obs[:D+2]) for w, obs in tapes}) == len(tapes)
    # All earlier deadlines leave the same different targets unresolved.
    values = [oracle(engine,tapes,D+i,b)[:2] for i in range(4)]
    assert values == [(i>=expected,i>=expected+1) for i in range(4)]
    return dict(ticks_before_labels=D, alphabet=k, words=words, labels=labels,
                full_cube=full, target_count=len(tapes), terminal=D+expected,
                protected=D+expected+1, ticks_D_through_D_plus_3=values)


def sharp(b):
    m, n = 2*b+1, b+2
    copies = (bit(b-1)-1)<<n
    split = tuple(bit(i)|(copies if i<2 else 0) for i in range(n))
    split_stats = scan(m,n,[b],split)
    stats = split_stats['batches'][b]
    assert stats['critical_by_size']=={n:1} and stats['self_failure']==1
    assert width(sum(bit(w) for w in split)) == m
    eng = Boards(m)
    balls = physical(eng,split)
    assert radius(eng,balls,split) == b+1
    # First pair share label 0. Other words have labels 1 through b.
    labels = [(0,0),(0,1)]+[(i,0) for i in range(1,b+1)]
    return dict(b=b, radius=b+1, active=m, all_subsets=split_stats,
                physical_clock=timer(m,b,split,labels,b==2,2))


def unit(b):
    m = b+1
    words = tuple(bit(i) for i in range(m))
    eng = Boards(m)
    balls = physical(eng,words)
    assert width(sum(bit(w) for w in words)) == m and radius(eng,balls,words)==2
    for i in range(1,m):
        for subset in combinations(words,i):
            assert width(sum(bit(w) for w in subset))<=b
    # For the full set in one remaining tick, test every assignment of b names.
    assignments = 0
    for tags in product(range(b),repeat=m):
        assignments += 1
        assert len(set(tags))<m
    assert assignments==b**m
    labels = [(i,i) for i in range(m)]
    return dict(b=b, radius=2, active=m, all_b_letter_assignments_rejected=assignments,
                physical_clock=timer(m,b,words,labels,True,1))


def main():
    scans = [scan(m,bit(m),range(2,max(3,m+1))) for m in range(5)]
    assert sum(s['tested'] for s in scans) == 65809
    scans.append(scan(5,5,range(2,6)))
    assert scans[-1]['batches'][2]['critical_by_size'][4] > 0
    examples = [sharp(b) for b in range(2,5)]
    units = [unit(b) for b in range(2,6)]
    print(json.dumps(dict(scans=scans,split_examples=examples,unit_examples=units),
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
