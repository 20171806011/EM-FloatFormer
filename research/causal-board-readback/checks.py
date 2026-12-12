"""Exact search over charged decision trees, physical writes and scratch-label
partitions. Only the Python standard library. No numerical tolerances.
"""
from functools import lru_cache
from itertools import combinations, product
import json


if not __debug__:
    raise RuntimeError('Python assertions disabled')


def bits(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S ^= b


def ideal(d, word):
    return sum(1 << (2*j+((word >> j) & 1)) for j in range(d))


def pareto(points):
    # Componentwise dominance. Keep the path labels until the very end.
    output = []
    for x in sorted(set(points), key=lambda v: (sum(v),v)):
        if not any(all(a <= b for a,b in zip(y,x)) for y in output):
            output.append(x)
    return tuple(output)


ZERO = ((0,)*8,)


@lru_cache(8192)
def add(A,B):
    return pareto(tuple(a+b for a,b in zip(x,y)) for x in A for y in B)


def combine(tables):
    out = ZERO
    for tab in tables:
        out = add(out,tab)
        if not out:
            break
    return out


def charge(S,e,q):
    return tuple(e if i in bits(S) else 0 for i in range(4)) + tuple(
        q if i in bits(S) else 0 for i in range(4))


def classes(labels):
    return tuple(sum(1 << j for j,a in enumerate(labels) if a == h)
                 for h in sorted(set(labels)))


def patterns(n, max_labels):
    # Canonical labels of all partitions: names have no meaning across ticks.
    for s in product(range(min(n,max_labels)), repeat=n):
        if all(x <= 1+max(s[:i], default=-1) for i,x in enumerate(s)):
            yield s


def same_on(labels,S):
    return len({labels[i] for i in bits(S)}) <= 1


def signals(boards,d):
    # All 2d actual coordinate probes; remove duplicates and complements.
    full = (1 << len(boards))-1
    masks = {sum(1 << i for i,a in enumerate(boards) if (a >> j) & 1)
             for j in range(2*d)}
    return tuple(sorted({min(M, full ^ M) for M in masks} - {0}))


B = 0b1100
C = 0b1010


@lru_cache(None)
def local(views, labels, available, S, batch):
    """One tick and one incoming scratch label. labels[i] specifies the
    exact required (new lamp, next scratch) pair in payload world i.
    Return all nondominated 4 environmental bills + 4 board bills.
    """
    def settle(A):
        if same_on(labels, A):
            return 0
        if available and same_on(labels,A & available) and same_on(labels,A & ~available):
            return 1
        return None

    if same_on(labels,S):
        return ZERO
    if batch:
        out = []
        for n in range(len(views)+1):
            for probes in combinations(views,n):
                partition = [S]
                for Y in probes:
                    partition = [T for A in partition for T in (A & Y, A & ~Y) if T]
                bills = [settle(T) for T in partition]
                if None not in bills:
                    out.extend(combine((charge(T,e,n),) for T,e in zip(partition,bills)))
        return pareto(out)

    bill = settle(S)
    out = [] if bill is None else [charge(S,bill,0)]
    for Y in views:
        left, right = S & Y, S & ~Y
        if left and right:
            out.extend(combine(((charge(S,0,1),),
                                local(views,labels,available,left,False),
                                local(views,labels,available,right,False))))
    return pareto(out)


@lru_cache(None)
def tick(before, after, current, replacement, available, batch):
    delta = tuple(x ^ y for x,y in zip(before,after))
    assert all(u.bit_count() == 1 for u in delta)
    labels = tuple(zip(delta,replacement))
    views = signals(before,4)
    return combine(local(views,labels,available,S,batch) for S in classes(current))


def possibilities(targets, groups, size, before):
    """All physical boards allowed by current information and tight time.
    The public header is now constant. Enumerate all 2^8 payload boards,
    retaining every possible order of installing the true lamps.
    """
    candidates = []
    for S in groups:
        candidates.append(tuple(q for q in range(256) if q.bit_count() == size
                                and all(not (q & ~targets[i]) and not (before[i] & ~q)
                                        for i in bits(S))))
    for assignment in product(*candidates):
        yield tuple(next(q for S,q in zip(groups,assignment) if S & (1 << i))
                    for i in range(4))


def suffix(max_labels,batch):
    # Four payload worlds (b,c). Gate response has just supplied b.
    # State names and the first guaranteed-positive lamp may depend on b,
    # never on c. At the last tick both bits can influence the saved name.
    T = tuple(ideal(4,15 ^ (1 << i)) for i in range(4))
    pairs = (0b0011,0b1100)
    one = (1,2,4,8)
    pre = tuple((a,a,b,b) for a,b in patterns(2,max_labels))
    post = tuple(patterns(4,max_labels))
    tried = feasible = 0
    profiles = []
    for q1 in possibilities(T,pairs,1,(0,)*4):
        for q2 in possibilities(T,pairs,2,q1):
            for q3 in possibilities(T,one,3,q2):
                for s1,s2,s3 in product(pre,pre,post):
                    tried += 1
                    # Global b, then c, then no environmental test.
                    # A read can be skipped even on individual branches.
                    v = combine((tick(q1,q2,s1,s2,B,batch),
                                 tick(q2,q3,s2,s3,C,batch),
                                 tick(q3,T,s3,(0,)*4,0,batch)))
                    if v:
                        feasible += 1
                    profiles.extend((max(x[:4]),max(x[4:])) for x in v)
    return dict(labels=max_labels, batch=batch, assignments=tried, realizable=feasible,
                nondominated=pareto(profiles))


def port(k):
    # Search all possible address groups sharing a scratch label.
    # Distinguish addresses by actual header lamp coordinates.
    N = 1 << k
    views = signals(tuple(ideal(k,i) for i in range(N)), k)
    outcomes = []
    for n in range(k+1):
        for picked in combinations(views,n):
            partition = [(1 << N)-1]
            for v in picked:
                partition = [T for S in partition for T in (S & v,S & ~v) if T]
            outcomes.append((n,tuple(partition)))

    @lru_cache(None)
    def adaptive(S):
        if S.bit_count() <= 1:
            return 0
        return 1+min(max(adaptive(S & v), adaptive(S & ~v))
                     for v in views if S & v and S & ~v)

    def fixed(S):
        return next(n for n,partition in outcomes
                    if all((S & T).bit_count() <= 1 for T in partition))

    result = []
    for batch,solve in enumerate((adaptive, fixed)):
        prices = [solve(S) for S in range(1 << N)]
        maximum = [max(S.bit_count() for S,c in enumerate(prices) if c <= n)
                   for n in range(k+1)]
        for m in range(7):
            M = 1 << m
            # Even perfectly selected groups cannot exceed their largest size.
            floor = next(n for n,s in enumerate(maximum) if M*s >= N)
            # A concrete labeling witnesses that this lower bound is tight.
            groups = classes(tuple(i % M for i in range(N)))
            witness = max(prices[S] for S in groups)
            assert witness == floor
            result.append(dict(k=k,m=m,batch=bool(batch),floor=floor))
    return result


def formula(k,m,R,batch):
    if R < k+2:
        return None
    return max(0,k-m) + max(0,2-m) + (1+(R == k+2)+batch if m == 0 else 0)


def exact_search():
    # More than four payload names cannot refine a four-element partition.
    tabs = {(M,b):suffix(M,b) for M,b in product((1,2,4),(False,True))}
    trials = 0
    for k in range(5):
        for g in port(k):
            m, batch, cost = g['m'],g['batch'],g['floor']
            for R in range(k+5):
                # Each path must pay k reliable digits plus the matched gate.
                front = tabs[min(4,1 << m),batch]['nondominated']
                got = min((cost + probes for reads,probes in front if k+1+reads <= R),
                          default=None)
                assert got == formula(k,m,R,batch), (k,m,R,batch,got,front)
                trials += 1
    return dict(suffix_tables=list(tabs.values()), instances=trials,
                address_groups_per_mode=sum(1 << (1 << k) for k in range(5)))


def tick_program(k, m, R, batch, t, state, read, measure):
    """No world, old action, free board image, or cost counters are passed in.
    Returns the one lamp to set and the next private name."""
    capacity = (1 << m)-1
    def payload(b,c,v):
        return 2*(k+2*b+c)+v
    if t < k:
        a = measure('header')
        return 2*t+a, (state | (a << t)) & capacity
    if t == k:
        address = state
        for j in range(m,k):
            address |= read(2*j+1) << j
        b = measure('singleton',address)
        return payload(1-b,0,1), b & capacity
    if t == k+1:
        if R > k+2:
            b = measure('global')
        else:
            b = state & 1 if m else read(payload(0,0,1))
        return payload(1-b,1,1), b & capacity
    if t == k+2:
        b = state & 1 if m else read(payload(0,0,1))
        c = measure('final')
        return payload(b,c,0), (b | (c << 1)) & capacity
    assert t == k+3
    b = state & 1 if m else read(payload(0,0,1))
    if m >= 2:
        c = (state >> 1) & 1
    elif m or not batch:
        c = 1-read(payload(b,0,0))
    else:
        lo, hi = read(payload(0,0,0)), read(payload(1,0,0))
        c = 1-(hi if b else lo)
    return payload(b,1-c,1), 0


def execute(k,m,R,batch):
    traces = 0
    by_state = {}
    largest = (0,0)
    for i,b,c in product(range(1 << k), (0,1), (0,1)):
        target = ideal(k+4,i | ((15 ^ (1 << (2*b+c))) << k))
        board = state = total = probes = 0
        for t in range(k+4):
            probes_here = []
            used = []
            def read(j):
                assert not used and 0 <= j < 2*(k+4)
                probes_here.append(j)
                return (board >> j) & 1
            def measure(kind, address=None):
                assert not used
                used.append(kind)
                if t < k:
                    assert kind == 'header'
                    return (i >> t) & 1
                if t == k:
                    assert kind == 'singleton' and 0 <= address < 1 << k
                    return b * int(address == i)
                if t == k+1:
                    assert kind == 'global'
                    return b
                assert t == k+2 and kind == 'final'
                return c
            j,nxt = tick_program(k,m,R,batch,t,state,read,measure)
            if batch:
                assert by_state.setdefault((t,state),probes_here) == probes_here
            probes += len(probes_here)
            total += len(used)
            assert 0 <= nxt < 1 << m and 0 <= j < 2*(k+4)
            state = nxt
            assert not (board >> j) & 1
            board |= 1 << j
            assert not board & ~target
        assert board == target
        assert total == R and probes == formula(k,m,R,batch)
        largest = (max(largest[0],total), max(largest[1],probes))
        traces += 1
    return traces, largest


def playback():
    cases = paths = 0
    samples = []
    for k in range(11):
        for m,extra,batch in product(range(k+3), (0,1), (False,True)):
            n,price = execute(k,m,k+2+extra,batch)
            paths += n
            cases += 1
            if k in (0,2,10) and m in (0,1,2,k):
                samples.append(dict(k=k,m=m,batch=batch,env=price[0],lamp=price[1]))
    return dict(programs=cases,paths=paths,samples=samples)


if __name__ == '__main__':
    print(json.dumps(dict(search=exact_search(),playback=playback()),
                     sort_keys=True,indent=2))
