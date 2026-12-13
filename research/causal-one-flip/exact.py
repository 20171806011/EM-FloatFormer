#!/usr/bin/env python3
"""Exact independent checks: integer arithmetic and full small-cube traversal."""
import itertools
import json
import math
from collections import Counter, deque

def direction(k):
    if k < 4:
        return (0, 1, 2, 4)[k]
    block, bit = divmod(k, 2)
    return ((block - 1) << 3) | (-bit & 7)

def positions(n):
    return [0] + [1 << x for x in range(n)]

def dimensions(d, name):
    return d + 2 if name == 'X' else d - 1

def update(name, phase, target, a):
    if name == 'X':
        return (a << 2 | target & 3) if phase else (target & ~3 | a & 3)
    return target ^ direction(a if phase else a & 3)

def state(name, word):
    target = 0
    for t, a in enumerate(word):
        target = update(name, t % 2, target, a)
    return target

def read(name, reg):
    s = 0
    while reg:
        i = (reg & -reg).bit_length()
        reg &= reg - 1
        s ^= (i if i <= 3 else (i - 3) << 2) if name == 'X' else direction(i)
    return s

def write(name, phase, reg, a):
    if name == 'X':
        value = read(name, reg)
        idx = (a ^ (value >> 2)) if phase else ((a ^ value) & 3)
        if phase and idx:
            idx += 3
    else:
        idx = a if phase else a & 3
    return reg ^ (1 << (idx-1) if idx else 0)

def replay(d, name, word):
    reg = 0
    for t, a in enumerate(word):
        assert 0 <= a < d
        new = write(name, t%2, reg, a)
        assert (reg ^ new).bit_count() <= 1 and new.bit_length() <= dimensions(d, name)
        reg = new
    assert read(name, reg) == state(name, word)
    return reg

def cube(d, name):
    b = dimensions(d, name)
    assert b <= 12
    universe = range(1 << b)
    # Translate and reverse bit positions: an isometry, not a free per-tick rewrite.
    def iso(x):
        return int(format(x,'0%db'%b)[::-1],2) ^ ((1 << b)-1)
    assert len({iso(x) for x in universe}) == 1 << b
    steps = no_op = 0
    for p in universe:
        s = read(name, p)
        assert 0 <= s < 4*d
        for k in (0,1):
            for a in range(d):
                out = write(name,k,p,a)
                assert out in universe and read(name,out) == update(name,k,s,a)
                f = (out ^ p).bit_count()
                assert f <= 1 and (iso(out) ^ iso(p)).bit_count() == f
                steps += 1
                no_op += not f
    todo, seen = deque([(0,0)]), {(0,0)}
    while todo:
        k,p = todo.popleft()
        for a in range(d):
            v = (k^1,write(name,k,p,a))
            if v not in seen:
                seen.add(v)
                todo.append(v)
    assert len(seen) == 2 * len(universe)
    counts = Counter(read(name,p) for p in universe)
    assert len(counts) == 4*d
    return dict(width=b,edges=steps,no_ops=no_op,states_clock_register=len(seen),
                reachable_aliases_per_target=[min(counts.values()),max(counts.values())])

def fork():
    max_ones = valid = overfull = 0
    for rows in itertools.product(range(16),repeat=4):
        diag = sum(row >> i & 1 for i,row in enumerate(rows))
        if diag > 1 or any(rows[i]>>j & rows[j]>>i & 1 for i in range(4) for j in range(i)):
            continue
        valid += 1
        max_ones = max(max_ones, sum(x.bit_count() for x in rows))
        overfull += min(x.bit_count() for x in rows) >= 2
    assert valid == 5*3**6 and max_ones == 7 and not overfull
    widths = {}
    for b in range(1,13):
        moves = positions(b)
        total = 0
        for c in (range(1,b+2) if b<=9 else [4]):
            for first in itertools.combinations(moves,c):
                assert len({x^y for x in first for y in moves}) == c*b+1-math.comb(c,2)
                total += 1
        widths[b] = total
    return dict(patterns=16**4,valid_patterns=valid,marked_max=max_ones,
                all_rows_at_least_two=overfull,checked_subsets_by_width=widths)

def test(r):
    d = 1 << r
    for x in range(4*d):
        for y in range(4*d):
            first = (8*d+x,8*d+y,8*d-x,8*d-y)
            assert sum(first)+(d-4)*8*d==8*d*d
            assert 4*d < min(first) and max(first) < 12*d
    # Exhaust every same-time target, not the joint Cartesian image.
    for v in range(4*d):
        u,l = divmod(v,8)
        if u == d//2-1:
            a,b = d-2,4
        else:
            a,b = (2*u+2 if u else 0),0
        words = {'X':(0,0,0,v//4,v%4),
                 'Y':(l&1,a,l&2,b,3 if l&4 else 0)}
        for name, word in words.items():
            assert read(name,replay(d,name,word)) == v
    first = [direction(a) for a in range(4)]
    all_dir = [direction(a) for a in range(d)]
    assert len(set(all_dir)) == d
    # All one-step fan-outs from every abstract label and both phases.
    for name in 'XY':
        for k in [0,1]:
            for value in range(4*d):
                vals = {update(name,k,value,a) for a in range(d)}
                assert len(vals)==(d if k else 4) and max(vals)<4*d
    # Two-step, low then high, from zero. X forgets start; Y translates.
    outcomes = {name:{state(name,(a,b)) for a in range(d) for b in range(d)}
                for name in 'XY'}
    assert outcomes['X'] == set(range(4*d))
    assert outcomes['Y'] == set(range(4*d-8))-{7}
    two = {n:len(z) for n,z in outcomes.items()}
    assert two == {'X':4*d,'Y':4*d-9}
    assert {x^y for x in first for y in all_dir} == outcomes['Y']
    # Geometric volumes and exact shared-branch capacity for each putative width.
    def capacity(b):
        return 4*b-5
    assert min(b for b in range(3,d+3) if capacity(b) >= two['X']) == d+2
    assert min(b for b in range(3,d+3) if capacity(b) >= two['Y']) == d-1
    radius2 = next(b for b in range(1,d+3) if 1+b+math.comb(b,2)>=4*d)
    assert max(radius2,d-1) < d+2
    # Alias incidence at t=4 on all selected words (0,i,l,k).
    # Construct the occupied physical labels independently from the column rule.
    moves = positions(d+2)
    high = [0]+moves[4:]
    assert len(high)==d
    # A direct check of the pairwise-row intersections and closed-form
    # fourth-tick occupancy, against set intersections on a small slice.
    grid = [set(h ^ k for k in high) for h in high]
    assert all(len(g)==d for g in grid)
    assert all(len(grid[i]&grid[j])==2 for i in range(d) for j in range(i))
    unique = set.union(*grid)
    assert len(unique)==1+math.comb(d,2)
    if r<=5:
        for l in range(4):
            for i in range(d):
                regs = {replay(d,'X',(0,i,l,k)) for k in range(d)}
                assert regs == {x ^ moves[l] for x in grid[i]}
    bound = (d**3+3*d-3)//(3*d-2)
    assert len(unique)>=bound
    # Sending the arriving symbol to the readout invalidates the one-step bound.
    # Starting at [0], a constant physical label + *free a* could predict d
    # targets for this test fork; this is not a perpetual zero-memory controller.
    assert len({(0,a) for a in range(d)})==d
    assert len({state('Y',(0,a)) for a in range(d)})==d
    assert len({0 for a in range(d)})==1
    return dict(d=d,all_integer_mass_rows=(4*d)**2,abstract_labels=4*d,
                abstract_bits=r+2,fanout=[4,d],time5_witnesses_each=4*d,
                X_width=d+2,Y_width=d-1,X_fanout_and_radius2_only=max(d-1,radius2),
                two_tick_targets=two,t4_alias_lower_states=4*bound,
                t4_selected_states_constructed=4*len(unique),
                tested_codes={name:cube(d,name) for name in 'XY' if dimensions(d,name)<=12})

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    print(json.dumps(dict(fork=fork(),cases=[test(r) for r in range(3,9)]),indent=2,sort_keys=True))
