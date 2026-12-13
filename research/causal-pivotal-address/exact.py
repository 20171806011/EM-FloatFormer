#!/usr/bin/env python3
"""Deterministic integer/rational checks; no inputs beyond this file."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import json


def dot(x, y):
    return (x & y).bit_count() & 1


def layout(r):
    m = (1 << r) - 1
    columns = list(product(range(m+1), range(1, m+1)))
    lo = {i: sum(dot(i, z) << u for u, (z, w) in enumerate(columns))
          for i in range(1, m+1)}
    hi = {i: sum((dot(i, z) ^ int(i == w)) << u for u, (z, w) in enumerate(columns))
          for i in range(1, m+1)}
    return columns, lo, hi


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            t = x.bit_length() - 1
            if t not in pivots:
                pivots[t] = x
                break
            x ^= pivots[t]
    return len(pivots)


def translation(columns, i, j, m):
    by_pair = {}
    for v in range(m+1):
        by_pair.setdefault((dot(i, v), dot(j, v)), v)
    assert len(by_pair) == 4
    idx = {p: u for u, p in enumerate(columns)}
    f = [idx[z ^ by_pair[(int(w == i), int(w == j))], w] for z, w in columns]
    assert sorted(f) == list(range(len(columns))) and all(f[f[t]] == t for t in f)
    return f


def perm(x, pi):
    return sum(((x >> t) & 1) << v for t, v in enumerate(pi))


def full_scale(r):
    columns, lo, hi = layout(r)
    m = len(lo)
    assert rank(lo.values()) == r and rank(hi.values()) == m
    assert lo[1] ^ lo[2] == lo[3] and hi[1] ^ hi[2] != hi[3]
    checks = 0
    for i, j in combinations(lo, 2):
        f = translation(columns, i, j, m)
        for row in (i, j):
            assert perm(hi[row], f) == lo[row] and perm(lo[row], f) == hi[row]
        checks += len(f)
    s = 4*m
    d = 1 << s
    K = len(columns)*s
    J = (64*m*K)**2
    assert (64*m*K)**2 < J+1
    assert F(2*K, 64*m*K) == F(1, 32*m)
    a = 1 << (r-3)
    cutoff, T = 6*a, 7*a
    assert T == (7*m+7)//8 and 3*m+1 < 4*cutoff
    assert 8*(cutoff-1)+m <= 7*m and 8*(T-1)+1 == 7*m
    assert s*r >= m+(r-1)*s+4
    assert s*T >= m+(T-1)*s+m+r+4
    # One grid step below each claimed optimum fails the strict label bound.
    for h, q, multiplier, list_bound in ((r, r, m, 1), (m, T, 1, (1 << m)*d**(m-T))):
        M = 1 << (m+(q-1)*s)
        assert multiplier*d**h >= 16*m*M*list_bound
    # High table: exact ball cardinality around any fixed d-ary vector.
    ball = sum(comb(m, j)*(d-1)**j for j in range(m-T+1))
    assert ball <= (1 << m)*d**(m-T)
    assert 128*m*(1 << m) <= d and 3*m <= m+s
    credit = F(T, m) + F(m-T, m*d)
    assert F(3, 8) + credit/4 >= F(19, 32)
    return dict(r=r, m=m, s=s, columns=len(columns), ranks=[r, m],
                pair_translations=comb(m, 2), column_images=checks,
                raw_selector_groups=K, majority_half_length=J,
                raw_archive_bits=K*(2*J+1) + m*d, payload_words_per_row=d,
                all_credit_exact_bits=[m+r*s, m+m*s],
                mean_grid_optimal_q=[r, T], mean_grid_optimal_bits=[m+r*s, m+T*s],
                arbitrary_bit_intervals=[[s*r-3, m+r*s], [s*T-m-r-3, m+T*s]],
                parity_control_grid_optimal_q=[1, 1], parity_control_witness_bits=3*m,
                high_grid_disagreement=str(F(3, 8)+credit/4))


def local_checks():
    for x, y in product((1, 3), repeat=2):
        # Independently draw two fair quarters; no shared-noise intervention.
        sc = sum((a < x) != (b < y) for a, b in product(range(4), repeat=2))
        assert 2*sc == 12+8*(x != y)
        for u in range(17):
            f = F(u, 16)
            l = sum((f - (a < x))**2 for a in range(4))/4
            assert l == F(3, 16) + (f - F(x, 4))**2
    exact_checks = 0
    for J in (*range(1, 33), 64, 128, 256, 512, 1024):
        C = comb(2*J, J)
        assert C*C*(J+1) <= 16**J
        prob = F(comb(2*J+1, J), 4**J)
        assert prob == F(2*J+1, J+1)*F(C, 4**J)
        assert prob*prob*(J+1) < 4
        exact_checks += 1
    raw_flips = 0
    for J in range(1, 6):
        for z in range(1 << (2*J+1)):
            maj = z.bit_count() > J
            raw_pivots = 0
            for t in range(2*J+1):
                before_after = (((z ^ (1 << t)).bit_count() > J) != maj)
                expected = abs(2*z.bit_count()-2*J-1) == 1 and ((z >> t)&1) == maj
                assert before_after == expected
                raw_flips += 1
                raw_pivots += before_after
            assert raw_pivots == (J+1)*int(abs(2*z.bit_count()-2*J-1) == 1)
    return dict(independent_draw_pairs=64, proper_score_checks=68,
                exact_central_checks=exact_checks, single_group_raw_toggles=raw_flips)


def small_cube():
    # r=2, s=1, J=1. Enumerate all majority signs and data, NOT all 2^42
    # raw boards. Every sign pattern has the same number of raw preimages.
    cols, lo, hi = layout(2)
    K = len(cols)
    cover = [Counter(), Counter()]
    count = 0
    selector_checks = 0
    pi = {(i,j): translation(cols, i, j, 3) for i,j in combinations(lo, 2)}
    for z in range(1 << K):
        for pair, f in pi.items():
            translated = perm(z, f)
            for i in pair:
                assert dot(hi[i], z) == dot(lo[i], translated)
                for c, cc in enumerate(f):
                    assert dot(hi[i], z ^ (1 << c)) == dot(lo[i], translated ^ (1 << cc))
                    selector_checks += 1
        a, b = [[dot(z, row) for row in M.values()] for M in (lo, hi)]
        addrs = [[1 << (2*i+t) for i,t in enumerate(u)] for u in (a, b)]
        for data in range(64):
            changed = sum(3 << (2*i) for i in range(3)
                          if a[i] != b[i] and (data >> (2*i)) & 3 in (1,2))
            swapped = data ^ changed
            undo = sum(3 << (2*i) for i in range(3)
                       if a[i] != b[i] and (swapped >> (2*i)) & 3 in (1,2))
            assert swapped ^ undo == data
            for v in (0,1):
                word = sum(int(bool(data & tag)) << i for i,tag in enumerate(addrs[v]))
                word2 = sum(int(bool(swapped & tag)) << i for i,tag in enumerate(addrs[1-v]))
                assert word == word2
                cover[v][(tuple((a,b)[v]),word)] += 1
            count += 1
    assert [len(c) for c in cover] == [32,64]
    assert all(len(set(c.values())) == 1 for c in cover)
    # In BOTH models: a legitimate selector or the addressed payload may
    # change the answer. Selector group t has raw triple 100 (low), others 000.
    t = cols.index((1,2))
    for M in (lo,hi):
        assert dot(0, M[1]) == 0 and dot(1 << t, M[1]) == 1
        archive = [0]*K
        archive[t] = 4
        data = 2  # first payload row [0,1]
        def answer(s, v):
            signs = sum(int(a.bit_count() >= 2) << j for j,a in enumerate(s))
            return (v >> dot(signs, M[1])) & 1
        original = answer(archive,data)
        witness = []
        for j in range(3*K+6):
            after = list(archive)
            ans = data
            if j < 3*K:
                after[j//3] ^= 1 << (j%3)
            else:
                ans ^= 1 << (j-3*K)
            if answer(after,ans) != original:
                witness.append(j)
        assert witness == [3*t,3*t+1,3*K]
    return dict(r=2,s=1,J=1,majority_sign_payload_records=count,
                selector_sign_toggles=selector_checks,all_distinct_address_answer_pairs=[32,64],
                raw_coordinates=3*K+6,raw_example_valid_indices_zero_based=witness)


def binary_lists(r):
    # s=1 is a geometry check outside the theorem's width condition.
    m = (1 << r)-1
    a = 1 << (r-3)
    rows = [sum(dot(i,x) << (i-1) for i in range(1,m+1)) for x in range(1<<r)]
    hist = Counter()
    for g in range(1<<m):
        hist[sum((x ^ g).bit_count() <= m-6*a for x in rows)] += 1
    assert max(hist) == 1
    high = sum(x.bit_count() <= m-7*a for x in range(1 << m))
    moment = sum(2**(m-x.bit_count()) for x in range(1 << m))
    assert moment == 3**m and high == sum(comb(m,j) for j in range(m-7*a+1))
    return dict(r=r,s=1,low_guesses=1<<m,low_list_size_histogram=sorted(hist.items()),
                high_list_size_at_zero=high,high_moment_at_zero=moment)


def parity_control():
    # All candidate payload values, every possible hard bit and all three
    # designated address xor directions; no access to either verification draw.
    successes = 0
    for u, x, y, z in product(range(2), repeat=4):
        sel = 0 if u != x else 1 if u != y else 2
        successes += u != (x,y,z)[sel]
    assert successes == 14
    fixed_labels = 0
    # Conditional on any fixed raw selector configuration. For every label
    # choose hard guesses and mark whether the requested selector is active.
    # Enumerate all 4^4 pairs of actual/alternate data for every such program.
    for sign in range(16):
        for active in range(16):
            histogram = Counter()
            for a, b in product(range(16), repeat=2):
                h = 4-(sign ^ a).bit_count()+((a ^ b) & active).bit_count()
                histogram[h] += 1
            mass = sum(count * 7**h for h,count in histogram.items())
            assert mass == 4**4 * 4**4 * 4**active.bit_count()
            assert mass <= 4**4 * 16**4
            fixed_labels += 1
    tangents = 0
    for m in range(129):
        for h in range(2*m+1):
            assert 32**m*(3+5*h) <= 3*7**h + 32**m*9*m
            tangents += 1
    assert F(15,16)+F(7,8)-F(1,128) > F(9,5)
    return dict(three_direction_credit=str(F(successes,16)),fixed_four_row_programs=fixed_labels,
                fixed_program_vectors=fixed_labels*4**4,tangent_checks=tangents,
                combined_hit_lower=str(F(15,16)+F(7,8)-F(1,128)))


if __name__ == "__main__":
    result = dict(scope="synthetic integer/rational checks, no Monte Carlo or RF",
                  threshold_instances=[full_scale(r) for r in (3,4,5)],
                  local=local_checks(),toy_quotient=small_cube(),parity=parity_control(),
                  binary_geometry=[binary_lists(r) for r in (3,4)])
    print(json.dumps(result,sort_keys=True,indent=2))
