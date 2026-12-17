#!/usr/bin/env python3
"""Finite rational audit. No floating point, sampling, or external libraries."""
from fractions import Fraction as F
from itertools import combinations, product
import json

if not __debug__:
    raise SystemExit("run without -O")


def simplex_grid(n, k):
    if k == 1:
        yield (n,)
        return
    for i in range(n+1):
        for tail in simplex_grid(n-i,k-1):
            yield (i,)+tail


def geometry():
    # Five probe probabilities in multiples of 1/4 per terminal mode;
    # inspect the full segment on p=0,1/8,...,1.
    laws = list(simplex_grid(4,5))
    possible = one = two_if_weakened = 0
    for p0,p1 in product(laws, repeat=2):
        hits = [[[ (8-z)*(p0[i]+p0[3+b]) + z*(p1[i]+p1[3+b])
                   for z in range(9)] for b in range(2)] for i in range(3)]
        allsix = all(max(row[b]) > 16 for row in hits for b in range(2))
        count = sum(any(a > 16 and b > 16 for a,b in zip(*row)) for row in hits)
        if allsix:
            possible += 1
            one += count == 1
            assert count <= 1
        else:
            two_if_weakened += count >= 2
    assert one > 0 and two_if_weakened > 0
    return dict(physical_readers=len(laws)**2, covers_all_six=possible,
                exactly_one_easy_when_feasible=one,
                two_easy_but_failed_all_six=two_if_weakened)


def private():
    cases = words = 0
    rows = []
    for d in range(1,11):
        # The conditional editor lottery is computed by counting sampled indices.
        reserve = F(1,4*d-1)
        baseline = F(d-1,2*d-1)
        phi = F(2*d,4*d-1)
        for x in product((0,1),repeat=d):
            words += 1
            w = [F(0)]*(d+1)
            for v in range(d):
                w[v if x[v] else d] += F(1,d)
            assert sum(w)==1
            for u in range(d):
                right = sum(t * (1 if z==u else baseline) for z,t in enumerate(w))
                # Terminal randomization uses a fresh coin, *not* the sampled index.
                for i in range(3):
                    rprob = F(1,2) if i==0 else right
                    col = rprob if x[u] else 1-rprob
                    hit = (reserve if i==0 else 0)+(1-reserve)*col
                    fixed_hit = F(1,3)+(1-F(1,3))/2 if i==0 else 1-F(1,3)
                    assert hit == phi and hit > F(1,2)
                    assert fixed_hit == F(2,3)
                    for b in range(2):
                        error = (1-hit)*sum(F(1,2) for guess in (0,1) if guess!=b)
                        assert error == F(2*d-1,2*(4*d-1)) < F(1,4)
                        cases += 1
        rows.append(dict(d=d,private_states=2*d+3,deterministic_write_states=1+2*2**d,
                         private_achievable_error=str((1-phi)/2)))
    return dict(words=words,world_challenge_bit_checks=cases,frontier_examples=rows)


def hamming(d):
    n = 2**d
    stars = [None]*(n+1)
    costs = [None]*(n+1)
    for k in range(1,n+1):
        def score(C):
            return sum(min((x^c).bit_count() for c in C) for x in range(n))
        costs[k], stars[k] = min((score(C),C) for C in combinations(range(n),k))
    return costs,stars


def rotations(d):
    n = 1<<d
    for shift in range(d):
        yield (lambda x, shift=shift: ((x<<shift)|(x>>(d-shift))) & (n-1)), shift


def shared():
    # Compare the lower bound with an equalizing shared-seed implementation,
    # for each old state budget and every individual (row,word,challenge).
    pairs = assignments = interactions = dictionaries = 0
    results = []
    for d in range(1,5):
        n = 1<<d
        D, stars = hamming(d)
        dictionaries += 2**n-1
        # Any deterministic two-address reader that does not include both
        # columns covers at most four of the six possible (row,bit) pairs.
        assert max(sum(i in ports or 3+b in ports for i in range(3) for b in range(2))
            for ports in combinations(range(5),2) if ports!=(3,4)) == 4
        # Evaluate the nearest vector on every possible write, independent of u.
        nearest = {k: [min(stars[k],key=lambda y: (x^y).bit_count()) for x in range(n)]
                   for k in range(1,n+1)}
        trace = []
        for budget in range(3,3*n+1):
            best,allocation = min((sum(D[k] for k in ks),ks)
                for ks in product(range(1,n+1),repeat=3) if sum(ks)<=budget)
            missed = min(d*n,best)
            trace.append(str(F(missed,6*d*n)))
            use_rows = best>=d*n
            pairs += 1
            for i,x,u in product(range(3),range(n),range(d)):
                misses = 0
                for shift in range(3):
                    row = (i+shift)%3
                    for rotate,tilt in rotations(d):
                        q = (u+tilt)%d
                        for flip in range(n):
                            interactions += 1
                            if use_rows:
                                misses += row==2
                            else:
                                encoded = nearest[allocation[row]][rotate(x)^flip]
                                # Remove coordinate flip before throwing u away;
                                # only the resulting single address reaches the final reader.
                                actual = ((encoded^flip)>>q)&1
                                misses += actual != ((x>>u)&1)
                assert misses==missed,(d,budget,i,x,u,missed,misses)
                assignments += 1
        results.append(dict(d=d,D_from_one_center=D[1:],errors_from_K3=trace))
    return dict(all_nonempty_codebooks=dictionaries,budget_checks=pairs,
                per_input_checks=assignments,seed_input_interactions=interactions,
                rate_distortion=results)


def mass_trade():
    cases = heavy = 0
    for denominator in range(1,17):
        for v in simplex_grid(denominator,4):
            w = [F(k,denominator) for k in v]
            top = max(w)
            cases += 1
            if top >= F(2,3):
                heavy += 1
                p = top
                a,b = [1,F(1,2),F(1,2)], [0,1,1]
            else:
                p = next(s for mask in range(16)
                         if F(1,3) <= (s := sum(t for j,t in enumerate(w)
                                           if mask>>j & 1)) <= F(2,3))
                x = F(1,3)/p
                y = (F(2,3)-p)/(1-p)
                a,b = [1,x,1-x], [y,1-y,1]
            assert all(0<=t<=1 for t in a+b)
            hit = [p*x+(1-p)*y for x,y in zip(a,b)]
            risk = max((1-h)/2 for h in hit)
            assert risk == max(F(1,6),top/4)
    return dict(seed_vectors=cases,heavy=heavy,balanced=cases-heavy)


if __name__ == '__main__':
    print(json.dumps(dict(geometry=geometry(),private=private(),shared=shared(),
                          seed_law=mass_trade()),
                     indent=2,sort_keys=True))
