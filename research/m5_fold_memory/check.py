#!/usr/bin/env python3
"""Finite independent cross-checks for M5. Run with Python 3, no dependencies."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from math import erfc, exp, pi, sqrt


def cell_allowed(rows, subset, action, gap):
    """One fixed action must work for every pair in this message."""
    positions = [row[action] for i, row in enumerate(rows) if subset >> i & 1]
    return all(abs(x - y) >= gap for x, y in combinations(positions, 2))


def shared_partition(rows, gap, menus):
    """Enumerate unlabeled partitions by successively removing a feasible cell."""
    full = (1 << len(rows)) - 1
    valid = {}
    for mask in range(1, full + 1):
        choices = []
        for menu in menus:
            action = next((a for a in menu if cell_allowed(rows, mask, a, gap)), None)
            if action is None:
                break
            choices.append(action)
        else:
            valid[mask] = tuple(choices)

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return ()
        best = None
        sub = mask
        while sub:
            if sub & (mask & -mask) and sub in valid:
                candidate = ((sub, valid[sub]),) + solve(mask ^ sub)
                if best is None or len(candidate) < len(best):
                    best = candidate
            sub = (sub - 1) & mask
        return best

    code = solve(full)
    assert sum(cell for cell, _ in code) == full
    assert all(action in menu and cell_allowed(rows, cell, action, gap)
               for cell, choices in code for action, menu in zip(choices, menus))
    return code


def partition_optimum(rows, gap, actions=(0, 1)):
    return tuple((cell, choices[0]) for cell, choices in shared_partition(rows, gap, (actions,)))


def load_optimum(rows, gap, actions=(0, 1)):
    """Independently enumerate row-to-action assignments, then evaluate congestion."""
    best = len(rows)
    for selection in product(actions, repeat=len(rows)):
        cost = 0
        for action in actions:
            counts = Counter(row[action] for row, a in zip(rows, selection) if a == action)
            cost += max((sum(counts[j + d] for d in range(gap)) for j in counts), default=0)
        best = min(best, cost)
    return best


def parity_refinement(rows, code):
    refined = []
    for cell, action in code:
        for parity in range(2):
            sub = sum(1 << i for i, row in enumerate(rows)
                      if cell >> i & 1 and row[action] % 2 == parity)
            if sub:
                refined.append((sub, action))
    assert len(refined) <= 2 * len(code)
    assert all(cell_allowed(rows, sub, action, 2) for sub, action in refined)
    return refined


def canonical_columns(n):
    """Restricted growth strings enumerate equality patterns on n ordered rows."""
    def extend(prefix):
        if len(prefix) == n:
            yield prefix
        else:
            for value in range(max(prefix, default=-1) + 2):
                yield from extend(prefix + (value,))
    yield from extend(())


def minimal_simple_adaptive_gain():
    """Exact gap depends only on equality; unrestricted integer alphabets are covered."""
    count = {}
    for n in range(1, 6):
        columns = list(canonical_columns(n))
        audited, gains = 0, 0
        for left, right in product(columns, repeat=2):
            rows = tuple(zip(left, right))
            if len(set(rows)) != n:
                continue
            audited += 1
            if min(max(Counter(col).values()) for col in (left, right)) <= 2:
                continue
            if len(partition_optimum(rows, 1)) == 2:
                gains += 1
        assert (gains > 0) == (n >= 5)
        count[n] = dict(simple_tables=audited, one_bit_beats_both_fixed=gains)
    return count


def audit_grid():
    grid = tuple(product(range(3), repeat=2))
    tested = 0
    premiums = Counter()
    for n in range(1, len(grid) + 1):
        for rows in combinations(grid, n):
            exact, robust = (partition_optimum(rows, gap) for gap in (1, 2))
            for gap, code in [(1, exact), (2, robust)]:
                assert len(code) == load_optimum(rows, gap)
            parity = parity_refinement(rows, exact)
            assert len(exact) <= len(robust) <= len(parity)
            bit_premium = (len(robust) - 1).bit_length() - (len(exact) - 1).bit_length()
            assert bit_premium in (0, 1)
            premiums[bit_premium] += 1
            tested += 1
    assert tested == 511
    return dict(tables=tested, bit_premium=dict(sorted(premiums.items())))


def example(rows):
    result = {}
    for gap, title in ((1, 'exact'), (2, 'robust')):
        code = partition_optimum(rows, gap)
        fixed = [len(partition_optimum(rows, gap, [a])) for a in range(2)]
        result[title] = dict(messages=len(code), fixed=fixed,
                             witness=[dict(action=a, rows=[i for i in range(len(rows))
                                                           if m >> i & 1]) for m, a in code])
    return result


def two_sheet_risk(n, offset_gap, h=1):
    """Direct finite posterior calculation for branch 0-1 and coordinate MSE."""
    atoms = defaultdict(list)
    for sheet, i, sign in product(range(2), range(n), (-1, 1)):
        observed = n * offset_gap * sheet + i + h * sign
        atoms[observed].append((sheet, Fraction(i, n)))
    errors = 0
    square_loss = Fraction()
    for outcomes in atoms.values():
        counts = Counter(sheet for sheet, _ in outcomes)
        errors += len(outcomes) - max(counts.values())
        center = sum(value for _, value in outcomes) / len(outcomes)
        square_loss += sum((value - center) ** 2 for _, value in outcomes)
    return Fraction(errors, 4 * n), square_loss / (4 * n)


def check_risks():
    output = {}
    for n in (8, 16, 32, 64, 128):
        s = Fraction(1, n)
        adjacent = two_sheet_risk(n, 1)
        separated = two_sheet_risk(n, 2)
        genie = s**2 * (1 - 2*s)
        assert separated == (0, genie)
        assert adjacent == (s / 2, genie + s * (1 - 2*s)**2 / 4)
        output[n] = dict(adjacent_branch_error=str(adjacent[0]),
                         adjacent_coordinate_mse=str(adjacent[1]),
                         separated_branch_error=str(separated[0]),
                         separated_coordinate_mse=str(separated[1]))
    return output


def all_grid_radii():
    """Enumerate every admissible shift, including zero and the touching endpoint."""
    tested = 0
    for n in range(1, 33):
        for h in range(n // 2 + 1):
            s = Fraction(h, n)
            error, mse = two_sheet_risk(n, 1, h)
            assert error == s / 2
            assert mse == (1 - 2*s)*s**2 + s*(1 - 2*s)**2 / 4
            tested += 1
    return tested


def affine_posterior(s, a, b, jump):
    """Integrate the posterior variance on the four translated supports exactly."""
    atoms = [(sheet, noise) for sheet in (0, 1) for noise in (-s, s)]
    cuts = sorted({sheet + endpoint + noise for sheet, noise in atoms for endpoint in (0, 1)})
    def density(y):
        values = []
        for sheet, noise in atoms:
            t = y - sheet - noise
            if 0 <= t < 1:
                values.append(a*(t-1) if sheet == 0 else jump+b*t)
        if not values:
            return 0
        mean = sum(values) / len(values)
        return sum((v-mean)**2 for v in values) / 4

    # Three interior nodes integrate each quadratic exactly without sampling a cut.
    rule = [(Fraction(1, 6), Fraction(3, 8)), (Fraction(1, 2), Fraction(1, 4)),
            (Fraction(5, 6), Fraction(3, 8))]
    return sum((r-l)*w*density(l+(r-l)*x) for l, r in zip(cuts, cuts[1:]) for x, w in rule)


def affine_checks():
    tested = 0
    for s, a, b, j in product(map(Fraction, ("0", "1/13", "1/3", "1/2")),
                              (-2, 0, 3), (-3, 0, 2), (-1, 0, 1)):
        direct = affine_posterior(s, a, b, j)
        guarded = (1-2*s)*(a*a+b*b)*s*s/2
        excess = s*j*j/4 + s*s*j*(a+b)/2 + s**3*(a*a+a*b+b*b)/3
        assert direct == guarded + excess
        tested += 1
    return tested


def gaussian_crossings():
    """Compare direct composite Simpson quadrature with the analytic Gaussian integral."""
    results = {}
    for n in (2, 4, 8, 16, 32):
        sigma = 1/n
        tail = lambda z: erfc(z/sqrt(2))/2
        phi = lambda z: exp(-z*z/2)/sqrt(2*pi)
        exact = tail(n) + sigma*(phi(0)-phi(n))
        count = 2048
        integral = sum((1 if i in (0, count) else 4 if i % 2 else 2)
                       * tail(i*n/count) for i in range(count+1)) / (3*count)
        assert abs(integral - exact) < 1e-11
        results[str(n)] = round(exact, 12)
    return results


def gaussian_kink():
    """Evaluate the two half-line posterior means by quadrature over the observed coordinate."""
    def coefficient(a, b):
        count = 4096
        step = 20/count
        total = 0.0
        for i in range(count+1):
            z = -10 + i*step
            left = erfc(z/sqrt(2))/2
            right = erfc(-z/sqrt(2))/2
            pdf = exp(-z*z/2)/sqrt(2*pi)
            diff = a*(z-pdf/left) - b*(z+pdf/right)
            weight = 1 if i in (0, count) else 4 if i % 2 else 2
            total += weight*left*right*diff*diff/2
        return step*total/3
    constant = coefficient(1, 1)
    kink = coefficient(1, -1)
    assert abs((constant-kink) - 4/(3*sqrt(pi))) < 1e-10
    return {"equal_slopes": round(constant, 10), "opposite_slopes": round(kink, 10)}


def wrap_mask():
    """Posterior gain from direct Gaussian cell probabilities for one periodic partition."""
    period = 2*pi*sqrt(2)
    n = 512
    gain = 0.0
    for i in range(n):
        y = period*(i+0.5)/n
        p = 0.0
        derivative = 0.0
        for k in range(-4, 6):
            left = (k*period-period/4-y)/sqrt(2)
            right = (k*period+period/4-y)/sqrt(2)
            p += (erfc(-right/sqrt(2))-erfc(-left/sqrt(2)))/2
            derivative += (exp(-left**2/2)-exp(-right**2/2))/(2*sqrt(pi))
        gain += derivative**2/(p*(1-p)*n)
    # The conditional mean dominates the explicit sine correction for this mask.
    assert 4/(pi**2*exp(1))-1e-10 <= gain <= 1/pi+1e-10
    return {"single_cosine_mask_normalized_risk": round(1-gain, 10)}


def late_reads():
    """Check the extremal family against DP and count each path edge directly."""
    output = {}
    for queries in range(1, 9):
        size = 2 * queries
        # For query a, visit a, a-1, a+1, a-2, a+2, ... modulo size.
        orders = [[(a + ((pos + 1) // 2) * (-1 if pos % 2 else 1)) % size
                   for pos in range(size)] for a in range(queries)]
        assert all(sorted(order) == list(range(size)) for order in orders)
        edges = Counter(tuple(sorted(pair)) for order in orders for pair in zip(order, order[1:]))
        assert len(edges) == size * (size - 1) // 2 and set(edges.values()) == {1}
        rows = [tuple(order.index(x) for order in orders) for x in range(size)]
        menu = tuple((q,) for q in range(queries))
        entry = dict(sheets=size, pairs=len(edges))
        if queries <= 5:
            exact = shared_partition(rows, 1, menu)
            robust = shared_partition(rows, 2, menu)
            assert (len(exact), len(robust)) == (1, size)
            entry["exact_and_stable_DP"] = [len(exact), len(robust)]
        output[queries] = entry
    return output


def triangle_ambiguity():
    """A rational-state check of the largest ambiguous diameter on each sheet.

    Distinct centers are four units apart. The two protocols use only the
    identifiable sheet to write a message. For a fixed sheet, intervals of
    possible returns overlap precisely when their means differ by ≤2s.
    """
    out = {}
    for inverse_d in (2, 4):
        d = Fraction(1, inverse_d)
        s = d**3
        n = s.denominator
        states = [Fraction(i, n) for i in range(-n, n + 1)]
        radii = {}
        for name, selection in (("zero_bits", (0, 0, 0)), ("one_bit", (1, 0, 0))):
            diameter = Fraction(0)
            for site, action in enumerate(selection):
                # Both candidate functions are monotone. Sweep the left
                # endpoint of each collision to find its farthest partner.
                means = [u if site != action else u**3 for u in states]
                right = 0
                for left, mu in enumerate(means):
                    while right + 1 < len(states) and means[right + 1] - mu <= 2*s:
                        right += 1
                    diameter = max(diameter, states[right] - states[left])
            radii[name] = (diameter / 2)**2
        assert radii == {"zero_bits": d**2, "one_bit": s**2}
        out[str(s)] = {name: str(value) for name, value in radii.items()}
    return out


def main():
    corner = ((0, 0), (0, 1), (1, 0))
    square = tuple(product(range(2), repeat=2))
    cross = ((0, 0), (0, 1), (0, 2), (1, 0), (2, 0))
    out = {}
    for name, rows, expected in [('corner', corner, (2, 3, 2, 3)),
                                 ('square', square, (2, 4, 2, 4)),
                                 ('cross', cross, (2, 3, 3, 4))]:
        table = example(rows)
        for index, title in enumerate(('exact', 'robust')):
            assert table[title]['messages'] == expected[index]
            assert table[title]['fixed'] == [expected[2 + index]] * 2
        out[name] = table
    out['late_queries'] = late_reads()
    out['cubic_triangle_grid_mini_max'] = triangle_ambiguity()
    out['two_sheet_posterior'] = check_risks()
    out['grid_radius_cases'] = all_grid_radii()
    out['affine_posterior_cases'] = affine_checks()
    out['gaussian_touching_error_by_inverse_sigma'] = gaussian_crossings()
    out['gaussian_scalar_cubic_coefficients'] = gaussian_kink()
    out['periodic_wrap_posterior'] = wrap_mask()
    out['three_by_three_subsets'] = audit_grid()
    out['canonical_simple_tables'] = minimal_simple_adaptive_gain()
    print(json.dumps(out, ensure_ascii=False, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
