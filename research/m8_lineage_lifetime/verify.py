#!/usr/bin/env python3
"""Exact finite-panel checks. Run with Python 3.10+ from any directory."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb


def masks(indices, budget):
    for size in range(min(budget, len(indices)) + 1):
        yield from combinations(indices, size)


def formula(proxy, times, cutoff, budget, audited=None):
    """Enumerate eligible masks; pass the prefix/high and first-failure/low tests."""
    audited = {} if audited is None else audited
    mismatches = sum(truth != proxy[i] for i, truth in audited.items())
    if mismatches > budget:
        return set()

    reference = tuple(audited.get(i, row) for i, row in enumerate(proxy))
    unaudited = tuple(i for i in range(len(proxy)) if i not in audited)
    answers = set()
    for mask in masks(unaudited, budget - mismatches):
        fixed = [row for i, row in enumerate(reference) if i not in mask]
        for t in range(times):
            low = sum(row[t] == '1' for row in fixed)
            high = low + len(mask)
            if low < cutoff:
                answers.add(t)
            if high < cutoff:
                break
        else:
            answers.add(times)
    return answers


def worlds(rows, times):
    words = [''.join(bits) for bits in product('01', repeat=times)]
    return product(words, repeat=rows)


def horizon(truth, times, cutoff):
    """Read an actual truth panel from start to finish, including a possible return."""
    for t in range(times):
        if sum(int(row[t]) for row in truth) < cutoff:
            return t
    return times


def row_distance(left, right):
    return sum(old != new for old, new in zip(left, right, strict=True))


def truth_table(rows, times):
    # Store the truth horizons once. They are independent of the observed panel.
    return [(truth, tuple(horizon(truth, times, q) for q in range(rows + 2)))
            for truth in worlds(rows, times)]


def compare_to_truths(proxy, times, table, audited=None):
    """Compute the minimum number of changed physical rows for each realized H."""
    rows = len(proxy)
    # A distance of rows + 1 denotes an impossible horizon.
    costs = [[rows + 1] * (times + 1) for _ in range(rows + 2)]
    for truth, horizons in table:
        if audited and any(truth[i] != word for i, word in audited.items()):
            continue
        cost = row_distance(truth, proxy)
        for cutoff, h in enumerate(horizons):
            costs[cutoff][h] = min(costs[cutoff][h], cost)

    comparisons = 0
    for cutoff, by_horizon in enumerate(costs):
        for budget in range(rows + 1):
            brute = {h for h, cost in enumerate(by_horizon) if cost <= budget}
            computed = formula(proxy, times, cutoff, budget, audited)
            if computed != brute:
                raise AssertionError((proxy, times, cutoff, budget, audited, brute, computed))
            comparisons += 1
    return comparisons


def check_small_panels():
    comparisons = 0
    for rows in range(4):
        for times in range(4):
            table = truth_table(rows, times)
            for proxy in worlds(rows, times):
                comparisons += compare_to_truths(proxy, times, table)
    print(f"Unreviewed panels, exhaustive S,T=0..3, q=0..S+1, k=0..S: {comparisons} comparisons")

    # None means unaudited; all audit selections and all possible returned truths.
    rows, times = 2, 2
    table = truth_table(rows, times)
    answers = (None, '00', '01', '10', '11')
    comparisons = 0
    for proxy in worlds(rows, times):
        for values in product(answers, repeat=rows):
            audited = {i: row for i, row in enumerate(values) if row is not None}
            comparisons += compare_to_truths(proxy, times, table, audited)
    print(f"All 2x2 proxy panels and all independent row audit outcomes: {comparisons} comparisons")


ALIGNED = ('100', '100', '111', '111')
DISJOINT = ('101', '101', '110', '110')
HOLE = ('000', '011', '101', '111')
TIMES = 3
CUTOFF = 3
BUDGET = 1


def separates(truths, indices):
    by_answer = {}
    for panel, h in truths:
        signature = tuple(panel[i] for i in indices)
        if h != by_answer.setdefault(signature, h):
            return False
    return True


def independent_designs(proxy):
    """Preselect whole rows; every pair of possible truths with unequal H must separate."""
    truths = [(panel, horizon(panel, TIMES, CUTOFF)) for panel in worlds(len(proxy), TIMES)
              if row_distance(panel, proxy) <= BUDGET]
    for size in range(len(proxy) + 1):
        valid = [indices for indices in combinations(range(len(proxy)), size)
                 if separates(truths, indices)]
        if valid:
            return valid
    raise AssertionError("Even full independent truth did not determine H")


def critical_rows(proxy, times, cutoff):
    first_failure = horizon(proxy, times, cutoff)
    needed = set()
    for t in range(first_failure):
        successful = {i for i, row in enumerate(proxy) if row[t] == '1'}
        if len(successful) == cutoff:
            needed.update(successful)
    if first_failure < times:
        failed = {i for i, row in enumerate(proxy) if row[first_failure] == '0'}
        if len(proxy) - len(failed) == cutoff - 1:
            needed.update(failed)
    return needed


def check_critical_rows():
    comparisons = 0
    for rows in range(4):
        audits = list(masks(range(rows), rows))
        for times in range(4):
            table = truth_table(rows, times)
            for proxy in worlds(rows, times):
                feasible = [(panel, hs) for panel, hs in table if row_distance(panel, proxy) <= 1]
                for q in range(rows + 2):
                    required = critical_rows(proxy, times, q)
                    truths = [(panel, hs[q]) for panel, hs in feasible]
                    for selected in audits:
                        universally_sufficient = separates(truths, selected)
                        assert universally_sufficient == required.issubset(selected), (
                            proxy, q, required, selected)
                        comparisons += 1
    print(f"k=1 critical-row rule versus every audit set, S,T=0..3: {comparisons} comparisons")


def margin_rows(proxy, times, q, k):
    """For a positive budget, recover the required fixed mask from column counts."""
    if not 1 <= q <= len(proxy):
        return set()
    required = set()
    h = horizon(proxy, times, q)
    for j in range(min(h + 1, times)):
        total = sum(word[j] == '1' for word in proxy)
        for i, word in enumerate(proxy):
            other = total - (word[j] == '1')
            if abs(other - (q - 1)) <= k - 1:
                required.add(i)
    return required


def monotone_cost(proxy, times, q, h):
    """Return the least repair cost. None means the threshold cannot cross at h."""
    if h > times or (h > 0 and q > len(proxy)) or (h < times and q == 0):
        return None
    good = [word for word in proxy if '01' not in word]
    early = sum(h > 0 and word[h - 1] == '0' for word in good)
    late = sum(h < times and word[h] == '1' for word in good)
    return (len(proxy) - len(good)
            + max(0, early - max(0, len(proxy) - q))
            + max(0, late - max(0, q - 1)))


def check_fixed_and_monotone():
    fixed_checks = cost_checks = 0
    # Include empty panels, edge thresholds, and both wide and tall panels.
    for rows, times in product(range(4), repeat=2):
        table = truth_table(rows, times)
        selections = list(masks(range(rows), rows))
        for proxy in worlds(rows, times):
            scored = [(truth, answers, row_distance(truth, proxy)) for truth, answers in table]
            monotone = [(answers, dist) for truth, answers, dist in scored
                        if all(all(a >= b for a, b in zip(word, word[1:])) for word in truth)]
            for q in range(rows + 2):
                for h in range(times + 2):
                    actual = min((d for answers, d in monotone if answers[q] == h), default=None)
                    guess = monotone_cost(proxy, times, q, h)
                    assert guess == actual, (proxy, q, h, guess, actual)
                    cost_checks += 1
                # A smaller exhaustive range is enough for independent pairwise separation,
                # which scans entire reply classes for every audit design.
                if rows * times <= 6:
                    for k in range(1, rows + 2):
                        required = margin_rows(proxy, times, q, k)
                        ball = [(truth, answers[q]) for truth, answers, d in scored if d <= k]
                        for selected in selections:
                            assert separates(ball, selected) == required.issubset(selected), (
                                proxy, q, k, selected)
                            fixed_checks += 1
    print(f"General-k fixed masks versus full audit reply classes: {fixed_checks} comparisons")
    print(f"Monotone closed repair costs versus all absorbing worlds: {cost_checks} comparisons")
    proxy = ('01', '11')
    ordinary = formula(proxy, 2, 1, 1)
    aging = {h for h in range(3) if monotone_cost(proxy, 2, 1, h) <= 1}
    assert ordinary == {0, 2} and aging == {2}
    print(f"Rows 01,11; k=q=1: H={sorted(ordinary)}, H_mono={sorted(aging)}")


def adaptive_depth(truths):
    """Solve the entire decision-tree game from possible truth labels and row replies."""
    @lru_cache(maxsize=None)
    def solve(world_ids, unread):
        if len({truths[index][1] for index in world_ids}) <= 1:
            return 0
        costs = []
        for row in unread:
            partitions = {}
            for index in world_ids:
                answer = truths[index][0][row]
                partitions.setdefault(answer, []).append(index)
            remaining = tuple(i for i in unread if i != row)
            costs.append(1 + max(solve(tuple(group), remaining) for group in partitions.values()))
        return min(costs)

    return solve(tuple(range(len(truths))), tuple(range(len(truths[0][0]))))


def check_adaptive():
    checked = 0
    for rows, times in product(range(3), repeat=2):
        table = truth_table(rows, times)
        for proxy in worlds(rows, times):
            for q in range(rows + 2):
                truths = [(truth, answers[q]) for truth, answers in table
                          if row_distance(truth, proxy) <= 1]
                assert adaptive_depth(truths) == len(critical_rows(proxy, times, q))
                checked += 1
    print(f"Radius-one optimal trees versus pivot counts: {checked} comparisons")
    proxy_or = ('0', '0')
    ball_or = [(truth, horizon(truth, 1, 1)) for truth in worlds(2, 1)
               if row_distance(truth, proxy_or) <= 1]
    costs = []
    for truth, label in ball_or:
        if truth[0] == '1':
            answer, cost = 1, 1
        else:
            answer, cost = int(truth[1]), 2
        assert answer == label
        costs.append(cost)
    mean = Fraction(sum(costs), len(costs))
    assert mean == Fraction(5, 3) and max(costs) == adaptive_depth(ball_or) == 2
    print(f"Uniform two-row OR ball: {len(costs)} worlds, mean {mean}, worst {max(costs)}")
    k, q, times = 2, 1, 2
    proxy = ('10',) * k + ('01',) * k
    truths = [(truth, horizon(truth, times, q)) for truth in worlds(len(proxy), times)
              if row_distance(truth, proxy) <= k]
    selections = list(masks(range(len(proxy)), len(proxy)))
    label = horizon(proxy, times, q)
    cert = min(len(a) for a in selections if all(
        h == label or any(truth[i] != proxy[i] for i in a) for truth, h in truths))
    static = min(len(a) for a in selections if separates(truths, a))
    adaptive = adaptive_depth(truths)
    assert (cert, adaptive, static) == (2, 3, 4)
    print(f"Twin groups k=2: proxy certificate={cert}, minimax depth={adaptive}, static={static}")


def tail_count(rows, d, r, c):
    return sum(comb(d, b) * comb(rows - d, r - b) for b in range(min(r, c) + 1))


def check_tolerant_and_noisy():
    counted = 0
    for rows in range(9):
        for r in range(rows + 1):
            samples = list(combinations(range(rows), r))
            for c in range(r + 2):
                counts = []
                for d in range(rows + 1):
                    count = sum(sum(i < d for i in a) <= c for a in samples)
                    assert count == tail_count(rows, d, r, c)
                    counts.append(count)
                    counted += 1
                for k in range(rows):
                    assert max(counts[k + 1:]) == counts[k + 1]
    print(f"Tolerant hypergeometric counts and worst d=k+1; S<=8: {counted} exact counts")

    # Enumerate every report on each sample, including adversarial reports chosen
    # after observing its rows. Compare the discard-and-patch union to all worlds.
    rows, times, k = 2, 2, 1
    table = truth_table(rows, times)
    words = [''.join(bits) for bits in product('01', repeat=times)]
    sample_checks = omission_checks = 0
    for proxy in worlds(rows, times):
        for q in range(1, rows + 1):
            ball = [(x, hs[q]) for x, hs in table if row_distance(x, proxy) <= k]
            for r in range(rows + 1):
                samples = list(combinations(range(rows), r))
                for e in range(r + 1):
                    reports = []
                    for a in samples:
                        options = []
                        for answer in product(words, repeat=r):
                            observed = dict(zip(a, answer, strict=True))
                            robust = set()
                            for drop in masks(a, e):
                                trusted = {i: v for i, v in observed.items() if i not in drop}
                                robust.update(formula(proxy, times, q, k, trusted))
                            exact = {h for x, h in ball
                                     if sum(x[i] != value for i, value in observed.items()) <= e}
                            assert robust == exact, (proxy, q, k, e, observed)
                            found = sum(proxy[i] != value for i, value in observed.items())
                            options.append((observed, found, robust))
                            sample_checks += 1
                        reports.append(options)
                    for truth, hs in table:
                        d = row_distance(truth, proxy)
                        for c in range(min(k, r) + 1):
                            omissions = sum(any(
                                found <= c and hs[q] not in robust
                                and sum(truth[i] != v for i, v in observed.items()) <= e
                                for observed, found, robust in options) for options in reports)
                            assert omissions <= (0 if d <= k else tail_count(rows, d, r, c + e))
                            if d > k:
                                assert omissions <= tail_count(rows, k + 1, r, c + e)
                            omission_checks += 1
    print(f"Patched noisy audits: {sample_checks} exact report sets, "
          f"{omission_checks} adversarial omission bounds (e=0 includes truthful reports)")

    times = tuple(map(Fraction, (1, 3, 8)))
    mid = (times[1] + times[2]) / 2
    radius = (times[2] - times[1]) / 2
    for i in range(1, 101):
        crossing = times[1] + (times[2] - times[1]) * Fraction(i, 100)
        assert [t >= crossing for t in times] == [False, False, True]
        assert abs(mid - crossing) <= radius
    assert abs(mid - times[2]) == radius
    print(f"Inter-grid (3,8]: 100 rational crossings, midpoint={mid}, radius={radius}")


def check_audits_without_replacement():
    counts_checked = maxima_checked = 0
    for population in range(9):
        for sample_size in range(population + 1):
            samples = list(combinations(range(population), sample_size))
            counts = []
            for differences in range(population + 1):
                # Exchangeability lets us place the discrepancies on the first d rows.
                misses = sum(all(i >= differences for i in sample) for sample in samples)
                assert misses == comb(population - differences, sample_size)
                counts.append(misses)
                counts_checked += 1
            for budget in range(population):
                assert max(counts[budget + 1:]) == counts[budget + 1]
                maxima_checked += 1
    print(f"Without-replacement audits, S=0..8: {counts_checked} counts and "
          f"{maxima_checked} worst-case comparisons")

    population, budget, alpha = 30, 3, Fraction(1, 20)
    miss = [Fraction(comb(population - budget - 1, r), comb(population, r))
            for r in range(population + 1)]
    minimum = next(r for r, probability in enumerate(miss) if probability <= alpha)
    assert minimum == 15
    print(f"No mismatches, S=30,k=3,alpha={alpha}: r=14 false-pass bound={miss[14]}, "
          f"r=15 bound={miss[15]}, minimum r={minimum}")


def examples():
    for name, proxy, expected in [('aligned', ALIGNED, {1, 2, 3}),
                                  ('disjoint', DISJOINT, {1, 2}),
                                  ('hole', HOLE, {0, 1, 3})]:
        counts = tuple(col.count('1') for col in zip(*proxy))
        answer = formula(proxy, TIMES, CUTOFF, BUDGET)
        brute = {horizon(w, TIMES, CUTOFF) for w in worlds(len(proxy), TIMES)
                 if row_distance(w, proxy) <= BUDGET}
        assert answer == brute == expected
        print(f"{name}: rows={proxy}, counts={counts}, H={sorted(answer)}")

    for audited, expected in [({0: '100'}, {1, 2, 3}),
                              ({0: '100', 1: '100'}, {1}),
                              ({0: '110'}, {2}),
                              ({0: '110', 1: '110'}, set())]:
        answer = formula(ALIGNED, TIMES, CUTOFF, BUDGET, audited)
        brute = {horizon(w, TIMES, CUTOFF) for w in worlds(len(ALIGNED), TIMES)
                 if row_distance(w, ALIGNED) <= BUDGET
                 and all(w[i] == truth for i, truth in audited.items())}
        assert answer == brute == expected
        print(f"aligned audit {audited}: H={sorted(answer)}")

    designs = independent_designs(ALIGNED)
    assert designs == [(0, 1)]
    print(f"aligned minimum preselected independent whole-row audits (0-based): {designs}")

    # Four records of every same physical trajectory; the population units stay fixed.
    replays = [(i, row) for i, row in enumerate(ALIGNED) for _ in range(4)]
    by_lineage = dict(replays)
    collapsed = tuple(by_lineage[i] for i in range(len(ALIGNED)))
    counted_as_new = tuple(row for _, row in replays)
    grouped = formula(collapsed, TIMES, CUTOFF, BUDGET)
    spurious = formula(counted_as_new, TIMES, 4 * CUTOFF, BUDGET)
    assert grouped == {1, 2, 3} and spurious == {1}
    print(f"4 copies per lineage: physical rows H={sorted(grouped)}, "
          f"counting copies as new rows at the same k gives H={sorted(spurious)}")

    population, audits = 4, 3
    for differences in range(population + 1):
        # By relabeling, the two worlds differ on rows 0..differences-1.
        outcomes = list(product(range(population), repeat=audits))
        misses = sum(all(i >= differences for i in draws) for draws in outcomes)
        missed_fraction = Fraction(misses, len(outcomes))
        assert missed_fraction == Fraction(population - differences, population) ** audits
        print(f"uniform row audits with replacement: S=4,r=3,d={differences}, "
              f"missed={misses}/64, probability={missed_fraction}")


if __name__ == '__main__':
    check_small_panels()
    check_critical_rows()
    check_fixed_and_monotone()
    check_adaptive()
    check_tolerant_and_noisy()
    check_audits_without_replacement()
    examples()
    print('All checks passed.')
