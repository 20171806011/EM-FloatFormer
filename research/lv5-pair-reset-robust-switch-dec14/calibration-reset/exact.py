"""Prospective pair-reset design. No external inputs, no simulation, exact rationals."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
import json
import math

HALF = Q(1, 2)
THETA = Q(9, 25)
A = Q(25, 41)
TARGET = Q(19, 20)
N = 6331


def decimal(x):
    """12-decimal downward display only. Decisions use exact arithmetic."""
    y = 10**12 * x.numerator // x.denominator
    return f"{y // 10**12}.{y % 10**12:012d}"


@cache
def cdf(n, k, p):
    """Binomial lower tail using common-denominator integer terms."""
    assert 0 <= p <= 1 and isinstance(p, Q)
    if k < 0:
        return Q()
    if k >= n:
        return Q(1)
    if k > n // 2:
        return 1 - cdf(n, n - k - 1, 1 - p)
    a, b = p.numerator, p.denominator - p.numerator
    if not b:
        return Q()
    t = s = b**n
    for j in range(k):
        t, rem = divmod(t * (n-j) * a, (j+1) * b)
        assert rem == 0
        s += t
    return Q(s, (a+b)**n)


@cache
def critical(n):
    """Maximal nonrandomized fair coin cutoff and probability of taking next count."""
    den = 1 << n
    t, s, i = 1, 0, 0
    while 40 * (s+t) <= den:
        s += t
        t = t * (n-i) // (i+1)
        i += 1
    return i-1, Q(den-40*s, 40*t)


def power(n, p, rnd=True):
    k, gamma = critical(n)
    if not rnd:
        gamma = Q()
    return cdf(n, k, p) + gamma * math.comb(n, k+1) * p**(k+1) * (1-p)**(n-k-1)


def first_true(test, lo, hi):
    """Integer monotone search with certified neighbors."""
    assert not test(lo) and test(hi)
    while hi-lo > 1:
        mid = (lo+hi) // 2
        if test(mid):
            hi = mid
        else:
            lo = mid
    assert not test(hi-1) and test(hi)
    return hi


def q_keep(l):
    return 25*(1-l) / (16+25*(1-l))


def adverse(l, above):
    return q_keep(l) if above else 1-q_keep(l)


def resolution(n, above, rnd):
    def test(i):
        z = power(n, adverse(Q(i, 10**6), above), rnd)
        return z >= TARGET if above else z < TARGET
    i = first_true(test, 0, 10**6)
    return [str(Q(k, 10**6)) for k in (i-1, i)]


def log_bounds(x):
    """Rational lower and upper bounds by the atanh series."""
    z, n = Q(x-1, x+1), 256
    a = 2*sum(z**(2*j+1) / (2*j+1) for j in range(n))
    return a, a + 2*z**(2*n+1) / ((2*n+1)*(1-z*z))


def hoeffding_count(p):
    a, b = log_bounds(40), log_bounds(20)

    def enough(n, i):
        d = 2*n*(HALF-p)**2 - a[i] - b[i]
        return d > 0 and d*d >= 4*a[i]*b[i]

    m = first_true(lambda n: enough(n, 1), 1, 10000)
    assert not enough(m-1, 0)
    return m


def direction(above):
    l = HALF if above else Q(1, 4)
    p = adverse(l, above)
    # The randomized envelope is monotone by ignoring the last mark.
    mr = first_true(lambda n: power(n, p) >= TARGET, 1, 4096)
    m = mr
    while power(m, p, False) < TARGET:
        m += 1
    k, gamma = critical(m)
    assert (mr, m, k) == ((858, 865, 403) if above else (2071, 2085, 997))
    assert cdf(m, k, HALF) <= Q(1, 40) < cdf(m, k+1, HALF)
    assert power(m, HALF) == Q(1, 40)
    md = Q(32, 205) if above else Q(139, 410)
    nstar = first_true(lambda x: cdf(x, m-1, md) <= 1-TARGET, m-1, 7500)
    assert nstar == (5829 if above else 6331)
    fail_cap = cdf(N, m-1, md)
    early = Q() if above else cdf(865, 403, q_keep(l))
    lower = power(m, p, False) - fail_cap - early
    assert lower > (Q(9505, 10000) if above else Q(9001, 10000))
    return dict(
        alternative=str(l), adverse_probability=str(p),
        randomized_min_marks=mr,
        randomized_power_previous=decimal(power(mr-1, p)),
        randomized_power_at_min=decimal(power(mr, p)),
        deterministic_min_marks=m, cutoff=k, null_tail=decimal(cdf(m, k, HALF)),
        randomized_extra_coin_at_next_count=decimal(gamma),
        deterministic_mark_power=decimal(power(m, p, False)),
        lambda_at_95pct_mark_power_deterministic=resolution(m, above, False),
        lambda_at_95pct_mark_power_best_randomized=resolution(m, above, True),
        hoeffding_sufficient_marks=hoeffding_count(p),
        informative_rate_floor=str(md), min_cap_for_95pct_availability=nstar,
        shortage_at_min=decimal(cdf(nstar, m-1, md)),
        shortage_one_fewer=decimal(cdf(nstar-1, m-1, md)),
        shortage_bound_at_design_cap=decimal(fail_cap),
        early_opposite_bound=decimal(early), capped_power_lower=decimal(lower))


def marginal(s, p):
    return 1-s, s*(1-p), s*p


PI = marginal(Q(3,4), Q(1,8))


def matrix(pi, l):
    return tuple((1-l)*pi[i]*pi[j]+(l*pi[i] if i == j else 0)
                 for i, j in product(range(3), repeat=2))


def off(tab):
    return sum(z for i, z in enumerate(tab) if i % 4)


def blend(items):
    items = list(items)
    assert sum(w for w, _ in items) == 1
    return tuple(sum(w*t[i] for w, t in items) for i in range(9))


def two(mu, upper, variance):
    assert 0 <= variance < mu*(upper-mu)
    a = (mu + variance/(upper-mu))/2
    b = variance/a
    ans = [(mu-a, b/(a+b)), (mu+b, a/(a+b))]
    assert all(0 < x < upper and 0 <= w <= 1 for x, w in ans)
    assert sum(w*x for x, w in ans) == mu
    assert sum(w*x*x for x, w in ans) == mu*mu + variance
    return ans


def radial(r, l):
    """Complete kept table for a concrete, interior 2-by-2 mixture."""
    assert 0 <= r < THETA
    result = blend((u*v, matrix(marginal(s,p), l))
                   for s,u in two(Q(3,4), Q(1), 3*r/16)
                   for p,v in two(Q(1,8), HALF, 7*r/(16*(3+r))))
    assert result == matrix(PI, l+(1-l)*r)
    return result


def witnesses():
    low, high = Q(1,3), HALF
    assert radial(Q(1,4), low) == radial(Q(), high)
    assert radial(Q(1,4), Q()) != radial(Q(), Q())
    assert radial(Q(1,10), low) == radial(Q(), Q(2,5))
    assert radial(Q(1,10), Q()) == radial(Q(), Q(1,10))

    def groups(l, h):
        return blend([(HALF, radial(Q(), l)), (HALF, radial(Q(1,9), h))])

    gl = Q(7,12), Q(1,8)
    gh = Q(1,36), Q(3,4)
    nominal = Q(25,68)
    t = groups(*gl)
    assert t == groups(*gh) == groups(nominal, nominal)
    assert sum(gl)/2 < THETA < sum(gh)/2
    assert 1 - off(t)/off(groups(Q(), Q())) == nominal
    # Same disagreement and both margins; not a contraction of reset off-diagonals.
    k = matrix(PI, HALF)
    z = tuple(x + Q(delta, 256) for x, delta in zip(k, (0,1,-1,-1,0,1,1,-1,0)))
    assert min(z) > 0 and z != k and off(z) == off(k)
    assert all(sum(z[3*i:3*i+3]) == sum(z[i::3]) == PI[i] for i in range(3))
    assert z[1] != z[3]
    instances = 0
    for r in map(lambda i: Q(i,100), range(36)):
        for l in map(lambda i: Q(i,20), range(21)):
            assert off(radial(r, l)) == (1-l)*off(radial(r, Q()))
            instances += 1
    return dict(
        nominal_pi=list(map(str, PI)), diversity=str(off(matrix(PI,Q()))),
        verified_radial_instances=instances,
        no_reset_same_kept_table_true_copy=['1/3', '1/2'],
        imperfect_reset_same_both_tables_true_copy=['1/3', '2/5'],
        two_groups_same_both_tables_means=list(map(str, (sum(gl)/2, sum(gh)/2))),
        observed_diversity_weighted_copy=str(nominal),
        cyclic_perturbation_same_mismatch_and_margins_but_not_copy_model=True)

def heterogeneous():
    # Enumerate the complete session×mark-law calculation, including matches.
    laws = [PI, marginal(Q(1,5), Q(1,11)), marginal(Q(7,8), Q(2,7)),
            marginal(Q(4,5), Q(1,16))]
    count = 0
    for l in (Q(), Q(1,4), THETA, HALF, Q(1)):
        atoms = []
        for pi in laws:
            k, r = matrix(pi, l), matrix(pi, Q())
            km, rm = A*off(k), (1-A)*off(r)
            assert km == q_keep(l)*(km+rm)
            atoms.append((1-km-rm, km, rm))
        # Conditional on any fixed subset of mismatches, check the marks.
        for mask in product((0,1), repeat=len(laws)):
            den = math.prod(a[1]+a[2] if bit else a[0] for a, bit in zip(atoms,mask))
            assert den > 0
            marks = sum(mask)
            hist = [Q()]*(marks+1)
            for outcomes in product(*[(1,2) if b else (0,) for b in mask]):
                mass = math.prod(a[t] for a, t in zip(atoms, outcomes))
                hist[outcomes.count(1)] += mass/den
                count += 1
            for j in range(marks+1):
                assert hist[j] == cdf(marks,j,q_keep(l))-cdf(marks,j-1,q_keep(l))
    return count


def assess(rows):
    """Synthetic decision kernel for a prospective *stopped* stream.

    Tuples are (session_index, first_fault, second_fault, arm).
    Faults 0,1,2 mean DROP,OK,FLIP. No missing field represents dropout.
    A record after predeclared stop is invalid. This is not authentication.
    """
    n = k = m = 0
    answer = None
    for idx, x, y, arm in rows:
        if answer is not None or type(idx) is not int or idx != n+1:
            raise ValueError('bad session sequence')
        if type(x) is not int or type(y) is not int or x not in range(3) or y not in range(3):
            raise ValueError('missing or invalid fault')
        if arm not in ('K','R'):
            raise ValueError('bad arm')
        n += 1
        if x != y:
            m += 1
            k += arm == 'K'
            if m == 865 and k <= 403:
                answer = 'ABOVE'
            if m == 2085:
                answer = 'BELOW' if m-k <= 997 else 'ABSTAIN'
        if n == N and answer is None:
            answer = 'ABSTAIN'
    if answer is None:
        raise ValueError('truncated stream')
    return answer, n, m, k


def boundary_tests():
    def trace(n, k):
        return [(i+1, 0, 1, 'K' if i < k else 'R') for i in range(n)]
    assert assess(trace(865,403))[0] == 'ABOVE'
    assert assess(trace(2085,1088))[0] == 'BELOW'
    assert assess(trace(2085,1087))[0] == 'ABSTAIN'
    assert assess(trace(2085,404))[0] == 'ABSTAIN'
    assert assess((i+1,1,1,'K') for i in range(N))[0] == 'ABSTAIN'
    assert assess(trace(864,403)+[(i+1,1,1,'K') for i in range(864,N-1)]
                  +[(N,0,1,'R')])[0] == 'ABOVE'
    for bad in (trace(866,403), trace(864,403), [(0,1,2,'R')],
                [(1,1,None,'R')], [(1,1,2,'?')], [(1,1,2,'R')]*2):
        try:
            assess(bad)
        except ValueError:
            continue
        raise AssertionError('malformed stream not refused')


def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    for n in range(20):
        for p in (Q(), Q(25,57), HALF, Q(75,139), Q(1)):
            s = Q()
            for k in range(n+1):
                s += math.comb(n,k)*p**k*(1-p)**(n-k)
                assert cdf(n,k,p) == s
    boundary_tests()
    alpha = cdf(865,403,HALF)+cdf(2085,997,HALF)
    assert alpha < Q(487,10000)
    print(json.dumps(dict(
        status='PROSPECTIVE_ONLY', numerical_display='floor to 12 decimals; exact comparisons',
        paid_call_cap=2*N, session_cap=N, physical_rows=0, arm_probability=str(A),
        threshold=str(THETA), equality_wrong_side_union_upper=decimal(alpha),
        independent_heterogeneous_trace_count=heterogeneous(),
        above=direction(True), below=direction(False),
        synthetic_boundary_and_rejection_tests=12,
        table_witnesses=witnesses()), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
