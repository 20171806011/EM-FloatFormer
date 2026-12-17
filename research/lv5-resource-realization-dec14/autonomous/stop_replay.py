"""Exact chronological, stopped-risk and compactness boundary checks."""
from fractions import Fraction as F
from itertools import product
import json


def pulse(m, v, t):
    return v ^ int(t % m == 0)


def orbit_clock():
    out, draws = [], 0
    for m in range(2, 21):
        states = set(product(range(2), range(m)))
        signatures = {u: tuple(pulse(m, u[0], u[1]+k) for k in range(m))
                      for u in sorted(states)}
        assert len(set(signatures.values())) == (2 if m == 2 else 2*m)
        for u, v in product(states, repeat=2):
            if u != v:
                assert signatures[u] != signatures[v] or m == 2
        # Enumerate the old BSC law from the uniform physical 2m-cycle.
        # No random seed or phase is supplied to the autonomous decoder.
        reset = tuple(range(2*m))
        for b, t in product(range(2), range(4*m)):
            denom = wrong = 0
            for x in reset:
                truth_old = x//m
                wt = 9 if truth_old == b else 1
                physical = (x+t) % (2*m)
                target = truth_old ^ int(physical % m == x % m)
                guess_clock = pulse(m, b, t)
                id_advance = t % m
                guess_fsm = pulse(m, b, id_advance)
                assert guess_clock == guess_fsm
                denom += wt
                wrong += wt*(guess_fsm != target)
                draws += 1
            assert F(wrong, denom) == F(1,10)
        out.append(dict(period=m, terminal_states=2, clock_states=2,
                        distinct_autonomous_signatures=len(set(signatures.values()))))
    return dict(orbits=out, latent_cells=draws)


def adapted():
    q, low, high = F(1,8), F(1,10), F(3,10)
    base = (1-q)*low + q*high
    assert base == F(1,8)
    value = low
    records = checks = 0
    rows = []
    for t in range(1, 14):
        denom = 8**t
        bad = first = last = 0
        for w in range(2**t):
            seq = [(w >> i)&1 for i in range(t)]
            at = next((i for i,z in enumerate(seq) if z), t-1)
            wt = 7**(t-w.bit_count())
            first += wt*(3 if seq[at] else 1)
            last += wt*(3 if seq[-1] else 1)
            bad += wt*bool(w)
            records += 1
            if seq[at] != max(seq):
                raise AssertionError("stopping-rule negative case")
        value = q*max(high,value)+(1-q)*max(low,value)
        g = high-(high-low)*(1-q)**t
        assert F(first,10*denom) == value == g
        assert F(last,10*denom) == base
        assert F(bad,denom) == 1-(1-q)**t
        checks += 3
        rows.append(dict(horizon=t, fixed=str(base), worst_adapted=str(g),
                         conditional_on_high=str(high)))
    assert high-(high-low)*(1-q)**16 > F(27,100)
    # Outcome of first high (finite a.s.) is Bayes risk d_high, not 1 or .125.
    return dict(checks=checks, first_high_error=str(high), traces=records, rows=rows)


def no_closed_limit():
    finite = 0
    for N in list(range(1, 51))+[128, 255, 1024]:
        q = F(1,4*(N+1))
        risk = 1-(1-q)**N
        assert 0 < q and 0 <= risk <= N*q < F(1,4)
        finite += 1
    witnesses = 0
    for q in [F(1,k) for k in range(1,601)]+[F(1,1000),F(17,1000)]:
        N = -(-q.denominator//q.numerator)
        assert N*q >= 1
        risk = 1-(1-q)**N
        assert risk >= F(1,2) > F(1,4)
        witnesses += 1
    return dict(finite_feasible_checks=finite, positive_rate_counter_horizons=witnesses,
                boundary_rate_is_excluded="0", allowed_prefix_failure="1/4")


def obligations():
    # Deterministic finite-pool illustration. All terminal levels have a
    # perfect candidate, whereas intersection can first fail later.
    m, pool = 9, tuple(tuple(i!=j for j in range(9)) for i in range(9))
    assert all(any(s[j] for s in pool) for j in range(m))
    counts = [sum(all(s[:t]) for s in pool) for t in range(m+1)]
    assert counts == list(range(9,-1,-1))
    risk_values = [tuple(F(int(not x),4) for x in s) for s in pool]
    values = [min(max(s[:t]) for s in risk_values) for t in range(1,m+1)]
    assert values == [F(0)]*(m-1)+[F(1,4)]
    return dict(completed_terminal_level_count=m, feasible_through=counts,
                prefixes=[str(v) for v in values])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization.")
    print(json.dumps(dict(closed_limit=no_closed_limit(), flags=adapted(), phase=orbit_clock(),
                          finite_obligations=obligations()), indent=2, sort_keys=True))
