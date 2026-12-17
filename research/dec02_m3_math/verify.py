"""Replay finite integer and curved-read checks with the Python standard library.

Run: python3 -B verify.py
The Decimal checks exercise covered states, including Gaussian guard boundaries.
They neither construct the probabilistic covering list nor integrate its risk.
"""
from bisect import bisect_left
from decimal import Decimal as D, getcontext
from fractions import Fraction
from itertools import product
import json
from math import prod

getcontext().prec = 76
ZERO, ONE, TWO = D(0), D(1), D(2)


def integer_check(radices, weights, divisors):
    tables = [{} for _ in radices]
    for n in product(*(range(b) for b in radices)):
        for i, table in enumerate(tables):
            value = sum((j-i)*w*k for j, (w,k) in enumerate(zip(weights, n)))
            assert value % divisors[i] == 0
            visible = n[:i] + n[i+1:]
            assert table.setdefault(value, visible) == visible
    minimum_gaps = []
    for i, table in enumerate(tables):
        keys = sorted(table)
        assert len(keys) == prod(radices)//radices[i]
        gap = min(b-a for a, b in zip(keys, keys[1:]))
        assert gap >= divisors[i]
        minimum_gaps.append(gap)
    return {"radices": radices, "tuples": prod(radices), "minimum_gaps": minimum_gaps}


def wrap(x, period):
    # Decimal remainder has the sign of x.
    y = x % period
    return y if y >= 0 else y + period


def nearest_pair(query, period, positions, visible_pairs):
    x = wrap(query, period)
    i = bisect_left(positions, x)
    candidates = [(i-1) % len(positions), i % len(positions)]
    def circular_distance(j):
        difference = abs(positions[j]-x)
        return min(difference, period-difference)
    return visible_pairs[min(candidates, key=circular_distance)]


def inverse_F(u):
    s = D("0.25")
    for _ in range(12):
        exp = s.exp()
        s -= (s + exp - u) / (1 + exp)
    return s


def curved_check(exponent):
    r = TWO**(-exponent)
    sigma = r.sqrt()
    guard = sigma*(8*(-r.ln())).sqrt()
    h = guard.sqrt()/8
    period = 8*h
    step = 100*guard
    K = int((h/(64*step)).sqrt())
    x = [step*(8*K+j) for j in range(3)]
    actions = [ZERO, ONE/2, ONE]
    menu = [ZERO, sigma, ONE]
    radius = r/(16*h)
    cloud = [[max(ZERO,q-radius), q, min(ONE,q+radius)] for q in menu]
    limit = TWO.ln()
    # One boundary anchor and one interior anchor, both on the actual u lattice.
    anchors = [ONE, ONE+int(D("0.4")/h)*h]
    tests = 0
    used_wrap_signs = set()
    max_relative_error = ZERO
    for anchor in anchors:
        anchor_s = inverse_F(anchor)
        slope = ONE+anchor_s.exp()
        # Test both ends of the anchor, leaving a strict margin at the right end.
        states_s = [anchor_s, anchor_s + h/(slope*(1+h))]
        coords = [(s, s+s.exp()) for s in states_s]
        tables = []
        for i in range(3):
            j,k = [j for j in range(3) if j != i]
            table = []
            for a,b in product(range(K), repeat=2):
                n = [0,0,0]
                n[j],n[k] = a,b
                U = sum(w*f for w,f in zip(x,n))
                V = sum(am*w*f for am,w,f in zip(actions,x,n))/slope
                table.append((wrap(V-actions[i]*U/slope, period), (a,b)))
            table.sort()
            pos, vis = zip(*table)
            gaps = [p2-p1 for p1,p2 in zip(pos,pos[1:])] + [period+pos[0]-pos[-1]]
            assert min(gaps) > 16*guard
            tables.append((pos,vis))
        for n in product(range(K), repeat=3):
            U = sum(w*f for w,f in zip(x,n))
            V = sum(am*w*f for am,w,f in zip(actions,x,n))/slope
            Z = sum(q*w*f for q,w,f in zip(menu,x,n))
            # Every tuple. Low/high corners get every perturbation sign pattern.
            corner = all(v in (0,K-1) for v in n)
            signs = list(product((-1,1), repeat=3)) if corner else [(-1,1,-1)]
            for eu,ez,ev in signs:
                du,dz,dv = eu*r/32,ez*r/32,ev*guard/16
                wraps = [(0,period/4),(int(limit/(4*period)),period/4)]
                if V>guard:
                    wraps.append((-1,period-V/2))
                for multiple,p_v in wraps:
                    v = p_v+V+dv+multiple*period
                    assert 0 <= v <= limit
                    used_wrap_signs.add((multiple>0)-(multiple<0))
                    for s,u in coords:
                        assert anchor-D("1e-68") <= u < anchor+h
                        z = D("0.45")
                        p_u,p_z = u-U-du,z-Z-dz
                        assert anchor-h <= p_u <= anchor+2*h and -1 <= p_z <= 2
                        for i,q in enumerate(menu):
                            action = actions[i]
                            visible_ids = [j for j in range(3) if j != i]
                            expected = tuple(n[j] for j in visible_ids)
                            for noise in [-guard,guard]:
                                # The entry point is the physical observation at the true s.
                                observation = v-action*s+noise
                                centered = observation-(p_v-action*(anchor_s+(p_u-anchor)/slope))
                                pair = nearest_pair(centered, period, *tables[i])
                                assert pair == expected
                                intercept = p_z-q*p_u + sum((menu[j]-q)*x[j]*nj
                                                            for j,nj in zip(visible_ids,pair))
                                for t in sorted(set(cloud[i])):
                                    assert min(range(3), key=lambda j:abs(t-menu[j])) == i
                                    estimate = max(D(-3), min(ONE, intercept-(t-q)*anchor))
                                    error = abs(estimate-(z-t*u))/r
                                    assert error <= ONE/8 + D("1e-43")
                                    max_relative_error = max(max_relative_error,error)
                                    tests += 1
    return {"r": f"2^-{exponent}", "K": K, "decoded_cases": tests,
            "v_wrap_signs": sorted(used_wrap_signs),
            "max_absolute_error_over_r": format(max_relative_error,".10f")}


def encode_query_smoke():
    """One fixed list, two populated message words and one exception word."""
    r = TWO**-88
    sigma = r.sqrt()
    guard = sigma*(8*(-r.ln())).sqrt()
    h = guard.sqrt()/8
    period = 8*h
    step = 100*guard
    K = int((h/(64*step)).sqrt())
    anchor = ONE+int(D("0.4")/h)*h
    anchor_s = inverse_F(anchor)
    d = ONE+anchor_s.exp()
    queries = [ZERO, sigma, ONE]
    actions = [ZERO, ONE/2, ONE]
    weights = [step*(8*K+j) for j in range(3)]

    def centers(n):
        u = sum(x*nj for x,nj in zip(weights,n))
        v = sum(a*x*nj for a,x,nj in zip(actions,weights,n))/d
        z = sum(q*x*nj for q,x,nj in zip(queries,weights,n))
        return u,v,z

    cube = [centers(n) for n in product(range(K),repeat=3)]
    # This table is fixed before source generation or encoding. Slot 1
    # duplicates slot 0 to exercise the deterministic first-cover tie rule.
    first = (anchor+h/8,D("0.25"),period/7)
    public = [first, first, (anchor+h/4,D("0.70"),period/2)]
    exception = len(public)
    candidate_readouts = []
    for i,(q,a) in enumerate(zip(queries,actions)):
        entries = []
        digit_ranges = [range(1) if j == i else range(K) for j in range(3)]
        for n in product(*digit_ranges):
            u,v,z = centers(n)
            entries.append((wrap(v-a*u/d,period),z-q*u))
        entries.sort()
        candidate_readouts.append(tuple(zip(*entries)))

    def covers(state, base):
        s,v,z = state
        u = s+s.exp()
        if not anchor <= u < anchor+h:
            return False
        pu,pz,pv = base
        for cu,cv,cz in cube:
            if abs(u-pu-cu) > r/32 or abs(z-pz-cz) > r/32:
                continue
            displacement = wrap(v-pv-cv,period)
            if min(displacement,period-displacement) <= guard/16:
                return True
        return False

    def encode(state):
        for i,base in enumerate(public):
            if covers(state,base):
                return i
        return exception

    def decode(word, i, observe):
        if word == exception:
            return ZERO
        pu,pz,pv = public[word]
        q,a = queries[i],actions[i]
        observation = observe(a)
        centered = observation-(pv-a*(anchor_s+(pu-anchor)/d))
        projected_target = nearest_pair(centered,period,*candidate_readouts[i])
        return max(D(-3),min(ONE,pz-q*pu+projected_target))

    # The finite support deliberately contains words 0 and 2. The exceptional
    # state is in the physical box and misses every public translate.
    examples = []
    for word in (0,2):
        pu,pz,pv = public[word]
        for cu,cv,cz in cube:
            for multiple in (0,7):
                # strict interior perturbations avoid classification by Decimal
                # rounding at an exact interval endpoint.
                u = pu+cu-r/64
                state = (inverse_F(u),pv+cv+multiple*period+guard/32,pz+cz+r/64)
                examples.append((state,word))
    examples.append(((inverse_F(anchor+h/3),D("0.15"),D("0.05")),exception))
    assert len({state for state,_ in examples}) == len(examples)
    counts = [0]*(len(public)+1)
    decisions = [encode(state) for state,_ in examples]
    cases = reads = 0
    largest_error = ZERO
    for (state,expected),word in zip(examples,decisions):
        assert expected == word
        counts[word] += 1
        s,v,z = state
        assert ZERO <= s <= TWO.ln() and ZERO <= v <= TWO.ln() and ZERO <= z <= ONE
        if word == 0:
            assert covers(state,public[1])
        for i,q in enumerate(queries):
            for noise in (-guard,guard):
                used_actions = []
                def observe(a):
                    used_actions.append(a)
                    return v-a*s+noise
                estimate = decode(word,i,observe)
                if word == exception:
                    assert estimate == ZERO and not used_actions
                    continue
                assert used_actions == [actions[i]]
                reads += len(used_actions)
                relative_error = abs(estimate-(z-q*(s+s.exp())))/r
                assert relative_error < ONE/16
                largest_error = max(largest_error,relative_error)
                cases += 1
    assert counts == [2*K**3,0,2*K**3,1]
    return {"r":"2^-88", "public_translate_count":len(public), "exception_word":exception,
            "distinct_states":len(examples), "encoded_states_per_word":counts,
            "covered_query_noise_cases":cases,"covered_physical_reads":reads,
            "max_covered_absolute_error_over_r":format(largest_error,".10f")}


def main():
    radix = []
    for k in [2,4,8,15]:
        radix.append(integer_check([k]*3,[8*k+j for j in range(3)],[1]*3))
    crt = []
    for primes in [[3,5],[5,7,11],[5,7,11,13],[7,11,13,17,19]]:
        crt.append(integer_check(primes, [prod(primes)//p for p in primes], primes))
    # epsilon=r^2, B=r^(1/2) up to log powers, h=r^(1/4).
    exponents = {}
    for m in range(2,10):
        log_r_count = 2-Fraction(1,4*(m-1))
        alpha = log_r_count/2
        assert alpha == 1-Fraction(1,8*(m-1))
        exponents[str(m)] = str(alpha)
    assert exponents["3"] == "15/16"
    print(json.dumps({"integer_triple": radix, "integer_crt": crt,
                      "finite_encode_query": encode_query_smoke(),
                      "physical_read": [curved_check(88),curved_check(96)],
                      "fixed_menu_upper_exponents": exponents},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
