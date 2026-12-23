"""R201. Python 3.10+, no dependencies, no environment inputs.

stdout is the artifact. For a byte comparison on any platform use
    python audit.py --check
or use a binary subprocess capture as in the manuscript. No Monte Carlo.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, gcd, isqrt
from pathlib import Path
import sys


def require(condition, detail="failed exact check"):
    if not condition:
        raise AssertionError(detail)


def dot(x, a):
    return (x & a).bit_count() & 1


@lru_cache(4096)
def majority(calls, p):
    # A fair tie, including the empty experiment.
    return sum(F((2 * j > calls) * 2 + (2 * j == calls), 2)
               * comb(calls, j) * p**j * (1-p)**(calls-j)
               for j in range(calls + 1))


def allocation(N, Q, q, p):
    """Independent repetition on a public schedule, per nonzero direction."""
    old = [F(0)] * (Q+1)
    costs = [majority(j, p) for j in range(min(q, Q)+1)]
    for _ in range(N):
        old = [min(old[t-j] + costs[j] for j in range(min(q, t)+1))
               for t in range(Q+1)]
    return old[Q]/N


def state_bit(s, b, w, z, replies):
    """A clockless tree. Return an address (int) or (signed output, new state)."""
    if w >= 2:
        if not replies:
            return w
        return b ^ z ^ replies[0], s
    if len(replies) < 2:
        return 1
    updated = replies[0] if replies[0] == replies[1] else s
    return b ^ z ^ (w & updated), updated


def spare_bit(s, b, w, z, replies):
    """Autonomous, deterministic start. Rank the eight equiprobable ordered
    splits using the observed seal sign and reference, then restore both.
    """
    if not replies:
        return w
    if len(replies) == 1:
        return 1
    u, v = replies
    if w == 1 and u != v:
        guess = int(4*b+2*z+u < 3+4*s)
    else:
        guess = u if w else 0
    return b ^ z ^ guess, v


def spare_long(s, b, w, z, replies):
    """Stronger asymmetry for p=1/4, all horizons >=2."""
    if not replies:
        return w
    if len(replies) == 1:
        return 1
    u, v = replies
    if w == 1 and u != v:
        guess = int(4*b+2*z+u < 2+6*s)
    else:
        guess = u if w else 0
    return b ^ z ^ guess, v


def short_balance(s, b, w, z, replies):
    # 7 credits, replenish three at the end of every root.
    # Only one call per credit. Stop on reaching margin two.
    n = len(replies)
    margin = 0
    for value in replies:
        margin += 2*value-1
    if w and n < s and -2 < margin < 2:
        return w
    next_label = s-n+3
    if next_label > 7:
        next_label = 7
    vote = int(margin > 0) if margin else b
    return b ^ z ^ (vote if w else 0), next_label


def menu3(s, b, w, z, replies):
    # Labels 1..6 mean (1,0),(1,1),...,(3,1). 7 is unused.
    if s == 0 and 1 <= w <= 3:
        if not replies:
            return w
        s = 2*w - 1 + replies[0]
    if not w:
        guess = 0
    elif s and (s+1)//2 == w:
        guess = (s-1) % 2
    else:
        guess = b  # b is independent of the row value
    return b ^ z ^ guess, s


def two_counters(s, b, w, z, replies):
    # Triangular numbering packs (next coordinate, partial law,
    # #draws, #ones) into 45+90 states. Four final states follow.
    if s >= 135:
        return b ^ z ^ dot(w, s-135), s
    block, local = divmod(s, 45)
    t = 0
    while (t+1)*(t+2)//2 <= local:
        t += 1
    if not replies:
        return 1 if block == 0 else 2
    count = local - t*(t+1)//2 + replies[0]
    if t < 8:
        new = block*45 + (t+1)*(t+2)//2 + count
    elif block == 0:
        new = 45*(1 + int(count >= 5))
    else:
        new = 135 + block-1 + 2*int(count >= 5)
    return b ^ z ^ (b if w else 0), new


def replay(policy, k, N, Q, q, W, p, init, mode="fresh"):
    """Enumerate literal b,w,Z, replies and transitions at every reachable state.

    Only the five arguments of the policy (state plus current-root data) are
    visible inside it. No access to truth, time, frontier masses or cost ledger.
    The observer merges equal states, keeping the largest reachable spend at
    each one. All future paths there are legal continuations of that maximum.
    """
    require(mode in ("fresh", "reuse", "fair", "bad_reference"))
    require(policy.__closure__ is None)
    require(not (set(policy.__code__.co_names) - {"len", "int", "divmod", "dot"}))
    require(sum(init.values()) == 1 and min(init.values()) > 0)
    M = 1 << k
    seen = set()
    high = 0
    max_first = 0
    risks = []

    def check(s):
        require(type(s) is int and 0 <= s < (1 << W), s)
        seen.add(s)

    for theta in range(M):
        @lru_cache(None)
        def kernel(s):
            check(s)
            row = defaultdict(F)
            loss = F(0)
            for b, w, z in product(range(2), range(M), range(2)):
                truth = b ^ z ^ dot(theta, w)
                refs = (0, 1) if mode == "bad_reference" else (z,)
                # The stack and weights are the evaluator's probability space.
                for ref in refs:
                    stack = [((), F(1, 4*M*len(refs)), None)]
                    while stack:
                        y, mass, first_flip = stack.pop()
                        action = policy(s, b, w, ref, y)
                        if type(action) is int:
                            require(0 <= action < M and len(y) < q)
                            rate = F(1, 2) if mode == "fair" else p
                            if mode == "reuse" and y:
                                rate = F(first_flip)
                            for flip, prob in ((0, 1-rate), (1, rate)):
                                if prob:
                                    reply = dot(action, theta) ^ flip
                                    stack.append((y + (reply,), mass*prob,
                                                  first_flip if y else flip))
                        else:
                            answer, dst = action
                            check(dst)
                            require(answer in (0, 1))
                            row[dst, len(y)] += mass
                            loss += mass*(answer != truth)
            require(sum(row.values()) == 1)
            return row, loss

        mu = dict(init)
        costs = {s: 0 for s in mu}
        errors = F(0)
        for i in range(N):
            nxt, expense = defaultdict(F), {}
            for s, prob in mu.items():
                row, risk = kernel(s)
                errors += prob*risk
                for (dst, calls), weight in row.items():
                    nxt[dst] += prob*weight
                    expense[dst] = max(expense.get(dst, 0), costs[s]+calls)
                    if i == 0:
                        max_first = max(max_first, calls)
            require(sum(nxt.values()) == 1 and min(nxt.values()) > 0)
            high = max(high, max(expense.values()))
            require(high <= Q, (policy.__name__, i, high, Q))
            mu, costs = nxt, expense
        risks.append(errors/N)
        kernel.cache_clear()
    return dict(k=k, N=N, Q=Q, q=q, W=W, p=p, controller=policy.__name__,
                init={str(s): mass for s, mass in init.items()}, noise=mode,
                first_max=max_first, path_max=high, reachable=len(seen),
                min_label=min(seen), max_label=max(seen), risks=risks,
                worst=max(risks))


def partitions(k):
    """Unrestricted one-bit encoder of the TRUE law, optimal decoder for each cell."""
    M = 1 << k
    best = F(1)
    hist = defaultdict(int)
    for mask in range(1 << M):
        errors = 0
        for s, w in product(range(2), range(M)):
            labels = [dot(t, w) for t in range(M) if (mask >> t) & 1 == s]
            ones = sum(labels)
            errors += min(ones, len(labels)-ones)
        risk = F(errors, M*M)
        hist[str(risk)] += 1
        best = min(risk, best)
    return best, dict(hist)


def bit_formula(k, N, p, initial_error):
    r = 2*p*(1-p)
    M = 1 << k
    stationary = p*p/(1-r)
    u = 1 - 2*(1-r)/M
    return (((M-2)*p+stationary)/M +
            (initial_error-stationary)*r*(1-u**N)/(2*(1-r)*N))


def fixtures():
    p = F(1, 4)
    a, hist = partitions(2)
    b = F(3, 4)*majority(2, p)
    require(a == b == F(3, 16))
    cases = []
    for k, n, prob, start in [(2, 1, p, F(0)), (2, 2, p, F(0)),
                              (2, 2, p, F(1, 2)), (2, 6, p, F(0)),
                              (2, 7, p, F(0)), (2, 8, p, F(0)),
                              (4, 64, F(1, 3), F(0))]:
        init = {0: 1-start}
        if start:
            init[1] = start
        c = replay(state_bit, k, n, 2*n, 2, 1, prob, init)
        for t, error in enumerate(c["risks"]):
            require(error == bit_formula(k, n, prob, 1-start if t & 1 else start))
        require(c["path_max"] == 2*n and c["reachable"] == 2)
        c["B"] = (1-F(1, 1 << k))*prob
        c["A_lower"] = a if k == 2 else F(11, 32)
        if k == 4:
            # d/2 - sqrt((M-1)(2^W-1))/(2M) >= 11/32 > 5/16.
            require(c["worst"] < c["B"] <= c["A_lower"])
        else:
            require((c["worst"] < min(a, b)) == (n >= 7 or bool(start)))
        cases.append(c)
    require(cases[2]["worst"] == F(93, 512))
    require(cases[5]["worst"] == F(25022900109, 137438953472))
    controls = {}
    for mode, expected in (("reuse", b), ("bad_reference", F(1, 2))):
        c = replay(state_bit, 2, 8, 16, 2, 1, p, {0: F(1)}, mode)
        require(all(v == expected for v in c["risks"]))
        controls[mode] = c["worst"]
    decoy = replay(state_bit, 2, 8, 16, 2, 1, p, {0: F(1)}, "fair")
    require(sum(decoy["risks"])/4 == F(3, 8))
    require(decoy["worst"] == bit_formula(2, 8, F(1, 2), 1) > F(3, 8))
    neutral = replay(state_bit, 2, 8, 16, 2, 1, p,
                     {0: F(1, 2), 1: F(1, 2)}, "fair")
    require(neutral["risks"] == [F(3, 8)]*4)
    controls.update(fair_initial_zero=decoy["risks"],
                    fair_initial_random=neutral["worst"])

    menu = replay(menu3, 4, 15, 1, 1, 3, p, {0: F(1)})
    m, n, M = 3, 15, 16
    value = F(n, M) + F(m-1, m)*(1-F(M-m, M)**n)
    predicted = F(15, 32) - (1-2*p)*value/(2*n)
    require(predicted == F(5101760499795024669, 11529215046068469760))
    require(menu["risks"] == [predicted]*16 and menu["path_max"] == 1)
    menu["A"] = F(15, 32) - (1-2*p)/(2*M)
    menu["B_public"] = F(15, 16)*allocation(15, 1, 1, p)
    menu["B_auto"] = F(15, 32)
    require(predicted < menu["A"] == menu["B_public"] == F(29, 64))

    cold = replay(two_counters, 2, 256, 18, 1, 8, p, {0: F(1)})
    e = majority(9, p)
    warm = (1-(1-e)**2)/2
    predicted = (18*F(3, 8)+238*warm)/256
    require(warm == F(1640002903, 34359738368))
    require(predicted == F(311124462449, 4398046511104))
    require(cold["risks"] == [predicted]*4 and cold["reachable"] == 139)
    require(cold["path_max"] == 18 and cold["max_label"] == 138)
    cold["W_below_k_lower"] = a - F(18, 512)
    cold["B_public"] = F(3, 4)*allocation(256, 18, 1, p)
    cold["warm_coordinate"] = warm
    require(predicted < cold["W_below_k_lower"] == F(39, 256))
    require(cold["B_public"] == F(741, 2048))
    reservoir = replay(short_balance, 4, 16, 52, 7, 3, p, {7: F(1)})
    target = F(159518433057094949910106056319735377945, 1 << 130)
    require(reservoir["risks"] == [target]*16 and reservoir["path_max"] == 52)
    require(reservoir["first_max"] == 7 and reservoir["reachable"] == 5)
    reservoir["A_prior_floor"] = F(3, 16)
    reservoir["B_public"] = F(15, 16)*allocation(16, 52, 7, p)
    require(target < reservoir["B_public"] == F(9195, 65536) < F(3, 16))
    spare = []
    for k in (2, 3, 4):
        m = 1 << k
        for prob in (F(1, 4), F(1, 3), F(49, 100)):
            record = replay(spare_bit, k, 2, 4, 2, 1, prob, {0: F(1)})
            tie = 2*prob*(1-prob)
            gap = 1-2*prob
            base = F(m-1, m)*prob
            gain = tie*gap/(8*m)
            require(record["risks"] == [base-gain]*m)
            require(record["path_max"] == 4 and record["reachable"] == 2)
            a_signal = 1-2*majority(4, prob)
            require(a_signal**2 < (m-1)*gap**2)
            record.update(B=base, strict_A_over_B=True, improvement=gain)
            spare.append(record)
    require(spare[0]["worst"] == F(93, 512))
    for n in (2, 3, 8, 64):
        record = replay(spare_long, 2, n, 2*n, 2, 1, p, {0: F(1)})
        factors = [F(1, 2)-F(3, 8)*F(n-1, n), -F(1, 2)+F(9, 8)*F(n-1, n)]
        target = [F(3, 16)-F(3, 64)*factors[t & 1] for t in range(4)]
        require(record["risks"] == target and record["worst"] < b)
        spare.append(record)
    return dict(oracle_one_bit_k2=hist, one_bit=cases, decoys=controls,
                spare=spare, one_call=menu, global_cold=cold, credits=reservoir)


@lru_cache(8192)
def split(weights, row, p):
    # Unnormalised integer posterior masses. Divide children by denominator.
    a, d = p.numerator, p.denominator
    return tuple(tuple(m*(a if dot(row, j) != y else d-a)
                       for j, m in enumerate(weights)) for y in range(2))


def stop_loss(weights, w):
    n = sum(c for t, c in enumerate(weights) if dot(t, w))
    return min(n, sum(weights)-n)


def bsc_test(weights, w, p, q):
    # Two simple hypotheses only. Compare with unrestricted adaptive-row DP.
    a = sum(c for t, c in enumerate(weights) if dot(t, w))
    b = sum(weights)-a
    return sum(comb(q, j)*min(a*p**j*(1-p)**(q-j), b*p**(q-j)*(1-p)**j)
               for j in range(q+1))


def solver(k, p, q):
    """Exact full-history Bayes benchmark. Cache keys include all time and budget.

    The cost function is homogeneous in the weights. Integer rescaling avoids
    posterior rounding. A query can be useful to a future root even when w=0.
    """
    M = 1 << k
    d = p.denominator

    @lru_cache(None)
    def stage(mass, n, t):
        if n == 0:
            return F(0)
        factor = gcd(*mass)
        if factor > 1:
            return factor*stage(tuple(m//factor for m in mass), n, t)
        return sum(tree(mass, w, min(q, t), n, t) for w in range(M))/M

    @lru_cache(None)
    def tree(mass, w, left, n, t):
        best = F(stop_loss(mass, w)) + stage(mass, n-1, t)
        if left:
            for row in range(M):  # includes a deliberately useless setting
                cost = sum(tree(x, w, left-1, n, t-1) for x in split(mass, row, p))/d
                best = min(best, cost)
        return best

    @lru_cache(None)
    def identify(mass, t):
        if not t:
            return F(max(mass))
        return max(sum(identify(x, t-1) for x in split(mass, row, p))/d
                   for row in range(M))

    return stage, tree, identify


def sphere_success(k, n, p):
    """Fractional filling of the 2^(n-k) most probable noise words."""
    left = F(2**n, 2**k)
    success = F(0)
    for j in range(n+1):
        used = min(left, comb(n, j))
        success += used*p**j*(1-p)**(n-j)
        left -= used
        if not left:
            break
    require(not left and 0 < success <= 1)
    return success


@lru_cache(None)
def log_lo(x):
    """Rational lower enclosure of ln(x) for x>=1 by positive series."""
    x = F(x)
    require(x >= 1)
    n = 0
    while x > 2:
        x /= 2
        n += 1
    y = (x-1)/(x+1)
    return (n*log_lo(F(2)) if n else F(0)) + 2*sum(y**j/j for j in range(1, 42, 2))


@lru_cache(None)
def cap_tape(k, n, p):
    """Exact capped masses (12aq) and their second moment (12aq1).
    D and rho include the fractional last Hamming shell.
    """
    volume = F(1 << n, 1 << k)
    bins = [comb(n, j) for j in range(n+1)]
    m = 0
    size = bins[0]
    while size < volume:
        m += 1
        size += bins[m]
    weights = [p**j*(1-p)**(n-j) for j in range(n+1)]
    cut = weights[m]
    caps = [min(x, cut) for x in weights]
    z = sum(j*x for j, x in zip(bins, caps))
    r = z-volume*cut
    s2 = volume*sum(j*x*x for j, x in zip(bins, caps))
    require(s2 <= z*volume*cut < z*z)
    require(1-r == sphere_success(k, n, p))
    return m, r, z, s2, caps


def finite_shell_window(k, n):
    """n positions, p=1/4. Ratio to the exact sphere error for (12au).
    Integer calculations retain all lattice ties even on large words.
    """
    vol = 1 << (n-k)
    total = 1 << (2*n)
    size = square = covered = ran = m = 0
    b, w = 1, 3**n
    while size+b < vol:
        size += b
        ran += b*w*size
        covered += b*w
        b = b*(n-m)//(m+1)
        w //= 3
        m += 1
    z = total-covered+size*w
    risk = z-vol*w
    ran += (total-covered)*vol
    square = size*w*w
    j = m
    bb, ww = b, w
    while j <= n:
        square += bb*ww*ww
        bb = bb*(n-j)//(j+1)
        ww //= 3
        j += 1
    floor = isqrt(vol*square)
    require(floor**2 <= vol*square < (floor+1)**2)
    # Conservative even on integer roots.
    lo = F(z-floor-1, 2*risk)
    hi = F(ran, 2*vol*risk)
    require(0 <= lo <= hi)
    if m and 3*m*m < (n-m)**2:
        cap = risk+b*w*(1 + F(3*m*(n-m), (n-m)**2-3*m*m))
        require(F(ran, vol) <= cap)

    def out(x):
        return (10**9*x.numerator)//x.denominator

    return dict(k=k, n=n, m=m, risk_in_billionths=out(F(risk, total)),
                over_sphere_low=out(lo), over_sphere_high=out(hi)+1,
                cap_over_sphere=out(F(z, risk)))


def cap_prefix_case(k, n, u):
    """Test (12as) at p=1/4 with a strictly smaller density threshold
    and a stricter probability ceiling. Sum exactly over the suffix
    using its two binomial partial sums.
    """
    volume = 1 << (n-k)
    size = m = 0
    covered = 0
    b, w = 1, 3**n
    while size+b < volume:
        size += b
        covered += w*b
        b, w = b*(n-m)//(m+1), w//3
        m += 1
    z = (1 << (2*n))-covered+size*w
    gap = F(m, n)-F(1, 4)
    length = u//2
    require(gap > 0 and u*gap*gap >= 96 and u < n)
    level = length*gap**2/16
    a = -(-level.numerator//level.denominator)
    scale = 3**a
    ceil = 3**((a+1)//2)
    # With j flips in the prefix, all suffix terms through i=m-j
    # are capped. Handle also a cap before 0 or after the last shell.
    size = 0
    tail = 4**length
    i, count, wt = -1, 1, 3**length
    c = known = 1
    total = exc = bad = 0
    last = 0
    for j in range(n-length, -1, -1):
        while i < min(length, m-j):
            i += 1
            size += count
            tail -= count*wt
            count = count*(length-i)//(i+1)
            wt //= 3
        d = size*w+known*tail
        total += c*d
        if d*scale > known << (2*length):
            exc += c*d
            bad += 1
            last = j
        known *= 3
        c = c*j//(n-length-j+1)
    require(total == z and 0 < exc < z and exc*ceil <= 2*z)
    exponent = z.bit_length()-exc.bit_length()
    if exc << exponent > z:
        exponent -= 1
    require(exc << exponent <= z < exc << (exponent+1))
    return dict(k=k, n=n, u=u, radius=m, first_charged=last,
                charged_shells=bad, lower_density=F(1, scale),
                upper_exception=F(2, ceil), negative_log2_exception_floor=exponent)


def cap_shell_stress():
    tests = kernels = strict = first = active = 0
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        for n in range(1, 11):
            for k in range(1, n+3):
                m, rho, z, s2, weights = cap_tape(k, n, p)
                eps = 1-rho/z
                tests += 1
                strict += s2 < eps*z*z
                # Reconstruct every possible next-bit conditional law
                # by backward summation, merging prefixes of equal weight.
                for i in range(n, 0, -1):
                    shorter = []
                    for x, y in zip(weights, weights[1:]):
                        require(p*(x+y) <= y <= x)
                        kernels += 1
                        shorter.append(x+y)
                    weights = shorter
                require(weights == [z])

                # Verify the exact second moment bound by an independent
                # adaptive assignment of input parities on every word.
                if n <= 5 and k <= 3:
                    M = 1 << k
                    arrays = [[] for _ in range(1 << n)]
                    caps = cap_tape(k, n, p)[4]
                    for t in range(M):
                        dist = Counter()
                        for word in range(1 << n):
                            out = 0
                            for j in range(n):
                                a = (out+j*3+1) % M
                                out |= (dot(t, a) ^ ((word >> j) & 1)) << j
                            dist[out] += caps[word.bit_count()]
                        require(len(dist) == (1 << n))
                        for y, wt in dist.items():
                            arrays[y].append(wt)
                    bias = sum(abs(sum((-1)**dot(t, v)*wt for t, wt in enumerate(col)))
                               for v in range(M) for col in arrays)/(M*M)
                    require(bias*bias <= s2)
                    active += 1

                # Finite high-rate geometric comparison with the exact RCU sum.
                if m > 0 and m*m*(1-p) < p*(n-m)**2:
                    size = 0
                    union = F(0)
                    for j in range(n+1):
                        count = comb(n, j)
                        size += count
                        union += count*p**j*(1-p)**(n-j)*min(1, F(size << k, 1 << n))
                    bm = comb(n, m)*p**m*(1-p)**(n-m)
                    a = F(m, n-m)
                    cap = rho+bm*(1+a*(1-p)/(p-a*a*(1-p)))
                    require(rho <= union <= cap)
                    first += 1

    prefixes = [cap_prefix_case(*x) for x in ((1, 4095, 1600), (1, 4095, 3200),
                                               (1, 4095, 4094), (768, 12288, 12280))]
    windows = [finite_shell_window(k, n) for k, n in
               ((144, 1024), (170, 1024), (190, 1024), (1820, 10000), (1600, 10000))]
    z = windows[-1]
    require(z["m"] == 2695 and z["risk_in_billionths"] == 4148)
    require(z["over_sphere_low"] >= 474870000 and z["over_sphere_high"] <= 589880000)
    require(z["cap_over_sphere"] < 1064000000)
    # Both clocks, k=1600, T=10000. The first upper bound uses the
    # code on the first root. The second pays the full early loss.
    costs = []
    for q, n, warmups in ((10000, 10**10, 0), (1, 10**12, 9999)):
        # ln 2 < .7 and C < .1888 at this crossover.
        charge = F(1064, 1000)*sqrt_up(F(7*1888*10000, 10*10000*2*n))
        lower = F(4148, 10**9)*(F(47487, 100000)-charge)
        upper = F(4149, 10**9)*F(58988, 100000)+F(warmups, 2*n)
        require(lower > F(1968, 10**9) and upper < F(2448+5*(q == 1), 10**9))
        costs.append(dict(q=q, N=n, lower=lower, upper=upper))
    return dict(shells=tests, conditional_kernels=kernels, strict_second_moment=strict,
                adaptive_arrays=active, geometric_sums=first, large_prefixes=prefixes,
                global_only_windows=windows, risk_certificates=costs)


def check_sequential(risk, eta, T, N, p):
    # Certify ln(8R/eta) + (1-2p) T ln((1-p)/p)/(eta N) >= 0.
    if eta and 8*risk < eta:
        x = eta/(8*risk)
        # After reduction y<=1/3. Omitted series < 3*(1/3)^43 per term.
        scale = x.numerator.bit_length()+1
        rhs_hi = log_lo(x) + F(3*scale, 3**43)
        lhs_lo = (1-2*p)*T*log_lo((1-p)/p)/(eta*N)
        require(lhs_lo >= rhs_hi, (risk, eta, T, N, p))
        return 1
    return 0


@lru_cache(None)
def test_envelope(h, p):
    """All stopped direct trees at small h. Drop only points above the hull."""
    @lru_cache(None)
    def rec(a, b, j):
        pts = {(F(0), F(min(a, b)))}
        if j:
            for (c0, l0), (c1, l1) in product(rec(a*(1-p), b*p, j-1),
                                              rec(a*p, b*(1-p), j-1)):
                pts.add((c0+c1+a+b, l0+l1))
        hull = []
        for c, l in sorted(pts):
            if hull and hull[-1][1] <= l:
                continue
            while len(hull) >= 2:
                (x, y), (u, v) = hull[-2:]
                if (v-y)*(c-u) < (l-v)*(u-x):
                    break
                hull.pop()
            hull.append((c, l))
        return tuple(hull)
    out = rec(F(1, 2), F(1, 2), h)
    require(out[0] == (F(0), F(1, 2)) and out[-1][1] == majority(h, p))
    return out


def phi(h, c, p):
    hull = test_envelope(h, p)
    for (x, y), (u, v) in zip(hull, hull[1:]):
        if c <= u:
            return y+(v-y)*(c-x)/(u-x)
    return hull[-1][1]


def sqrt_up(x):
    den = 2**48
    # Round towards larger square root, hence a slightly weaker lower bound.
    a = isqrt((x.numerator*den**2)//x.denominator)
    if F(a*a, den*den) < x:
        a += 1
    require(F(a*a, den*den) >= x)
    return F(a, den)


def envelope_checks():
    p = F(1, 4)
    cases = 0
    for h in (1, 3, 5, 7, 9):
        for t in range(1, 33):
            for a in range(t+1):
                m = F(min(a, t-a), t)
                err = bsc_test((a, t-a), 1, p, h)/t
                require(err >= 4*m*(1-m)*majority(h, p))
                cases += 1
    even = bsc_test((1, 2), 1, p, 2)/3
    require(even == F(3, 16) < F(8, 9)*majority(2, p))
    return dict(odd_cap_priors=cases, even_cap_test=even,
                even_wrong_lower=F(8, 9)*majority(2, p),
                fair_curves={str(h): test_envelope(h, p) for h in range(1, 6)})


def bounds(k, N, T, q, p, risk, W=None):
    d = 1-F(1, 1 << k)
    cap = F(1) if W is None else min(1, F(1 << W, 1 << k))
    deficits = [1-min(cap, sphere_success(k, min(i*q, T), p)) for i in range(N)]
    eta = sum(deficits)/N
    h = min(q, T)
    slices = sum((weak_slice(k, min(T, i*q), p) for i in range(N)), F(0))
    require(slices*majority(h, p) <= N*risk, ("capacity slice", k, N, T, h))
    lb = max(d*majority(T, p), d*majority(h, p)/N,
             eta*majority(h, p)/2, eta/4-F(T, 2*N))
    # Apply arbitrary call truncations, then guess fairly on overflow.
    for j in range(h):
        lb = max(lb, eta*majority(j, p)/2-F(T, 2*N*(j+1)))
    if h <= 5:
        b = sum(max(F(3, 4)*(1-cap), d-sqrt_up(d*(d-z))) for z in deficits)/N
        if b > 0:
            require(b*phi(h, F(T, N)/b, p) <= risk, ("stopped", h, b, risk))
    if p == F(1, 4) and h % 2:
        require(eta*majority(h, p) <= risk, ("odd cap", h, eta, risk))
    require(lb <= risk, (k, N, T, q, p, risk, lb, W))
    return lb, check_sequential(risk, eta, T, N, p)


def dp_audit():
    reported = []
    prim_tests = dp_tests = whole = transfer = kl = 0
    channel_points = (F(1, 4), F(1, 3), F(49, 100))
    for k, q, max_n, call_limit in ((1, 1, 5, 5), (1, 3, 3, 6),
                                    (2, 0, 3, 0), (2, 1, 4, 4),
                                    (2, 2, 3, 5), (2, 3, 2, 4),
                                    (3, 1, 2, 2), (3, 2, 2, 3)):
        M = 1 << k
        prior = (1,)*M
        d = F(M-1, M)
        saved = {}
        for p in channel_points:
            stage, tree, identify = solver(k, p, q)
            if k <= 2 and q > 0:
                for mass in product(range(3), repeat=M):
                    if not sum(mass):
                        continue
                    for w in range(M):
                        targeted = bsc_test(mass, w, p, q)
                        optimal = tree(mass, w, q, 1, q)
                        require(optimal == targeted, (p, q, mass, w))
                        require(optimal >= 2*majority(q, p)*stop_loss(mass, w))
                        prim_tests += 1
            for t in range(min(call_limit, 4)+1):
                acq = identify(prior, t)/M
                require(acq <= sphere_success(k, t, p))
                if t <= k:
                    require(acq == sphere_success(k, t, p))
                whole += 1
            for n in range(1, max_n+1):
                for T in range(min(n*q, call_limit)+1):
                    risk = stage(prior, n, T)/(n*M)
                    upper = d*allocation(n, T, q, p)
                    lower, certified = bounds(k, n, T, q, p, risk)
                    if T:
                        _, rho, z, s2, _ = cap_tape(k, T, p)
                        v = max(F(0), 1-sqrt_up(s2)/z)
                        require(risk >= z*v*majority(min(q, T), p))
                        require(risk >= z*(v-sqrt_up(2*(1-2*p)**2*T/n))/2)
                        require(risk >= rho*majority(min(q, T), p)/2)
                    kl += certified
                    require(risk <= upper <= d*majority(T//n, p))
                    if n == 1:
                        require(risk == d*majority(T, p))
                    if T == 1:
                        v = F(n, M)+F(M-2, M-1)*(1-F(1, M)**n)
                        require(risk == d/2 - (1-2*p)*v/(2*n))
                    if T >= 1:
                        require(risk <= saved[n, T-1, p])
                    for pp in channel_points:
                        if (n, T, pp) in saved:
                            other = saved[n, T, pp]
                            require(other <= risk)
                            require(other*(1+(p-pp)**2/(pp*(1-pp)))**T >= risk**2)
                            transfer += 1
                    saved[n, T, p] = risk
                    if p == F(1, 4) and n == max_n and T == call_limit:
                        reported.append(dict(k=k, N=n, T=T, q=q, p=p, cut=lower,
                                             full_history=risk, independent=upper))
                    dp_tests += 1
            stage.cache_clear()
            tree.cache_clear()
            identify.cache_clear()
    # Force evaluation of the logarithm enclosure when the exponential is tiny.
    for h in (9, 31, 127, 255):
        p = F(1, 4)
        risk = F(3, 4)*majority(h, p)
        _, certified = bounds(2, 4, 4*h, h, p, risk, 0)
        require(certified == 1)
        kl += certified
    return dict(full_history_cases=dp_tests, posterior_tests=prim_tests,
                sphere_tests=whole, measure_change_tests=transfer,
                nontrivial_log_certificates=kl, examples=reported)


def one_bit_bayes():
    """Two roots, k=q=2, one bit, public index, p=1/4, Q=4.

    Enumerate the first binary query trees and all 16 leaf-to-bit maps.
    On root two the most extreme posterior odds are 9. Hence 2 agreeing
    replies can be followed, with MAP on a tie. Dualize the three absolute
    Walsh correlations of the saved bit to separate the four first-root w's.
    """
    p = F(1, 4)
    tie = 2*p*(1-p)
    signs = list(product((-1, 1), repeat=3))
    impulses = [[sum(s[w-1]*(-1)**dot(t, w) for w in range(1, 4))
                 for t in range(4)] for s in signs]
    # Scale each conditional two-root sum by 64 * 64.
    best = [[10**9]*4 for _ in signs]
    count = 0
    for a, left, right in product(range(4), repeat=3):
        lo, hi = split((1,)*4, a, p)
        leaves = split(lo, left, p) + split(hi, right, p)
        losses = [sum(stop_loss(x, w) for x in leaves) for w in range(4)]
        for mask in range(16):
            ys = [sum(x[t] for j, x in enumerate(leaves) if mask >> j & 1)
                  for t in range(4)]
            require(max(ys) <= 9*min(ys))
            require(max(16-v for v in ys) <= 9*min(16-v for v in ys))
            for j, f in enumerate(impulses):
                corr = sum((2*y-16)*a0 for y, a0 in zip(ys, f))
                for w in range(4):
                    # root 2 base loss 3/16, gain (tie/8) * corr/64
                    b = 64*losses[w]+768-3*corr
                    best[j][w] = min(best[j][w], b)
            count += 1
    require(tie/8 == F(3, 64))
    opt = F(min(map(sum, best)), 4096*4*2)
    require(opt == F(177, 1024), opt)
    # An unrestricted-Bayes lower for W=1 cannot exceed the autonomous rule.
    require(opt < F(93, 512) < F(3, 16))
    return dict(first_trees_with_maps=count, dual_signs=len(signs),
                public_one_bit_bayes=opt)


def transition_stress():
    """Width two, one query per root. Enumerate public transition layers.

    Each row may map a fresh direct observation to 0,1,identity or complement.
    The two probabilities per pair are scaled by 4. Keeping reachable pairs
    of state probabilities is exact for these deterministic update maps.
    """
    options = [(0, 0), (4, 4), (1, 3), (3, 1)]
    states = {(0, 0)}
    den = 1
    minima = []
    visits = 0
    for _ in range(6):
        new = set()
        for a, b in states:
            for (x, y), (u, v) in product(options, repeat=2):
                c, d = (den-a)*x + a*u, (den-b)*y + b*v
                new_err = 4*den - abs(c-d)
                # E is the sum of the two errors, B=3, not the prior average.
                require(12*new_err >= 4*den)
                new.add((c, d))
                visits += 1
        states = new
        den *= 4
        minima.append(F(min(den-abs(a-b) for a, b in states), 2*den))
    return dict(width_two_update_pairs=visits,
                pooled_classification_minima_by_depth=minima,
                final_distinct_law_pairs=len(states))


def stationary(matrix):
    """Solve xP=x and sum x=1 with exact pivoting."""
    n = len(matrix)
    rows = [[matrix[i][j] - (i == j) for i in range(n)] + [F(0)]
            for j in range(n-1)]
    rows.append([F(1)]*(n+1))
    for col in range(n):
        pivot = next(i for i in range(col, n) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        rows[col] = [y/rows[col][col] for y in rows[col]]
        for i in range(n):
            if i != col:
                rows[i] = [x-rows[i][col]*y for x, y in zip(rows[i], rows[col])]
    x = [row[-1] for row in rows]
    require(sum(x) == 1 and min(x) > 0)
    for j in range(n):
        require(sum(x[i]*matrix[i][j] for i in range(n)) == x[j])
    return x


def occupation_stress():
    """Four hypotheses, four states. Choose update coordinates by the state.

    A reset of 1/16 to uniform is part of these auxiliary Markov chains.
    This tests the occupation inequalities, not the original hard-cap game.
    """
    p = F(1, 4)
    cases = 0
    profiles = set()
    smallest_error = F(1)
    for h, policy in product((1, 2, 3), product((F(0), F(1, 2), F(1)), repeat=4)):
        measures = []
        for law in range(4):
            matrix = []
            for s, r in enumerate(policy):
                row = [F(1, 64)]*4
                for w, chance in ((1, r), (2, 1-r)):
                    move = (p if dot(law ^ s, w) == 0 else 1-p)**h
                    row[s ^ w] += F(15, 16)*chance*move
                    row[s] += F(15, 16)*chance*(1-move)
                matrix.append(row)
            measures.append(stationary(matrix))
        total = [sum(z) for z in zip(*measures)]
        B = 3**h
        dom = []
        for mu in measures:
            ratio = sorted(x/(d-x) for x, d in zip(mu, total))
            require(all(b <= B**2*a for a, b in zip(ratio, ratio[1:])))
            count = sum(x > 1 for x in ratio)
            require(max(ratio) <= B**(2*count))
            dom.append(count)
        require(sum(dom) <= 4)
        profiles.add(tuple(sorted(dom)))
        loss = 1 - sum(max(col) for col in zip(*measures))/4
        require(loss >= F(1, 2*B**2))
        smallest_error = min(loss, smallest_error)
        cases += 1
    return dict(reset_chains=cases, min_map_error=smallest_error,
                dominance_profiles=sorted(profiles))


def grouped_jump_stress():
    """(29a) Hamming labels, masks, jump heights and biased return paths.

    The small trees and stochastic paths test separate ingredients. They
    are not instantiations of the asymptotic choice of all constants.
    """
    owners = masks = subsets = 0
    for k, width in ((3, 2), (5, 2), (7, 3), (9, 3)):
        M, G = 1 << k, 1 << width
        keep = [i for i in range(k) if i >= G-1 or (i+1) & i]
        centers = set()
        for law in range(M):
            syndrome = 0
            for j in range(1, G):
                if law >> (j-1) & 1:
                    syndrome ^= j
            center = law ^ ((1 << (syndrome-1)) if syndrome else 0)
            key = sum(((center >> j) & 1) << i for i, j in enumerate(keep))
            require(key*G+syndrome < M and (key, syndrome) not in centers)
            centers.add((key, syndrome))
            owners += 1
        require(len(centers) == M)
        for subset in range(1 << G):
            A = subset >> 1
            # Walsh transform of literal mask weights in units 1/(4*M*M).
            # This denominator also covers the negative uniform component.
            total = []
            for mask in range(M):
                base = 3**((~mask & A).bit_count()) * (1 << (k-A.bit_count()))
                total.append(2*base-(2-(subset & 1))*M)
            for i in range(k):
                for j in range(M):
                    if j >> i & 1:
                        h = j ^ (1 << i)
                        total[h], total[j] = total[h]+total[j], total[h]-total[j]
            for y, sample in enumerate(total):
                inside = (not y and subset & 1) or (y.bit_count() == 1 and y & A)
                if inside:
                    require(sample == M*M)
                else:
                    require(0 <= 2*sample <= M*M)
                masks += 1
            subsets += 1

    def tree(n, fan):
        records = {}
        remaining = [(0, n, None, False, 0)]
        while remaining:
            lo, size, parent, excluded, depth = remaining.pop()
            if size == 1 and excluded:
                continue
            node = lo+size//2
            require(node not in records)
            records[node] = (parent, depth, lo, lo+size, excluded)
            if size > 1:
                step = max(1, size//fan)
                for j in range(lo, lo+size, step):
                    off = (excluded and j == lo) or (j == node)
                    remaining.append((j, step, node, off, depth+1))
        require(set(records) == set(range(n)))
        return records

    nodes = edges = routes = 0
    for n, fan, G in product((1, 4, 8, 32, 128), (2, 4, 16), (4, 8, 16)):
        records = tree(n, fan)
        mid = G//2
        children = defaultdict(list)
        for x, (parent, depth, lo, hi, off) in records.items():
            if parent is not None:
                children[parent].append(x)
                require(depth == records[parent][1]+1)

        def height(s):
            return records[s//G][1]*(mid-1) + (s % G or mid)-1
        for x, (parent, depth, lo, hi, off) in records.items():
            for t in range(n):
                choices = [c for c in children[x] if records[c][2]+records[c][4]
                           <= t < records[c][3]]
                require(len(choices) == int(lo+off <= t < hi and t != x))
                routes += 1
            for j in range(G):
                s = G*x+j
                nodes += 1
                moves = [(s, 1)]
                if j == 0:
                    moves.extend((G*x+mid+l, l) for l in range(1, mid))
                    moves.extend((G*c, mid-1) for c in children[x])
                else:
                    moves.extend((G*x+v, 1) for v in (j-1, j+1) if 0 < v < G)
                    if j == 1:
                        moves.append((G*(x if parent is None else parent), 1))
                    if j == mid:
                        moves.append((G*x, 1))
                for dest, cost in moves:
                    require(0 <= dest < G*n and 0 < cost <= mid-1)
                    require(cost+height(s) <= 2+height(dest))
                    edges += 1

    # Exact tridiagonal solution of visits to the ordinary positions
    # before a parent exit or an accidental return to the current pivot.
    chains = 0
    maximum = F(0)
    for G, noise in product((8, 16, 32, 64), (F(1, 32), F(1, 128))):
        mid, pi = G//2, F(1, 8)
        sigma, tau = pi/4, pi/(4*G**2)
        for start in (1, mid, mid+1, G-1):
            up = [pi*noise if i < G-1 else 0 for i in range(G)]
            down = [pi if i > 1 else 0 for i in range(G)]
            kill = [sigma*noise if i == mid else tau if i == 1 else 0 for i in range(G)]
            diag = [up[i]+down[i]+kill[i] for i in range(G)]
            rhs = [F(int(i == start)) for i in range(G)]
            for i in range(2, G):
                coeff = up[i-1]/diag[i-1]
                diag[i] -= coeff*down[i]
                rhs[i] += coeff*rhs[i-1]
            visit = [F(0)]*(G+1)
            for i in range(G-1, 0, -1):
                visit[i] = (rhs[i]+pi*visit[i+1])/diag[i]
            require(visit[1]*tau+visit[mid]*sigma*noise == 1)
            require(visit[mid] <= 2/pi+F(1, 1 << (mid-2))*noise/tau)
            require(sum(visit) <= 3/tau+2*G/pi)
            maximum = max(maximum, visit[mid]*sigma*noise)
            chains += 1
    return dict(owners=owners, subsets=subsets, weighted_parity_tests=masks,
                labels=nodes, support_edges=edges, subtree_checks=routes,
                exact_return_chains=chains, max_wrong_exit=maximum)


def rotation_stress():
    """Test the slot allocator, with a toy 3F workspace replacing a module.

    This is a combinatorial test of the time multiplexing only. A separate
    large-count case below uses the actual walk bound, without enumerating it.
    """
    m, k = 2, 8
    b, g, f = 2**m, 2**(2*m), 2**(k-2*m)
    full = set()
    counts = [1]*g  # one initial group module on every path
    missing = [0]*g
    largest = 0
    windows = 1
    for epoch in range(b):
        full.difference_update(range(epoch*b, epoch*b+b))
        busy = range(b, g) if epoch == 0 else range((epoch-1)*b, epoch*b)
        for active in busy:
            require(active not in full)
            owner, offsets = [], []
            for group in range(g):
                slots = 3*f if active == group else f if group in full else 1
                offsets.append(len(owner))
                owner.extend((group, sub) for sub in range(slots))
            require(len(owner) <= 2**k)
            largest = max(largest, len(owner))
            # Decode with just the clock and label, then recode by intervals.
            # Check waiters keep all required data through each reassignment.
            for label, pair in enumerate(owner):
                omitted = set(range(epoch*b, epoch*b+b))
                def interval(d):
                    if d == active:
                        return 3*f
                    pending = (epoch == 0 and d > active) or (
                        epoch > 0 and active < d < epoch*b)
                    return 1 if d in omitted or pending else f
                start, idx = 0, 0
                while label >= start + interval(idx):
                    start += interval(idx)
                    idx += 1
                require((idx, label-start) == pair and label < (1 << k))
                require(offsets[idx]+pair[1] == label)
                if idx != active:
                    require(pair[1] < (f if idx in full else 1))
            counts[active] += 1
            windows += 1
            full.add(active)
        for group in range(g):
            require((group not in full) == (group//b == epoch))
            missing[group] += group not in full
    require(max(counts) == 3 and min(counts) == 2 and set(missing) == {1})
    require(windows <= 1+2*g)
    # A separate, symbolic-size ledger with actual p=1/4 walk workspace.
    m, k, q, Q, N = 24, 96, 3, 4*10**9, 256*2**96
    b, g, f = 2**m, 2**(2*m), 2**(k-2*m)
    step = 128+32
    factor = (10*m+2)*(2*step*(step+1))
    per_module = 10*step*(k+m)
    reserved = (1+2*g)*((per_module+q-1)//q)
    # C >= Delta^2/(2 ln 2) > 1/6 here, using ln 2 < 3/4.
    require(log_lo(F(2))+F(3, 3**43) < F(3, 4))
    require(Q >= 6*4000000*k and Q <= N*q)
    require((1+F(6*k, q))*2**(4*m) <= N)
    require(factor*g <= 2**k and factor*f <= b*(f-1))
    require(3*per_module <= Q and reserved < N)
    return dict(toy_windows=windows, toy_label_peak=largest,
                toy_paid_counts=counts, toy_omission_counts=missing,
                large_ledger_only=dict(k=k, m=m, Q=Q, N=N, q=q,
                                       worst_paid_slots=3*per_module,
                                       training_root_upper=reserved,
                                       full_suffix_module_labels=factor*f))


def walk_stress():
    """Exact prefix-node propagation at block boundaries; all k=2 laws."""
    def bin_weights(n):
        return [comb(n, i)*3**(n-i) for i in range(n+1)]

    # For a false prefix any nonzero difference agrees on exactly half the masks.
    for width in range(1, 6):
        for diff in range(1, 1 << width):
            require(sum(dot(diff, j) for j in range(1 << width)) == 1 << (width-1))
    # m0=128, threshold 3/8. m1=32 with fair tie.
    good_check = F(sum(bin_weights(128)[:49]), 4**128)
    bad_check = F(sum(comb(128, i) for i in range(49)), 2**128)
    bit_error = majority(32, F(1, 4))
    require(1-good_check+bit_error < F(1, 25) and bad_check < F(1, 25))
    # A complete node's children on its chain are represented by larger depths.
    k, cap, steps = 2, 4, 20
    peaks = []
    for theta in range(4):
        mu = {(0, 0): F(1)}
        for i in range(1, steps+1):
            new = defaultdict(F)
            for (depth, word), mass in mu.items():
                mask = (1 << min(depth, k))-1
                accept = good_check if word == theta & mask else bad_check
                parent = max(0, depth-1)
                new[parent, word & ((1 << min(parent, k))-1)] += mass*(1-accept)
                if depth < k:
                    for flip in (0, 1):
                        digit = ((theta >> depth) & 1) ^ flip
                        nxt = word | digit << depth
                        new[depth+1, nxt] += mass*accept*(bit_error if flip else 1-bit_error)
                else:
                    new[min(k+cap, depth+1), word] += mass*accept
            require(sum(new.values()) == 1)
            mu = new
            risk = sum(x for (d, w), x in mu.items() if d < k or w != theta)
            if i >= 2*k:
                # Strictly lower than exp(-i/10)+2exp(-cap).
                require(risk <= F(9, 10)**i + 2*F(1, 3)**cap)
        peaks.append(risk)
    require(len(set(peaks)) == 1)
    # Store a short certified interval rather than thousands of digits.
    digits = 12
    while peaks[0]*10**digits < 1000:
        digits += 4
        require(digits <= 100)
    down = int(peaks[0]*10**digits)
    require(F(down, 10**digits) <= peaks[0] < F(down+1, 10**digits))
    return dict(exact_laws=4, cap=cap, steps=steps, calls_per_step=160,
                final_bad_probability_interval=[F(down, 10**digits),
                                                F(down+1, 10**digits)])


def guard_stress():
    """Count early votes and selected continuations, without assuming independence
    of the full vote and the decision to take the last samples."""
    checks = 0
    worst_cond = F(0)
    for p in (F(1, 4), F(1, 3), F(2, 5)):
        for h in (4, 5, 7, 8, 9, 12, 15, 16, 18, 21, 25, 31, 32, 63, 64, 127):
            if h*(1-2*p)**2 < 1:
                continue
            n = (3*h+3)//4
            extra = h-n
            early = late = skip = F(0)
            for j in range(n+1):
                prob = comb(n, j)*p**j*(1-p)**(n-j)
                if 2*abs(n-2*j) >= n*(1-2*p):
                    early += prob*(2*j > n)
                else:
                    skip += prob
                    for l in range(extra+1):
                        vote = F(2*(2*(j+l) > h)+(2*(j+l) == h), 2)
                        late += prob*comb(extra, l)*p**l*(1-p)**(extra-l)*vote
            base = majority(h, p)
            require(early <= 12*base and late <= base and early+late >= base)
            require(0 <= skip < 1 and extra*7 >= h)
            worst_cond = max(worst_cond, (early+late)/base)
            checks += 1
    return dict(experiments=checks, max_relative_to_full_vote=worst_cond)


def mixed_frame_stress():
    """Fixed true noise. Average each alternative's *full* word likelihood
    over all random linear row designs, independently of the projected formula.
    """
    checks = tiles = 0
    log = []
    for m in (1, 2):
        k, w = 2, 1
        M = 1 << k
        n = 2*m+2  # pilot and one frame, including its final adaptive call
        p = F(1, 4)
        gap = 1-2*p
        bias = gap**m
        # The first row is the pilot. Last tap is either a fresh row or a repeat.
        weights = [3**(n-i) for i in range(n+1)]
        designs = []
        for rows in product(range(M), repeat=2*m):
            final = w
            for a in rows[:-1]:
                final ^= a
            u = 0
            for a in rows[:m]:
                u ^= a
            designs.append(((w,)+rows[:-1]+(final,), rows[-1], u))
        for theta in range(M):
            for noise in product(range(2), repeat=n):
                totals = [0]*M
                actual = None
                for base, spare, u in designs:
                    first = [dot(a, theta)^noise[j] for j, a in enumerate(base)]
                    pilot = first[0]
                    flag = pilot ^ (sum(first[1:]) % 2)
                    address = u if flag else spare
                    last = dot(address, theta)^noise[-1]
                    test = (-1)**(sum(first[1:m+1])+last) if flag else 0
                    trace = (pilot, flag, test)
                    if actual is None:
                        actual = trace
                    require(actual == trace)
                    for alt in range(M):
                        if alt != theta:
                            misses = sum(dot(a, alt) != z for a, z in zip(base, first))
                            misses += dot(address, alt) != last
                            totals[alt] += weights[misses]
                    tiles += 1
                for alt in range(M):
                    if alt == theta:
                        continue
                    orientation = (-1)**(pilot ^ dot(w, alt))
                    ratio = (1+gap*orientation)*(1+(-1)**flag*orientation*bias**2)
                    if flag and orientation < 0:
                        ratio *= 1 + test*2*gap*bias/(1+bias**2)
                    observed = F(totals[alt], len(designs)*4**n)
                    require(observed == ratio/2**n)
                    checks += 1
        # Check both hypotheses of a tentative guess without a prior.
        frame_means = []
        for wrong in (0, 1):
            value = F(0)
            for f in product(range(2), repeat=n-1):
                if wrong ^ (sum(f[:-1]) % 2):
                    value += (-1)**(sum(f[:m])+f[-1])*F(weights[sum(f)], 3*4**(n-1))
            frame_means.append(value)
        require(frame_means == [0, gap*bias])
        log.append(dict(half_length=m, means=frame_means,
                        designs=len(designs), atoms=2**n))
    return dict(likelihood_identities=checks, literal_trace_evaluations=tiles,
                parameters=log)


def nested_masks(depth):
    start = 0
    blocks = []
    masks = []
    for j in range(depth+1):
        length = 1 << (depth-j)
        blocks.append(start)
        masks.append(sum(((1 << length)-1) << i for i in blocks))
        start += length
        require(masks[-1].bit_count() == (j+1)*length)
        require(masks[-1].bit_length() == start)
    return tuple(masks)


def nested_weights(masks, gap, wrong):
    """Exact projection density by the Fourier expansion of a cylinder."""
    joint = {0: 1}
    reach = F(1)
    mass = []
    for j, mask in enumerate(masks):
        fresh = mask.bit_length() - (masks[j-1].bit_length() if j else 0)
        moment = sum(sign*gap**((r ^ mask).bit_count()) for r, sign in joint.items())
        bias = moment/(2**j*reach)
        if wrong:
            require(gap**mask.bit_count() <= bias <= gap**fresh)
        else:
            require(bias == (0 if j else gap**fresh))
        bit = -bias if wrong else bias
        mass.append(reach*(1+bit)/2)
        reach -= mass[-1]
        if not wrong and j:
            # Check the pairing combinatorially, for arbitrary noise level.
            for r, sign in joint.items():
                mate = r ^ masks[j-1]
                require(joint[mate] == -sign)
                require((r ^ mask).bit_count() == (mate ^ mask).bit_count())
        new = {r ^ mask: (1 if wrong else -1)*b for r, b in joint.items()}
        require(not new.keys() & joint.keys())
        joint.update(new)
    mass.append(reach)
    require(sum(mass) == 1 and min(mass) > 0)
    return mass


def nested_stress():
    """Independent exact checks of stopping cylinders and code likelihood.
    Index of a trace is its number of initial negative signs.
    """
    cylinders = symbols = atoms = identities = traces = 0
    examples = []
    for depth in range(1, 9):
        masks = nested_masks(depth)
        n = masks[-1].bit_length()
        fair = [F(1, 2**min(i+1, depth+1)) for i in range(depth+2)]
        for p in (F(1, 4), F(1, 3), F(49, 100)):
            gap = 1-2*p
            left, right = (nested_weights(masks, gap, v) for v in (0, 1))
            cylinders += 2*len(masks)
            a = sum((x-y)**2/u for x, y, u in zip(left, right, fair))
            require(gap**(2*depth+2)/2**depth <= a <= 6)
            for wrong, prob in enumerate((left, right)):
                require(all(v <= 3*u for v, u in zip(prob, fair)))
                divergence = sum((v-u)**2/u for v, u in zip(prob, fair))
                require(divergence <= 2*gap**(2 << depth)+2*wrong*a)
                if depth <= 3:
                    # Direct enumeration does not use the Fourier recurrence.
                    counts = [0]*len(prob)
                    weights = [p.numerator**j*(p.denominator-p.numerator)**(n-j)
                               for j in range(n+1)]
                    for noise in range(1 << n):
                        stop = next((j for j, r in enumerate(masks)
                                     if dot(noise, r) == wrong), len(masks))
                        counts[stop] += weights[noise.bit_count()]
                        atoms += 1
                    require([F(v, p.denominator**n) for v in counts] == prob)
            symbols += 1
            if p == F(1, 4) and depth <= 3:
                examples.append(dict(depth=depth, calls=n, separation=a,
                                     correct=left, incorrect=right))

    for depth, k in ((1, 2), (2, 1)):
        masks = nested_masks(depth)
        M = 1 << k
        n = masks[-1].bit_length() + 1  # includes the initial direct pilot
        fair = [F(1, 2**min(i+1, depth+1)) for i in range(depth+2)]
        gap = F(1, 2)
        prob = [nested_weights(masks, gap, v) for v in (0, 1)]
        design = list(product(range(M), repeat=n-1))
        for w in range(M):
            for theta in range(M):
                for error in range(1 << n):
                    pilot = dot(w, theta) ^ (error & 1)
                    totals = [0]*M
                    observed = None
                    for tape in design:
                        # Replay every address, substituting the random spare
                        # if the frame has already stopped progressing.
                        used = []
                        word = stage = 0
                        live = True
                        for j, row in enumerate(tape):
                            check = live and masks[stage].bit_length() == j+1
                            if check:
                                row = w
                                for i, old in enumerate(used):
                                    if (masks[stage] >> i) & 1:
                                        row ^= old
                            used.append(row)
                            bit = dot(row, theta) ^ ((error >> (j+1)) & 1)
                            word |= bit << j
                            if check:
                                live = dot(word, masks[stage]) != pilot
                                stage += int(live)
                        if observed is None:
                            observed = stage
                        require(observed == stage)
                        for alt in range(M):
                            if alt != theta:
                                miss = int(pilot != dot(w, alt))
                                miss += sum(dot(row, alt) != ((word >> j) & 1)
                                            for j, row in enumerate(used))
                                totals[alt] += 3**(n-miss)
                        traces += 1
                    for alt in range(M):
                        if alt != theta:
                            wrong = pilot ^ dot(w, alt)
                            ratio = (1+(-1)**wrong*gap)*prob[wrong][observed]/fair[observed]
                            require(F(totals[alt], len(design)*4**n) == ratio/2**n)
                            identities += 1
    return dict(cylinder_tests=cylinders, divergence_tests=symbols, bsc_atoms=atoms,
                literal_design_traces=traces, likelihood_identities=identities,
                examples=examples)


def two_root_controller(p):
    """Public index distinguishes the two roots. All other retained data
    consist of a single label. Enumerate outcomes including sign and ticket.
    """
    gap = 1-2*p
    tie = 2*p*(1-p)
    coin = (F(3, 2)-2*gap-gap*gap)/3
    require(F(1, 12) <= coin <= F(1, 2))
    if p == F(1, 4):
        require(coin == F(1, 12))
    avg = F(3, 4)*p - tie*(gap+gap*gap/2)/16
    log = []
    for theta in range(4):
        mu = {0: F(1)}
        costs = {0: 0}
        losses = []
        for i in (1, 2):
            nxt, spent = defaultdict(F), {}
            loss = F(0)
            for s, prob in mu.items():
                require(type(s) is int and s in range(1 << 1))
                for b, w, z in product(range(2), range(4), range(2)):
                    if i == 1:
                        options = [(a, other) for a in (range(1, 4) if w == 0 else (w,))
                                   for other in range(1, 4) if other != a]
                    else:
                        options = [(w, w)]
                    for row, other in options:
                        for f, g in product(range(2), repeat=2):
                            y = f ^ dot(theta, row)
                            addr = (w if i == 1 and w and y else other)
                            x = g ^ dot(theta, addr)
                            rate = p**(f+g)*(1-p)**(2-f-g)
                            mass = prob * rate/(16*len(options))
                            if i == 1:
                                dst = int(not (y or x))
                                if w and y and not x:
                                    decisions = [(0, coin), (1, 1-coin)]
                                else:
                                    decisions = [(y if w else 0, F(1))]
                            else:
                                dst = s
                                guess = y if y == x else 1-s
                                decisions = [(guess if w else 0, F(1))]
                            require(type(dst) is int and dst in range(1 << 1))
                            nxt[dst] += mass
                            spent[dst] = max(spent.get(dst, 0), costs[s]+2)
                            for guess, weight in decisions:
                                truth = b ^ z ^ dot(theta, w)
                                loss += mass*weight*((b ^ z ^ guess) != truth)
            require(sum(nxt.values()) == 1 and max(spent.values()) == 2*i <= 4)
            mu, costs = nxt, spent
            losses.append(loss)
            if i == 1:
                require(mu[1] == ((1-p)**2 if theta == 0 else p*p+2*p*gap/3))
        require(sum(losses)/2 == avg)
        log.append(dict(plus=mu[1], losses=losses, average=avg))
    return dict(k=2, W=1, p=p, first_tie_probability=coin,
                peak_calls=4, laws=log, worst=avg)


def two_call_spectra():
    """Exact Walsh l1 maxima over 2-call bit statistics. Independently
    enumerate the adaptive rows and all 4-leaf maps in the sign basis.
    """
    cases = []
    maps = list(product((-1, 1), repeat=4))
    for k in (2, 3, 4):
        m = 1 << k
        for a, d in ((1, 2), (1, 3), (1, 50)):
            top = 0
            for first, x, y in product(range(m), repeat=3):
                # Fourier expansion multiplied by 4*d^2.
                for u, v, w, z in maps:
                    vals = defaultdict(int)
                    vals[first] += (u+v-w-z)*d*a
                    vals[x] += (u-v)*d*a
                    vals[y] += (w-z)*d*a
                    vals[x ^ first] += (u-v)*a*a
                    vals[y ^ first] -= (w-z)*a*a
                    vals[0] = 0
                    top = max(top, sum(map(abs, vals.values())))
            gap = F(a, d)
            best = F(top, 4*d*d)
            require(best == gap + gap**2/(2 if k == 2 else 1))
            cases.append(dict(k=k, gap=gap, trees_with_maps=m**3*16, maximum=best))
    return cases


def quadratic_check():
    """Check the finite-dimensional public construction with exact weights."""
    table = []
    for k in (4, 6, 8):
        m = 1 << k
        # v(x)=(-1)^(x_0 x_1 + x_2 x_3 + ...).
        v = [(-1)**((x & (x >> 1) & ((m-1)//3)).bit_count()) for x in range(m)]
        spectrum = [F(0)]*m
        for a in range(1, m):
            for sign in (1, -1):
                choices = [b for b in range(1, m) if b != a and v[b]*v[a ^ b] == sign]
                require(len(choices) == m//2 - 2*int(v[a] == sign))
                for b in choices:
                    # Coefficient of gap * (1+gap).
                    spectrum[b] += F(v[b], 2*(m-1)*len(choices))
        require(spectrum == [F(0)] + [F(x, m-1) for x in v[1:]])
        gains = []
        for theta in range(m):
            corr = sum(v[b]*(-1)**dot(b, theta) for b in range(1, m))
            require((1+corr)**2 == m)
            gains.append(F(corr*corr, m-1))
        require(min(gains) == F(isqrt(m)-1, isqrt(m)+1) and sum(gains) == m)
        table.append(dict(k=k, minimum_gain_ratio=min(gains), mean=F(1)))
    return table


def rounding_stress():
    """Exact enumeration of finite directed supports, including zero edges.
    Floors use all equiprobable residues, never floating-point potentials.
    """
    n, horizon = 3, 11
    half = horizon//2
    tail = horizon-half
    graphs = labels = shifts = pruned = marked = 0
    for costs in product((-1, 0, 1), repeat=n*n):  # -1 means absent
        edges = [(i, a, j) for i in range(n) for j in range(n)
                 if (a := costs[n*i+j]) >= 0]
        if len({i for i, _, _ in edges}) != n:
            continue
        live = {0}
        ledger = {0: 0}
        for time in range(horizon):
            nxt = {}
            for i, c, j in edges:
                if i in ledger:
                    nxt[j] = max(nxt.get(j, 0), ledger[i]+c)
            ledger = nxt
            if time < half:
                live.update(nxt)
        total = max(ledger.values())
        inner = [(i, c, j) for i, c, j in edges if i in live and j in live]
        # Dynamic programming of path costs times tail, allowing early stop.
        val = [0]*n
        for _ in range(len(live)-1):
            new = val.copy()
            for i, c, j in inner:
                new[i] = max(new[i], tail*c-total+val[j])
            val = new
        require(all(tail*c+val[j] <= val[i]+total for i, c, j in inner))
        failures = [0]*len(inner)
        bad_vertex = [0]*n
        for shift in range(tail):
            heights = [(x+shift)//tail for x in val]
            ok = []
            bad = set()
            for pos, (i, c, j) in enumerate(inner):
                if c+heights[j] <= heights[i]:
                    ok.append((i, c, j))
                else:
                    failures[pos] += 1
                    bad.add(i)
            # One shifted fractional part controls a union over all
            # outgoing edges, without a degree factor in (44c).
            for i in bad:
                require((val[i]+shift) % tail+total >= tail)
                bad_vertex[i] += 1
            marked += len(bad)
            # Independent positive-cycle check by reachability.
            reach = [1 << i for i in range(n)]
            for i, c, j in ok:
                reach[i] |= 1 << j
            for h in range(n):
                for i in range(n):
                    if (reach[i] >> h) & 1:
                        reach[i] |= reach[h]
            require(all(c == 0 or not (reach[j] >> i) & 1 for i, c, j in ok))
            shifts += 1
        require(all(x <= total for x in failures))
        require(all(x <= total for x in bad_vertex))
        if horizon >= (total+2)*n:
            # Sparse supports forbid paid cycles, even *before* rounding.
            # The discounted potential may still clip an acyclic edge.
            reach = [1 << i for i in range(n)]
            for i, c, j in inner:
                reach[i] |= 1 << j
            for h in range(n):
                for i in range(n):
                    if (reach[i] >> h) & 1:
                        reach[i] |= reach[h]
            require(all(c == 0 or not (reach[j] >> i) & 1 for i, c, j in inner))
        pruned += sum(failures)
        graphs += 1
        labels += len(inner)
    return dict(graphs=graphs, horizon=horizon, internal_edges=labels, shifts=shifts,
                clipped_edges=pruned, marked_vertex_shifts=marked)


def retry_stress():
    """Shifted level argument (44b), last-visit factorization (44c).
    Use exact absorbing chains, with a geometric stop before each root.
    Costly last exits and active short-circuiting are both present.
    """
    def solve(mat, exits):
        # Nonnegative substochastic mat, common independent stop.
        n = len(mat)
        a = [[int(i == j)-x for j, x in enumerate(row)]+out
             for i, (row, out) in enumerate(zip(mat, exits))]
        for i in range(n):
            require(a[i][i] > 0)
            a[i] = [x/a[i][i] for x in a[i]]
            for j in range(n):
                if i != j:
                    a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
        out = [row[n:] for row in a]
        for i, row in enumerate(out):
            require(sum(row) == 1 and min(row) >= 0)
            for j, x in enumerate(row):
                require(x == exits[i][j]+sum(
                    mat[i][l]*out[l][j] for l in range(n)))
        return out

    def ratios(x, y, scale):
        require(len(x) == len(y))
        for a, b in zip(x, y):
            require(a <= scale*b and b <= scale*a)

    # Vertex i has potential V_i=i*r, r=num/den. An upward step
    # costs zero. A downward step may consume multiple replies.
    cases = changes = entrance_tests = late = zero = last = 0
    for n, (num, den) in product(range(2, 8),
                                 ((1, 2), (1, 3), (2, 3), (1, 1),
                                  (5, 4), (2, 1))):
        if n*num < den:
            continue
        cap = 3
        max_call = [min(cap, (v+1)*num//den) for v in range(n)]
        for shift in range(den):
            levels = [[(v*num-shift)//den-j for j in range(t)]
                      for v, t in enumerate(max_call)]
            alphabet = sorted(set(x for row in levels for x in row))
            sep = {a: {i for i in range(n)
                       if 0 <= num*i-a*den-shift < num} for a in alphabet}
            # Explicitly check the barrier on every supported transition,
            # including those on which the experiment cuts short.
            for a, src in sep.items():
                for v, row in enumerate(levels):
                    if a not in row:
                        continue
                    for w in range(n):
                        if den*(row.index(a)+1)+w*num <= (v+1)*num:
                            require(w in src or w*num < a*den+shift)
                for i in range(n-1):
                    if i*num < a*den+shift <= (i+1)*num:
                        require(i+1 in src)

            def chain(changed):
                # Reports 0,1 are exits. The other n reports are
                # truncation markers, with no carried transcript.
                move = [[F(0)]*n for _ in range(n)]
                out = [[F(0)]*(n+2) for _ in range(n)]
                for v, row in enumerate(levels):
                    out[v][v % 2] += F(1, 8)
                    move[v][min(n-1, v+1)] += F(7, 16)
                    weight = F(7, 16)
                    for j, a in enumerate(row, 1):
                        bit = int(a in changed) ^ ((v+j) % 2)
                        p = F(1+2*bit, 4)
                        w = min(n-1, v+1+(-j*den//num))
                        require(w >= 0 and den*j+w*num <= (v+1)*num)
                        # Stop on the first zero, with a paid transition.
                        move[v][w] += weight*(1-p)
                        weight *= p
                    if len(row) == cap:
                        out[v][1-v % 2] += weight
                    else:
                        out[v][2+v] += weight
                    require(sum(move[v])+sum(out[v]) == 1)
                return move, out

            old = None
            for end in range(len(alphabet)+1):
                mat, ex = chain(set(alphabet[:end]))
                prob = solve(mat, ex)
                if old is not None:
                    barrier = sep[alphabet[end-1]]
                    for before, after in zip(old, prob):
                        ratios(before, after, 3**(2*(1+len(barrier))))
                        entrance_tests += 1
                    changes += 1
                old = prob
                if end == 0:
                    start = prob
                late += sum(int(sum(row[2:]) > 0) for row in ex)
            for before, after in zip(start, prob):
                bound = sum(2*(1+len(x)) for x in sep.values())
                ratios(before, after, 3**bound)

            # Last visit computed two ways. Split the excursion at a
            # marked label. Restart on another hit, conditioning only
            # the *last* segment on absorption before this restart.
            marks = sorted({i for a in alphabet for i in sep[a]})
            if not marks:
                zero += 1
                continue
            laws = []
            for changed in (set(), set(alphabet)):
                mat, ex = chain(changed)
                full = solve(mat, ex)
                m = len(marks)
                inside = [[x if v not in marks else F(0)
                           for v, x in enumerate(row)] for row in mat]
                with_tags = [[row[v] for v in marks]+e
                             for row, e in zip(mat, ex)]
                partial = solve(inside, with_tags)
                reduced = [partial[v] for v in marks]
                jumps = [x[:m] for x in reduced]
                reports = [x[m:] for x in reduced]
                mass = [sum(x) for x in reports]
                cond = [[x/y for x in row] for row, y in zip(reports, mass)]
                tagged = solve(jumps, [[y*int(i == j) for j in range(m)]
                                       for i, y in enumerate(mass)])
                for i, v in enumerate(marks):
                    for j, x in enumerate(full[v]):
                        require(x == sum(y*row[j] for y, row in zip(tagged[i], cond)))
                    last += 1
                laws.append(cond)
            for x, y in zip(*laws):
                ratios(x, y, 3**(2*((n-1)*num//den+2*cap+1)))
            cases += 1
        # Average number of changed levels plus separator sizes over
        # a common shift, on exactly the integer grid used above.
        count = members = 0
        for shift in range(den):
            used = set((v*num-shift)//den-j for v in range(n)
                       for j in range(max_call[v]))
            count += len(used)
            members += sum(0 <= v*num-a*den-shift < num
                           for v in range(n) for a in used)
        require(max(count, members) <= n*num)
    return dict(grids=cases+zero, empty_marks=zero, changed_levels=changes,
                ratio_checks=entrance_tests, truncation_rows=late, last_visit=last)


def retry_ledger():
    """Qualification rows from fresh production directions and a
    pathwise delay ledger. No random condition is used for spending.
    """
    masks = cases = paths = 0
    for k, poly in ((1, 3), (2, 7), (3, 11), (4, 19), (5, 37), (6, 67)):
        M = 1 << k
        for diff in range(1, M):
            outputs = set()
            for w in range(M):
                x = w
                word = 0
                for i in range(k):
                    word |= dot(diff, x) << i
                    x <<= 1
                    if x & M:
                        x ^= poly
                    require(0 <= x < M)
                outputs.add(word)
                masks += k
            require(len(outputs) == M)
    for N, Q, J, h in product((2, 13, 61, 200), (1, 3, 29, 181, 512),
                               (1, 2, 4, 9), (1, 2, 4)):
        T = min(Q, N*h)
        delay = -(-(4*J*N)//T)
        stop = delay+J
        # Worst charge reaching an integer state. Allow arbitrary
        # early acceptance/rejection after any number of calls.
        live = {0: 0}
        for _ in range(N):
            nxt = {}
            for s, cost in live.items():
                require(0 <= s <= stop)
                if s == stop or s < delay:
                    choices = [(min(s+1, stop), 0)]
                else:
                    choices = []
                    for c in range(1, min(h, stop-s)+1):
                        choices.extend([(stop, c), (0, c)])
                        if s+c < stop:
                            choices.append((s+c, c))
                for target, c in choices:
                    require(cost+c <= T//4)
                    nxt[target] = max(nxt.get(target, 0), cost+c)
                    paths += 1
            live = nxt
        cases += 1
    return dict(field_parities=masks, delay_cases=cases, ledger_edges=paths)


def balance_stress():
    """Integer arithmetic and hard ledgers of (24i)-(24m)."""
    paths = shortages = 0
    for unit, increment, top in product((1, 2, 3), (1, 2), (3, 4, 6)):
        for ideal in product(range(6), repeat=5):
            balance = top
            charged = start = 0
            for i, c in enumerate(ideal):
                require(0 <= balance <= top)
                if balance == top:
                    start = i
                actual = min(c, balance*unit)
                if actual < c:
                    length = i-start+1
                    require(sum(ideal[start:i+1]) >
                            (top-increment+length*(increment-1))*unit)
                    shortages += 1
                balance = min(top, balance-(-(-actual//unit))+increment)
                charged += actual
                require(charged <= (top+i*increment)*unit)
            paths += 1
    ledgers = 0
    for denom in (5, 10, 19, 64):
        eps = F(1, denom)
        for r in (F(16*denom), F(40*denom, 3), F(1999*denom, 7)):
            unit = eps*r//8
            inc = (1-eps/4)*r//unit
            top = inc + (-(-1000*r//(eps**2*unit)))
            n = 1+((top-inc)*unit//(r-inc*unit))
            require((top+(n-1)*inc)*unit <= n*r)
            require((top-inc)*unit*eps**2 >= 1000*r)
            require((inc-1)*unit >= (1-eps/2)*r)
            require(top <= 20000*denom**3)
            ledgers += 1

    # An intentionally small layout for counting, not a bound on
    # the constant in the long subroutine. Keys are true group labels
    # as stored on paths, independent of whether that prefix is right.
    schedules = labels = 0
    for period, spare, deficit in ((8, 1, 1), (16, 1, 2), (16, 2, 1),
                                    (32, 2, 2), (32, 3, 1)):
        d = (period*(spare+1)-1).bit_length()
        size = 1 << d
        G = 2*period
        M = size*G
        K = M >> deficit
        hot = (period >> deficit)-2*spare
        require(hot > 0)
        used = [0]*G
        for i in range(period):
            classes = [(i+j) % period for j in range(hot)]
            for g in range(G):
                used[g] += int(g//2 in classes)
            # Each live group occupies a disjoint numerical range.
            # Check both ends and all branch types, including wrong
            # estimates and all credit values. No external balance.
            for j in range(hot+1):
                end = 0
                for g in range(G):
                    cl = g//2
                    if j < hot and cl == classes[j]:
                        count = size*spare
                    elif cl in classes[:j]:
                        count = size
                    else:
                        count = spare+1
                    require(0 <= end <= end+count-1 < K)
                    labels += count
                    end += count
                require(end <= K)
                schedules += 1
        require(used == [hot]*G)
    return dict(ideal_paths=paths, clipped_intervals=shortages,
                integer_ledgers=ledgers, class_layouts=schedules, states_counted=labels)


def cycle_obstruction_stress():
    """Universal incidence and the acyclic remainder used in (24m).
    Finite edge counting, no stationarity assumptions.
    """
    incidences = 0
    for rows in product(range(16), repeat=2):
        for cut in (2, 3, 4):
            candidates = set(range(4))
            small = [0]*4
            for law_set in rows:
                support = {v for v in range(4) if law_set >> v & 1}
                if len(support) == 1:
                    candidates -= support
                if 2 <= len(support) < cut:
                    for t in support:
                        small[t] += 1
            require(len(candidates) >= 2 and min(small[v] for v in candidates) < cut)
            incidences += 1
    graphs = removed = inequalities = 0
    # For each graph prune sinks and independently find the vertices
    # without a path of length three. The latter cannot reach a cycle.
    for arcs in product(range(8), repeat=3):
        reach3 = {v for v in range(3) if any(
            (arcs[v] >> a & 1) and (arcs[a] >> b & 1) and arcs[b]
            for a in range(3) for b in range(3))}
        live = set(range(3))
        order = []
        while live:
            sink = next((i for i in live if not any(arcs[i] >> j & 1 for j in live)), None)
            if sink is None:
                break
            live.remove(sink)
            order.append(sink)
        require(live == reach3)
        for weights in product(range(4), repeat=3):
            total = 0
            slack = 0
            for i in order:
                incoming = sum(weights[j] for j in range(3) if arcs[i] >> j & 1)
                require(incoming <= total)
                slack = max(slack, weights[i]-5*incoming)
                total += weights[i]
                require(total <= slack*(6**len(order)-1)//5)
                inequalities += 1
        graphs += 1
        removed += len(order)
    return dict(incidence_cases=incidences, small_graphs=graphs,
                removed_vertices=removed, weighted_inequalities=inequalities)


def capacity_schedule_stress():
    """Two-class switch in (24n), and the scheduling weights for
    piecewise-linear inverse maps including a flat initial interval.
    """
    def entropy(t):
        return t*log_lo(1/t)+(1-t)*log_lo(1/(1-t))

    regions = {}
    # All log arguments are in [1,4]. The three remaining nats error
    # allowances below dominate the positive-series tails after scaling.
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        lam = log_lo((1-p)/p)
        cap = log_lo(F(2))-entropy(p)
        D = (1-2*p)*lam
        tol = F(1, 10**12)
        require(min(cap, D) > F(1, 10000) and 100*F(30, 3**43) < tol*min(cap, D))

        def point(a):
            information = entropy(a)-entropy(p)
            return information/cap, 1-(information+lam*(1-p-a))/D
        lo, hi = F(1, 2), 1-p
        for _ in range(28):
            middle = (lo+hi)/2
            rate, div = point(middle)
            if div > rate+tol:
                hi = middle
            else:
                require(rate > div+tol)
                lo = middle
        unit = 10**6
        lower = (point(hi)[0]-tol)*unit
        upper = (point(lo)[0]+tol)*unit
        regions[str(p)] = [F(lower//1, unit), F(-(-upper//1), unit)]
        require(F(3, 5) < lower/unit < upper/unit < F(2, 3))
    # Limiting F(16/25)=16/25. Mark that value separately.
    require((1+F(3, 5))**2/4 == 1-F(3, 5)**2 == F(16, 25))

    # Unit-spaced version of the convex release map. Integer images at
    # knots, linear interpolation, exact preimages going backwards.
    maps = intervals = weights = boundary = 0
    for length, flat, slope in product((18, 24, 36), (0, 2, 4),
                                        (F(1, 3), F(1, 2), F(2, 3))):
        end = F(length-3)
        bend = F(length//2)
        knots = sorted({F(0), F(flat), bend, end})
        pieces = []
        right = F(length)
        for a, b in reversed(list(zip(knots, knots[1:]))):
            s = F(1) if a == bend else F(0) if b <= flat else slope
            left = right-(b-a)*s
            pieces.append((a, b, s, left))
            right = left
        pieces.reverse()

        def finish(t):
            for a, b, s, left in pieces:
                if a <= t <= b:
                    return left+(t-a)*s
            raise AssertionError(t)

        # Build the tail price integral by the identity D(t)=1+D(e(t)).
        def tail(t):
            if t >= end:
                return (length-t)/(length-end)
            return 1+tail(finish(t))
        pts = set(knots+[F(length)])
        while True:
            more = set()
            for a, b, s, left in pieces:
                if s:
                    more.update(a+(t-left)/s for t in pts if left < t < left+(b-a)*s)
            if more <= pts:
                break
            pts.update(more)
        ordered = sorted(pts)

        def integrate(first, last):
            return sum(cost*max(0, min(b, last)-max(a, first))
                       for a, b, cost in cells)
        cells = [(a, b, (tail(a)-tail(b))/(b-a))
                 for a, b in zip(ordered, ordered[1:])]
        rates = [c for a, b, c in cells]
        require(rates == sorted(rates) and rates[0] >= 0)
        weights += len(cells)
        for a, b, w in cells:
            if a < end:
                for t in (a, (a+b)/2, b):
                    require(integrate(t, finish(t)) == 1)
                    intervals += 1
        t = F(0)
        for j in range(1, length+1):
            allowed = t <= end
            require(allowed == (integrate(F(0), F(length)) >= j))
            if allowed:
                t = finish(t)
            boundary += 1
        maps += 1
    return dict(fixed_point_intervals=regions, high_noise_limit=F(16, 25),
                maps=maps, price_cells=weights, unit_integrals=intervals,
                horizon_cuts=boundary)


def area_stress():
    """One node. Check the exact overlap loss, both KL half-integrals
    and the many-law tail bound, on mixtures at varying prior odds.
    """
    pairs = 0
    cases = 0
    # Four candidate laws. Every pair of linear addresses, two fresh replies.
    p = F(1, 4)
    for u, v in product(range(4), repeat=2):
        distributions = []
        for t in range(4):
            prob = []
            for i, j in product(range(2), repeat=2):
                n = int(dot(u, t) != i)+int(dot(v, t) != j)
                prob.append(p**n*(1-p)**(2-n))
            distributions.append(prob)
        for weights in ((1, 1, 1, 1), (100, 2, 1, 7), (7, 12, 4, 5)):
            odds = [F(x, sum(weights)-x) for x in weights]
            require(sum(x > 1 for x in odds) <= 1)
            require(sum(x for x in odds if x <= 1) <= 2)
            for t, law in enumerate(distributions):
                rival = [sum(w*q[j] for s, (w, q) in
                             enumerate(zip(weights, distributions)) if s != t)
                         /(sum(weights)-weights[t]) for j in range(4)]
                for x, y in ((law, rival), (rival, law)):
                    div = sum((a-b)**2/b for a, b in zip(x, y))
                    require(div <= (1+F(4, 3))**2-1)
                    # Each term a ln(a/b) - a + b is nonnegative. A positive
                    # partial integral never exceeds the sum over all entries.
                    for a, b in zip(x, y):
                        if a > b:
                            require(a*log_lo(a/b) >= a-b)
                        elif a < b:
                            require(a*(log_lo(b/a)+F(30, 3**43)) <= b-a)
                    for scale in (F(1, 32), F(1, 3), F(1), F(3, 2), F(2), F(3), F(9), F(32)):
                        overlap = sum(min(a, scale*b) for a, b in zip(x, y))
                        loss = 1 - overlap/min(1, scale)
                        require(0 <= loss <= 1-2*majority(2, p))
                        if scale > 1:
                            require(loss == sum(max(F(0), a-scale*b)
                                                for a, b in zip(x, y)))
                            require(loss*(scale-1) <= div)
                        if scale >= 9 or scale <= F(1, 9):
                            require(loss == 0)
                        cases += 1
                    pairs += 1
    return dict(node_comparisons=pairs, prior_tests=cases)


def derivative_stress():
    """Check the running maximum and the discrete integration by parts,
    and verify the binomial grouping in (38c) by integer comparisons.
    """
    moves = active = shielded = merges = 0
    n = 24
    for k in range(1, 13):
        # Grid version with mass measured in fixed integer units.
        mass = 1 << 30
        mu = [0]*(n+1)
        mu[n//2] = mass
        peak = [max(0, n//2-i)*mass for i in range(n+1)]
        for step in range(180):
            # Periodically erase some separation by merging.
            if step % 9 == 5:
                i, j = min(t for t, p in enumerate(mu) if p), max(
                    t for t, p in enumerate(mu) if p)
                if i+1 >= j:
                    continue
                c = min(mu[i], mu[j])
                mu[i] -= c
                mu[j] -= c
                mu[(i+j)//2] += c
                mu[(i+j+1)//2] += c
                merges += 1
                b = 0
            else:
                j = max(range(1, n), key=lambda t: mu[t])
                b = min(j, n-j, 1+(k+7*step) % k)
                c = mu[j]//2
                mu[j] -= 2*c
                mu[j-b] += c
                mu[j+b] += c
            require(sum(mu) == mass and sum(i*p for i, p in enumerate(mu)) == mass*n//2)
            current = [sum(mu[j]*(j-i) for j in range(i+1, n+1)) for i in range(n+1)]
            new = [max(x, y) for x, y in zip(current, peak)]
            u = [x-y for x, y in zip(new, peak)]
            area = sum(u)
            old_slope = [x-y for x, y in zip(peak[1:], peak)]
            slope = [x-y for x, y in zip(new[1:], new)]
            delta = [x-y for x, y in zip(slope, old_slope)]
            loss = sum(t*t for t in delta)
            jumps = [x-y for x, y in zip(slope[1:], slope)]
            work = sum(x*x-y*y for x, y in zip(slope, old_slope))
            require(min(jumps) >= 0 and u[0] == u[-1] == 0)
            require(work == -loss-2*sum(x*y for x, y in zip(jumps, u[1:])))
            require(area**2 <= (2*b)**3*loss)
            require(mass*area+work <= 2*b**3*mass**2)
            peak = new
            moves += 1
            active += area > 0
            shielded += any(x > y for x, y in zip(new, current))
    tails = positions = comparisons = 0
    for h in (1, 2, 3, 8, 19, 32, 127, 256, 513):
        for pp in (F(49, 100), F(255, 512)):
            # lambda sqrt(h) <= 1 by ln(1+x) <= x.
            require(h*(1-2*pp)**2 <= pp**2)
            p, q = pp.numerator, pp.denominator-pp.numerator
            law = {2*j-h: comb(h, j)*q**j*p**(h-j)
                   for j in range(h//2+1, h+1)}
            support = sorted(law)
            for i in range(h):
                r = 1+isqrt((16*h-1)//(i+1))
                require((r-1)**2*(i+1) < 16*h <= r*r*(i+1))
                require(r*r*(i+1) <= 25*h)
                ys = [y for y in support if y*y >= i*h]
                for a, b in zip(ys, ys[r:]):
                    require(b == a+2*r and 3*law[b] <= law[a])
                    comparisons += 1
                if ys:
                    # Worst y-a bound over a in this cell with y>a.
                    left = isqrt(i*h)
                    require(sum((y-left)*law[y] for y in ys) <=
                            8*r*sum(law[y] for y in ys[:r]))
                    positions += len(ys)
                tails += 1
    return dict(updates=moves, positive_gains=active,
                saved_peak_strict=shielded, contractions=merges,
                shifted_tail_bins=tails, lattice_positions=positions,
                group_ratios=comparisons)


def stage_ledger():
    """Upper bounds for (41), including partial small-step storage. Capacity
    values here are exact design surrogates for slot and packing arithmetic.
    """
    checks = 0
    blocks = 0
    max_ratio = F(0)
    for z in (F(1, 16), F(1, 2), F(1), F(3), F(4095), F(4096), F(100000)):
        a = max(1, z//4096)
        b = -(-2562//min(1, z))
        clip = 1+isqrt(-(-16384**2//min(1, z))-1)
        require((clip-1)**2*min(1, z) < 16384**2 <= clip**2*min(1, z))
        partial = 2*b*(2*clip+1)
        for k0 in (1, 2, 3, 5, 16, 17, 100, 1000, 8000):
            for u in (a, 2*a, 17*a, 100*a):
                left = k0
                occupied = paid = 0
                while left:
                    d = (left+1)//2 if left > 2*u else left
                    left -= d
                    top = max(d, u)
                    steps = (40*top+a-1)//a
                    depth = (8*top+a-1)//a
                    nodes = (depth+2)*(1 << (k0-left))
                    occupied += (steps+1)*nodes*partial
                    paid += steps*8200*a
                    blocks += 1
                allowed_sq = (1 << (2*(41+k0)))*F(u, a)**4/min(1, z)**3
                require(occupied**2 <= allowed_sq and paid <= 8200*41*(k0+u))
                max_ratio = max(max_ratio, sqrt_up(F(occupied**2, 1)/allowed_sq))
                checks += 1
    # The ratio may have a large denominator. Report a certified upper bound.
    return dict(ledgers=checks, blocks=blocks,
                ratio_upper=F(-(-1000000*max_ratio//1), 1000000))


def optimum_autonomous_bit(s, b, w, z, replies):
    """Deterministic two-root optimum at k=2, p=1/4. One fixed start, one kernel."""
    a = w if w else 1+(2*b+z) % 3
    repeat = s or (w and not b)
    if not replies:
        return w if s else a
    if len(replies) == 1:
        if s:
            return w
        return a if repeat or replies[0] else 1+a % 3
    u, v = replies
    if s:
        return b ^ z ^ ((u & v) if w else 0), 1
    guess = (u | v) if repeat else (u if w else 0)
    switch = int(not v or (w == 1 and b == z == u == 0))
    return b ^ z ^ guess, switch


def optimum_public_bit(i, s, b, w, z, replies):
    """Only i is supplied in addition to the state and current data."""
    if i == 1:
        a = w if w else 1+(2*b+z) % 3
        if not replies:
            return a
        if len(replies) == 1:
            return a if replies[0] else 1+a % 3
        u, v = replies
        return b ^ z ^ (u if w else 0), int(not v and (not u or not w))
    if len(replies) < 2:
        return w
    u, v = replies
    return b ^ z ^ ((u if u == v else 1-s) if w else 0), s


def deterministic_two_roots():
    """Finite certificates for (25e). Gains use a baseline loss of 48/256.
    The two upper bounds on gains use separate relaxations of the same
    4-world experiment. Enumerations here do not sample any trajectories.
    """
    worlds = range(4)
    binary = range(2)
    zero = (0,)*4

    def counts(kernel, i, s):
        losses, switches = [], []
        for t in worlds:
            loss = switch = total = 0
            for b, w, z, f, g in product(binary, worlds, binary, binary, binary):
                replies = ()
                for flip in (f, g):
                    addr = kernel(i, s, b, w, z, replies)
                    require(type(addr) is int and addr in worlds)
                    replies += (dot(addr, t) ^ flip,)
                out, dst = kernel(i, s, b, w, z, replies)
                require(out in binary and type(dst) is int and dst in range(1 << 1))
                weight = (3-2*f)*(3-2*g)
                loss += weight*(out != (b ^ z ^ dot(w, t)))
                switch += weight*dst
                total += weight
            require(total == 256)
            losses.append(loss)
            switches.append(switch)
        return tuple(losses), tuple(switches)

    def score(public):
        kernel = (optimum_public_bit if public else
                  lambda i, s, b, w, z, y: optimum_autonomous_bit(s, b, w, z, y))
        loss, prob = counts(kernel, 1, 0)
        stay, _ = counts(kernel, 2, 0)
        move, _ = counts(kernel, 2, 1)
        sums = [256*x+(256-p)*y+p*z for x, p, y, z in zip(loss, prob, stay, move)]
        gains = [96*256-x for x in sums]
        if public:
            require(loss == (48,)*4 and sorted(prob) == [48, 50, 50, 156])
            require((stay, move) == ((84, 36, 36, 36), (12, 60, 60, 60)))
            require(sorted(gains) == [1872, 1872, 1920, 2016])
        else:
            require(loss == stay == (66, 42, 42, 42) and sorted(prob) == [95, 97, 97, 195])
            require(move == (12, 60, 60, 60))
            require(sorted(gains) == [1314, 1326, 1326, 1362])
        risks = [F(x, 2*256**2) for x in sums]
        return dict(loss256=loss, switch256=prob, next_loss256=[stay, move],
                    gains=gains, risks=risks, worst=max(risks), first_max=2, path_max=4)

    public, auto = score(True), score(False)
    raw = replay(optimum_autonomous_bit, 2, 2, 4, 2, 1, F(1, 4), {0: F(1)})
    require(raw["risks"] == auto["risks"] and raw["path_max"] == 4)
    require(F(177, 1024) < public["worst"] == F(1419, 8192) <
            F(3739, 21504) < auto["worst"] == F(11631, 65536) < F(93, 512))

    def gap(h):
        return 4*h[0]-sum(h)

    def atoms(w, n):
        # Coordinatewise upper covers of one or four normalized decision vectors.
        for i in range(-n, n+1):
            yield tuple(3*i*(-1)**dot(w, t) for t in worlds)
        for bit in binary:
            for i in range(1, n+1):
                yield tuple(3*n+i if dot(w, t) == bit else -3*n-9*i for t in worlds)

    def covers(table, y):
        return any(all(x <= v for x, v in zip(y, z)) for z in table)

    rows = range(1, 4)
    local = {w: list(atoms(w, 1)) for w in rows}
    full = {w: list(atoms(w, 4)) for w in rows}
    for w in rows:
        for four in product(local[w], repeat=4):
            require(covers(full[w], tuple(map(sum, zip(*four)))))
    # Every query tree, output map and switching event, after harmless padding.
    events = set()
    decisions = 0
    for a, b, c in product(worlds, repeat=3):
        weights = [tuple((3-2*(u ^ dot(t, a)))*(3-2*(v ^ dot(t, c if u else b)))
                         for t in worlds) for u, v in product(binary, repeat=2)]
        masks = [tuple(sum(weights[j][t] for j in worlds if (m >> j) & 1)
                       for t in worlds) for m in range(16)]
        events.update(masks)
        best = max(map(gap, masks))
        for w in rows:
            for out in masks:
                y = tuple(out[t]-12 if dot(t, w) else 4-out[t] for t in worlds)
                require(sum(y) <= 0 and sum(y) % 4 == 0 and covers(local[w], y))
                if sum(y) == 0:
                    require(y in local[w][:3] and best <= 20+min(0, 4*y[0]//3))
                decisions += 1
    require(len(events) == 180 and decisions == 3072)
    for h in events:
        for i in worlds:
            rest = sum(h)-h[i]
            require(4*h[i]-sum(h) in range(-20, 21, 4))
            require(19*h[i]-rest <= 256)
            for j in worlds:
                require(h[i]-h[j] <= 8 and h[i] <= 9*h[j] and 9*h[i]-h[j] <= 128)
    high = {h for h in events if gap(h) == 20}
    near = {h for h in events if gap(h) == 16}
    require(len(high) == 6 and len(near) == 18)
    for h in high | near:
        require(9 <= h[0] <= 15 and all(0 <= h[0]-x <= 8 for x in h[1:]))
        if h in high:
            require(h[0] in (9, 12) and min(h[0]-x for x in h[1:]) == 6)
            require(sum(h[1:]) == 3*h[0]-20 and min(h[1:]) == h[0]-8)
            require(max(h[1:]) == h[0]-6)
            for i in rows:
                pair = h[0]+h[i]
                other = sum(h)-pair
                require(9*other-pair >= 24 and 9*(32-pair)-(32-other) >= 24)

    pooled = {tuple(map(sum, zip(*x))) for x in product(*full.values())}
    efficient = sorted(x for x in pooled if sum(x) == 0)
    starts = sorted({tuple(sorted(x)) for x in efficient})
    require((len(pooled), len(efficient), len(starts)) == (4913, 729, 55))
    # Public relaxation: lose the coupling to the gain vector but keep the
    # entire 4-law vector of each transition, with up to one near-maximal gap.
    totals = {zero}
    for _ in range(15):
        totals = {tuple(map(sum, zip(x, y))) for x in totals for y in high}
    totals = {tuple(map(sum, zip(x, y))) for x in totals for y in high | near}
    reduced = {(p[0], *sorted(p[1:])) for p in totals}
    require((len(totals), len(reduced)) == (10065, 1898))
    maximum = 0
    for p, q, r, s in reduced:
        off = (36*(2*p-256), 12*(256-2*q), 12*(256-2*r), 12*(256-2*s))
        for a, b, c, d in efficient:
            maximum = max(maximum, min(256*a+off[0], 256*b+off[1],
                                       256*c+off[2], 256*d+off[3]))
    require(maximum == min(public["gains"]) == 1872)

    # Autonomous relaxation: coordinatewise improvement of gain profiles,
    # followed by necessary integer box constraints on the transition.
    pairs = []
    raw_pairs = 0
    target = 1314
    for a in starts:
        for b in pooled:
            if any(x == y and u > v for x, y, u, v in zip(a, a[1:], b, b[1:])):
                continue
            raw_pairs += 1
            if any(256*(x+max(x, y)) <= target for x, y in zip(a, b)):
                continue
            low = tuple(max(0, (target-512*x)//(y-x)+1) if y > x else 0
                        for x, y in zip(a, b))
            upp = tuple(min(256, (512*x-target-1)//(x-y)) if y < x else 256
                        for x, y in zip(a, b))
            pairs.append((a, b, low, upp))
    counts_left = [raw_pairs, len(pairs)]
    for m, n, budget in [(1, 1, 128), (1, 9, 0), (9, 1, 2048)]:
        pairs = [(a, b, l, u) for a, b, l, u in pairs
                 if all(m*l[i]-n*u[j] <= budget for i in worlds for j in worlds if i != j)]
        counts_left.append(len(pairs))
    for m, n, budget in [(3, 1, 320), (-3, -1, 320), (19, 1, 4096)]:
        pairs = [(a, b, l, u) for a, b, l, u in pairs
                 if all(m*(l[i] if m > 0 else u[i]) -
                        n*sum(y for j, y in enumerate(u if n > 0 else l) if j != i)
                        <= budget for i in worlds)]
        counts_left.append(len(pairs))
    require(counts_left == [155155, 2660, 61, 13, 9, 6, 5, 3])
    checks = []
    for a, b, l, u in sorted(pairs):
        require(a == (-18, 6, 6, 6) and l[1:] == (0, 0, 0) and u[0] == 256)
        require(0 < b[0]-a[0] <= 54 and all(0 < a[i]-b[i] <= 21 for i in rows))
        lower = 3*l[0]-sum(u[1:])
        require(lower > 320+4*a[0]//3 and F(lower-6)+F(256*4, 21) > 320)
        checks.append(dict(a=a, b=b, low=l, high=u, required_gap=lower))
    return dict(parameters=[2, 2, 4, 2, 1, F(1, 4)], public=public, autonomous=auto,
                raw_autonomous=raw, local_decisions=decisions, local_events=len(events),
                public_masses=len(totals), public_representatives=len(reduced),
                public_comparisons=len(reduced)*len(efficient), relaxed_max=maximum,
                autonomous_screen=counts_left, impossible_pairs=checks)


def two_root_rigidity(p):
    """Test the equality cases in the two-root proof. Orient the signs so
    that law 0 should get the plus label. Check the first-root Bayes outputs
    against the terminal rules when reusing an initial kernel.
    """
    num, den = p.numerator, p.denominator
    gap = 1-2*p
    target = gap+gap*gap/2
    best_stats = first_maps = plus_ok = minus_ok = 0
    for a, b, c in product(range(4), repeat=3):
        lo, hi = split((1,)*4, a, p)
        leaves = split(lo, b, p) + split(hi, c, p)
        for mask in range(16):
            probs = [F(sum(leaf[t] for i, leaf in enumerate(leaves)
                           if (mask >> i) & 1), den*den) for t in range(4)]
            score = (3*probs[0]-sum(probs[1:]))/2
            require(score <= target)
            if score != target:
                continue
            best_stats += 1
            require(a != 0 and b not in (0, a))
            require(probs[0] >= (1-p)**2)
            for w in range(1, 4):
                fourier = sum((-1)**dot(w, t)*(2*y-1) for t, y in enumerate(probs))/4
                require(fourier > 0)
                if sum(stop_loss(v, w) for v in leaves) != 4*num*den:
                    continue
                for outputs in range(16):
                    loss = [F(sum(leaf[t] for j, leaf in enumerate(leaves)
                                  if ((outputs >> j) & 1) != dot(w, t)), den*den)
                            for t in range(4)]
                    if sum(loss) != 4*p:
                        continue
                    first_maps += 1
                    for fav in (0, 1):
                        desired = [p*p if fav == dot(w, t) else 2*p-p*p
                                   for t in range(4)]
                        if loss != desired:
                            continue
                        if fav == 1:
                            minus_ok += 1
                        else:
                            require(a == w == c)
                            plus_ok += 1
    require(plus_ok > 0 and minus_ok == 0 and 6*(1-p)**2 > target)
    return dict(p=p, optimal_statistics=best_stats, admissible_outputs=first_maps,
                plus_compatible=plus_ok, minus_compatible=minus_ok)


def stationary_two_root(p):
    """The exact private, autonomous two-root equalizer. No free clock.
    A plus sign is integer 1. The initial draw is the only shared coin,
    and that draw *is* the one-bit state, overwritten at every transition.
    """
    gap = 1-2*p
    tau = 2*p*(1-p)
    eps = gap**2/4
    U, V = (1-p)**2, p*p+2*p*gap/3
    beta = (3*U+V)/(4-eps)
    cap = gap+gap*gap/2
    value = (4*cap-6*eps*U)/(4-eps)
    prediction = 3*p/4-tau*value/16
    require(0 < beta < 1 and gap+eps < value < cap)
    require(3*p/4-tau*cap/16 < prediction < 3*p/4-tau*gap/32)
    if p == F(1, 4):
        require((beta, value, prediction) == (F(88, 189), F(293, 504), F(3739, 21504)))

    def decisions(s, b, w, z, a, other, replies):
        if not replies:
            return a
        if len(replies) == 1:
            return other if not w or (s and not replies[0]) else w
        u, v = replies
        dst = int(u == v == 0)
        guess = (u if u == v else 1-s) if w else 0
        return b ^ z ^ guess, dst

    require(decisions.__closure__ is None)
    laws = []
    pool = []
    for t in range(4):
        kernels = []
        for s in range(2):
            loss, plus = F(0), F(0)
            for b, w, z in product(range(2), range(4), range(2)):
                choices = [(a, v) for a in (range(1, 4) if w == 0 else (w,))
                           for v in range(1, 4) if v != a]
                for a, other in choices:
                    for f, g in product(range(2), repeat=2):
                        y = ()
                        for flip in (f, g):
                            addr = decisions(s, b, w, z, a, other, y)
                            require(type(addr) is int and 0 <= addr < 4)
                            y += (dot(t, addr) ^ flip,)
                        guess, dst = decisions(s, b, w, z, a, other, y)
                        require(type(dst) is int and 0 <= dst < (1 << 1))
                        wt = p**(f+g)*(1-p)**(2-f-g)/(16*len(choices))
                        loss += wt*(guess != b ^ z ^ dot(t, w))
                        plus += wt*dst
            require(plus == (U if not t else (V if s else V+eps)))
            require(loss == 3*p/4-tau*(2*s-1)*(3 if not t else -1)/8)
            kernels.append((loss, plus))
        mu = [beta, 1-beta]
        losses = []
        for _ in range(2):
            losses.append(sum(mu[s]*kernels[s][0] for s in range(2)))
            u = sum(mu[s]*kernels[s][1] for s in range(2))
            mu = [1-u, u]
            if len(losses) == 1:
                pool.append(u)
        require(sum(losses)/2 == prediction)
        laws.append(dict(theta=t, stages=losses, average=prediction))
    require(pool == [U]+[V+eps*beta]*3)

    # Local weighted best response at the actual equalizer posterior.
    # Terminal output and transition leaf are optimized separately, summing
    # their two independent maxima at each address tree.
    m = [1-eps, 1, 1, 1]
    h = [3, -1, -1, -1]
    goal = (4-eps)*value
    dual = 4*cap-3*eps*(2*U-1)
    den = p.denominator**2
    address_tests = 0
    local = []
    for s in range(2):
        mu = pool if s else [1-x for x in pool]
        pi = [x*(1+y) for x, y in zip(m, mu)]
        sub = sum(m[t]*mu[t]*(2*s-1)*h[t] for t in range(4))
        opt = []
        for w in range(4):
            best = None
            for a, b, c in product(range(4), repeat=3):
                lo, hi = split((1,)*4, a, p)
                leaves = split(lo, b, p) + split(hi, c, p)
                stat = sum(abs(sum(m[t]*h[t]*x[t] for t in range(4)))
                           for x in leaves)/den
                require(stat <= dual)
                if not a or b in (0, a):
                    require(stat <= dual-2*gap**2)
                cost = sum((stop_loss([x[t]*pi[t] for t in range(4)], w)
                            for x in leaves), F(0))/den
                gain = 8*((p if w else F(0))*sum(pi)-cost)/tau
                if w and s == 0 and not (a == w == b):
                    require(gain <= 0)
                payoff = stat+gain
                best = payoff if best is None else max(best, payoff)
                address_tests += 1
            opt.append(best)
        local.append(sum(opt)/4-sub)
    require(local == [goal, goal], (p, local, goal))
    return dict(k=2, W=1, N=2, q=2, path_max=4, p=p, risks=laws, worst=prediction,
                initial_minus=beta, normalized_gain=value,
                stationary_local_certificates=local, address_tests=address_tests)


def partition_stress():
    """Omniscient label geometry. Then a noisy warm encoder whose only
    retained value is a nonlinear bit. It uses 25 repetitions per coordinate.
    """
    checks = groups = 0
    rows = []
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        for h in (0, 1, 2, 3, 4, 5, 8):
            e = majority(h, p)
            def binary(a, n):
                return bsc_test((a, n-a), 1, p, h)/n

            def cell(mask, k):
                pts = [t for t in range(1 << k) if (mask >> t) & 1]
                total = sum(binary(sum(dot(w, t) for t in pts), len(pts))
                            for w in range(1 << k))
                return total/(1 << k)

            prior = F(1)
            for mask in range(1, 15):
                n = mask.bit_count()
                risk = (n*cell(mask, 2)+(4-n)*cell(15-mask, 2))/4
                prior = min(prior, risk)
                checks += 1
            require(prior == min(e/2, F(9, 16)*binary(1, 3)))
            plane = F(3, 4)*e
            tetra = F(3, 8)*e + binary(1, 4)/2
            values = []
            for mask in range(256):
                if mask.bit_count() == 4:
                    v = cell(mask, 3)
                    require(v in (plane, tetra))
                    values.append(v)
                    groups += 1
            require(min(values) == min(plane, tetra))
            if p == F(1, 4) and not h % 2:
                tie = comb(h, h//2)*(p*(1-p))**(h//2)
                require(binary(1, 3) == e-tie/6)
                rows.append(dict(q=h, prior_k2=prior, plane=plane, tetrahedron=tetra))

    def label(t):
        return ((t >> 2) ^ (t & (t >> 1))) & 1

    def predict(s, w, u, v):
        if w == 0:
            return F(0)
        # p=1/4 and uniform points of a tetrahedron. Follow agreement.
        if u == v:
            return F(u)
        count = sum(dot(w, t) for t in range(8) if label(t) == s)
        return F(1, 2) if count == 2 else F(count > 2)

    p = F(1, 4)
    flip = majority(25, p)
    cases = []
    N = 8
    for t in range(8):
        mu = [F(0), F(0)]
        for err in range(8):
            s = label(t ^ err)
            require(type(s) is int and s in range(1 << 1))
            n = err.bit_count()
            mu[s] += flip**n*(1-flip)**(3-n)
        require(sum(mu) == 1)
        errors = []
        for s in range(2):
            loss = F(0)
            for w, f, g in product(range(8), range(2), range(2)):
                target = dot(w, t)
                chance = predict(s, w, f ^ target, g ^ target)
                loss += p**(f+g)*(1-p)**(2-f-g)*abs(target-chance)/8
            errors.append(loss)
        require(errors[label(t)] == F(11, 64) and errors[1-label(t)] == F(17, 64))
        risk = sum(a*b for a, b in zip(mu, errors))
        require(risk < F(3, 16))
        cases.append(risk)
    # Warm scratch is erased after qualification. All N roots make two calls.
    return dict(prior_partitions=checks, four_law_sets=groups, low_noise_rows=rows,
                noisy_nonlinear=dict(k=3, W=1, N=N, T_pre=75, Q=75+2*N, q=2,
                                     p=p, first_latency=77, fixed_laws=cases,
                                     worst=max(cases), oracle_plane=F(3, 16)))


def lattice_stress():
    """Clipping at every integer margin and quadratic envelope on entire intervals.
    Use exact likelihoods for both parities, including zero-length tests.
    """
    clips = pieces = profiles = tests = 0
    for p in (F(1, 4), F(1, 3), F(2, 5), F(49, 100)):
        num, good = p.numerator, p.denominator-p.numerator
        gap, odds = 1-2*p, (1-p)/p
        for q in [*range(12), 20, 33, 69, 80, 121, 400, 401, 900]:
            low, high = {}, {}
            for j in range(q % 2, q+1, 2):
                i = (q-j)//2
                low[j] = comb(q, i)*good**i*num**(q-i)
                high[j] = comb(q, i)*good**(q-i)*num**i
            twice = 2*sum(low.values())-low.get(0, 0)
            outside, inside = twice-low.get(0, 0), 0
            for a in range(q+1):
                if a in low:
                    inside += high[a]+(low[a] if a else 0)
                    if a:
                        outside -= 2*low[a]
                require(outside**2*odds**a <= 4*odds**2*twice**2)
                require(inside**2 <= 4*odds**(q % 2+a)*twice**2)
                clips += 1
            require(outside == 0 and inside == p.denominator**q)
            tests += 1
            defect = (1-gap**2)/((q+2+q % 2)*gap**2)
            rho = F(low.get(0, 0), twice)
            if not q % 2:
                require(rho >= gap and (1-defect)*rho <= gap)
            # r_j*t-s_j is the new term when the opposite orientation loses.
            slope = offset = F(0)
            for j in low:
                left = F(high[j]-low[j], high[j]+low[j])
                right = (F(high[j+2]-low[j+2], high[j+2]+low[j+2])
                         if j+2 in low else F(1))
                mult = 1 if j else F(1, 2)
                slope += mult*F(high[j]+low[j], twice)
                offset += mult*F(high[j]-low[j], twice)
                if q % 2 and ((q+6)*gap**2 >= 3 or p == F(1, 4)):
                    x = min(right, max(left, slope/2))
                    require(slope*x-offset <= x*x)
                    pieces += 1
                if not q % 2 and q*gap**2 >= 100:
                    x = min(right, max(left, slope/2))
                    require(slope*x-offset-x*x <= rho*rho/4)
                    if right >= 3*gap/2:
                        t = max(x, 3*gap/2)
                        require(slope*t-offset <= t*t)
                    pieces += 1
            require(slope-offset == 1)
            for t in (F(0), F(1, 8), F(1, 4), F(1, 2), F(3, 4), F(4, 5), F(9, 10)):
                actual = 1-sum(min((1+t)*low[j], (1-t)*high[j]) +
                               ((1-t)*low[j] if j else 0) for j in low)/twice
                # Nearest optimal line of the infinite lattice, rationally.
                a = (1+q) % 2
                while odds**(a+1)*(1-t) < 1+t:
                    a += 2
                left = odds**((a+1)//2)
                right = odds**(-(a//2))
                limit = 1-((1-t)*left+(1+t)*right)/(2 if q % 2 else odds+1)
                require((1-defect)*actual <= limit <= actual <= t)
                if q <= 33:
                    require(1-bsc_test((1+t, 1-t), 1, p, q) *
                            p.denominator**q/twice == actual)
                profiles += 1
    return dict(binary_experiments=tests, clip_thresholds=clips, profiles=profiles,
                full_quadratic_intervals=pieces)


def gain_majorant(n, rho, even_coset=False):
    """Construct a dual majorant with rational pivots. Only the inequalities
    checked at the end, not optimality or a pivot heuristic, enter the proof.
    """
    require(not even_coset or n == 16)
    grid = list(range(n % 2, n+1, 4 if even_coset else 2))
    terms = [[1]*len(grid), [x*x-n for x in grid], [n-x*x for x in grid]]
    for j in range(4, n+1, 2):
        terms.append([-sum((-1)**i*comb((n-x)//2, i)*comb((n+x)//2, j-i)
                           for i in range(j+1)) for x in grid])
    if n == 16 and not even_coset:
        terms.append([int(x % 4 == 0)*2-1 for x in grid])
    if even_coset or n in (17, 20):
        residues = (3, 5) if n == 17 else (4,)
        terms.append([4*int(x % 8 in residues)-3 for x in grid])
    target = [x*(1 if 5*x > 4*n else rho) for x in grid]

    # Bland pivots in the auxiliary maximization over weights on the grid.
    # Last row is the negative objective. Each slack inherits its row index.
    m, h = len(terms), len(grid)
    tab = [list(map(F, v))+[F(i == 0)] for i, v in enumerate(terms)]
    tab.append([-F(x) for x in target]+[F(0)])
    basic = list(range(h, h+m))
    free = list(range(h))
    for steps in range(10000):
        if min(tab[-1][:-1]) >= 0:
            break
        j = min((j for j in range(h) if tab[-1][j] < 0), key=lambda j: free[j])
        i = min((i for i in range(m) if tab[i][j] > 0),
                key=lambda i: (tab[i][-1]/tab[i][j], basic[i]))
        pivot = tab[i][j]
        tab[i][j] = F(1)
        tab[i] = [x/pivot for x in tab[i]]
        for r in range(m+1):
            if r == i or not tab[r][j]:
                continue
            v = tab[r][j]
            tab[r][j] = F(0)
            tab[r] = [x-v*y for x, y in zip(tab[r], tab[i])]
        free[j], basic[i] = basic[i], free[j]
    else:
        raise AssertionError("no certificate")
    coef = [F(0)]*m
    for j, var in enumerate(free):
        if var >= h:
            coef[var-h] = tab[-1][j]

    # Independent pointwise verification using the originally defined terms.
    require(all(a >= 0 for a in coef))
    for j, x in enumerate(grid):
        require(sum(a*v[j] for a, v in zip(coef, terms)) >= target[j],
                (n, rho, even_coset, x))
    return coef[0], len(grid), steps


def gain_lines(n, rho):
    g6 = F(3, 8)+F(15, 8)*rho
    g10 = F(5, 8)+F(15, 8)*rho
    g20 = max((5+129*rho)/32, (5+265*rho)/64)
    if rho <= F(35, 69):
        return (g6+F(n-6, 4)*(g10-g6), g10+F(n-10, 10)*(g20-g10))
    return (g6+F(n-6, 14)*(g20-g6),)


def twenty_laws():
    """Spread and graph over F4 = F2[u]/(u^2+u+1)."""
    def times(x, y):
        ux = ((x << 1) & 3) ^ (3 if x & 2 else 0)
        return (x if y & 1 else 0) ^ (ux if y & 2 else 0)
    graph = [x+4*y+16*times(x, y) for x, y in product(range(4), repeat=2)]
    seven = graph+[64+16*x for x in range(4)]
    spread = [[4*x for x in range(4)]]
    spread += [[x+4*times(x, b) for x in range(4)] for b in range(4)]
    require(sorted(x for plane in spread for x in plane if x) == list(range(1, 16)))
    eight = [v+16*tag for tag, plane in zip((0, 1, 2, 4, 8), spread) for v in plane]
    histograms = []
    for rank, cell in ((7, seven), (8, eight)):
        count = defaultdict(int)
        require(len(set(cell)) == 20)
        for w in range(1 << rank):
            x = abs(20-2*sum(dot(v, w) for v in cell))
            count[x] += 1
        require(count == {4: 126, 12: 1, 20: 1} if rank == 7 else
                count == {4: 250, 12: 5, 20: 1})
        histograms.append(dict(count))
        moment = sum(count[x]*v for x, v in ((4, -19), (12, 237), (20, 4845)))
        require(moment == 4096-11*(1 << rank))
    return histograms


def spectral_certificate():
    """Envelope of normalized gain per label at p=1/4, every even cap."""
    lattice = certificates = steps = peak = 0
    for rho in (F(1, 2), F(35, 69), F(5, 7), F(1)):
        for n in range(1, 28):
            for mode in ((False, True) if n == 16 else (False,)):
                value, points, count = gain_majorant(n, rho, mode)
                require(value <= min(gain_lines(n, rho)), (n, rho, mode, value))
                lattice += points
                certificates += 1
                steps += count
                peak = max(peak, count)
        for left, right in zip(gain_lines(28, rho), gain_lines(29, rho)):
            require(left > 0 and left*left >= 28*rho*rho)
            require(2*left*(right-left) >= rho*rho)
        for rank in (7, 8):
            t = F(1, 1 << rank)
            value = 20*t+rho*(4*(F(31, 32)+2*t)+12*(F(1, 32)-3*t))
            require(value <= min(gain_lines(20, rho)))
        # First line for small sizes follows by interpolation from rho=1/2,1.
        require(gain_lines(1, F(1, 2))[0] == 1 and
                gain_lines(2, F(1, 2))[0] == F(17, 16))
    require((certificates, lattice) == (112, 856))
    A, B = (0, 1, 2, 4, 8, 15), (3, 5, 6, 7, 9, 14)
    other = sorted(set(range(16))-set(A)-set(B))
    for cell in (A, B):
        require(sorted(t ^ v for t, v in combinations(cell, 2)) == list(range(1, 16)))
    trials = 0
    rho_examples = []
    thresholds = [F(5, 7), F(3, 5), F(35, 69)]
    thresholds_q = []
    # Scale by 4^q, update fair error and the tie mass independently.
    err, tie = F(1, 2), 1
    for j in range(110):
        q = 2*j
        rho = tie/(2*err)
        if thresholds and rho <= thresholds[0]:
            thresholds_q.append((thresholds.pop(0), q))
        if q in (0, 2, 4, 6, 10, 20):
            rho_examples.append(dict(q=q, rho=rho))
        if q <= 20:
            require(err == 4**q*majority(q, F(1, 4)))
            for s, parts in (
                    (2, [(0,), (1, 2, 3)]),
                    (4, [A, B, other[:3], other[3:]]),
                    (8, [A, sorted(set(range(16))-set(A))])):
                M = sum(map(len, parts))
                require(sorted(t for cell in parts for t in cell) == list(range(M)))
                total = F(0)
                for cell in parts:
                    for w in range(M):
                        n1 = sum(dot(t, w) for t in cell)
                        total += bsc_test([len(cell)-n1, n1], 1, F(1, 4), q)
                        trials += 1
                value = total*4**q/(M*M*err)
                goal = ((9-3*rho)*(s-1)/(8*s) if s < 8 else
                        1-(F(1, 2)+15*rho/8)/8)
                require(value == goal)
        err = 16*err-4*tie
        tie = comb(q+2, j+1)*3**(j+1)
    require(not thresholds)
    require([q for _, q in thresholds_q] == [4, 10, 200])
    return dict(majorants=certificates, lattice_checks=lattice,
                pivots=steps, max_pivots=peak, twenty_laws=twenty_laws(),
                public_direction_checks=trials, first_even_at_most=thresholds_q,
                weights=rho_examples,
                even_limits=[F(15, 32), F(45, 64), F(105, 128), 1-min(gain_lines(16, F(1, 2)))/16])


def eight_law_converse():
    """Classify all ranks up to affine injection. Overcounting is harmless."""
    slopes = {3: F(0), 4: F(3, 16), 5: F(37, 160),
              6: F(17, 64), 7: F(17, 64)}
    columns = []
    for rank, slope in slopes.items():
        m = 1 << rank
        seed = (0,)+tuple(1 << j for j in range(rank))
        counts = [0, 0, 0]
        rest = [v for v in range(m) if v not in seed]
        for tail in combinations(rest, 8-len(seed)):
            cell = seed+tail
            rows = [[1-2*dot(t, w) for t in cell] for w in range(1, m)]
            planes = [set(plane) for plane in combinations(cell, 4)
                      if plane[0] ^ plane[1] ^ plane[2] ^ plane[3] == 0]
            require(rank != 5 or planes)

            def candidates():
                yield 0, [1]*8
                for P in planes:
                    yield 1, [4 if t in P else 1 for t in cell]
                for P, R in product(planes, repeat=2):
                    if len(P & R) == 1:
                        yield 2, [3 if t in P & R else 4 if t in P
                                  else 1 if t in R else 2 for t in cell]

            for category, weights in candidates():
                mags = [abs(sum(a*b for a, b in zip(weights, row))) for row in rows]
                if (5*max(mags) <= 4*sum(weights) and
                        sum(mags) <= m*sum(weights)*slope):
                    counts[category] += 1
                    break
            else:
                raise AssertionError(("eight-law prior", cell))
        columns.append(counts)
    require(columns == [[1, 0, 0], [165, 0, 0], [100, 75, 150],
                        [57, 0, 0], [1, 0, 0]])
    return columns


def eight_law_witness():
    """Actual affine copies. Tie choices operate on each entire core."""
    a = (0, 1, 2, 4, 8, 3, 5, 10)
    four = [a, tuple(x for x in range(16) if x not in a)]
    five = []
    for j, slab in enumerate((0, 3, 5, 6)):
        five.append(tuple(4*slab+x for x in range(4)) +
                    (4+j, 8+j, 16+j, 28+(j ^ 1)))
    A, B = (0, 1, 2, 4, 8, 15), (3, 5, 6, 7, 9, 14)
    leftover = sorted(set(range(16))-set(A)-set(B))
    six = []
    for slab in range(4):
        for j, base in enumerate((A, B)):
            six.append(tuple(16*slab+x for x in base) +
                       (16*(slab ^ 1)+leftover[j], 16*(slab ^ 2)+leftover[j+2]))

    directions = cases = 0
    outputs = []
    for rank, parts in ((4, four), (5, five), (6, six)):
        m = 1 << rank
        require(sorted(v for cell in parts for v in cell) == list(range(m)))
        ties = {}
        for state, cell in enumerate(parts):
            require(type(state) is int and state in range(1 << (rank-3)))
            weights = [4]*4+[1]*4 if rank == 5 else [1]*8
            tally = [0]*8
            for w in range(1, m):
                signs = [1-2*dot(v, w) for v in cell]
                score = sum(x*y for x, y in zip(signs, weights))
                decision = (score > 0)-(score < 0)
                if not score and rank == 4:
                    decision = (1 if state else
                                {3: 1, 7: -1, 11: -1, 12: 1, 15: 1}[w])
                if not score and rank == 6:
                    require(signs[6] == signs[7])
                    which = [i for i in range(6) if signs[i] == signs[6]]
                    require(len(which) == 2)
                    decision = signs[6]*(1 if which[0] < 3 <= which[1] else -1)
                override = rank == 5 and abs(score) == 16
                ties[state, w] = (decision, override)
                tally = [x+decision*y for x, y in zip(tally, signs)]
                directions += 1
            require(tally == {4: [3]*8, 5: [7]*4+[9]*4, 6: [17]*8}[rank])

        for q in ((2,) if rank == 5 else (0, 2, 4, 8, 10, 20)):
            # Direct sum over error counts with denominator 10 * 4^q per direction.
            e = majority(q, F(1, 4))
            rho = F(comb(q, q//2)*3**(q//2), 4**q)/(2*e)
            gain = {4: (1+3*rho)/16, 5: F(1, 32)+37*rho/160, 6: (1+17*rho)/64}[rank]
            risks = []
            for state, cell in enumerate(parts):
                for t in cell:
                    errors = 0
                    for w in range(1, m):
                        pred, override = ties[state, w]
                        agree = pred*(1-2*dot(t, w))
                        for j in range(q+1):
                            if 2*j == q:
                                loss = 5*(1-agree)
                            elif override and (1 if 2*j < q else -1) == -agree:
                                loss = 8*int(2*j > q)+2*int(agree == -1)
                            else:
                                loss = 10*int(2*j > q)
                            errors += loss*comb(q, j)*3**(q-j)
                    risks.append(F(errors, 10*4**q*m))
                    cases += 1
            require(min(risks) == max(risks) == e*(1-gain), (rank, q, risks))
            if q in (2, 10):
                outputs.append(dict(k=rank, W=rank-3, q=q,
                                    fixed_laws=m, normalized_risk=1-gain))
    return dict(affine_prior_counts=eight_law_converse(),
                state_directions=directions, exact_fixed_laws=cases,
                decoder_examples=outputs, even_limits=[F(1, 2), F(3, 4), F(27, 32)])


def affine_column_copy(source, dest):
    """Positive result witnesses an invertible affine match of column multisets.
    Extend along an affine basis. Counts must agree on every generated point.
    """
    a, b = Counter(source), Counter(dest)
    if sorted(a.values()) != sorted(b.values()):
        return False
    order = sorted(a, key=a.get, reverse=True)
    basis = [order[0]]
    space = [order[0]]
    for v in order:
        if v not in space:
            space += [x ^ v ^ basis[0] for x in space]
            basis.append(v)
    require(len(space) == 1 << max(source).bit_length() == 1 << max(dest).bit_length())

    def extend(images):
        if len(images) == len(space):
            return True
        for z in b:
            if z in images or b[z] != a[basis[len(images).bit_length()]]:
                continue
            add = [x ^ z ^ images[0] for x in images] if images else [z]
            if all(b[x] == a[space[len(images)+i]] for i, x in enumerate(add)):
                if extend(images+add):
                    return True
        return False

    return extend([])


def doubly_even_reps():
    """Doubly even subspaces of binary length 16, dimension 6 containing
    the all-ones word. Fix first a weight-four row. Columns omit the ones row.
    """
    reps = [(0,)*12+(1,)*4]
    counts = []
    for dim in range(1, 5):
        nxt = []
        candidates = 0
        for columns in reps:
            labels = sorted(set(columns))
            sizes = [columns.count(t) for t in labels]
            # Each split is taken once modulo permutations of equal columns.
            for split in product(*(range(1+n) for n in sizes)):
                if sum(split) not in (4, 8):
                    continue
                if any(sum(a for a, t in zip(split, labels) if (t >> j) & 1) % 2
                       for j in range(dim)):
                    continue
                trial = []
                for n, a, t in zip(sizes, split, labels):
                    trial.extend([t]*(n-a)+[t+(1 << dim)]*a)
                trial = tuple(sorted(trial))
                # A dependent extension is exactly an affine previous row.
                if any(len({dot(t, w+(1 << dim)) for t in trial}) == 1
                       for w in range(1 << dim)):
                    continue
                candidates += 1
                if not any(affine_column_copy(trial, old) for old in nxt):
                    nxt.append(trial)
        counts.append([candidates, len(nxt)])
        reps = nxt
    require(counts == [[5, 3], [46, 7], [294, 9], [728, 8]])
    return reps, counts


def sixteen_exception():
    """All rank-eight candidates when the mod-four quadratic attains 3/4."""
    reps, stages = doubly_even_reps()
    gains = Counter()
    distinct_codes = tested = 0
    for columns in reps:
        rows = [65535]+[sum(((t >> j) & 1) << i for i, t in enumerate(columns))
                        for j in range(5)]
        radical = [0]
        for v in rows:
            radical += [a ^ v for a in radical]
        require(len(set(radical)) == 64 and all(x.bit_count() % 4 == 0
                                                for x in radical))
        seen = set()
        probes = []
        for v in range(65536):
            if v in seen or v.bit_count() % 4 != 2 or any(dot(v, w) for w in rows):
                continue
            probes.append(v)
            seen.update(v ^ w for w in radical)
        require(len(probes) == 6)
        planes = set()
        for v, u in combinations(probes, 2):
            if not dot(u, v):
                continue
            even = frozenset(a ^ w for a in (0, v, u, v ^ u) for w in radical)
            if even in planes:
                continue
            require(len(even) == 256)
            planes.add(even)
            distinct_codes += 1
            # All 128 odd cosets, one representative each.
            seen = set()
            for z in range(65536):
                if z in seen or not z.bit_count() % 2:
                    continue
                seen.update(z ^ w for w in even)
                tested += 1
                points = {t+32*((v >> i) & 1)+64*((u >> i) & 1)+128*((z >> i) & 1)
                          for i, t in enumerate(columns)}
                if len(points) < 16:
                    continue
                value = sum(abs(16-2*w.bit_count())+abs(16-2*(w ^ z).bit_count())
                            for w in even)
                require(value <= 1728)
                gains[value] += 1
            require(len(seen) == 32768)
        require(len(planes) == 2)
    require(gains == {1728: 256, 1712: 194, 1696: 28, 1680: 2, 1664: 2})
    return dict(rank_extensions=stages, even_spaces=distinct_codes,
                odd_cosets=tested, unscaled_sums=dict(gains))


def sixteen_witness():
    """Attaining affine graphs and their tie rules in dimensions 5, 6, 7."""
    programs = {}
    def bit_pair(x):
        return int(x == 3)
    def times(x, y):
        xy = ((x << 1) & 3) ^ (3 if x & 2 else 0)
        return (x if y & 1 else 0) ^ (xy if y & 2 else 0)
    for t in range(32):
        a, b, s = t & 3, (t >> 2) & 3, t >> 4
        label = (s ^ bit_pair(b)) if not a else dot(a, b)
        programs.setdefault(5, defaultdict(list))[label].append(t)
    for k in (6, 7):
        for t in range(1 << k):
            a, b, s = t & 3, (t >> 2) & 3, t >> 4
            label = s ^ times(a, b) ^ (4*bit_pair(a) if k == 7 else 0)
            programs.setdefault(k, defaultdict(list))[label].append(t)

    n = directions = 0
    for k, cells in programs.items():
        m = 1 << k
        require(sorted(cells) == list(range(1 << (k-4))))
        for members in cells.values():
            require(len(members) == 16)
            total = [0]*16
            for w in range(1, m):
                terms = [1-2*dot(w, x) for x in members]
                sign = (sum(terms) > 0)-(sum(terms) < 0)
                if k == 5 and not sign:
                    require(w < 4)
                    sign = -1
                total = [v+sign*t for v, t in zip(total, terms)]
                directions += 1
            require(total == [{5: 5, 6: 12, 7: 26}[k]]*16)
            n += len(total)
    for x in range(0, 17, 2):
        offset = 2*int(x % 8 == 4)+F(3, 2)*int(x % 4 == 2)
        require(F(x*x, 8)+offset-16*int(x == 16) >= x)
        gain = x if x == 16 else F(10) if x == 14 else F(x, 2)
        require(gain <= F(x*x, 16)+offset/2)
    return dict(fixed_laws=n, cell_directions=directions, limiting_risk=F(57, 64),
                exceptional_rank=sixteen_exception())


def menu_constants(k, p):
    n, gap = 1 << (k-1), 1-2*p
    if k % 2:
        a = 6*gap/n
        b = gap*(3-gap)*(2-a)/(n-1+2*gap-gap**2)
        c = gap*(2-a-b)
    else:
        a = 2*gap/n
        b = gap*(2-a)/(n-1+gap)
        c = b
    require(0 <= min(a, b, c) <= max(a, b, c) <= 1)
    return a, b, c


def menu_signs(k):
    n = 1 << (k-1)
    mask = (n if k % 2 else 2*n)//3
    return tuple((-1)**((x & (x >> 1) & mask).bit_count() +
                         int(k % 2 and x == n)) for x in range(2*n))


def compressed_menu_replay(k, N, p):
    """One call, maximum reachability ledger and four literal labels.
    Decisions return the probability of output one and the successor label.
    Parameters are installed integers/tables, no mutable policy data.
    """
    signs, coins, n = menu_signs(k), menu_constants(k, p), 1 << (k-1)

    def decide(s, b, w, z, replies):
        if w == 0:
            return F(b ^ z), s
        j = int(w >= n)
        if not s:
            if not replies:
                return w
            val = replies[0]
            dest = 1 if (-1)**val == signs[w] else 2+j
            return F(b ^ z ^ val), dest
        if s == 1:
            chance = F(1)
        elif s == 2+j:
            chance = F(0)
        else:
            chance = coins[2 if w == n else j]
        return (chance if (-1)**(b ^ z)*signs[w] < 0 else 1-chance), s

    require(set(decide.__code__.co_freevars) == {"coins", "n", "signs"})
    M = 2*n
    gain = F(N, M)+F(M-2, M-1)*(1-F(1, M)**N)
    optimum = F(M-1, 2*M)-(1-2*p)*gain/(2*N)
    fixed = []
    reached = set()
    for theta in range(M):
        transition = []
        for state in range(1 << 2):
            loss, dst = F(0), defaultdict(F)
            for b, w, z in product(range(2), range(M), range(2)):
                act = decide(state, b, w, z, ())
                if type(act) is int:
                    require(state == 0 and act == w != 0)
                    cases = [(decide(state, b, w, z, (dot(act, theta) ^ f,)), prob, 1)
                             for f, prob in ((0, 1-p), (1, p))]
                else:
                    cases = [(act, F(1), 0)]
                for (one, label), prob, calls in cases:
                    require(type(label) is int and 0 <= label < (1 << 2))
                    require(0 <= one <= 1 and calls <= 1)
                    dst[label, calls] += prob/(4*M)
                    loss += prob*abs((b ^ z ^ dot(theta, w))-one)/(4*M)
            require(sum(dst.values()) == 1)
            transition.append((loss, dst))
        mu, high = {0: F(1)}, {0: 0}
        total = F(0)
        for _ in range(N):
            new, budget = defaultdict(F), {}
            for state, weight in mu.items():
                reached.add(state)
                loss, dst = transition[state]
                total += weight*loss
                for (j, cost), a in dst.items():
                    new[j] += weight*a
                    budget[j] = max(budget.get(j, 0), high[state]+cost)
            require(sum(new.values()) == 1 and max(budget.values()) == 1)
            mu, high = new, budget
        fixed.append(total/N)
    require(set(fixed) == {optimum} and reached == set(range(4)))
    return dict(k=k, W=2, N=N, Q=1, q=1, p=p, mixing=coins, risks=fixed, optimum=optimum,
                maximum_spend=1, reached=sorted(reached))


def compressed_menu_stress():
    """Check every off-constant Walsh coefficient with integer arithmetic."""
    tests = 0
    for k in range(2, 10):
        n, M = 1 << (k-1), 1 << k
        v = menu_signs(k)
        for p in (F(1, 4), F(1, 3), F(49, 100)):
            gap = 1-2*p
            a, b, c = menu_constants(k, p)
            # Common denominator avoids repeated Fraction multiplication.
            d = a.denominator*b.denominator*c.denominator
            x = [int(d*(c if j == n else b if j > n else a)) for j in range(M)]
            for u in range(1, M):
                coeff = sum(v[w]*v[w ^ u]*(d - x[w]*int((w >= n) != ((w ^ u) >= n)))
                            for w in range(1, M) if w != u)
                require(gap*coeff + v[u]*x[u]*(n if u < n else n-1) == 0)
                tests += 1
    runs = [compressed_menu_replay(k, (1 << k)-1, p) for k, p in
            ((2, F(1, 3)), (3, F(1, 4)), (4, F(1, 4)), (5, F(49, 100)))]
    require(runs[2]["optimum"] < F(5101760499795024669, 11529215046068469760))
    return dict(fourier_checks=tests, runs=runs)

@lru_cache(None)
def weak_slice(k, n, p):
    """Max lower factor in (12b) over integer offsets up to k+2.
    Enumerate binomial shells directly, using no real logarithms.
    """
    best = F(0)
    weights = [p**j*(1-p)**(n-j) for j in range(n+1)]
    for a in range(1, k+3):
        t = sum((comb(n, j)*v for j, v in enumerate(weights)
                 if 2**(n+a)*v <= 2**k), F(0))
        best = max(best, t-sqrt_up(t/2**a))
    return best


def reserve_stress():
    """(12r), a genuine two-block warm controller on all fixed laws.

    A single installed flag label serves EVERY fallback root. The runtime
    state never sees the pre-spend. In the audit the last N*q iid flips
    are used either in the suffix or in ordinary service, never in both.
    Mix over independent uniform requests by summing the one-root losses.
    """
    words = passed = missed = false = 0
    results = []
    for k, n, N, q, p, factor in (
            (2, 6, 3, 1, F(1, 3), F(3, 2)),
            (3, 8, 1, 3, F(1, 4), F(2)),
            (2, 10, 3, 3, F(1, 4), F(8))):
        M, W, D = 1 << k, k+1, N*q
        Q = n+D
        row = [1+j % (M//2-1) for j in range(n)]
        prefix = [sum(dot(u, t) << j for j, u in enumerate(row))
                  for t in range(M//2)]
        bit = M//2
        den, a = p.denominator, p.numerator
        def mult(y, size):
            l = y.bit_count()
            return a**l*(den-a)**(size-l)
        def good(y):
            return 2**n*mult(y, n) >= bit*factor*den**n
        def warm(y, y2):
            success = [t for t, x in enumerate(prefix) if good(x ^ y)]
            if len(success) != 1:
                return M, n
            return success[0]+bit*(2*y2.bit_count() > D), Q

        def service(s, w, reply):
            require(s in range(1 << W))
            if s == M:
                if len(reply) < q:
                    return "pay", w
                return "done", (int(w != 0 and 2*sum(reply) > q), s)
            require(0 <= s < M)
            return "done", (dot(s, w), s)

        # Each real root receives at most q bits. The corrected sign
        # removes b and the independent matched reference exactly.
        def root(s, w, t, noise):
            ys = []
            while True:
                kind, v = service(s, w, ys)
                if kind == "done":
                    y, nxt = v
                    require(nxt == s)
                    return y != dot(w, t), len(ys)
                require(v == w and len(ys) < q)
                ys.append(dot(v, t) ^ ((noise >> len(ys)) & 1))
        # Precompute the per-state contributions, since the same
        # histories reach the same controller from many padded words.
        @lru_cache(None)
        def loss(s, t, tail):
            err = cost = 0
            for _ in range(N):
                roots = [root(s, w, t, tail) for w in range(M)]
                err += sum(v for v, _ in roots)
                require(len({c for _, c in roots}) == 1)
                cost += roots[0][1]
                tail >>= q
            return err, cost

        risk = []
        low = F(sum(mult(z, n) for z in range(1 << n) if not good(z)), den**n)
        for t in range(M):
            numerator = fail = accept = erase = 0
            x1, x2 = prefix[t % bit], ((1 << D)-1)*(t >= bit)
            for z1 in range(1 << n):
                y = x1 ^ z1
                pre = mult(z1, n)
                first, spent = warm(y, x2)
                fail += pre*any(good(x ^ y) and j != t % bit
                                for j, x in enumerate(prefix))
                accept += pre*(first == t)
                erase += pre*(first == M)
                # On acceptance, either polarity of the suffix is possible.
                other, alt = warm(y, x2 ^ ((1 << D)-1))
                require(alt == spent and other == (first ^ (bit if first != M else 0)))
                for z2 in range(1 << D):
                    # The suffix is estimated by a strict majority, with D odd.
                    s = first ^ (bit if first != M and 2*z2.bit_count() > D else 0)
                    err, post = loss(s, t, z2 if s == M else 0)
                    require(spent+post == Q and (s == M) == (post > 0))
                    if s == M:
                        missed += 1
                    elif s == t:
                        passed += 1
                    else:
                        false += 1
                    numerator += pre*mult(z2, D)*err
                    words += 1
            require(fail*factor <= den**n)
            ea = F(erase, den**n)
            ca = F(accept, den**n)
            actual = F(numerator, den**Q*N*M)
            fallback = F(M-1, M)*majority(q, p)
            suffix = majority(D, p)
            require(actual == ea*fallback+(1-ea-ca+ca*suffix)/2)
            require(actual <= low*fallback+F(1, factor)+suffix/2)
            risk.append(actual)
        require(len(set(risk)) == 1 and 0 < ea < 1)
        results.append(dict(k=k, N=N, Q=Q, q=q, p=p, W=W, offset_factor=factor,
                            fallback_mass=ea, risk=risk[0]))
    require(min(passed, missed, false) > 0 and passed+missed+false == words)
    return dict(words=words, correct_frozen=passed, false_frozen=false,
                paid_production=missed, instances=results)


def raw_global(k, p, Q):
    """Prior optimum of a completely unconstrained warm experiment.
    At a leaf optimize all requested directions separately.
    """
    M, den = 1 << k, p.denominator
    tau = [[1-2*dot(w, t) for t in range(M)] for w in range(M)]

    @lru_cache(None)
    def tree(weights, depth):
        if depth == 0:
            return sum(abs(sum(b*v for b, v in zip(row, weights))) for row in tau)
        return max(sum(tree(next_mass, depth-1)
                       for next_mass in split(weights, u, p))
                   for u in range(M))
    out = F(tree((1,)*M, Q), M*den**Q)
    count = tree.cache_info().currsize
    tree.cache_clear()
    return out, count


def column_global(k, d, p, fixed=False):
    """Upper width endpoint A. Bit j in a type corresponds to check j.
    The sums include zero and use the unnormalised path coefficients.
    """
    gap = 1-2*p
    base = gap.denominator
    powers = [gap.numerator**j*base**(k+d-j) for j in range(k+d+1)]

    @lru_cache(None)
    def endpoint(counts, z):
        val = 0
        for ones in product(*(range(x+1) for x in counts)):
            mass = 1
            for n, y in zip(counts, ones):
                mass *= comb(n, y)
            coeff = 0
            for s in range(1 << d):
                n = s.bit_count()+sum(x-t if dot(s, i) else t for i, (x, t)
                                       in enumerate(zip(counts, ones)))
                coeff += (-1)**dot(s, z)*powers[n]
            val += mass*abs(coeff)
        return val

    @lru_cache(None)
    def node(counts, z):
        n = len(counts)
        if n == 1 << d:
            if fixed:
                return sum(endpoint(counts, zz) for zz in range(n))
            return endpoint(counts, z)
        best = 0
        for u in product(*(range(x+1) for x in counts)):
            children = tuple(x-y for x, y in zip(counts, u))+u
            test = node(children, z)
            if not fixed:
                test = test+node(children, z+n)
            best = max(best, test)
        return best

    result = F(node((k,), 0), base**(k+d)*(1 << d))
    node.cache_clear()
    endpoint.cache_clear()
    return result


def switch_stress():
    """Verify (4a-g) with unrestricted posterior actions, the grouped
    recursion and a separate integer allocation dynamic program.
    """
    design = queries = columns = votes = ident = 0
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        gap = 1-2*p
        for k, top in ((1, 5), (2, 5), (3, 5), (4, 3)):
            for Q in range(top+1):
                exact, calls = raw_global(k, p, Q)
                queries += calls
                if Q <= k:
                    require(exact == (1+gap)**Q)
                if Q == k+1:
                    require(exact == sum(comb(k, j)*gap**min(j, k+1-j)
                                         for j in range(k+1)))
                if Q >= k:
                    grouped = column_global(k, Q-k, p)
                    require(grouped == exact, (k, Q, p, exact, grouped))
                    columns += 1
                design += 1
        for k in range(1, 12):
            v = column_global(k, 1, p)
            require(v == sum(comb(k, j)*gap**min(j, k+1-j) for j in range(k+1)))
            columns += 1
            if k >= 2:
                require(v > (1+gap)**k)

        curve = [1-2*majority(j, p) for j in range(16)]
        for j in range(1, 8):
            require(curve[2*j] == curve[2*j-1])
            require(curve[2*j+1]-curve[2*j] == gap*comb(2*j, j)*(p*(1-p))**j)
        for N in (1, 2, 3, 7, 12, 13):
            for q in range(1, 8):
                for Q in range(10):
                    target = 1-2*allocation(N, Q, q, p)
                    if Q <= N:
                        formula = gap*Q/N
                    else:
                        roots = min((q-1)//2*N, (Q-N)//2)
                        base, rem = divmod(roots, N)
                        formula = ((N-rem)*curve[1+2*base]+rem*curve[3+2*base])/N
                    require(formula == target)
                    def needed(u, strict):
                        budget = lambda y: 1+(y//1) if strict else -((-y)//1)
                        if u == 0 and not strict:
                            return 0
                        if u < gap or u == gap and not strict:
                            return budget(N*u/gap)
                        for j in range(1, (q+1)//2):
                            lo, hi = curve[2*j-1], curve[2*j+1]
                            if u < hi or u == hi and not strict:
                                return (2*j-1)*N+2*budget(N*(u-lo)/(hi-lo))
                        return N*q+1+Q
                    for val in (F(0), gap, target, target/2, F(1), (2*gap+gap**2)/15):
                        require((Q >= needed(val, False)) == (target >= val))
                        require((Q >= needed(val, True)) == (target > val))
                    votes += 1
        if p == F(1, 4):
            u = ((1+gap)**2-1)/15
            require(2*gap/u == 12)
            for n in (11, 12, 13):
                val = 1-2*allocation(n, 2, 1, p)
                require((val-u)*(12-n) > 0 if n != 12 else val == u)

        # Any first dependency uses l out of j previously independent rows.
        prev = None
        for l in range(11):
            cost = sum(comb(l, i)*min(gap**i, gap**(l+1-i))
                       for i in range(l+1))/(1+gap)**l
            require(cost == (1+gap)*majority(l+1, gap/(1+gap)))
            if l:
                require(cost == prev if l % 2 else cost < prev)
            prev = cost
            if l >= 2:
                require(l % 2 == 0 or 2*comb(l, (l+1)//2) < (1 << l))
            ident += 1
    fixed = column_global(3, 2, F(1, 4), fixed=True)
    moving = column_global(3, 2, F(1, 4))
    require((fixed, moving) == (F(261, 64), F(131, 32)))
    return dict(global_cases=design, raw_posterior_states=queries, grouped=columns,
                allocation_checks=votes, switch_comparisons=12*votes, dependence_costs=ident,
                k_three_two_extra=dict(adaptive=moving, fixed=fixed))


def five_call_switch():
    """Exact coefficientwise search in (4h). Integer basis v^i*(1-v)^(5-i),
    v = 2*Delta. A common factor 1/(4*4^5) is restored at the root.
    """
    from itertools import permutations

    def poly(co):
        cs = [1]
        for step in range(5):
            hi = 3 if step < co else 1
            cs = [2*x+hi*y for x, y in zip(cs+[0], [0]+cs)]
        return cs

    def add(x, y):
        return tuple(a+b for a, b in zip(x, y))

    def branch(y, w, state):
        return tuple(c+int(dot(w, t) == y) for t, c in enumerate(state))

    scores = [tuple(1+sum(1-2*(dot(w, t) ^ ((mask >> (w-1)) & 1))
                          for w in range(1, 4)) for t in range(4)) for mask in range(8)]
    menu, root = tuple(range(8)), (0, 0, 0, 0)
    small = set()
    for chosen in combinations(scores, 4):
        best = min(tuple(sorted(tuple(row[t] for t in sigma) for row in chosen))
                   for sigma in permutations(range(4)))
        small.add(tuple(sorted(scores.index(row) for row in best)))
    require(len(small) == 9)
    likelihood = [poly(co) for co in range(6)]

    @lru_cache(None)
    def payoff(state, mask):
        return tuple(sum(scores[mask][t]*likelihood[c][j]
                         for t, c in enumerate(state)) for j in range(6))

    def prune(xs):
        out = []
        for x in sorted(set(xs), reverse=True):
            if not any(all(b >= a for a, b in zip(x, y)) for y in out):
                out.append(x)
        return tuple(out)

    def adapt(allowed):
        @lru_cache(None)
        def tree(state, n):
            if n == 5:
                return prune(payoff(state, m) for m in allowed)
            opts = []
            for w in range(4):
                x, y = (tree(branch(v, w, state), n+1) for v in range(2))
                opts.extend(add(i, j) for i in x for j in y)
            return prune(opts)
        return tree(root, 0)

    def fixed(rows, allowed):
        vals = ((0,)*6,)
        for word in product(range(2), repeat=5):
            state = root
            for y, w in zip(word, rows):
                state = branch(y, w, state)
            ans = prune(payoff(state, i) for i in allowed)
            vals = prune(add(x, y) for x in vals for y in ans)
        return vals

    full = adapt(menu)
    lists = tuple(combinations_with_replacement(range(4), 5))
    nonad = prune(x for rows in lists for x in fixed(rows, menu))
    bit2 = prune(x for m in sorted(small) for x in adapt(m))
    all_four = tuple(combinations(menu, 4))
    require(bit2 == prune(x for m in all_four for x in adapt(m)))
    raw = []
    for d in (1, 3):
        yy = [0]*6
        for word in product([0, 1], repeat=5):
            if 2*sum(word[:d]) > d:
                yy = add(yy, likelihood[5-sum(word)])
        raw.append(yy)
    base = tuple(16*comb(5, j)*4**5 for j in range(6))
    rep = tuple(v-12*w for v, w in zip(base, add(*raw)))

    def vector(quant):
        # quant lists monomial coefficients of 4*(H-H_B) in Delta,
        # starting at degree 1. Elevate the polynomial to degree 5.
        return tuple(rep[j]+sum(c*2**(10-i)*comb(5-i, j-i)
                                for i, c in enumerate(quant, 1) if i <= j)
                     for j in range(6))

    a = vector((-1, 2, 1, -2, 0))
    b = vector((-2, 6, -1, -2, -1))
    c = vector((-4, 8, 1, -4, -1))
    g = vector((-1, 0, 1, 0, 0))
    steps = [tuple(i*(y-x)//4 for x, y in zip(a, b)) for i in range(5)]
    require(all(4*v == y-x for x, y, v in zip(a, b, steps[1])))
    require(set(full) == {add(a, slope) for slope in steps})
    require(set(nonad) == {g} | {tuple(x-y for x, y in zip(c, slope))
                                 for slope in steps[:4]})
    require(bit2 == (c,))
    require(c in fixed((1, 1, 2, 2, 3), (0, 3, 5, 6)))
    require(g in fixed((1, 1, 1, 2, 3), menu))
    require(c[-1]*128 == 351*4096 and b[-1]*128 == 363*4096)
    require(rep[-1]*32 == 89*4096)

    def one_program(t, scheme, width):
        total = (0,)*6
        for word in product(range(2), repeat=5):
            first, second = word[0] ^ dot(t, 1), word[1] ^ dot(t, 2)
            y = first+2*second
            true = t ^ y
            if width == 3:
                tree = scheme
                for f in word[2:]:
                    u = tree[0]
                    tree = tree[1+(f ^ dot(true, u))]
                state = tree
                for w in range(1, 4):
                    state ^= dot(w, y) << (w-1)
                require(0 <= state < (1 << width))
                value = scores[state][t]
            else:
                obs = (0, 0)+tuple(f ^ dot(true, w)
                                   for f, w in zip(word[2:], (1, 2, 3)))
                def agree(z):
                    return sum(dot(z, w) == j for j, w in
                               zip(obs, (1, 2, 1, 2, 3)))
                state = y ^ max(range(4), key=agree)
                require(width == 2 and 0 <= state < (1 << width))
                value = 4*int(state == t)
            total = add(total, [4*value*h for h in likelihood[5-sum(word)]])
        return total

    for t in range(4):
        for node, target in (((3, 0, 4), a), ((0, 0, 0), b)):
            tree = (1, (2, node, (2, 0, 6)), (1, (3, 0, 4), (3, 1, 5)))
            require(one_program(t, tree, 3) == target)
        require(one_program(t, None, 2) == c)

    def pivot(p):
        x = 1-2*p
        return x**3+3*x**2+4*x-2
    l = F(310601649935, 10**12)
    r = l+F(1, 10**12)
    require(pivot(l) > 0 > pivot(r))
    return dict(menus=len(all_four), orbits=len(small), schedules=len(lists),
                retained=[len(h) for h in (full, nonad, bit2)],
                fixed_law_tapes=4*3*32, a=a, b=b, c=c, g=g, repetition=rep,
                crossover=[l, r], risk_at_quarter=[F(149, 1024), F(156, 1024),
                                                    F(161, 1024)])


def erasure_stress():
    """Enumerate code matrices. For each, take the worst false qualification
    probability. Find one installed code for each tested threshold.
    """
    count = words = designs = 0
    for k, n in ((1, 4), (2, 4), (2, 5)):
        p = F(1, 4)
        M = 1 << k
        lookup = [3**(n-j) for j in range(n+1)]
        for offset in (1, 2):
            # A fractional offset log2(3/2) or log2(2).
            threshold = F(2+offset, 2)
            cut = M*threshold*2**n
            best = F(1)
            for matrix in product(range(M), repeat=n):
                code = [sum(dot(row, t) << i for i, row in enumerate(matrix))
                        for t in range(M)]
                worst = 0
                for t, encoded in enumerate(code):
                    bad = 0
                    for noise in range(1 << n):
                        y = encoded ^ noise
                        false = any(lookup[(y ^ z).bit_count()] >= cut
                                    for j, z in enumerate(code) if j != t)
                        bad += lookup[noise.bit_count()]*false
                        words += 1
                    worst = max(worst, bad)
                best = min(best, F(worst, 4**n))
                designs += 1
            require(best*threshold <= 1)
            count += 1
    return dict(thresholds=count, design_instances=designs, tested_words=words)


def owner_frontier(p, h, t, c):
    """(12f). Intersect a count test with the two bottleneck costs.
    Independently find the optimal supporting weight using every word.
    """
    require(0 <= t <= 1 and c >= 1)
    e = majority(h, p)
    points = [(F(0), F(1))]
    for j in range(h, h//2, -1):
        a, b = points[-1]
        points.append((a+comb(h, j)*p**j*(1-p)**(h-j),
                       b-comb(h, j)*(1-p)**j*p**(h-j)))
    require(sum(points[-1]) == 2*e)
    options = points.copy()
    for (a, b), (u, v) in zip(points, points[1:]):
        f = a/c-t*(a+b)/2
        g = u/c-t*(u+v)/2
        if f < 0 < g:
            options.append(((g*a-f*u)/(g-f), (g*b-f*v)/(g-f)))
    r, alpha, beta = min((max(a/c, t*(a+b)/2), a, b) for a, b in options)
    require(t*(alpha+beta)/2 == r and t*e <= r <= min(t/2, e))

    # Dual independent of the count sweep or the minimizing alpha, beta.
    words = [(p**j*(1-p)**(h-j), (1-p)**j*p**(h-j))
             for j in (w.bit_count() for w in range(1 << h))]
    slopes = {F(0)} | {(b/a-1)/2 for a, b in words if b > a}
    def supporting(u):
        return sum(min((1+2*u)*a, b) for a, b in words)/2

    dual = max(t*supporting(u)/(1+c*t*u) for u in slopes)
    require(dual == r, ("owner dual", p, h, t, c, r, dual))
    pooled = sum(min((t/2+F(1, c))*a, t*b/2) for a, b in words)
    psi = max(t*e, min(e/(2*c), r))
    require(r <= pooled <= 2*r and r/2 <= psi <= r)
    return r, psi


def normal_two_root_stress():
    """Certify (12i2) for a mesh of ordinary risk constraints. Do not
    assume which first query, prediction or transfer event is best.
    """
    def formula(p, A):
        c, g = (1-p)/p, (1-2*p)/(2*p)
        if 2*A < p:
            B = F(1, 2)-c*A
            gain = max(0, (c*A-B)*(p-A)/(1-B), (c*A-B)*p-g*A*(A-p*B))
            return 1-g*(A+gain)
        if A < p:
            return 1-g*(A+g*p*(2*p+p*p-A))
        return 2*p

    def first(p):
        # Four possible normalized query maps on the fresh source bit.
        points = set()
        for inputs, guesses, nexts in product(product(range(2), repeat=2), repeat=3):
            a = b = s = t = F(0)
            for y in (0, 1):
                weight = p if y else 1-p
                a += weight*guesses[y]
                s += weight*nexts[y]
                for x in (0, 1):
                    w = (p if y != inputs[x] else 1-p)/2
                    b += w*(x != guesses[y])
                    t += w*nexts[y]
            points.add((a, b, s, t))
        return sorted(points)

    single = combinations_tested = interior = exact = tests = lower = 0
    for p in (F(1, 4), F(1, 3), F(2, 5), F(49, 100)):
        g = (1-2*p)/(2*p)
        half = F(1, 2)
        # The second label agrees or disagrees with the first owner.
        # Allow arbitrary binary noiseless inputs on both laws and both
        # possible fresh bits. This even drops the linearity restriction.
        for bits in product(range(2), repeat=6):
            agree, u, x0, x1, y0, y1 = bits
            target = 1-agree

            def risk(signal, truth):
                return (1-p)*((y0, y1)[signal] != truth)+p*((y1, y0)[signal] != truth)
            new = risk(0, 0)
            old = risk(u, target)
            star = (risk(x0, 0)+risk(x1, 1))/2
            require(old >= target*(1-(1-p)*new/p))
            require(star >= half-g*min(p, new))
            lower += 1

        # For fixed second-test error x at the returning owner's label,
        # attainable pairs of total errors form a polygon. Intersect every
        # edge with the first coordinate A. Both coordinates of every
        # corner are affine in x, so a quadratic checks the whole interval.
        pts = first(p)
        constraints = {p*i/24 for i in range(24)} | {p/(4*(1-p))}
        if p == F(1, 4):
            constraints |= {F(55, 304), F(1, 41), F(1, 11), F(1, 10)}
        for A in sorted(constraints):
            owned = (2*A < p)
            cap = A if owned else F(0)
            S = formula(p, A)
            corners = set()
            for a, b, s, t in pts:
                if owned:
                    B = half-(1-p)*A/p
                    pair = (a+s*B-A, 1-s, b+half-g*t*A-S, -g*(1-t))
                else:
                    pair = (a+p*s-A, F(0), b+half-(half-p)*t-S, F(0))
                corners.add(pair)
            below, above = [], []
            attained = False
            for x, dx, y, dy in sorted(corners):
                require(dx >= 0)
                if x <= 0:
                    h = min(cap, -x/dx) if dx else cap
                    below.append((h, x, dx, y, dy))
                    require(min(y, y+h*dy) >= 0)
                    attained |= min(y, y+h*dy) == 0
                    single += 1
                if x+cap*dx >= 0:
                    l = max(F(0), -x/dx) if dx else F(0)
                    above.append((l, x, dx, y, dy))
            for hi, x, dx, y, dy in below:
                for lo, X, dX, Y, dY in above:
                    if lo > hi:
                        continue
                    c0 = X*y-x*Y
                    c1 = dX*y+X*dy-dx*Y-x*dY
                    c2 = dX*dy-dx*dY
                    choices = [lo, hi]
                    if c2 and lo < -c1/(2*c2) < hi:
                        choices.append(-c1/(2*c2))
                        interior += 1
                    for z in choices:
                        val = c0+z*(c1+z*c2)
                        require(val >= 0, (p, A, z, val))
                        attained |= val == 0 and X+dX*z > x+dx*z
                    combinations_tested += 1
            require(attained, (p, A, "no equality"))
            exact += 1
        tests += len(pts)
    p = F(1, 4)
    # One-sided plateau endpoints from the two limiting cost polygons.
    g = (1-2*p)/(2*p)
    A = p/2
    left1 = 1-g*(A+((1-p)/p*A-A)*p-g*A*(A-p*A))
    left2 = 1-g*(p+g*p*(p+p*p))
    flat = [(A/left1, A/formula(p, A), A/2), (p/left2, p/formula(p, p), p/2)]
    require(flat == [(F(32, 211), F(8, 49), F(1, 16)),
                     (F(16, 43), F(1, 2), F(1, 8))])
    checks = [(F(1, 40), F(1, 82)), (F(1, 11), F(1, 24)),
              (F(1, 4), F(55, 608)), (F(3, 4), F(3, 16))]
    for t, e in checks:
        require(t*formula(p, 2*e) == 2*e)
    return dict(vertices=tests, second_tests=lower, ordinary_budgets=exact,
                single_corners=single, edges=combinations_tested, interior=interior,
                flat_intervals_and_risks=flat, equalizations=checks)


def displaced_owner_stress():
    """Rational checks for (12o-q). Log bounds, binary transfer, trailing
    slices and overlapping releases. No large limiting controller is unrolled.
    """
    def log_interval(x):
        x = F(x)
        require(x > 0)
        if x < 1:
            l, h = log_interval(1/x)
            return -h, -l
        low = log_lo(x)
        return low, low + F(3*(1+x.numerator.bit_length()), 3**43)

    dl, dh = log_interval(3)
    dl, dh = dl/2, dh/2

    def rate(d, y):
        x = F(1, 2)+y/(4*d)
        require(F(1, 2) <= x <= 1)
        al, ah = log_interval(4*x/3)
        bl, bh = log_interval(4*(1-x)) if x < 1 else (F(0), F(0))
        low = x*al+(1-x)*bl
        high = x*ah+(1-x)*bh
        require(0 < low <= high)
        return d*low/dh, d*high/dl

    def below(t):
        return (t.numerator*10**6)//t.denominator

    a, u = F(9, 10), F(1, 10)
    examples = []
    for d in (F(1, 5), F(27, 100), F(3, 10)):
        c = 2*d
        # For all U(v) <= u both upper quantiles saturate.
        end = rate(d, c)[1]
        require(end < min(a, c-u) and rate(d, F(0))[1] < u)
        z0, z1 = rate(d, u)
        require(below(1+z0) == below(1+z1))
        if d == F(1, 5):
            require(2*c < a)
            out = 10**6
        elif d == F(3, 10):
            require(2*c-2*u-z1 > a)
            out = below(1+z0)
        else:
            # At the interior optimum a+v = 2c-U. Bracket the root U.
            l, h = F(7009667, 10**8), F(7009669, 10**8)
            require(0 < l < h < u and l+rate(d, l)[0] > u)
            require(2*l+rate(d, l)[1] < 2*c-a < 2*h+rate(d, h)[0])
            out = below(2*c-h)
            require(out == below(2*c-l))
            # An explicit strict two-level schedule below that optimum.
            y = F(7, 100)
            b0, b1 = rate(d, y)
            v0, v1 = y+b0, y+b1
            require(u < v0 <= v1 < u+z0)
            l1, d0, d1 = F(7, 20), F(199, 1000), F(9399, 20000)
            require(end < min(l1, d0, d1))
            require(d0 < l1 < a and d1 > d0)
            require(d+b0-d0 > v1 and c+b0-d1 > v1)
            require(d0+c > max(v1+l1, c) and d1+c > v1+a)
        examples.append(dict(d=d, optimal=out, free_transfer=below(1+z0)))
    require([t["optimal"] for t in examples] == [1000000, 1009903, 1036178])
    require([t["free_transfer"] for t in examples] == [1013871, 1029179, 1036178])

    # For every deterministic event on up to four direct votes compare
    # its owner probability with a thinned likelihood threshold at the
    # exact same change probability. Include likelihoods at the mass cap.
    trials = 0
    for h, frac in product(range(1, 5), ((1, 4), (1, 3), (49, 100))):
        f, r = frac
        g = r-f
        weights = [(g**j*f**(h-j), f**j*g**(h-j))
                   for j in (i.bit_count() for i in range(1 << h))]
        orders = sorted(weights, reverse=True)
        x = y = 0
        for i in range(1 << len(weights)):
            if i:
                pos = (i & -i).bit_length()-1
                polarity = 1 if (i >> (pos+1)) % 2 == 0 else -1
                x += polarity*weights[pos][0]
                y += polarity*weights[pos][1]
            X, Y = x, y
            for j, k in orders:
                if X <= j:
                    require(0 <= X and Y*j >= X*k)
                    break
                X -= j
                Y -= k
            else:
                require(False, "probability mass overflow")
            trials += 1

    # Each digit is a scaled hazard. A crossing can overshoot the
    # nominal slice mass by more than an entire adjacent batch.
    slices = advances = 0
    for mass in product((0, 1, 2, 5, 13), repeat=6):
        start = 0
        while start < len(mass) and sum(mass[start:]) >= 3:
            end = start
            while sum(mass[start:end+1]) < 3:
                end += 1
            t, left = end, 3
            while left:
                take = min(left, mass[t])
                if take:
                    require(sum(mass[t+1:end+1]) < 3)
                    for finish in range(t+1, len(mass)):
                        if sum(mass[t+1:finish+1]) >= 12:
                            require(finish > end and sum(mass[end+1:finish+1]) >= 3)
                            advances += 1
                    left -= take
                    slices += 1
                t -= 1
            start = end+1
    # A given candidate is registered on at most four attempts. Enumerate
    # all those calendars with two priorities at one old label. At every
    # possible test check both the true input and its assigned priority.
    n = 9
    lengths = (2, 4)
    universe = list(product(range(n), lengths))
    windows = overlaps = earlier = 0
    for cnt in range(1, 5):
        for attempts in combinations(universe, cnt):
            entries = []
            for t, size in attempts:
                begin = (t//size+1)*size
                entries.append((t, size, begin, begin+size))
            for t, size, begin, stop in entries:
                require(t < begin and stop <= t+2*size+1)
                for i in range(t+1, min(n, stop)):
                    pending = [b for j, b, _, z in entries if j < i < z]
                    active = [b for _, b, w, z in entries if w <= i < z]
                    require(size in pending and min(pending) <= size)
                    if i >= begin:
                        require(size in active and min(active) <= size)
                    if active:
                        overlaps += int(min(active) < max(active))
                        earlier += int(i < begin and min(pending) < size)
                    windows += 1
    require(overlaps and earlier)
    return dict(exponent_floors_in_millionths=examples,
                likelihood_tests=trials, trailing_slices=slices,
                batch_advances=advances, pending_slots=windows,
                overlapping_slots=overlaps, early_releases=earlier)


def owner_stress():
    """Exact ROC, copy map in (12i), and the two-root potential in (12j)."""
    tests = labels = addresses = fair = stage = 0
    for h, p, t in product(range(8), (F(1, 4), F(1, 3), F(49, 100)),
                           (F(0), F(1, 40), F(1, 4), F(2, 5), F(1, 2), F(1))):
        ref, base = owner_frontier(p, h, t, 1)
        for c in (1, 2, 3, 17, 100):
            r, psi = owner_frontier(p, h, t, c)
            require(ref/c <= r <= ref and psi <= base)
            tests += 1
    p = F(1, 4)
    examples = []
    for t, expect in ((F(1, 40), F(1, 82)), (F(1, 4), F(1, 10)),
                      (F(2, 5), F(1, 8)), (F(1, 2), F(1, 8))):
        r, psi = owner_frontier(p, 1, t, 1)
        _, lower = owner_frontier(p, 1, t, 2)
        require(psi == expect and r == t/(2+2*t))
        examples.append(dict(t=t, aut=psi, owner=r, two_lower=lower,
                             extra_label=p*t))
    require(examples[0]["two_lower"] == F(1, 84))
    # Replay the one-label coincidence with an actual randomized test.
    # On an opposing answer, contradict with probability 4/82.
    A = 2*examples[0]["aut"]
    u = 2*A
    owner = p*u
    source = (owner+1-(1-p)*u)/2
    require(owner == source/40 == F(1, 82))
    # Worst direction for a transfer in (12j), on the complete boundary.
    B0 = (1-p)/p
    for a in (A, p/(2*B0+3)):
        cap = a/(p-2*a)
        for m, n in product(range(33), repeat=2):
            b = cap*m/32
            gamma = n*B0*b/((1-cap)*32)
            require(0 <= gamma < 1 and a*gamma <= (p-2*a)*(1-gamma)*b)
            stage += 1

    for j in (1, 2):
        k = 2*j+2
        K = 1 << k
        mask = (1 << j)-1
        for law in range(K):
            y, x = law >> j, law & mask
            outside = y >= 1 << (j+1)
            c = ((x << 1) | (1-(y & 1))) if outside else y
            virtual_x = c >> 1
            for s in range(1 << j):
                label = (c << j) | s
                require(0 <= label < K and label >> j == c and label & mask == s)
                labels += 1
            seen = defaultdict(int)
            for w in range(K):
                v, suffix = w & mask, w >> j
                desired = dot(law, w) ^ dot(c, suffix)
                if outside:
                    require((y ^ c) & 1)
                    seen[v, desired] += 1
                else:
                    require(desired == dot(x, v))
                for row, d1, d0 in product(range(1 << j), range(2), range(2)):
                    r = (d1*suffix) ^ (d0 ^ dot(row, virtual_x) ^
                                       (d1*dot(virtual_x, v)))
                    address = (r << j) | row
                    require(0 <= address < K)
                    correct = d0 ^ (d1*desired) if outside else dot(row, x)
                    require(dot(address, law) ^ dot(r, c) == correct)
                    addresses += 1
            if outside:
                for v in range(1 << j):
                    require(seen[v, 0] == seen[v, 1] == (K >> (j+1)))
                    fair += 1
    return dict(primal_dual=tests, examples=examples, potential=stage,
                copy_labels=labels, transformed_addresses=addresses,
                conditionally_fair=fair, special_plateau=owner)


def nuisance_stress():
    """One block bit and two independent, unknown routed bits. Decode from
    8 raw replies with no old w. A one-level frame follows each pilot.
    """
    def emit(t, tape, noise):
        out = 0
        for j in (0, 1):
            bit = (t >> (j+1)) & 1
            data = t & 1
            a = (tape >> (3*j)) & 1
            rows = (bit, a*data, bit ^ (a*data))
            y = [r ^ ((noise >> (4*j+i)) & 1) for i, r in enumerate(rows)]
            check = y[0] ^ y[1] ^ y[2]
            spare = (tape >> (3*j+2)) & 1
            last = (bit ^ (a*data)) if check else data*spare
            y.append(last ^ ((noise >> (4*j+3)) & 1))
            out |= sum(r << (4*j+i) for i, r in enumerate(y))
        return out

    def reconstruct(t, tape, word):
        # Candidate residuals from the received bits, not their emission masks.
        f = 0
        for j in (0, 1):
            offset = 4*j
            z = (word >> offset) & 15
            pilot = 2 << j
            a = (tape >> (3*j)) & 1
            last = pilot ^ a if (z & 7).bit_count() % 2 else (tape >> (3*j+2)) & 1
            for i, u in enumerate((pilot, a, a ^ pilot, last)):
                f |= (dot(t, u) ^ ((z >> i) & 1)) << (offset+i)
        return f

    # Projected masses relative to 1/2,1/4,1/4 for depth one. The second
    # negative check has the extra X sign, as in the nested construction.
    rel = ((F(5, 4), F(3, 4), F(3, 4)),
           (F(3, 4), F(3, 4), F(7, 4)))
    count = identities = 0
    both = []
    for t in range(8):
        # Spare entries at constrained slots are not enumerated twice.
        designs = [v for v in range(64) if not v & 18]
        totals = [[0]*8 for _ in range(256)]
        for tape in designs:
            records = set()
            for noise in range(256):
                word = emit(t, tape, noise)
                records.add(word)
                require(reconstruct(t, tape, word) == noise)
                for alt in range(8):
                    if (alt ^ t) & 1:
                        alt_noise = reconstruct(alt, tape, word)
                        totals[noise][alt] += 3**(8-alt_noise.bit_count())
                count += 1
            require(len(records) == 256)
        for noise, col in enumerate(totals):
            word = emit(t, 0, noise)
            for alt in range(8):
                if not (alt ^ t) & 1:
                    continue
                ratio = F(1)
                for j in range(2):
                    y = (word >> (4*j)) & 15
                    wrong = (y ^ (alt >> (j+1))) & 1
                    first = (y & 7).bit_count() & 1
                    second = (y & 11).bit_count() & 1
                    idx = first*(1+second)
                    ratio *= (1+(-1)**wrong*F(1, 2))*rel[wrong][idx]
                require(F(col[alt], len(designs)*4**8) == ratio/256)
                identities += 1
        both.append(totals)
    # Independent test of the direction average in (53), using these
    # smaller exact frames in place of the calibrated segment. One
    # global bit is mixed with each of two actual two-bit directions.
    mixed = []
    for noise in range(256):
        ratio = F(1)
        for j in (0, 1):
            z = (noise >> (4*j)) & 15
            a = (z & 7).bit_count() & 1
            idx = a*(1+((z & 11).bit_count() & 1))
            ratio *= (3*rel[0][idx]+rel[1][idx])/4
        mixed.append(ratio/256)
    def assignment(t, a, b):
        return (t & 1) | (dot(t, a) << 1) | (dot(t, b) << 2)
    averaged = 0
    for theta in range(4):
        for diff in (1, 3):
            idxs = [(assignment(theta, a, b), assignment(theta ^ diff, a, b))
                    for a, b in product(range(4), repeat=2)]
            for noise in range(256):
                total = sum(both[t][noise][other] for t, other in idxs)
                require(F(total, 16*len(designs)*4**8) == mixed[noise])
                averaged += 1
    return dict(complete_words=count, distinct_block_likelihoods=identities,
                true_direction_averages=averaged)


def streaming_stress():
    """Small literal length codes, then one symbolic-size arithmetic layout.
    No matrix search or stochastic simulation is claimed for the large case.
    """
    labels = 0
    for k in range(4, 15):
        used = set()
        offset = 0
        u = k
        while u > 3:
            n = u//2
            for t in range(n):
                for prefix, replies in product(range(1 << (k-u)), range(1 << t)):
                    key = (1 << t)-1+replies
                    label = offset+prefix*((1 << n)-1)+key
                    require(label not in used and label < 1 << k)
                    used.add(label)
                    old, field = divmod(label-offset, (1 << n)-1)
                    length = (field+1).bit_length()-1
                    require((old, length, field+1-(1 << length)) == (prefix, t, replies))
                    labels += 1
            offset += (1 << (k-u))*((1 << n)-1)
            u -= max(1, n//3)
    # Use conservative 1/6 capacity and a_j=y+j, to test alignment and
    # reserve inequalities. Neither simplification is needed by the proof.
    k, y, Cden = 10**21, 10**5, 6
    z = 10**19
    h, T = z*Cden, 8*k
    cutoff = (30000*Cden)**2*y
    u = k
    blocks = []
    start = 0
    while u > cutoff:
        n = u//2
        j = len(blocks)
        a = y+j
        # Floor the lower code dimension conservatively.
        rad = 256*(n//Cden+1)*a
        b = 9*n//(10*Cden)-isqrt(rad)-1
        require(4096*a*Cden <= n and n <= 4*b*Cden)
        blocks.append((start, start+n, n-Cden*b))
        start += n
        u -= b
    require(2*u > cutoff >= u and z >= 128*cutoff)
    last = 100*u*Cden
    require(start+last <= T and 5*last <= 4*h)
    counts = [0]*len(blocks)
    root = pos = 0
    shortest = h
    while start+last-pos > h:
        end = min(start, pos+h)
        require(5*(end-pos) >= h)
        length, idx = max((min(end, b)-max(pos, a), i)
                          for i, (a, b, _) in enumerate(blocks))
        require(length*180*Cden >= h)
        counts[idx] += 1
        pos = end
        root += 1
        shortest = min(shortest, length)
    for visits, (a, b, surplus) in zip(counts, blocks):
        require(visits*h <= b-a+2*h and 40000*Cden*visits <= surplus)
    require(start+last-pos <= h and sum(counts) == root)
    return dict(toy_labels=labels, ledger_only=dict(k=k, cap=h, T=T, slots=start+last,
                terminal_dimension=u, blocks=len(blocks), preliminary_roots=root,
                shortest_mixed_segment=shortest))


def calibrated_pair(depth, p):
    """Law of the two hidden signs after all-negative conditioning.
    Marginalize unexposed positions by parity, independently of (49).
    """
    gap = 1-2*p
    masks = nested_masks(depth)
    n = masks[-2].bit_length()
    u = 1 << (n-2)
    v = masks[-1] ^ u ^ (1 << n)
    require(v.bit_count() == depth-1)
    # Syndrome plus the two latent bits. Columns with the same pattern
    # can be XOR-ed first. The parity of m identical columns has bias gap^m.
    groups = defaultdict(int)
    for j in range(n):
        col = sum(((r >> j) & 1) << i for i, r in enumerate((*masks[:-1], u, v)))
        groups[col] += 1
    dist = {0: 1}
    den = p.denominator
    for col, size in groups.items():
        total = den**size
        bias = (den-2*p.numerator)**size
        even = (total+bias)//2
        new = defaultdict(int)
        for z, val in dist.items():
            new[z] += even*val
            new[z ^ col] += (total-even)*val
        dist = new
    syndrome = (1 << depth)-1
    counts = [dist[syndrome | (t << depth)] for t in range(4)]
    require(sum(dist.values()) == den**n)
    success = F(sum(counts), den**n)
    require(success == (1-gap**(1 << depth))/(1 << depth))
    joint = {((-1)**(t & 1), (-1)**(t >> 1)): F(c, sum(counts))
             for t, c in enumerate(counts)}
    r = sum(vv*mu for (uu, vv), mu in joint.items())
    require((1-gap**2)*gap**(depth-1)/2 <= r <= 1)
    require(sum(uu*mu for (uu, vv), mu in joint.items()) == gap)
    require(sum(uu*vv*mu for (uu, vv), mu in joint.items()) == 0)
    if depth == 3:
        literal = [0]*4
        for word in range(1 << n):
            if all(dot(word, x) for x in masks[:-1]):
                j = word.bit_count()
                literal[dot(word, u)+2*dot(word, v)] += (
                    p.numerator**j * (den-p.numerator)**(n-j))
        require(counts == literal)
    return r, joint, success


@lru_cache(None)
def complementary_plan(depth, bits):
    """Check membership masks (slot indices as bits) on the specified
    projection history. Negative signs are ones. Look ahead by at
    most one check when supplying a mask to an executing tree.
    """
    size = 1 << depth
    keep = (1 << size)-1
    raw, carried = [keep], [keep]
    flag = 1
    if bits & 1:
        for j in range(1, depth+1):
            size //= 2
            start = (2 << depth)-2*size
            query = ((1 << size)-1) << start
            for i in range(j):
                pos = (2 << depth)-(2 << (depth-i))
                active = keep & (((1 << (1 << (depth-i)))-1) << pos)
                require(active.bit_count() == 2*size)
                low = active & -active
                require(active == ((1 << (2*size))-1)*low)
                query |= ((1 << size)-1)*low
            raw.append(query)
            if j < depth:
                negative = bits >> j & 1
                keep = query if negative else query ^ keep
                flag = 1 if negative else flag ^ 1
                carried.append(keep)
    return tuple(raw), tuple(carried), flag if bits & 1 else 0


def complementary_trace(depth, noise, wrong):
    trace = 0
    for j in range(depth+1):
        mask = complementary_plan(depth, trace)[0][j]
        trace |= (dot(noise, mask) ^ wrong) << j
        if trace == 0:
            break
    return trace


@lru_cache(None)
def complementary_density(depth, gap, wrong):
    """Full adaptive projection law by exact polynomial evaluation, without
    using the negative-set permutation or a simulated guess probability.
    """
    n = (2 << depth)-1
    powers = [gap.numerator**i * gap.denominator**(n-i) for i in range(n+1)]
    out = {}
    for bits in [0, *range(1, 1 << (depth+1), 2)]:
        masks = complementary_plan(depth, bits)[0]
        signs = []
        words = [0]
        for j, q in enumerate(masks):
            signs.append(-1 if ((bits >> j) ^ wrong) & 1 else 1)
            words += [w ^ q for w in words]
        mult = [1]
        for sign in signs:
            mult += [sign*s for s in mult]
        value = F(sum(s*powers[w.bit_count()] for s, w in zip(mult, words)),
                  powers[0]*(1 << len(masks)))
        require(value > 0)
        out[bits] = value
    require(sum(out.values()) == 1)
    return out


def complementary_test(depth, probs):
    return sum(prob*(1-2*(bits >> depth))*complementary_plan(depth, bits)[2]
               for bits, prob in probs.items())


def complementary_stress():
    """(19a1), (19d-e) and (49) on the complementary path geometry."""
    cases = paths = atoms = maps = pairs = zero_sums = moments = singles = 0
    gains = []
    for depth in range(1, 9):
        n = (2 << depth)-1
        fair = complementary_density(depth, F(0), 0)
        reps = [0, *range(1, 1 << (depth+1), 2)]
        require(len(fair) == 1+(1 << depth))
        require(sum(fair[t] for t in reps if complementary_plan(depth, t)[2]) >= F(1, 4))
        for p in (F(1, 4), F(1, 3), F(49, 100)):
            gap = 1-2*p
            rho = gap**(1 << depth)
            left, right = [complementary_density(depth, gap, x) for x in range(2)]
            require(complementary_test(depth, left) == 0)
            require(complementary_test(depth, right) <= -gap**(depth+1)/108)
            for i in reps:
                require(left[i] == fair[i]*(1-rho if i else 1+rho))
                require(fair[i]/9 <= right[i] <= 3*fair[i])
                if i and i < 1 << depth:
                    token = i ^ (1 << depth)
                    delta = (right[i]-right[token])/(right[i]+right[token])
                    if complementary_plan(depth, i)[2]:
                        require(-gap <= delta <= -gap**(depth+1)/3)
                    else:
                        require(delta == 0)
                paths += 1
            sep = sum((left[i]-right[i])**2/fair[i] for i in reps)
            require(gap**(2*depth+2)/108**2 <= sep <= 6)
            require(sep <= 256*gap**(2*depth+2))
            for wrong, law in enumerate((left, right)):
                div = sum((law[i]-fair[i])**2/fair[i] for i in reps)
                require(div <= 2*rho**2+2*wrong*sep)
                if depth <= 3:
                    counts = Counter()
                    weights = [p.numerator**j * (p.denominator-p.numerator)**(n-j)
                               for j in range(n+1)]
                    for noise in range(1 << n):
                        trace = complementary_trace(depth, noise, wrong)
                        counts[trace] += weights[noise.bit_count()]
                        atoms += 1
                    require({t: F(c, p.denominator**n) for t, c in counts.items()} == law)
            if depth >= 3 and depth <= 6:
                _, table, stop = calibrated_pair(depth, p)
                for tr in range(1, 1 << depth, 2):
                    raw, keep, _ = complementary_plan(depth, tr)
                    # Recover selected first coordinates from the carried halves.
                    u = 1 << (n-3)
                    v = raw[-1] ^ u ^ (1 << (n-1))
                    require(v.bit_count() == depth-1 and u & raw[-1])
                    words = {0: 1}
                    for j, q in enumerate(raw[:-1]):
                        w = 1-2*((tr >> j) & 1)
                        words.update({s ^ q: w*z for s, z in words.items()})
                    for a, b in product(range(2), repeat=2):
                        subset = a*u ^ b*v
                        num = sum(z*gap**((s ^ subset).bit_count()) for s, z in words.items())
                        value = sum(m*x**a*y**b for (x, y), m in table.items())
                        require(num/(1-rho) == value)
                        moments += 1
                    require((left[tr]+left[tr | (1 << depth)]) == stop)
                    require(stop * (1 << (depth-1)) == (1-rho)/2)
                    pairs += 1
            if gap == F(1, 2) and depth <= 5:
                old = [nested_weights(nested_masks(depth), gap, w) for w in (0, 1)]
                stop = sum((x-y)**2 * 2**min(i+1, depth+1)
                           for i, (x, y) in enumerate(zip(*old)))
                gains.append(dict(depth=depth, stopped=stop, complementary=sep,
                                  statistic=complementary_test(depth, right)))
            cases += 1

        # Structural test on each history with the first negative sign.
        for tr in range(1, 1 << depth, 2):
            raw, keep, _ = complementary_plan(depth, tr)
            old = [0]
            for j in range(1, depth+1):
                old += [x ^ raw[j-1] for x in old]
                # Remove every slot of the fresh group.
                z = raw[j] & ((1 << raw[j-1].bit_length())-1)
                sizes = [(z ^ x).bit_count() for x in old]
                require(min(sizes) >= (1 << (depth-j))+j-1 >= depth)
                require(sum(F(1, 1 << b) for b in sizes) <= F(6, 1 << depth))
                for x in old:
                    require((x ^ z).bit_count() == (x ^ z ^ keep[j-1]).bit_count())
                    zero_sums += 1
                # A single flip must satisfy either possible final outcome
                # in exactly 2^(depth-j) positions, on the same prefix.
                for out in range(2):
                    h = 0
                    for i in range(1 << depth):
                        if all(((x >> i) ^ (tr >> t)) & 1 == 0
                               for t, x in enumerate(raw[:j])) and (z >> i) & 1 == out:
                            h += 1
                    require(h == 1 << (depth-j))
                    singles += 1

    # Small full-word likelihood identity, complement used even at a
    # positive second check. Rebuild addresses in time order from replies.
    depth, gap, n = 2, F(1, 2), 7
    right = [complementary_density(depth, gap, w) for w in (0, 1)]
    fair = complementary_density(depth, F(0), 0)
    trials = complementary = 0
    for target, guess, wrong_target in product(range(2), repeat=3):
        for noise in range(1 << n):
            trace = complementary_trace(depth, noise, target ^ guess)
            total = 0
            for design in range(1 << n):
                diff, word, stage, actual = 0, 0, 0, 0
                for j in range(n):
                    plan = complementary_plan(depth, actual)[0]
                    mask = plan[stage] if stage < len(plan) else 0
                    checking = mask.bit_length() == j+1
                    if checking:
                        h = target ^ wrong_target ^ dot(mask, diff)
                        reply = target ^ ((noise >> j) & 1) ^ dot(mask, (word ^ noise) & ((1 << j)-1))
                    else:
                        h = (design >> j) & 1
                        reply = (noise >> j) & 1
                    diff |= h << j
                    word |= reply << j
                    if checking:
                        actual |= (guess ^ dot(mask, word)) << stage
                        stage += 1
                require(actual == trace)
                total += 3**(n-(noise ^ diff).bit_count())
                trials += 1
                complementary += trace == 1 or trace == 5
            ratio = right[guess ^ wrong_target][trace]/fair[trace]
            require(F(total, 4**n) == ratio)
            maps += 1
    require(complementary > 0)
    return dict(cases=cases, projected_traces=paths, literal_noise=atoms,
                correct_sign_pair_paths=pairs, pair_moments=moments,
                single_flip_counts=singles, toggled_terms=zero_sums,
                full_word_identities=maps, designs=trials,
                positive_second_continues=complementary, comparisons=gains)


def ancestry_stress():
    """(19d) with arbitrary choices of an earlier negative product.
    The current mask can select entire or empty cells off its toggle.
    No nested ordering of the blocks is assumed.
    """
    leaves = skipped = translated = products = pivots = bit_counts = 0
    longest_skip = 0
    for depth in range(1, 5):
        for length in (depth, depth+2):
            for pattern in range(2):
                for history in range(1, 1 << depth, 2):
                    # Each parity from the earlier checks can be the toggle
                    # exactly when its product is negative at this history.
                    menus = [[x for x in range(1 << j) if dot(x, history)]
                             for j in range(1, depth+1)]
                    for choices in product(*menus):
                        first = 1 << length
                        n = first
                        masks = [(1 << first)-1]
                        fresh = list(masks)
                        for j, g in enumerate(choices, 1):
                            cells = defaultdict(list)
                            for i in range(n):
                                a = sum(((w >> i) & 1) << t for t, w in enumerate(masks))
                                cells[a].append(i)
                            z = 0
                            for lab, cell in cells.items():
                                if dot(lab, g):
                                    require(len(cell) % 2 == 0)
                                    z |= sum(1 << i for i in cell[pattern::2])
                                elif (lab+pattern+j) % 3:
                                    z |= sum(1 << i for i in cell)
                            if j < depth:
                                count = (1+2*((j+pattern) % 2)) << (length-j)
                                fresh.append(((1 << count)-1) << n)
                                masks.append(z | fresh[-1])
                                n += count
                        old = [0]
                        for mask in masks:
                            old += [w ^ mask for w in old]
                        # Follow last nonzero indices from the final mask.
                        chain = []
                        j = depth
                        while j:
                            j = choices[j-1].bit_length()-1
                            chain.append(j)
                        chain.reverse()
                        r = len(chain)
                        require(chain[0] == 0)
                        skipped += r < depth
                        longest_skip = max(longest_skip, depth-r)
                        signs = [1-2*dot(w, history) for w in range(len(old))]
                        delta = old[choices[-1]]
                        shifts = [z ^ w for w in old]
                        weights = [v.bit_count() for v in shifts]
                        require(min(weights) >= (1 << (length-r))+r-1 >= length)
                        for value in shifts:
                            require(value.bit_count() == (value ^ delta).bit_count())
                            for t, j in enumerate(chain):
                                m, rem = divmod(fresh[j].bit_count(), 1 << (r-t))
                                require(rem == 0 and m > 0)
                                require(m <= (value & fresh[j]).bit_count()
                                        <= fresh[j].bit_count()-m)
                                pivots += 1
                            translated += 1
                        for bit in range(2):
                            singles = sum(all(dot(1 << i, w) == ((history >> t) & 1)
                                              for t, w in enumerate(masks))
                                          and dot(1 << i, z) == bit for i in range(first))
                            require(singles == (1 << (length-depth)))
                            bit_counts += 1
                        for base in (2, 3, 50):  # Delta = 1/base
                            powers = [base**(n-i) for i in range(n+1)]
                            branch = sum(s * powers[w.bit_count()] for s, w in zip(signs, old))
                            require(branch == powers[0]-powers[first])
                            require(sum(powers[j] for j in weights) <= 6*powers[length])
                            require(sum(s*powers[j] for s, j in zip(signs, weights)) == 0)
                            for u in (0, 1, z & -z, ((1 << n)-1)//7, old[-1] >> 1):
                                mu = sum(s*powers[(w ^ u).bit_count()]
                                         for s, w in zip(signs, old))
                                mv = sum(s*powers[(w ^ u).bit_count()]
                                         for s, w in zip(signs, shifts))
                                require(abs(mu*mv)*base**length <= 64*branch**2)
                                products += 1
                        leaves += 1
    require(longest_skip == 3)
    return dict(geometries=leaves, missing_ancestors=skipped, largest_skip=longest_skip,
                translates=translated, group_counts=pivots,
                single_flip_counts=bit_counts, conditional_products=products)


def long_segment_stress():
    """(53a). Small slow traces, two adaptive fast frames and all pilot
    flips. Use exact densities for both targets. No rare-event estimate
    is inferred from the short lengths in this part.
    """
    histories = ratios = products = positive = 0
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        gap = 1-2*p
        for depth in (1, 2, 3):
            fair = complementary_density(depth, F(0), 0)
            q = [complementary_density(depth, gap, i) for i in range(2)]
            for first_weight in (0, 1, 2):
                # A direct pilot in the toy initializer. For a fair target
                # each observed pilot is fair, with posterior weights 1-p,p.
                for pilot in range(2):
                    prior = [p if t != pilot else 1-p for t in range(2)]
                    normal = [F(0), F(0)]
                    mix_mass = F(0)
                    for a, b in product(fair, repeat=2):
                        swap = int(q[0][a] < q[1][a])
                        change = int(first_weight == 0 and swap)
                        decisions = [pilot, pilot ^ change]
                        law = [q[decisions[0] ^ t][a]*q[decisions[1] ^ t][b]
                               for t in range(2)]
                        mixture = sum(x*y for x, y in zip(prior, law))
                        mix_mass += mixture
                        density = mixture/(fair[a]*fair[b])
                        for t in range(2):
                            ratio = mixture/law[t]
                            require(ratio > 0)
                            normal[t] += ratio*law[t]
                            positive += ratio > 1
                            # A fair direction flip at the competitor gives
                            # the same projected density as averaging the
                            # nuisance target, including both pilot factors.
                            other = sum((1+(-1)**(pilot ^ t ^ flip)*gap) *
                                        law[t ^ flip] for flip in range(2))
                            require(other == 2*fair[a]*fair[b]*density)
                            ratios += 1
                        histories += 1
                    require(normal == [1, 1] and mix_mass == 1)
                    products += 1
    require(positive > 0)

    # Exact evolution of the tentative majority and the number of wrong
    # guesses made before a batch. A concrete initializer has failure
    # 27^(-r), each subsequent prediction has conditional error <=1/64.
    # 9/7 > exp(1/4) and 3^(-r) < exp(-r).
    checks = states = 0
    for r in (1, 2, 3, 8, 12):
        den = 27**r
        cur = Counter({(r, 0, False): den-1, (-r, 0, True): 1})
        for m in range(48):
            bad = sum(v for (lead, j, initial), v in cur.items()
                      if lead < 0 or (lead == 0 and initial))
            require(F(bad, den) <= F(2, 3**r)*F(5, 8)**m)
            new = Counter()
            for (lead, j, initial), weight in cur.items():
                wrong = int(lead < 0 or (lead == 0 and initial))
                # The optional dependence on current state tests feedback.
                miss = 1 if (lead+m+j) % 3 else 0
                new[lead+1, j+wrong, initial] += weight*(64-miss)
                if miss:
                    new[lead-1, j+wrong, initial] += weight*miss
                states += 1
            cur = new
            den *= 64
            require(sum(cur.values()) == den)
            num = sum(weight*9**j*7**(m+1-j) for (_, j, _), weight in cur.items())
            require(F(num, den*7**(m+1)) <= 1+F(20, 3**r))
            checks += 1
    return dict(histories=histories, conditional_ratios=ratios, ratios_above_one=positive,
                normalized_mixtures=products, integer_count_states=states,
                weighted_occupations=checks)


def calibrated_stress():
    signs = (-1, 1)
    pairs = atoms = additions = predictions = truncated = digits = 0
    correlated = trees = 0
    cases = []
    sample = None
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        gap = 1-2*p
        for depth in range(3, 9):
            r, law, branch = calibrated_pair(depth, p)
            success = branch * (1 << (depth-1))
            require(success == (1-gap**(1 << depth))/2)
            pairs += 1
            if depth == 3:
                atoms += 1 << 14
                if p == F(1, 4):
                    sample = dict(depth=3, p=p, success=success, r=r,
                                  joint=[law[i] for i in product(signs, repeat=2)])
            if depth > 5:
                continue
            for x, y in product((0, F(1, 3), -gap, 1), repeat=2):
                # Prepare once. Include all discarded pairs, a rejected
                # addition, then a timeout after a bounded number of retries.
                mass = moment = F(0)
                for (u, v), a in law.items():
                    for l1, l2, flip in product(signs, repeat=3):
                        z = u*v*l1*l2*flip
                        prob = a*(1+l1*x)*(1+l2*y)*(1+flip*gap)/8
                        if z == 1:
                            mass += prob
                            moment += prob*u*l1
                require(mass == F(1, 2) and moment/mass == gap*(x+r*y))
                additions += 1
                for cap in (1, 2, 5):
                    failure = (1-success*mass)**cap
                    total = sum((1-success*mass)**i for i in range(cap))
                    require(failure+total*success*mass == 1)
                    require(total*success*moment == (1-failure)*gap*(x+r*y))
                    truncated += 1

            # Include perfect positive and negative correlation. Conditioning
            # on either branch of a fresh gate must preserve the joint input.
            for x, corr in product((F(-1, 3), 0, gap), signs):
                prior = {(j, j*corr): F(1+j*x)/2 for j in signs}
                mass = defaultdict(F)
                new_mean = F(0)
                for (l1, l2), mu in prior.items():
                    for (u, v), a in law.items():
                        for flip in signs:
                            z = u*v*l1*l2*flip
                            prob = mu*a*(1+flip*gap)/2
                            mass[l1, l2, z] += prob
                            if z == 1:
                                new_mean += 2*prob*u*l1
                for (l1, l2), mu in prior.items():
                    require(all(2*mass[l1, l2, branch] == mu for branch in signs))
                require(new_mean == gap*x*(1+r*corr))
                correlated += 1

    # (50)-(52). Build the signed-digit chains and reduce both actual
    # combining trees using the conditional moments, including zero siblings.
    for p in (F(1, 4), F(1, 3), F(2, 5), F(7, 16), F(49, 100)):
        gap = 1-2*p
        Dq = (1/gap-1)/2
        D = -(-Dq.numerator//Dq.denominator)
        d = (D-1).bit_length()
        for power in (32, 64):
            eps = F(1, 1 << power)
            depth = 3
            while gap**(1 << depth) > eps:
                depth += 1
            r, law, _ = calibrated_pair(depth, p)
            b = gap*r
            h = 1
            while gap**(h-1) > eps:
                h += 1
            w = 1 if D == 1 else max(gap**D*r, b**d)
            R = gap*w
            P0 = 8*(1 << depth)
            slots = 2*(P0+1)*(D*h+D*D+2*D)+(3*D+2)*P0+D+1
            gamma = gap**3*r*w
            require(0 < gamma**2/(128*(2*slots+2)) <= gap**2)
            cases.append(dict(p=p, power=power, depth=depth, columns=D, h=h,
                              slots=2*slots+2, use_scaled=D > 1 and w == b**d))
            for m in (F(-1), -gap, F(-1, 2), F(-1, 7), F(0), F(1, 7), gap,
                      F(1, 2), F(1)):
                vals = []
                residual = m
                for _ in range(h):
                    a, c = residual.numerator, residual.denominator
                    val = ((2*abs(a)+c-1)//(2*c))*(-1 if a < 0 else 1)
                    require(abs(val) <= D and abs(residual-val) <= F(1, 2))
                    vals.append(val)
                    digits += 1
                    residual = (residual-val)/gap
                approx = sum(v*gap**j for j, v in enumerate(vals))
                require(abs(m-approx) <= eps/2)
                columns = []
                for i in range(D):
                    cur = F(0)
                    for val in reversed(vals):
                        sign = (1 if val > i else -1 if val < -i else 0)
                        cur = gap*cur+b*sign
                    columns.append(cur)
                require(sum(columns) == b*approx)
                if D == 1:
                    t = columns[0]
                else:
                    versions = []
                    for scaled in (False, True):
                        layer = {i if scaled else 1 << i: v
                                 for i, v in enumerate(columns)}
                        gates = 0
                        for _ in range(d if scaled else D):
                            parents = {j//2 for j in layer}
                            gates += len(parents)
                            layer = {i: ((b if scaled else gap)*layer.get(2*i, 0)
                                         +b*layer.get(2*i+1, 0)) for i in parents}
                        weight = b**d if scaled else gap**D*r
                        require(gates <= (2*D-1 if scaled else D**2))
                        require(layer == {0: weight*sum(columns)})
                        versions.append((weight, layer[0]))
                        trees += 1
                    weight, t = max(versions)
                    require(weight == w)
                require(abs(t-b*w*m) <= eps and gap*b*w == b*R)
                final = F(0)
                for X in signs:
                    active = mean = F(0)
                    for (u, v), a in law.items():
                        for R1, T1, f1, f2 in product(signs, repeat=4):
                            prob = (a*(1+R1*R)*(1+T1*t)
                                    *(1+gap*f1)*(1+gap*f2)/16)
                            if X*u*v*T1*R1*f1 == -1:
                                active += prob
                                mean += prob*(-u*T1*f2)
                    require(active == F(1, 2))
                    require(mean/active == gap*(b*R*X-gap*t))
                    require(X*(mean/active+gap**2*t) == gamma)
                    final += (1+m*X)*mean/(2*active)
                    predictions += 1
                require(abs(final) <= eps)
    return dict(pairs=pairs, literal_noise_atoms=atoms,
                additions=additions, correlated_additions=correlated,
                truncated_retries=truncated, signed_digits=digits, trees=trees,
                conditional_predictions=predictions, settings=cases, example=sample)


def posterior_grid_stress():
    """(53b-d). Reduce actual scaled gates to conditional means, then
    evaluate the two last checks by their raw hidden signs. A separate
    ternary tree checks the pathwise log-bias charges without logarithms.
    """
    signs = (-1, 1)
    trees = outputs = atoms = prefixes = paths = charged = 0
    high = decreased = mixtures = 0
    records = []
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        gap = 1-2*p
        for depth in (3, 4):
            r, law, _ = calibrated_pair(depth, p)
            b = gap*r
            for a in (1, 2, 3, 5):
                d = (a-1).bit_length()
                w = b**d
                gamma = gap**2*b*a*w
                require(0 < gamma <= gap**2*b)
                for j in range(-a, a+1):
                    means = []
                    for count, factor in ((j, b), (a, gap)):
                        layer = [factor*((i < count)-(i < -count)) for i in range(1 << d)]
                        while len(layer) > 1:
                            layer = [gap*r*layer[i]+b*layer[i+1]
                                     for i in range(0, len(layer), 2)]
                        require(layer == [w*factor*count])
                        means.append(layer[0])
                        trees += 1
                    x, y = means
                    for target in signs:
                        mass = moment = F(0)
                        for (u, v), mu in law.items():
                            for t, c, f1, f2 in product(signs, repeat=4):
                                wt = mu*(1+t*x)*(1+c*y)*(1+gap*f1)*(1+gap*f2)/16
                                if target*u*v*t*c*f1 == -1:
                                    mass += wt
                                    moment -= wt*u*t*f2
                                atoms += 1
                        require(mass == F(1, 2))
                        require(moment == mass*gamma*(target-F(j, a)))
                        outputs += 1

    # One literal coefficient and two enlarged toy coefficients. Here
    # preparation is complete. The first sign can discard the second.
    # Keep unconditional plus and minus masses from the initial pilot.
    for gamma, a in ((F(3, 136), 1), (F(1, 4), 2), (F(1, 3), 5)):
        dist = [(F(3, 4), F(1, 4), F(1), F(0), F(0))]
        err = []
        for i in range(8):
            require(sum(x+y for x, y, *_ in dist) == 1)
            require(sum(x for x, *_ in dist) == F(3, 4))
            e = sum(2*min(x, y) for x, y, *_ in dist)
            require(e <= (1-gamma**2/256)**i)
            err.append(e)
            mixtures += 1
            for x, y, ratio, cost, bound in dist:
                require(ratio == x+y and cost*a*a <= bound <= gamma**2*i)
                charged += 1
            if i == 7:
                break
            more = []
            for x, y, ratio, cost, bound in dist:
                m = (x-y)/(x+y)
                t = F(round(a*m), a)
                b = gamma*(m-t)
                q = gamma**2*min(F(1), a*a*(1-abs(m)))
                require(abs(t) <= 1 and abs(t-m) <= F(1, 2*a))
                require(a*a*b*b <= q)
                decreased += q < gamma**2
                high += abs(t) == 1
                more.append((x/2, y/2, ratio/2, cost, bound+q))
                for z in signs:
                    more.append((x*(1+z*gamma*(1-t))/4, y*(1-z*gamma*(1+t))/4,
                                 ratio*(1+z*b)/4, cost+b*b, bound+q))
                prefixes += 1
            dist = more
        for v in range(8):
            require(sum(err[v:])*gamma**2*a*a <= 512*a*a*(1-gamma**2/256)**v)
        records.append(dict(gamma=gamma, a=a, pilot_ambiguity=err[0],
                            final_ambiguity=err[-1], expected_charge=sum((x+y)*c
                                for x, y, _, c, _ in dist)))
        paths += len(dist)
    require(high > 0 and decreased > 0)
    return dict(trees=trees, final_checks=outputs, hidden_atoms=atoms,
                posterior_prefixes=prefixes, ternary_paths=paths,
                sum_checks=charged, mixtures=mixtures, endpoint_roundings=high,
                reduced_charges=decreased, toy_tables=records)


def noisy_rank_stress():
    """Subspace obstruction in (12y-z). Ordered tuples may repeat and
    may include zero. Verify their moments from a separate XOR recurrence.
    """
    from math import prod

    tuples = tests = subsets = moments = 0
    hist = Counter()
    # Symbols in a tiny ambient space. Counts are by sequence, not by orbit.
    for k, length in ((2, 8), (3, 4), (3, 6), (4, 4)):
        M = 1 << k
        profiles = set()
        for tail in product(range(M), repeat=length-1):
            last = 0
            for x in tail:
                last ^= x
            space = [0]
            extra = []
            for x in tail+(last,):
                if x in space:
                    extra.append(space.index(x))
                else:
                    space += [y ^ x for y in space]
            r = length-len(extra)
            require(len(space) == 1 << r)
            used = 0
            for e in extra:
                used ^= e
            h = max(extra, key=int.bit_count)
            require(used == (1 << r)-1 and h.bit_count()*len(extra) >= r)
            profiles.add((r, h))
            hist[k, length, r] += 1
            tuples += 1
        for r, b in sorted(profiles):
            h = b.bit_count()
            for p, flip in product((F(1, 4), F(1, 3), F(49, 100)), range(2)):
                delta = 1-2*p
                def term(x):
                    return 1+delta*(-1)**(x ^ flip)
                total = sum(prod(term((y >> j) & 1) for j in range(r))
                            * term(dot(y, b)) for y in range(1 << r))
                require(total == (1 << r)*(1+((-1)**flip*delta)**(h+1)))
                tests += 1

    for k in (2, 3, 4):
        M = 1 << k
        for mask in range(1, 1 << M, 97 if k == 4 else 1):
            support = [t for t in range(M) if (mask >> t) & 1]
            beta = [sum((-1)**dot(w, t) for t in support) for w in range(M)]
            counts = [1]+[0]*(M-1)
            for l in range(1, 9):
                counts = [sum(counts[x ^ t] for t in support) for x in range(M)]
                if l % 2 == 0:
                    require(sum(v**l for v in beta) == M*counts[0])
                    for threshold in (F(1, 8), F(1, 4), F(1, 2)):
                        n = sum(abs(v) >= threshold*len(support) for v in beta)
                        require(n*(threshold*len(support))**l <= M*counts[0])
                    moments += 1
            subsets += 1
    require(sum(hist.values()) == tuples)
    return dict(zero_sum_tuples=tuples, rank_histogram=[
        [*key, value] for key, value in sorted(hist.items())],
        tilted_factors=tests, supports=subsets, fourier_moments=moments)


def second_payment_stress():
    """(12ag-an). Enumerate *adaptive* noiseless parity trees on the
    hidden fair activations. The selected-set identity is checked after
    averaging across the leaves of each separate tree.
    """
    trees = cases = leaves = literal = merged = biased = 0
    transforms = permutations = equal = 0
    for a, b, c in product(range(8), repeat=3):
        trees += 1
        spectra = Counter()
        for active in range(8):
            cases += 1
            groups = defaultdict(list)
            for word in range(8):
                f = word & active
                first = dot(f, a)
                w = c if first else b
                groups[first, dot(f, w)].append(f)
                # sqrt(3) times the unnormalized surrogate, jointly
                # with the score numerator 1 - 4 F on each coordinate.
                spectra[f, 3*(active.bit_count()-2*f.bit_count())] += 1
                literal += 1
            sq = selected = 0
            for (first, _), values in groups.items():
                x, y = a & active, (c if first else b) & active
                space = {0, x, y, x ^ y}
                rank = len(space).bit_length()-1
                coordinates = [i for i in (1, 2, 4) if i & active]
                keep = sum(i for i in coordinates if i in space or any(
                    (i ^ j) in space for j in coordinates if j != i))
                merged += any(i & keep and i not in space for i in coordinates)
                single = active ^ keep
                require(keep.bit_count() <= 2*rank)
                s = [single.bit_count()-2*(f & single).bit_count() for f in values]
                t = [keep.bit_count()-2*(f & keep).bit_count() for f in values]
                require(sum(s) == sum(i*j for i, j in zip(s, t)) == 0)
                require(sum(i*i for i in s) == len(s)*single.bit_count())
                sq += sum(j*j for j in t)
                selected += len(t)*keep.bit_count()
                leaves += 1
            require(sq == selected)
        for f in range(8):
            mass = sum(w for (x, _), w in spectra.items() if x == f)
            total = sum(w*y for (x, y), w in spectra.items() if x == f)
            require(mass == 3**(3-f.bit_count()))
            require(total == (3-4*f.bit_count())*mass)
            biased += 1

        # Exact pivot bound for affine bijections of three biased bits.
        images = [dot(x, a)+2*dot(x, b)+4*dot(x, c) for x in range(8)]
        if len(set(images)) == 8:
            transforms += 1
            for shift in range(8):
                score = sum(3**(3-i.bit_count()) * 2**(3-(z ^ shift).bit_count())
                            for i, z in enumerate(images))
                require(score <= 7**3)
                equal += score == 7**3
                permutations += 1
    require(merged > 0 and equal == 6)

    # The orientation rank moment itself, with adaptively chosen rows,
    # the second-call decision and early cutoff recomputed on every leaf.
    rank_checks = paid = stopped = nonfresh = 0
    for key in range(96):
        total = F(0)
        for law in range(8):
            for noise in range(16):
                chosen = {0}
                predicted = {0}
                count = err = dep = 0
                last = key
                for w in ((key & 7), (key >> 3) & 7, (3*key+1) & 7):
                    if count >= 3:
                        break
                    u = (last+key//2+w) & 7
                    fresh = u not in chosen
                    possible = (last+key) % 3 == 1
                    if fresh and not possible:
                        vec = u ^ w
                        predicted.update(x ^ vec for x in tuple(predicted))
                        err += dot(vec, law) ^ (last & 1)
                    for second in range(2):
                        if second:
                            u = (u ^ (key+last)) & 7
                        dep += u in chosen
                        chosen.update(x ^ u for x in tuple(chosen))
                        reply = dot(u, law) ^ ((noise >> count) & 1)
                        count += 1
                        last = (last*2+reply+1) % 29
                        paid += 1
                        if not possible or not reply:
                            break
                r = len(predicted).bit_length()-1
                stopped += count < 4
                nonfresh += dep > 0
                total += F(3**(4-noise.bit_count()), 8*4**4) * F(8, 7)**r / 2**(err+dep)
        require(0 < total <= 1)
        rank_checks += 1
    require(0 < stopped < rank_checks*128 and nonfresh > 0)

    # Outward constants. The systematic test verifies the capacity bracket.
    delta, beta = F(1, 1024), F(1, 1 << 31)
    require(8**6 > 2*7**6 and 3+9*(10+66+8) < 760)
    require(760*delta < 1-delta)
    require(F(1, 2)-F(2, 5)*(1-F(1, 6)+F(1, 40)) > F(3, 20))
    require(36*beta < (delta*F(3, 20))**2)
    require(beta < (1-delta)*delta/4)
    lo, hi = F(1887, 10000), F(1888, 10000)
    require(F(23-lo, 96) < F(238, 1000) and (9+3*hi)/16 < F(3, 5))
    def bounds(n):
        scale = 10**9
        q = isqrt(n*scale**2)
        return F(q, scale), F(q+1, scale)

    x, y = bounds(2)
    u, v = bounds(5)
    tmin, tmax = (2-y)/4, (2-x)/4
    umax = (5-u)/8
    gain = (F(1, 2)-(1-lo)*tmax)/16 + (F(1, 2)-(1-lo)*umax)*3/160
    upper = F(1, 4)-gain/2
    cost = (1-tmin)**2 + hi*tmin*(1-tmin)
    require(cost < F(753, 1000) and upper < F(23603, 100000))
    return dict(trees=trees, activation_cases=cases, affine_leaves=leaves,
                literal_words=literal, nonsingleton_free=merged,
                projected_scores=biased, invertible=transforms,
                affine_tests=permutations, rearrangement_equalities=equal,
                oriented_histories=rank_checks*128, orientation_tables=rank_checks,
                paid=paid, before_fourth=stopped, dependent_histories=nonfresh,
                early_fraction=delta, plateau_limit=beta,
                grid_width_upper=cost, two_decision_risk_upper=upper)


def systematic_stress():
    """(12ac-e). Threshold crossings AFTER a systematic prefix.

    Difference words consist of the two original bits, then their
    subsequent random linear combinations. Enumerate every list of
    five more equations and every true noise word at p = 1/4.
    """
    n, l, factor = 7, 2, F(5, 4)
    M = 1 << l
    extra = n-l
    stop = []
    for f in range(1 << n):
        initial = 3**(l-((M-1) & f).bit_count())
        num = initial
        for size in range(l, n+1):
            if size > l:
                num *= 1 if (f >> (size-1)) & 1 else 3
            if num >= M*factor*2**size:
                stop.append(size)
                break
        else:
            stop.append(0)
    reached = Counter(stop)
    require(len(reached) >= 3)
    best = 4**n
    tallies = [0]*(1 << n)
    lists = 0
    for u in range(1 << extra):
        for v in range(1 << extra):
            nuisance = (1+(u << l), 2+(v << l), 3+((u ^ v) << l))
            bad = 0
            for f in range(1 << n):
                hit = sum(bool(stop[z ^ f]) for z in nuisance)
                tallies[f] += hit
                bad += bool(hit)*3**(n-f.bit_count())
            best = min(best, bad)
            lists += 1
    worst = F(0)
    for f, cnt in enumerate(tallies):
        # Conditional tilt sum over all four initial differences.
        weights = [3**(l-((f ^ t) & (M-1)).bit_count()) for t in range(M)]
        require(sum(weights) == M*2**l)
        cost = F(cnt, lists)
        require(cost*M*factor <= F(sum(weights[1:]), 2**l))
        worst = max(cost, worst)
    require(0 < best*factor <= 4**n)

    # Exact capacity bounds via integer comparisons on log2(3).
    # C = (3/4)*log2(3)-1. Verify both risk roundings independently.
    lo, hi = F(1887, 10000), F(1888, 10000)
    for bound, lower in ((lo, True), (hi, False)):
        y = (1+bound)*4/3
        cmp = 3**y.denominator-2**y.numerator
        require(cmp > 0 if lower else cmp < 0)
    u = F(9, 50)
    peak = max(hi/4, hi*(1-u)*u+u**2)
    upper = F(3, 8)-(lo*(1-u)+u)/8
    require(peak < F(61, 1000) < F(1, 16))
    require(upper < F(3332, 10000))
    require(2*(8*(F(5, 8)-2*F(2683, 10000)))**2 > 1)
    require((1+F(1, 2)-F(5, 4))**2/2 == F(1, 32))
    # (12ae) at exact rational square roots, including the case of
    # very small rational C (algebra, not a claim about rational p).
    checks = 0
    for x, y in product(range(1, 44), range(1, 51)):
        root_c = F(x, 100)
        root_beta = F(y, 100)*root_c
        gamma, u = 2*root_beta/root_c, root_beta/(1+root_c)
        a = root_c**2*(gamma-u)+u
        require(0 < 2*u < gamma <= 1)
        require(a == (1+root_c)*root_beta)
        require(root_c**2*gamma**2/4 == a*u == root_beta**2)
        checks += 1
    return dict(code_lists=lists, noise_words=len(stop), stopping_counts=sorted(reached.items()),
                conditional_union=worst, best_error_event=F(best, 4**n),
                capacity=[lo, hi], memory_upper=peak, risk_upper=upper,
                balanced_designs=checks)


def direction_cut_stress():
    """Independent tuples in a heavy fiber, and the residual equation ledger."""
    cases = ranks = chains = updates = 0
    for k, j in ((3, 2), (4, 3)):
        M = 1 << k
        for lawset in (range(M), range(M//2), [x for x in range(M) if
                        (x & 1) ^ ((x >> 1) & (x >> 2) & 1)]):
            B = tuple(lawset)
            sizes = defaultdict(int)
            for rows in product(range(M), repeat=j):
                cells = [0]*(1 << j)
                for t in B:
                    cells[sum(dot(t, w) << i for i, w in enumerate(rows))] += 1
                sizes[max(cells)] += 1
                ranks += 1
            for hit in range(1, len(B)+1):
                # For any heavy cell of size hit, the count of ordered
                # independent samples is >= product(hit-2^i).
                prob = F(sum(c for m, c in sizes.items() if m >= hit), M**j)
                count = 1
                for i in range(k):
                    if hit <= (1 << i):
                        break
                    count *= hit-(1 << i)
                    require(prob*F(count, len(B)**(i+1)) <= F(1, 1 << (j*i)))
                    cases += 1
    for k, chunks, drop in ((4, (1, 1, 2), 0), (5, (1, 2, 2), 1)):
        # Each row of a small matrix joins just before a block decode.
        # Ground truth is used only as a check on the algebra of (56).
        M = 1 << k
        for t in range(M):
            for seed in range(M):
                prefix = shift = ledger = 0
                for i, new in enumerate(chunks):
                    w = (seed+7*i) % M
                    width = k-shift+1
                    if i >= drop:
                        answer = dot(w, t)
                        entry = ((w >> shift) << 1) | (answer ^ dot(w, prefix))
                        ledger = (ledger << width) | entry
                    require(0 <= ledger < 1 << (width*max(0, i+1-drop)))
                    block = (t >> shift) % (1 << new)
                    compressed = 0
                    for r in range(i-drop+1):
                        v = (ledger >> (r*width)) % (1 << width)
                        residual = (v & 1) ^ dot(v >> 1, block)
                        row = v >> (1+new)
                        require(residual == dot(row, t >> (shift+new)))
                        compressed |= (2*row+residual) << (r*(width-new))
                        updates += 1
                    prefix |= block << shift
                    shift += new
                    ledger = compressed
                require(prefix == t and ledger == 0)
                chains += 1
    ledgers = []
    # Use certified integer units k, L and z for the layout only. No
    # specific real BSC capacity or large-matrix error is being asserted.
    for beta in (F(1, 64), F(1, 2), F(1)):
        eta, m = F(1, 32), 1024
        z, J0 = 10**9, 10**18
        L, S = J0*z, int(beta*J0)
        k, J = L-S, J0-1
        discard = int((1-eta)*S)
        e = J-discard
        slots = calls = bits = peak = 0
        d = e-int(eta*S/4)
        require(0 < d <= e < k)
        for b in range(m):
            size = (J*(b+1))//m - (J*b)//m
            cost = (size+(b+1 == m))*z
            allocation = int(cost-size-eta*S/(4*m))
            slots += size
            calls += cost
            peak = max(peak, max(0, slots-discard)*(k-bits+1))
            bits += min(allocation, k-d-bits)
            require(0 < bits <= k-d)
        upper = (1-(1-eta)*beta)**2/4 + F(1, m)
        require(bits == k-d and calls == L and slots == J)
        require(F(peak, k*J0) <= upper)
        ledgers.append(dict(beta=beta, initial_dimension=k, storage=peak,
                            normalized_upper=upper, blocks=m, tail=d))
    return dict(heavy_fiber_bounds=cases, matrix_subsets=ranks,
                residual_replays=chains, equation_updates=updates,
                layout_only=ledgers)


def cut_schedule_stress():
    """Stress (58) and the tapered intervals of (59) with exact arithmetic.
    Large dimensional values here describe only the accounting, not a code.
    """
    J0, z = 1 << 160, 1 << 80
    L = J0*z
    xi, margin = F(1, 2), 1 << 16
    schedules = cuts = 0
    for rho in (1 << 82, 1 << 120, 1 << 132):
        W = rho*rho*z
        for delta in (-3*rho, 0, 2*rho):
            S = J0+delta
            k = L-S
            require(k <= W)
            root = isqrt(k-1)+1
            a = max(root, rho)
            phi = max(0, delta+(2+xi)*rho)+100*root
            zp = F(L-phi, J0)
            u, v = 32*isqrt(L), (1000*k-1).bit_length()
            require(0 < phi < S)
            prev = lost = 0
            R = J0//2
            while True:
                final = R < margin*a
                if final:
                    R = a
                j = J0-R
                n = j-prev
                miss = ((1+xi/4)*a if final else F(20*(W+4*k), z*R))
                ell = n+(-miss.numerator//miss.denominator) - (0 if final else 4)
                require(0 < ell < n-2)
                b = j*zp-lost+u+v
                rank = (k-b-ell-2)//1
                require(rank*(n-ell-2) > W+b+ell+1+n)
                lost += ell
                prev = j
                cuts += 1
                if final:
                    break
                R //= 2
            require(lost >= S-phi+u+root)
            schedules += 1
    cases = []
    for E, surplus in ((2048, 512), (10**6, 4096), (10**9, 10**6)):
        i = steps = peak = 0
        while i < E:
            value = F(surplus)+F((2*i-E)**2, 4*E)
            length = value//256
            if E-i < 2*length:
                length = E-i
            require(value/512 <= length <= value/128)
            peak = max(peak, (i+length)*(E-i))
            require(128*peak <= 32*E*E+E*surplus)
            i += length
            steps += 1
        cases.append(dict(equations=E, surplus=surplus, blocks=steps,
                          peak_coefficient=peak))
    return dict(layout_only=cases, schedules=schedules, charged_cuts=cuts)


def window_schedule_stress():
    """Integer margins in both parts of (59g). Use exact dyadic capacities,
    attained at unique p by continuity. No simulated gigantic code or noise.
    """
    z, L, y = 1 << 580, 1 << 1536, 1 << 28
    J0 = L//z
    examples = []
    for ci in (16, 64):
        T, h = L*ci, z*ci
        require(y > 100*T.bit_length())
        # gap >= sqrt(C) >= 1/8, l<=12, D<=4, h'<=4097.
        P0 = 4*4**12
        cap = 2*(P0+1)*(4*4097+16+8)+14*P0+5
        rlo = F(1, 4*8**11)
        gamma = F(1, 8**3)*rlo*(rlo/8)**2
        xi = gamma**2/(128*(2*cap+2))
        require(z*xi > y*(1 << 40))
        for case in ('stream', 'residual', 'trim'):
            S = {'stream': 2*J0, 'residual': J0//2,
                 'trim': J0+J0//16}[case]
            k = L-S
            require(16*ci*k*k <= 1 << 4096)
            rc = J0//2
            W = k if case == 'stream' else z*rc**2
            if case == 'stream':
                rc = isqrt(k//z)  # Lower endpoint of a unit enclosure.
            require(k <= W and rc**2*z <= W < (rc+1)**2*z)
            margin = S-J0+2*rc
            require(margin**2 > y*L*max(ci, k.bit_length()**2)*(1 << 40))
            if case == 'stream':
                require(8*(S-J0) > margin+2)
                dstar = 10**5*y*ci
                u, paid, blocks = k, 0, 0
                while u > dstar:
                    n = u//2
                    a = 256*n*y*h*h//ci
                    b = (n*(z-1)-isqrt(a-1)-1)//h
                    require(b*2*ci >= n >= b*ci and k-u+n <= k-u//2)
                    # Even two partial roots and a one-bit tolerance charge.
                    gap = n*(z-1)-h*(b+3)
                    require(gap > 0 and gap*gap*ci >= 225*n*y*h*h)
                    u -= b
                    paid += n
                    blocks += 1
                require(dstar//2 <= u <= dstar and u//2 > blocks.bit_length()+2)
                require(4*paid*(z-1) <= h*(4*k+S-J0))
                suffix = 100*u*ci
                total = paid+suffix
                require(4*suffix <= h and total <= T)
                last = (total-1)//h
                require(last < J0 and 2*paid >= (2*last-1)*h)
                examples.append(dict(case=case, inverse_capacity=ci,
                                     blocks=blocks, suffix=u,
                                     paid_bits=total.bit_length()))
                continue

            require(8*(S-J0) < margin)
            f = margin//16
            J, E = J0-1, 2*rc-f//4
            require(J-E >= f//4-1 and 16*E > 13*margin and 10*f <= E)
            schedule = [(0, J-E, 0)]
            i = 0
            while i < E:
                v = 4*E*f+(2*i-E)**2
                length = v//(1024*E)
                if E-i < 2*length:
                    length = E-i
                require(512*4*E*length >= v >= 128*4*E*length)
                schedule.append((i, length, length))
                i += length
            extra = paid = 0
            u = k
            trimmed = False
            for j, (i, length, retained) in enumerate(schedule):
                calls = length*h+(h if j == len(schedule)-1 else 0)
                paid += calls
                nc = calls//ci
                cost = isqrt(256*nc*y-1)+1
                bits = nc-length-cost
                require(bits > 0 and (cost-1)**2 >= 225*nc*y)
                extra += cost
                if retained:
                    require(u <= (E-i)*z+i+z)
                    rank = min(i+length, u//2)
                    rect = rank*(u-rank)
                    require(128*(i+length)*(E-i) <= 32*E*E+E*f)
                    require(rect+z*rc*f//16 <= W)
                    require(rect+T+4*k+T.bit_length()+2 <= W)
                trimmed |= bits > u
                u = max(0, u-bits)
            require(paid == T and 8*extra <= margin and 2*u <= 2*E-margin)
            require(trimmed == (case == 'trim') and (u > 0) != trimmed)
            examples.append(dict(case=case, inverse_capacity=ci,
                                 blocks=len(schedule), trimmed=trimmed,
                                 rank_margin_bits=(E-u).bit_length()))
    return examples


def echelon_stress():
    """Store a projected binary system as one integer, including failure.
    Row bit zero is the RHS. Pivot columns are omitted in the code.
    """
    def pack(n, rows):
        basis = {}
        for v in rows:
            for pivot in basis:
                if v >> (pivot+1) & 1:
                    v ^= basis[pivot]
            if v <= 1:
                if v == 1:
                    return 1
                continue
            pivot = (v >> 1).bit_length()-1
            for i in basis:
                if basis[i] >> (pivot+1) & 1:
                    basis[i] ^= v
            basis[pivot] = v
        data = sum(1 << j for j in basis)
        cursor = n
        for j in sorted(basis):
            for b in [-1]+[i for i in range(n) if i not in basis]:
                data |= ((basis[j] >> (b+1)) & 1) << cursor
                cursor += 1
        rank = len(basis)
        require(cursor == n+rank*(n+1-rank))
        require(data < 1 << cursor)
        return data << 1

    def unpack(n, label):
        require(label >= 0 and (label == 1 or not label & 1))
        if label == 1:
            return [1]
        data = label >> 1
        pivots = [i for i in range(n) if data >> i & 1]
        data >>= n
        rows = []
        for j in pivots:
            v = 2 << j
            for b in [-1]+[i for i in range(n) if i not in pivots]:
                v |= (data & 1) << (b+1)
                data >>= 1
            rows.append(v)
        require(data == 0)
        return rows

    def solves(rows, t):
        return all(dot(v >> 1, t) == (v & 1) for v in rows)

    systems = inconsistent = substitutions = 0
    k = 3
    for entries in product(range(2 << k), repeat=3):
        label = 0
        for j, v in enumerate(entries):
            label = pack(k, unpack(k, label)+[v])
            require(label == pack(k, entries[:j+1]))
        rows = unpack(k, label)
        require(all(solves(rows, t) == solves(entries, t) for t in range(1 << k)))
        systems += 1
        inconsistent += label == 1
        for bit in (0, 1):
            small = pack(k-1, [((v >> 2) << 1) | ((v & 1) ^ (bit*(v >> 1 & 1)))
                               for v in rows])
            reduced = unpack(k-1, small)
            require(all(solves(reduced, t) == solves(entries, (t << 1) | bit)
                        for t in range(1 << (k-1))))
            substitutions += 1
    return dict(three_equation_systems=systems, inconsistent=inconsistent,
                prefix_substitutions=substitutions)


def field_line_stress():
    """(59b). Interpolation and an adversary choosing a fresh line at every point."""
    m = 16

    def mul(i, j):
        z = 0
        while j:
            if j & 1:
                z ^= i
            j >>= 1
            i <<= 1
            if i >= m:
                i ^= 0b10011  # x^4 + x + 1
        return z

    table = [[mul(i, j) for j in range(m)] for i in range(m)]
    inv = [None] + [table[i].index(1) for i in range(1, m)]
    points = list(product(range(m), repeat=2))
    # Include all slopes, even those not allowed by a binary column.
    partitions = [[tuple(m*x + (table[s][x] ^ b) for x in range(m))
                   for b in range(m)] for s in range(m)]
    partitions.append([tuple(range(x*m, (x+1)*m)) for x in range(m)])
    lines = [line for group in partitions for line in group]
    powers = [[1]*m]
    for _ in range(12):
        powers.append([table[x][powers[-1][x]] for x in range(m)])

    def interpolate(A):
        # Increase the total degree until there are more unknowns than equations.
        d = 1
        while comb(d+2, 2) <= len(A):
            d += 1
        basis = [(a, t-a) for t in range(d+1) for a in range(t+1)]
        rows = [[table[powers[a][x]][powers[b][y]] for a, b in basis]
                for x, y in points]
        pivots = {}
        for pos in sorted(A):
            row = rows[pos][:]
            for col, val in enumerate(row):
                if not val:
                    continue
                if col not in pivots:
                    pivots[col] = [table[inv[val]][z] for z in row]
                    break
                row[:] = [x ^ table[val][y] for x, y in zip(row, pivots[col])]
        coeff = [0]*len(basis)
        coeff[next(i for i in range(len(basis)) if i not in pivots)] = 1
        for col in sorted(pivots, reverse=True):
            for x, y in zip(pivots[col], coeff):
                coeff[col] ^= table[x][y]
        zeros = set()
        for pos, row in enumerate(rows):
            total = 0
            for x, y in zip(row, coeff):
                total ^= table[x][y]
            if not total:
                zeros.add(pos)
        require(A <= zeros and len(zeros) <= d*m and d*d <= 16*len(A))
        return d, zeros

    tests = nontrivial = checks = 0
    sample = []
    for size in (1, 2, 3, 5, 6, 9, 12, 15, 17, 28, 52):
        for step in (1, 17, 79):
            A = {(step*i+5) % (m*m) for i in range(size)}
            d, zeros = interpolate(A)
            for line in lines:
                count = len(zeros.intersection(line))
                require(count == m or count <= d)
                checks += 1
            ways = [int(i in A) for i in range(m*m)]
            for j in range(1, 5):
                new = [m**j if i in A else m*ways[i] for i in range(m*m)]
                for line in lines:
                    score = sum(ways[i] for i in line)
                    for i in line:
                        new[i] = max(new[i], score)
                ways = new
                prob = F(sum(ways), m**(2+j))
                require(prob <= F((j+1)*d, m))
                tests += 1
                nontrivial += (j+1)*d < m
                if size == 2 and step == 79:
                    sample.append(prob)
    # Enumerate also singular matrices. For each nonzero binary column
    # preserve ALL combinations annihilating it and insert the new row.
    lifts = singular = 0
    for d in (1, 2, 3):
        for X in product(range(8), repeat=d):
            def value(c):
                row = 0
                for j, v in enumerate(X):
                    if c >> j & 1:
                        row ^= v
                return row
            old = [value(c) for c in range(1 << d)]
            for a in range(1, 1 << d):
                b = a & -a
                for w in range(8):
                    Y = tuple(r ^ ((w ^ old[b]) if a >> j & 1 else 0)
                              for j, r in enumerate(X))
                    now = [0]
                    for y in Y:
                        now += [x ^ y for x in now]
                    require(now[b] == w)
                    require(all(now[c] == v for c, v in enumerate(old) if not dot(c, a)))
                    lifts += 1
                    singular += len(set(old)) < len(old)
    return dict(sets=tests//4, lines=checks, adaptive_DP=tests,
                nontrivial_bounds=nontrivial, two_points=sample,
                lift_checks=lifts, singular=singular)


def projection_stress():
    """Greedy conditional comparison, useful spectra and basis multiplicity."""
    def span(rows):
        U = {0}
        for r in rows:
            if r not in U:
                U |= {v ^ r for v in U}
        return frozenset(U)

    def affine(U, ref, t):
        return len(U) if all(not dot(r, ref ^ t) for r in U) else 0

    # A conditional distribution of affine assignments with unequal integer mass.
    # Include missing probability as histories already killed, with zero function.
    families = passes = repeated = overflows = rare = 0
    for k, d in ((4, 2), (5, 3), (6, 4)):
        M = 1 << k
        for seed in range(24):
            Vs = []
            refs = []
            weights = []
            for i in range(1+seed % 6):
                V = span(((1 << j) ^ ((seed+3*i+5*j) % M))
                         for j in range(d-int(i % 3 == 1)))
                Vs.append(V)
                refs.append((5*seed+11*i) % M)
                weights.append(1+(seed*i+i*i) % 9)
            mass = sum(weights) + seed % 3

            def mixture(Us):
                return [sum(c*affine(U, ref, t) for U, ref, c in zip(Us, refs, weights))
                        for t in range(M)]
            full = mixture(Vs)
            for m, b in product(range(1, 7), (0, 1, k//2, k, k+1)):
                tau = F(1 << d, 1 << m)
                Us = [frozenset({0}) for _ in Vs]
                H = set()
                steps = 0
                while True:
                    approx = mixture(Us)
                    bad = [t for t in range(M) if full[t]-approx[t] > tau*mass]
                    if len(bad) < (1 << b):
                        break
                    walsh = [sum(1-2*dot(a, t) for t in bad) for a in range(M)]
                    require(sum(z*z for z in walsh) == M*len(bad))
                    spec = {a for a, w in enumerate(walsh) if abs(w) << (m+2) > len(bad)}
                    require(len(spec) << b <= M << (2*m+4))
                    H.update(spec)
                    gained = 0
                    for i, (U, V) in enumerate(zip(Us, Vs)):
                        value = sum(affine(V, refs[i], t)-affine(U, refs[i], t)
                                    for t in bad)
                        by_freq = sum(walsh[a]*(1-2*dot(a, refs[i])) for a in V-U)
                        require(value == by_freq)
                        if 4*len(spec & (V-U)) < tau:
                            require(2*value <= tau*len(bad))
                            continue
                        Us[i] = span(U | (V & spec))
                        require(len(Us[i]) > len(U))
                        gained += weights[i]
                    require(gained << (m+1) >= mass)
                    steps += 1
                    require(steps <= d << (m+1))
                require(len(H) << b <= d*M << (3*m+5))
                for U in Us:
                    if len(U) == 1 << d:
                        require(span(U & H) == U and 4*len(U & H) >= tau)
                        overflows += 1
                families += 1
                passes += steps
                rare += bool(bad)
                repeated += steps > 1
    require(repeated and rare and overflows)

    # Count ordered bases by a separate recursion, without selecting one
    # representative matrix. All subsets through 3 dimensions, then dense
    # and punctured larger examples where the multiplicity exceeds one.
    bases = positive_l = 0
    for d in range(1, 6):
        M = 1 << d
        masks = (range(1 << M) if d <= 3 else
                 [(1 << M)-1, (1 << M)-2, (1 << (M-2))-1,
                  sum(1 << i for i in range(M) if i % 3)])
        for A in masks:
            H = frozenset(i for i in range(M) if (A >> i) & 1)
            if len(span(H)) < M:
                continue

            @lru_cache(None)
            def ways(U):
                if len(U) == M:
                    return 1
                return sum(ways(U | frozenset(x ^ y for y in U)) for x in H-U)
            count = ways(frozenset({0}))
            ways.cache_clear()
            for m in range(0, d+2):
                if (len(H) << (m+2)) < M:
                    continue
                ell = max(0, d-m-3)
                require(count >= 1 << (ell*ell))
                require(d*d-ell*ell <= 2*d*(m+3))
                bases += 1
                positive_l += ell > 0
    return dict(mixtures=families, projection_passes=passes,
                repeated_projection=repeated, residual_bad_sets=rare,
                rank_overflows=overflows, basis_tests=bases, positive_l=positive_l)


def conditional_path_stress():
    """Exercise (59f) separately from (59c). Use short fair paths,
    small tolerances and arbitrary label-dependent exception thresholds.
    Keep prediction counts distinct from the killed/projected histories.
    A signed equation is encoded as twice its row plus its target bit.
    """
    unit = frozenset({0})
    killed = frozenset()
    counts = defaultdict(int)
    for k, d, final, v in ((4, 2, 3, 0), (5, 2, 3, 1), (4, 2, 4, 2)):
        M = 1 << k
        cap = 1 << d
        laws = range(M)

        @lru_cache(None)
        def affine(U):
            return tuple(len(U)*int(all(dot(r >> 1, t) == r % 2 for r in U))
                         for t in laws)

        for mode in range(4):
            exact = {0: [1]*M}
            histories = {0: {unit: 1}}
            for i in range(1, final+1):
                m = final-i+v
                tau = F(cap, 1 << m)
                extended = defaultdict(lambda: [0]*M)
                paths = defaultdict(lambda: defaultdict(int))
                lost = defaultdict(int)
                for s in histories:
                    # One or two fair replies, with the second branch counted
                    # twice when stopped. Compress at a many-to-one transition.
                    for w, (y, weight) in product(laws, ((0, 2), (1, 1), (2, 1))):
                        bit = (int(y == 1) ^ (dot(s, w) & int(y != 2)))
                        eq = (w << 1) | bit
                        a = (eq ^ ((s >> 1) & 6)) if mode == 3 else eq % (2*M >> mode)
                        E = extended[a]
                        for t, c in enumerate(exact[s]):
                            if dot(w, t) == bit:
                                E[t] += 2*c*weight
                        for V, c in histories[s].items():
                            if V and (eq in V or eq ^ 1 in V):
                                lost[a] += weight*c
                                U = killed
                            else:
                                U = V | frozenset(x ^ eq for x in V)
                            paths[a][U] += weight*c

                def density(proj, weights):
                    total = [0]*M
                    for V, mass in weights.items():
                        for t, x in enumerate(affine(proj[V])):
                            total[t] += x*mass
                    return total

                exact = {}
                histories = {}
                for a, weights in paths.items():
                    mass = sum(weights.values())
                    full = density({V: V for V in weights}, weights)
                    proj = {V: unit if V else killed for V in weights}
                    size = 1 << ((a+mode) % (k+1))
                    while True:
                        approx = density(proj, weights)
                        bad = [t for t in laws if full[t]-approx[t] > tau*mass]
                        if len(bad) < size:
                            break
                        spec = {r for r in laws if
                                abs(sum(1-2*dot(r, t) for t in bad)) << (m+2) > len(bad)}
                        changes = 0
                        for V, U in proj.items():
                            add = [x for x in V-U if x >> 1 in spec]
                            if 4*len(add) >= tau:
                                for x in add:
                                    U = U | frozenset(x ^ z for z in U)
                                proj[V] = U
                                changes += 1
                        require(changes)
                        counts["iterations"] += 1
                    new = defaultdict(int)
                    for V, U in proj.items():
                        if len(U) == cap:
                            lost[a] += weights[V]
                            counts["rank_kills"] += 1
                            U = killed
                        new[U] += weights[V]
                    histories[a] = new
                    post = density({U: U for U in new}, new)
                    exclude = (lost[a] << (m+2)) > mass
                    counts["excluded_labels"] += exclude
                    counts["pair_exclusions"] += (0 if exclude else len(bad))
                    counts["kept_with_new_kill"] += bool(lost[a] and not exclude)
                    exact[a] = [c if not exclude and t not in bad else 0
                                for t, c in enumerate(extended[a])]
                    for t in laws:
                        require(extended[a][t] <= mass*(cap + 2*(i-1)*tau))
                        require(exact[a][t] <= post[t]+2*i*tau*mass)
                        counts["label_law_checks"] += 1
                        counts["positive_residue"] += exact[a][t] > post[t]
                require(sum(sum(vv.values()) for vv in histories.values()) == (4*M)**i)
        affine.cache_clear()
    require(all(counts[x] > 0 for x in ("positive_residue", "rank_kills",
                "excluded_labels", "pair_exclusions", "kept_with_new_kill")))
    return dict(counts)


def sequential_cut_stress():
    """Integral tilts and exponent ledgers for (59c-f). Capacities are symbolic."""
    tests = regions = groups = neg = zero = pos = 0
    for power, z_add in product(range(8, 29, 2), (F(1, 4), F(1, 2), F(3, 4))):
        n = 1 << power
        k, J = n**5, n**4
        root = isqrt(k)
        require(root**2 == k)
        z, S = n + z_add, int(z_add*J)
        require(J*z == k+S and 64*(k+S) < 81*k)
        v = 10*(k+2).bit_length()
        u = 35*root  # convenient upper rounding of the real u
        require(u*u >= 1024*(k+S))
        for shift in (-500, -49, 0, 1, 75, 128):
            # Use exact r_c, taking W integral by construction.
            rc = (J-S)//2 + shift*root
            if not 0 < 2*rc < J:
                continue
            width = z*rc*rc
            require(width.denominator == 1)
            F0 = S-J+2*rc
            Phi = 4*max(0, F0+100*root)
            if Phi >= S:
                require(S*S <= 32*F0*F0 + 320000*k)
                continue
            Sp = S-Phi
            zp = z-F(Phi, J)
            j = J-rc-Phi//4-root
            d = j-(Sp+u+v+4)
            require(0 < j < J and zp >= 8 and k >= 4*j+4*v)
            require(d >= rc+Phi//2+50*root and d <= j)
            require(zp*(J-j) >= z*rc+10*v+20)
            require(width <= d*(zp*(J-j)-10*v-20))
            require(Sp+u-j+d <= -v-4)
            tests += 1
            neg += F0 < 0
            zero += F0 == 0
            pos += F0 > 0
            for i in (1, j//3, j-1, j):
                m = j-i+v
                require(j+m+2+d-k <= -v-1)
                require(2*d*(j+1)**2 <= 1 << (2*v+7))
                regions += 1
                for a in (0, 1, Sp+u+1, j):
                    b = k-i*zp+i-d-u-v-1+a
                    require(i*zp+u-i-k+d+1+b == -v+a)
                    require(b >= zp*(J-i)-(j-i)+3+a)
                    ell = max(0, d-m-3)
                    log_d = (d-1).bit_length()
                    loss = width + d*d-ell*ell + d*(-b+3*m+5+log_d)
                    require(loss <= -d*(a+m+3*v+10))
                    groups += 1
    require(neg and pos and zero)
    return dict(symbolic_tilts=tests, below=neg, equality=zero, above=pos,
                prefix_cuts=regions, scale_exponents=groups)


def public_powers():
    """Equation (66a): check all subsets through four slots against the
    randomized likelihood-ratio polygon. Certify the minimizing corner
    and round alpha to an enclosing millionth by rational logs.
    """
    def log_bounds(v):
        q = 1/v
        a = log_lo(q)
        return a, a+F(3*(q.numerator.bit_length()+1), 3**43)

    log_cases = subsets = 0
    samples = []
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        previous = F(1)
        for h in range(1, 11):
            left = sum(p**j*(1-p)**(h-j)*comb(h, j) for j in range(h+1))
            require(left == 1)
            last = F(0)
            for need in range(1, h+1):
                a = sum(comb(h, j)*(1-p)**j*p**(h-j) for j in range(need, h+1))
                b = sum(comb(h, j)*p**j*(1-p)**(h-j) for j in range(need, h+1))
                al, au = log_bounds(a)
                bl, bu = log_bounds(b)
                lo, hi = al/bu, au/bl
                require(lo > last)
                last = hi
                log_cases += 1
                if need == 1:
                    require(a == 1-p**h and b == 1-(1-p)**h)
                    require(p**(2*h) <= lo < hi < previous)
                    previous = lo
                    scaled = (10**6*(1-hi)/(2-hi))//1
                    require(10**6*(1-lo)/(2-lo) < scaled+1)
                    if p == F(1, 4) and h <= 6:
                        samples.append(dict(cap=h, alpha_floor_millionths=scaled))
            if h > 4:
                continue
            den = p.denominator
            u, v = p.numerator, den-p.numerator
            words = [(v**j*u**(h-j), u**j*v**(h-j))
                     for j in (z.bit_count() for z in range(1 << h))]
            shell = [(comb(h, j)*v**j*u**(h-j), comb(h, j)*u**j*v**(h-j))
                     for j in range(h, -1, -1)]
            # Gray order changes one word in the event at each step.
            x = y = old = 0
            for tick in range(1 << len(words)):
                mask = tick ^ (tick >> 1)
                if tick:
                    diff = mask ^ old
                    dx, dy = words[diff.bit_length()-1]
                    sign = 1 if mask & diff else -1
                    x += sign*dx
                    y += sign*dy
                old = mask
                sx = sy = 0
                for dx, dy in shell:
                    if y <= sy+dy:
                        require((x-sx)*dy <= (y-sy)*dx)
                        break
                    sx += dx
                    sy += dy
                else:
                    require(False, "mass exceeds full word space")
                subsets += 1
    return dict(nonempty_tail_comparisons=log_cases, word_events=subsets,
                p_one_fourth=samples)


def transient_stress():
    """Three-layer exact substochastic flows, at p=1/4. We use the
    weaker exponent 1/5 and reciprocal 5 to test the propagation
    without floating-point exponents. Include exits and zero masses.
    """
    transitions = []
    for rule in product(range(3), repeat=4):
        # two inputs, two live destinations, and exit 2
        pairs = []
        for good in (0, 1):
            mat = []
            for i in range(2):
                row = [0, 0, 0]
                row[rule[2*i+good]] += 3
                row[rule[2*i+1-good]] += 1
                mat.append(tuple(row))
            pairs.append(mat)
        transitions.append(pairs)
    flows = {(1, 0, 1, 0, 1): 1}
    count = merge = 0
    for den in (1, 4, 16):
        nxt = defaultdict(int)
        for (a, b, c, d, before), weight in flows.items():
            for P, Q in transitions:
                aa = a*P[0][0]+b*P[1][0]
                bb = a*P[0][1]+b*P[1][1]
                cc = c*Q[0][0]+d*Q[1][0]
                dd = c*Q[0][1]+d*Q[1][1]
                A, B = aa+bb, cc+dd
                total = den*4
                live = before and 2*min(A, B) >= total
                for x, y in ((aa, cc), (bb, dd)):
                    require((x == 0) == (y == 0))
                    # Lower comparison to total auxiliary flow.
                    require(4*x*total**5 >= A*y**5)
                    require(4*y*total**5 >= B*x**5)
                    if before:
                        require(x**5 <= 16*y*total**4)
                        require(y**5 <= 16*x*total**4)
                if a*b and (P[0][0]*P[1][0] or P[0][1]*P[1][1]):
                    merge += weight
                count += weight
                nxt[aa, bb, cc, dd, int(live)] += weight
        flows = nxt
    require(sum(flows.values()) == 81**3)
    # Rare episodes occur beyond the short complete enumeration.
    # Run a mixture of the two live positions with a geometric exit
    # from an ever smaller position, and a deterministic main edge.
    episodes = 0
    for steps in range(1, 45):
        for alt in range(steps+1):
            a = F(3, 4)**alt*F(1, 4)**(steps-alt)
            b = F(1, 4)**alt*F(3, 4)**(steps-alt)
            require(a**5 <= b and b**5 <= a)
            # Applying the same power bound to complements works on
            # one reply, but fails already on two unanimous replies.
            if steps == 1:
                require((1-a)**5 <= 1-b and (1-b)**5 <= 1-a)
            if alt == steps and steps >= 2:
                require((1-b)**5 > 1-a)
            episodes += 1
    return dict(prefix_flows=count, complete_programs=81**3, merges=merge,
                terminal_flow_types=len(flows), rare_products=episodes)


def rectangle_stress():
    """Public schedules with differing branch lengths, rational branch
    weights on denominator 16, then the geometric inset in (62).
    """
    def branch(target, word, cost):
        ones = word.bit_count()
        return (target, 4**(2-cost)*3**(cost-ones),
                4**(2-cost)*3**ones, cost)

    def level(a, total):
        # floor log base 4 of total/a, truncated at total's exponent
        return (total.bit_length()-1)//2 - (((a-1).bit_length()+1)//2 if a else 0)

    vertices = adaptive = edges =0
    for seed in range(256):
        nodes = [(s & 1, 1-(s & 1), 0) for s in range(4)]
        denominator = 1
        for j in range(12):
            new = []
            for s in range(4):
                x = (seed+(j+1)*(s+3)) % 4
                y = (x+1+(seed >> 3) % 3) % 4
                z = (y+1+j % 3) % 4
                kind = (seed//(1 << (2*(j % 4)))+s+j) % 4
                children = [branch(x, 0, 0)]
                if kind == 1:
                    children = [branch(x, 0, 1), branch(y, 1, 1)]
                elif kind == 2:
                    children = [branch(x, 0, 1), branch(y, 1, 2), branch(z, 3, 2)]
                    adaptive += 1
                elif kind == 3:
                    children = [branch(x, 0, 2), branch(y, 1, 2), branch(z, 2, 2),
                                branch((s+1) % 4, 3, 2)]
                require(sum(e[1] for e in children) == sum(e[2] for e in children) == 16)
                a = sum(pa*nodes[t][0] for t, pa, pb, c in children)
                b = sum(pb*nodes[t][1] for t, pa, pb, c in children)
                worst = max(nodes[t][2]+c for t, pa, pb, c in children)
                first = second = False
                for t, pa, pb, c in children:
                    f, g, _ = nodes[t]
                    require(16*f <= a*4**c and 16*g <= b*4**c)
                    first |= 16*f <= a
                    second |= 16*g <= b
                    edges += 1
                require(first and second)
                area = level(a, 16*denominator)*level(b, 16*denominator)
                require(area <= worst**2)
                vertices += 1
                new.append((a, b, worst))
            nodes = new
            denominator *= 16

    n, staircases, insets = 5, 0, 0
    for heights in product(range(n+1), repeat=n):
        if tuple(sorted(heights, reverse=True)) != heights:
            continue
        staircases += 1
        for x in range(n):
            for y in range(heights[x], n):
                for u in range(x+1, n+1):
                    for v in range(y+1, n+1):
                        # Interior points x+1/2,y+1/2, remap toward (u,v)
                        # by 1/4. Check the box area against the smallest
                        # grid down-set containing the image.
                        i = (3*(2*x+1)+2*u+7)//8
                        j = (3*(2*y+1)+2*v+7)//8
                        outside = sum(max(0, j-h) for h in heights[:i])
                        require(64*outside >= (2*(u-x)-1)*(2*(v-y)-1))
                        insets += 1
    return dict(vertices=vertices, nonuniform_nodes=adaptive,
                charged_leaf_checks=edges, staircases=staircases, insets=insets)


def integer_frontier(n, width, filtered=True):
    """Closure of (71). Permanent exits cost no temporary labels.
    Full small catalogs provide an independent check on domination.
    """
    exits = {(0, n, 0), (n, 0, 0)}
    seen = {()}
    stack = [()]
    best = 0
    while stack:
        layer = stack.pop()
        sources = exits.union(layer)
        choices = set(sources)
        for a, b, c in sources:
            for x, y, z in sources:
                length = 1+max(c, z)
                if length <= n:
                    choices.add((min(a, x+1), min(b+1, y), length))
        if filtered:
            # Replacing a dominated corner in a proposed next layer
            # can only increase future margins and decrease charges.
            choices = {x for x in choices if not any(
                y != x and y[0] >= x[0] and y[1] >= x[1] and y[2] <= x[2]
                for y in choices)}
        choices.difference_update(exits)
        for a, b, c in choices:
            require(a+b <= c+1 or a*b == 0)
            best = max(best, min(a, b))
        opts = sorted(choices)
        size = min(width, len(opts))
        for depth in ([size] if filtered else range(1, size+1)):
            for new in combinations(opts, depth):
                if new not in seen:
                    seen.add(new)
                    stack.append(new)
    return best, len(seen)


def public_integer_stress():
    """Full small instances of (71), rounded two-witness paths (73),
    and ordered scheduling of non-disjoint output sets."""
    catalog = {}
    crude = optimized = checks = 0
    for w, stop in ((1, 9), (2, 9), (3, 6), (4, 5)):
        distances = []
        for n in range(1, stop+1):
            d, cnt = integer_frontier(n, w)
            distances.append(d)
            optimized += cnt
            if (n <= 5 and w <= 2) or (n <= 3 and w <= 3):
                other, cnt = integer_frontier(n, w, filtered=False)
                require(other == d)
                crude += cnt
                checks += 1
            require(1 <= d <= (n+1)//2)
            if w >= 2:
                require(d >= isqrt(n))
        catalog[str(w)] = distances
    require(catalog["1"] == [1]*9)
    require(catalog["2"][:6] == [1, 1, 2, 2, 2, 3])
    require(catalog["3"][:5] == [1, 1, 2, 2, 3])
    require(catalog["4"] == catalog["3"][:5])

    # Generate exact weighted witness pairs from the top of a
    # backwards grid. Edges can cost different numbers. A transformed
    # probe must not use a counter on the simulated path.
    corners = copies = probes = unequal = 0
    inf = 10**6
    for h in (1, 2, 3):
        for b in (h+1, 2*h+1, 3*h, 5*h):
            for seed in range(9):
                grid = {}
                for x in range(31):
                    for y in range(31):
                        c = 1+(x+2*y+seed) % h
                        d = 1+(3*x+y+2*seed+1) % h
                        first = (x, max(0, y-c))
                        second = (max(0, x-d), y)
                        gx, gy = x//b, y//b
                        if not x*y:
                            data = (inf if x else 0, inf if y else 0, 0, 0)
                        else:
                            left, right = grid[first], grid[second]
                            cost = max(c+left[3], d+right[3])
                            choices = [a for a in (left, right)
                                       if a[0] >= gx and a[1] >= gy]
                            if gx*gy == 0:
                                data = (inf if gx else 0, inf if gy else 0, 0, cost)
                            elif choices:
                                data = (*choices[seed % len(choices)][:3], cost)
                                copies += 1
                            else:
                                require(x % b < h and y % b < h)
                                data = (min(left[0], right[0]+1),
                                        min(right[1], left[1]+1),
                                        1+max(left[2], right[2]), cost)
                                probes += 1
                                unequal += int(c != d)
                        require(data[0] >= gx and data[1] >= gy)
                        require((data[2]-1)*(b-h) <= data[3])
                        grid[x, y] = data
                        corners += 1

    # Multigraph includes parallel edges and loops. For each source
    # waiting for its turn use a separate pending-source position.
    edges = list(combinations_with_replacement(range(5), 2))
    serial = extra = 0
    for m in range(1, 6):
        for row in combinations_with_replacement(edges, m):
            todo = [set(e) for e in row]
            components = []
            while todo:
                order = [todo.pop()]
                touched = set(order[0])
                while True:
                    j = next((i for i, e in enumerate(todo) if touched & e), None)
                    if j is None:
                        break
                    order.append(todo.pop(j))
                    touched.update(order[-1])
                components.append((len(touched)-len(order), order))
            outputs = set().union(*row)
            live = set()
            count = peak = m
            for surplus, order in sorted(components, key=lambda c: c[0]):
                require(surplus <= 1)
                for e in order:
                    live.update(e)
                    count -= 1
                    peak = max(peak, count+len(live))
            require(count == 0 and live == outputs)
            require(peak <= max(m, len(outputs))+1)
            extra += int(peak > max(m, len(outputs)))
            serial += 1
    return dict(distances=catalog, unfiltered_agreements=checks,
                unfiltered_states=crude, filtered_states=optimized,
                rounding_corners=corners, effective_probes=probes,
                variable_probe_edges=unequal, effective_copies=copies,
                multigraphs=serial, extra_label_used=extra)


def staged_sign_stress():
    """Four states, public windows. Compare all fresh path masses
    after every layer to the final product formula."""
    cases = 0
    peak = 0
    for h, length, runs, groups in product(range(1, 4), repeat=4):
        for good in (False, True):
            success = 1-(F(1, 4) if good else F(3, 4))**h
            alive = {1: (F(1), 0)}
            N = length*runs*groups
            for i in range(N):
                new = defaultdict(lambda: (F(0), 0))
                for s, (mass, cost) in alive.items():
                    for hit in (False, True):
                        prob = success if hit else 1-success
                        b = s if s != 1 else (1 if hit else 2)
                        if (i+1) % length == 0:
                            if b == 1:
                                b = 3
                            if (i+1) % (runs*length) == 0:
                                b = 1 if b == 3 else 0
                            elif b == 2:
                                b = 1
                        val, previous = new[b]
                        charged = cost+(s == 1)*h
                        require(0 <= b < 4 and charged <= N*h)
                        new[b] = val+mass*prob, max(previous, charged)
                        peak = max(peak, charged)
                alive = new
                require(sum(t[0] for t in alive.values()) == 1)
            require(set(alive) <= {0, 1})
            require(alive[1][0] == (1-(1-success**length)**runs)**groups)
            cases += 1
    return dict(four_label_replays=cases, peak_charged=peak)


def rounded_vote_stress():
    """Minimum wrong leaves for each reachable quantized candidate."""
    comparisons = rounding = edges = 0
    for depth in range(1, 10):
        G = 8*(depth+1)
        for truth in range(4):
            states = {(a, G): int(a != truth) for a in range(4)}
            for j in range(1, depth+1):
                new = {}
                for (a, x), i in states.items():
                    for (b, y), l in states.items():
                        z = x+y if a == b else abs(x-y)
                        out = a if x >= y else b
                        w = z//2
                        if not w:
                            out = 0
                        score = w if out == truth else -w
                        require((score+j-G)*2**j+2*G*(i+l) >= 0)
                        if 4*(i+l) <= 2**j:
                            require(out == truth and w > 0)
                        tag = 0 if not w else 1+out*G+w-1
                        require(0 <= tag < 1+4*G)
                        new[out, w] = min(new.get((out, w), i+l), i+l)
                        comparisons += 1
                        rounding += z % 2
                states = new
            edges += len(states)
    return dict(merges=comparisons, nonexact_halvings=rounding,
                final_summaries=edges)


def noisy_public_binary(T, h, K, p, grid):
    """Full binary closure of (76), with pointwise dominance and caching."""
    factor = F(T, T+1)
    values = [factor**i for i in range(4*T*T + 1)]
    require(values[-1] <= p**T)

    @lru_cache(None)
    def up(x):
        if not x or not grid:
            return x
        y = next(v for v in reversed(values) if v >= x)
        require(x <= y <= x/factor)
        return y

    @lru_cache(None)
    def combine(l, r, address):
        a, b, u = l
        c, d, v = r
        t = 1 + max(u, v)
        prob = 1-p if address else p
        return up((1-p)*a+p*c), up((1-prob)*b+prob*d), t

    start = ((F(0), F(1), 0), (F(1), F(0), 0))
    seen = {start}
    stack = [start]
    best = F(1)
    while stack:
        live = stack.pop()
        best = min(best, min(max(a, b) for a, b, t in live))
        catalog = set(live)
        for _ in range(h):
            possible = [e for e in catalog if e[2] < T]
            catalog.update(combine(x, y, u) for x in possible
                           for y in possible for u in (0, 1))
            # Componentwise substitution can never hurt a later entry.
            catalog = {x for x in catalog if not any(
                y != x and y[2] <= x[2] and y[0] <= x[0] and y[1] <= x[1]
                for y in catalog)}
        size = min(K, len(catalog))
        for new in combinations(sorted(catalog), size):
            if new not in seen:
                seen.add(new)
                stack.append(new)
    return best, len(seen)


def noisy_public_stress():
    """Certified log mesh, deterministic binary optima and dyadic rounding."""
    exact_sets = upper_sets = cases = 0
    samples = {}
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        for K in (2, 4):
            for T in range(1, 4):
                for h in range(1, T+1):
                    best, n = noisy_public_binary(T, h, K, p, False)
                    upper, m = noisy_public_binary(T, h, K, p, True)
                    exact_sets += n
                    upper_sets += m
                    require(majority(T, p) <= best <= upper <= best*F(T+1, T)**T)
                    if K == 4 or T == h:
                        require(best == majority(T, p))
                    if p == F(1, 4) and T == 3:
                        samples[f"K={K},h={h}"] = [best, upper]
                    cases += 1

    # All distributions on the smaller dyadic trees. The unbounded law
    # also provides independent moment checks on the sum-units scaling.
    merges = halves = clipped = nodes = 0
    for depth in range(1, 8):
        G = depth+1
        for mean in (F(0), F(1, 2), F(1, 50)):
            for clip in (12, 256*G*(isqrt(G-1)+1)):
                probs = {-G: (1-mean)/2, G: (1+mean)/2}
                var = 1 - mean*mean
                for i in range(1, depth+1):
                    step = F(2**(i//2), G)
                    ratio = 2 if i % 2 == 0 else 1
                    updates = defaultdict(F)
                    extra = F(0)
                    for x, px in probs.items():
                        for y, py in probs.items():
                            a, rem = divmod(x+y, ratio)
                            merges += 1
                            if rem:
                                halves += 1
                                extra += px*py*step**2/4
                            for z in range(a, a+1+rem):
                                out = min(clip, max(-clip, z))
                                clipped += out != z
                                updates[out] += px*py/(1+rem)
                    probs = updates
                    require(sum(probs.values()) == 1)
                    require(all(abs(x) <= clip for x in probs))
                    if clip > 12:
                        n = 2**i
                        var = 2*var+extra
                        require(sum(x*step*m for x, m in probs.items()) == n*mean)
                        require(sum((x*step-n*mean)**2*m for x, m in probs.items())
                                == var <= 2*n)
                    nodes += 1
    require(halves and clipped)
    return dict(cases=cases, exact_sets=exact_sets, grid_sets=upper_sets,
                exact_and_upward=samples, distributions=nodes,
                dyadic_merges=merges, ties=halves, forced_clips=clipped)


def sensitivity_stress():
    """Exact Doob ratios and dyadic first-hit estimates in (79)-(82)."""
    chains = bands = hits = rows = split_checks = rare = 0
    for length in (4, 9, 24, 71):
        for seed in range(13):
            def prob(i, s):
                if not seed:
                    return F(1, 2) if s == 0 else F(0)
                return F(((i+seed)*(1+s)+3*seed+i*i) % 9, 8)

            # Backward conditional means for event final state zero.
            Z = [(F(1), F(0))]
            for i in reversed(range(length)):
                Z.append(tuple(prob(i, s)*Z[-1][0] + (1-prob(i, s))*Z[-1][1]
                               for s in (0, 1)))
            Z.reverse()
            start = Z[0][0]
            if start == 0:
                require(seed > 0)
                continue
            mass = [(F(1), F(0))]
            inc = []
            for i in range(length):
                pair = []
                for s in (0, 1):
                    p = prob(i, s)
                    gap = abs(Z[i+1][0]-Z[i+1][1])
                    deviation = p*abs(Z[i+1][0]-Z[i][s]) + (1-p)*abs(Z[i+1][1]-Z[i][s])
                    # Sign coefficient from upper/lower half split.
                    signed = min(p, 1-p)*gap
                    require(signed <= deviation <= 2*signed)
                    split_checks += 1
                    pair.append(deviation)
                inc.append(pair)
                v = sum(mass[-1][s]*prob(i, s) for s in (0, 1))
                mass.append((v, 1-v))
            require(mass[-1][0] == start)
            total = sum(inc[i][s]*mass[i][s] for i in range(length) for s in (0, 1))
            require(total <= 2)
            if not seed:
                require(start == F(1, 2**length) and total == length*start)
                rare += 1

            b = start
            covered = 0
            while b <= 1:
                # First-hit masses, independent of the full forward table.
                waiting = (F(1), F(0))
                cost = band = 0
                for i in range(length+1):
                    for s in (0, 1):
                        x = Z[i][s]
                        if x >= b and waiting[s]:
                            cost += waiting[s]*(x+b)
                            hits += 1
                        if i < length and (b == start or b <= x) and x < 2*b:
                            band += mass[i][s]*inc[i][s]
                    if i == length:
                        break
                    stay = [waiting[s] if Z[i][s] < b else 0 for s in (0, 1)]
                    v = sum(stay[s]*prob(i, s) for s in (0, 1))
                    waiting = (v, sum(stay)-v)
                require(band <= 3*2*cost and cost <= 2*start)
                covered += band
                bands += 1
                # At a single tilted transition the factor simplifies
                # before comparison with the un-tilted variation.
                for s in (0, 1):
                    i = bands % length
                    x = Z[i][s]
                    q = prob(i, s)
                    weights = [v*(y+b)/(x+b) for v, y in zip((q, 1-q), Z[i+1])]
                    require(sum(weights) == 1)
                    require(sum(v*abs(y/(y+b)-x/(x+b))
                                for v, y in zip(weights, Z[i+1]))
                            == b*inc[i][s]/(x+b)**2)
                    rows += 1
                b *= 2
            require(covered == total)
            chains += 1
    return dict(chains=chains, first_hit_bands=bands, entries=hits,
                exact_tilts=rows, split_checks=split_checks, rare_events=rare)


def block_summary_stress():
    """(83) against literal paths. Small test catalog at k=W=h=1, p=1/4.
    Six root actions include a data gate, a coin, and two state gates.
    """
    A = tuple(range(6))
    checks = overflows = programs = compressed = floor_checks = 0

    @lru_cache(None)
    def events(action, theta, state):
        # Events are input data (w, coin), weighted BSC flip, output state,
        # incurred loss and cost. b and Z cancel in every comparison.
        out = []
        for w, coin, flip in product((0, 1), repeat=3):
            pay = (False, True, bool(w), state == 0, state == 1, bool(coin))[action]
            nxt = theta ^ flip if pay else state
            out.append((nxt, int(w and nxt != theta), int(pay), 1 if flip else 3))
        require(sum(x[3] for x in out) == 16)
        return out

    def step(action):
        cost = [-1]*4
        mat = [0]*8
        loss = [0]*4
        for theta, s in product((0, 1), repeat=2):
            for nxt, err, pay, weight in events(action, theta, s):
                i = 2*theta+s
                mat[2*i+nxt] += weight
                loss[i] += weight*err
                cost[2*s+nxt] = max(cost[2*s+nxt], pay)
        return 1, tuple(cost), tuple(mat), tuple(loss)

    def concat(x, y):
        a, ca, ma, ea = x
        b, cb, mb, eb = y
        cost = []
        for s, t in product((0, 1), repeat=2):
            cost.append(max((ca[2*s+d]+cb[2*d+t] for d in (0, 1)
                             if ca[2*s+d] >= 0 and cb[2*d+t] >= 0), default=-1))
        mat = []
        loss = []
        for i in range(4):
            # Loss uses cumulative, denominator 16**(a+b).
            v = i & ~1
            loss.append(ea[i]*16**b+sum(ma[2*i+d]*eb[v+d] for d in (0, 1)))
            for t in (0, 1):
                mat.append(sum(ma[2*i+d]*mb[2*(v+d)+t] for d in (0, 1)))
        return a+b, tuple(cost), tuple(mat), tuple(loss)

    def evaluate(seq):
        if len(seq) == 1:
            return step(seq[0])
        i = len(seq)//2
        return concat(evaluate(seq[:i]), evaluate(seq[i:]))

    @lru_cache(None)
    def block(n):
        if n == 1:
            return frozenset(map(step, A))
        return frozenset(concat(a, b) for a in block(n//2) for b in block(n-n//2))

    def literal(seq, theta, start):
        # Keep a separate spend distribution instead of a maximum.
        dist = {(start, 0): 1}
        val = 0
        for a in seq:
            nxt = defaultdict(int)
            val *= 16
            for (s, spent), mass in dist.items():
                for d, z, pay, wt in events(a, theta, s):
                    val += z*mass*wt
                    nxt[d, spent+pay] += mass*wt
            dist = nxt
        end = [sum(m for (s, c), m in dist.items() if s == t) for t in (0, 1)]
        costs = [max((c for s, c in dist if s == t), default=-1) for t in (0, 1)]
        return val, tuple(end), tuple(costs)

    values = {}
    for n in range(1, 6):
        found = set()
        for seq in product(A, repeat=n):
            q = evaluate(seq)
            found.add(q)
            _, cost, mat, loss = q
            programs += 1
            for i in range(4):
                s = i & 1
                require(literal(seq, i//2, s)
                        == (loss[i], mat[2*i:2*i+2], cost[2*s:2*s+2]))
                checks += 1
            overflows += int(max(cost[:2]) < max(cost))
        require(found == block(n))
        compressed += len(found)
        stat = {evaluate((a,)*n) for a in A}
        for T in range(n+1):
            def score(pool):
                return min(F(max(e[0], e[2]), n*16**n)
                           for _, c, m, e in pool if max(c[:2]) <= T)
            public, auto = score(found), score(stat)
            require(public <= auto)
            if n == 5:
                values[str(T)] = (public, auto)
            if T == 0:
                require(public == auto == F(1, 2))
            floor_checks += 1
    require(overflows)
    return dict(programs=programs, retained_sets=compressed, comparisons=checks,
                harmless_overflows=overflows, budget_checks=floor_checks,
                restricted_five_root_public_autonomous=values)


def two_score_words(h):
    """(24v) Count signed reply words by the two terminal magnitudes."""
    live = {(0, 0): 1}
    leaves = defaultdict(int)
    for n in range(1, h+1):
        upcoming = defaultdict(int)
        for (s, t), count in live.items():
            for y in (-1, 1):
                a, b = abs(s+y), abs(t-y)
                if a > b or n == h:
                    leaves[n, a, b] += count
                else:
                    upcoming[a, b] += count
        live = upcoming
    require(not live and sum(c*2**(h-n) for (n, s, t), c in leaves.items()) == 2**h)
    return leaves


def two_score_stress():
    """Uniform certificate for the stopped mixed experiment.
    All lower/upper endpoints are computed with integers. ln is reduced
    to [1,2], then bounded by the positive series with a fixed-point
    recurrence for the odd powers. No binary floating point is used.
    """
    H = 64
    leaves = two_score_words(H)
    # Cross-check orientation and the aggregation using all words to depth 12.
    check = defaultdict(int)
    for bits in product((-1, 1), repeat=12):
        s = t = 0
        for i, y in enumerate(bits, 1):
            t += (-1 if s*t >= 0 else 1)*y
            s += y
            if abs(s) > abs(t) or i == 12:
                check[i, abs(s), abs(t)] += 1
                break
    require(check == {key: c*2**(12-key[0]) for key, c in two_score_words(12).items()})

    unit = 10**18

    def series(num, den):
        require(den <= num <= 2*den)
        y = (num-den)*unit//(num+den)
        square = y*y//unit
        partial = 0
        v = y
        for j in range(1, 42, 2):
            partial += 2*(v//j)
            v = v*square//unit
        # y loses <1 unit, y^2 loses <3. Each recurrence loses
        # <4 new units, besides the previous error. The omitted tail
        # is <3*unit/3**43 < 1. Total <2*21*(1+4*20+1)+1.
        return partial, partial+4000

    low2, high2 = series(2, 1)

    def log_ratio(num, den):
        power = num.bit_length()-den.bit_length()
        if num < den << power:
            power -= 1
        a, b = series(num, den << power)
        return a+power*low2, b+power*high2

    den = 6000
    bases = [2*(2*den)**n for n in range(H+1)]

    def data(i):
        # delta=i/den, ell=atanh(delta). I(s) is increasing, and
        # log cosh(s*ell)-log cosh(t*ell) is monotone for each s,t.
        left, right = den+i, den-i
        ell0, ell1 = log_ratio(left, right)
        d0, d1 = i*ell0//den, (i*ell1+den-1)//den
        powers = [(left*right)**j for j in range(H+1)]
        sums, logs, info = [], [], []
        for s in range(H+1):
            x, y = left**s, right**s
            sums.append(x+y)
            a, b = log_ratio((x+y)**2, 4*powers[s])
            logs.append((a//2, (b+1)//2))
            q = 2*(x+y)
            info.append((max(0, (s*(x-y)*ell0)//q-logs[-1][1]),
                         (s*(x-y)*ell1+q-1)//q-logs[-1][0]))
        return sums, powers, logs, info, d0, d1

    certificates = {}

    def evaluate(i, lo, hi):
        lsum, lp, ll, li, d0, _ = lo
        usum, up, ul, ui, _, d1 = hi
        # Scale lengths, information and divergence by unit^2.
        nlo = nhi = ilo = ihi = jlo = jhi = 0
        prob_lo = prob_hi = 0
        for (n, a, b), cnt in leaves.items():
            base = bases[n]
            w = cnt*unit
            w0 = w*lsum[a]*up[(n-a)//2]//base
            w1 = (w*usum[a]*lp[(n-a)//2]+base-1)//base
            prob_lo += w0
            prob_hi += w1
            nlo += n*w0
            nhi += n*w1
            ilo += w0*li[a][0]
            ihi += w1*ui[a][1]
            g0 = min(ll[a][0]-ll[b][1], ul[a][0]-ul[b][1])
            g1 = max(ll[a][1]-ll[b][0], ul[a][1]-ul[b][0])
            jlo += min(w0*g0, w1*g0)
            jhi += max(w0*g1, w1*g1)
        require(prob_lo <= unit <= prob_hi)
        require(0 < jlo <= jhi < nlo*d0)
        # For the lifted weak channel C ln 2 / D <= 1/4. Above
        # delta=1/3 the physical and frame channels coincide.
        ratio = F(1, 4) if i < den//3 else F(ui[1][1], d0)
        lower_u = F(ilo, nhi*d1)/ratio
        lower_f = F(jlo, nhi*d1)
        upper_f = F(jhi, nlo*d0)
        upper_cost = ratio*F(nhi*d1-jlo, ilo)
        return lower_u, lower_f, upper_f, upper_cost

    previous = data(den//6)
    for i in range(den//6, den//2):
        current = data(i+1)
        u, f, g, rho = evaluate(i, previous, current)
        require(u > F(7, 10) and F(1, 10) < f <= g < F(35, 100), (i, u, f, g))
        require(rho < F(915, 1000), (i, rho))
        key = "weak" if i < den//3 else "direct"
        x = certificates.setdefault(key, [1, 1, 0, 0])
        x[:] = [min(u, x[0]), min(f, x[1]), max(g, x[2]), max(rho, x[3])]
        previous = current
    def certificate(entry, a, b, c, d):
        u, f, g, rho = entry
        require(u > F(a, 1000) and f > F(b, 1000))
        require(g < F(c, 1000) and rho < F(d, 1000))

    certificate(certificates["weak"], 830, 150, 240, 914)
    certificate(certificates["direct"], 790, 230, 280, 910)
    u, f, g, rho = evaluate(den//2, previous, previous)
    certificate((u, f, g, rho), 798, 275, 276, 908)
    alpha, y = F(51, 100), F(1001, 1000)
    require(y+alpha*(1+F(915, 1000)+y/(24-y)) < 2)
    return dict(terminal_states=len(leaves), raw_words=2**12, mesh=den,
                intervals=den//3, bounds=certificates,
                endpoint_lower_u=u, endpoint_f=[f, g], endpoint_upper_cost=rho)


def full_vote_stress():
    """(17a-d). Exact schedule margins and a smaller two-batch sign tree.
    At p=1/4 no inner conversion is needed. Test both tied and
    nontied odds and both hidden parity values, also with timeouts.
    """
    rho, lo, hi = F(262, 1000), F(15, 100), F(28, 100)
    require(4**4 > 3**5 and 4**500 < 3**631)  # 1/4 < ln(4/3)/ln(3) < 131/500
    # (12n) needs a closer upper bound than the 0.262 used for (17a-d).
    require(4**271 < 3**342 and 1/(1-F(71, 271)) == F(1355, 1000))
    bracket = min(F(1, 2)-2*rho+rho*t-t*t/2 for t in (lo, hi))
    slack = lo*bracket
    rate = 1-rho+F(1, 2)*F(79, 100)*(1-F(915, 1000))
    require(slack > F(6, 10000) and rate > F(771, 1000))
    require(slack > F(1, 8192)+10*F(1, 10**5))
    require(1-F(1, 4) < F(76, 100) < rate)

    p, h, pilot, size = F(1, 4), 18, 4, 4
    direct, roots = majority(h, p), (4, 6)
    accept = F(32)
    auth = [x*x for x in roots]
    # sigma=1/2 here so all gate inequalities square to rationals.
    for i, threshold in enumerate(auth, 1):
        require(threshold*F(3, 4)**(pilot+i*size) > 1)
    require(accept*F(3, 4)**(h//2) > 1)

    def frame(sign, hidden, deadline):
        # Independent enumeration of the physical parity inputs. A negative
        # orientation asks a+w with the pilot restored after the call.
        table = defaultdict(F)
        branches = 0
        for noise in product((-1, 1), repeat=size):
            s = t = 0
            w = noise.count(-1)
            prob = p**w*(1-p)**(size-w)
            for j, flip in enumerate(noise, 1):
                orient = -1 if s*t >= 0 else 1
                reply = hidden*flip*(sign if orient < 0 else 1)
                s, t = s+reply, t+orient*reply
                if abs(s) > abs(t) or j == size:
                    break
            if j > deadline:
                # A hard cap truncates the ideal observation, before
                # reaching any later bit. Sum out all unobserved bits.
                table[None] += prob
            else:
                a, b = abs(s), abs(t)
                table[F(1+3**a, 1+3**b)*F(3)**((b-a)//2)] += prob
            branches += 1
        require(sum(table.values()) == 1)
        return table, branches

    words = 0
    frames = {}
    for sign, v, cap in product((-1, 1), (-1, 1), (3, 4)):
        table, n = frame(sign, v, cap)
        words += n
        frames[sign, v, cap] = table
        if v == 1:
            require(table == frames[sign, -1, cap])
    for value, prob in frames[1, 1, size].items():
        require(prob == value*frames[-1, 1, size][value])

    @lru_cache(None)
    def finish(odds, n, sign):
        # Actual error probability of the remaining direct continuation.
        loss = F(0)
        for j in range(n+1):
            wt = p**j*(1-p)**(n-j)*comb(n, j)
            final = odds**sign*F(3)**(n-2*j)
            loss += wt*(1 if final < 1 else F(final == 1, 2))
        return loss

    def run(x, v, caps):
        # Store previous authorized odds explicitly for the fallback.
        risk = [F(0)]*4
        events = [F(0)]*4
        spent = set()

        def pay(i, old, prob, sign, used):
            remaining = h-pilot-i*size
            risk[i] += prob*finish(old, remaining, sign)
            events[i] += prob
            spent.add(used+remaining)

        def step(i, odds, previous, prob, sign, used):
            if i == 2:
                if odds >= accept:
                    risk[3] += prob*(sign < 0)
                    events[3] += prob
                    spent.add(used)
                else:
                    pay(i, previous, prob, sign, used)
            elif odds < auth[i]:
                pay(i, previous if i else odds, prob, sign, used)
            else:
                for change, mass in frames[sign, v[i], caps[i]].items():
                    if change is None:
                        pay(i+1, odds, prob*mass, sign, used+caps[i])
                    else:
                        step(i+1, odds*change, odds, prob*mass, sign, used+size)

        for j in range(pilot+1):
            mass = p**j*(1-p)**(pilot-j)*comb(pilot, j)
            s = x*(pilot-2*j)
            guess = 1 if s >= 0 else -1
            step(0, F(3)**abs(s), None, mass, guess*x, pilot)
        require(sum(events) == 1 and max(spent) == h and min(spent) == 12)
        require(risk[0] <= direct and risk[3]*accept <= 1)
        for i in (1, 2):
            rem = h-pilot-size*i
            require(risk[i]*roots[i-1] <= 2*F(3, 4)**(rem//2))
        return tuple(events), tuple(risk)

    cases = 0
    found = [False]*4
    results = {}
    for caps in product((3, 4), repeat=2):
        for x in (-1, 1):
            ref = run(x, (1, 1), caps)
            for v in product((-1, 1), repeat=2):
                events, losses = run(x, v, caps)
                require((events, losses) == ref)
                cases += 1
                found = [a or b > 0 for a, b in zip(found, losses)]
            results["".join(map(str, caps))] = dict(events=events, losses=losses)
    require(all(found))
    return dict(uniform_rate_lower=rate, authorization_slack=slack,
                h=h, words=words, fixed_sign_experiments=cases,
                majority_error=direct, cap_patterns=results)


def binary_counts(h, N, p, exhaustive=False, tangent_den=0):
    """Four-count search (34c), k=W=1. Integer numerators until the end.
    Optionally substitute the tangent at sign mean zero, with delta=1/tangent_den.
    """
    num, den = (1, 2) if tangent_den else (p.numerator, p.denominator)
    m = 8 << h
    d = 8*den**h
    mass = N*d**(N-1)

    def prefixes(copies):
        # Starting at the words with most ones.
        table = [(0, 0, 0, 0)]
        for j in range(h, -1, -1):
            z = num**j*(den-num)**(h-j)
            o = num**(h-j)*(den-num)**j
            for _ in range(copies*comb(h, j)):
                a, b, c, e = table[-1]
                table.append((a+z, b+o, c+(h-2*j)*z, e+(2*j-h)*o))
        return table

    def occupation(a, b, start):
        # Differentiate also, using previous-numerator scaling.
        out = []
        for t in (0, 1):
            total, slope, occupied, grad, denom = 0, 0, start, 0, 1
            for i in range(N):
                total, slope = total*d+occupied, slope*d+grad
                grad = (a[2+t]*(denom-occupied)+b[2+t]*occupied +
                        (b[t]-a[t])*grad)
                occupied = a[t]*(denom-occupied) + b[t]*occupied
                denom *= d
            out.extend((total, slope))
        return out

    t_table = prefixes(8)
    scale = tangent_den or 1
    assert_bound = mass*d*scale
    out = [(z, d//2-o, dz, -do) for z, o, dz, do in prefixes(4)]
    best, witness, checked = 2*assert_bound, None, 0
    for a, b, init in product(range(m+1), range(m+1), range(2)):
        x, dx, y, dy = occupation(t_table[a], t_table[b], init)
        if tangent_den:
            # Signed slopes follow the paired null action, so row-one
            # order is still valid whenever the small tilt below holds.
            require(tangent_den > 2*N*h)
            left = [((scale*(mass-x)-dx)*z+(mass-x)*dz,
                     (scale*(mass-y)-dy)*o+(mass-y)*do)
                    for z, o, dz, do in out]
            right = [((scale*x+dx)*z+x*dz, (scale*y+dy)*o+y*do)
                     for z, o, dz, do in out]
        else:
            left = [((mass-x)*z, (mass-y)*o) for z, o, _, _ in out]
            right = [(x*z, y*o) for z, o, _, _ in out]
        for table in (left, right):
            require(all(u <= w and v >= z for (u, v), (w, z)
                        in zip(table, table[1:])))
        # Crossings suffice for each fixed pair of transition counts.
        j = len(right)-1
        for i, (lo, hi) in enumerate(left):
            while j and lo+right[j-1][0] >= hi+right[j-1][1]:
                j -= 1
            choices = range(len(right)) if exhaustive else range(max(0, j-1), j+1)
            for t in choices:
                costs = lo+right[t][0], hi+right[t][1]
                checked += 1
                if max(costs) < best:
                    best = max(costs)
                    witness = (init, a, b, i, t)
    require(0 <= best <= assert_bound//4)
    return F(best, assert_bound), witness, checked


def binary_replay(h, N, p, program):
    """Literal padded replies and input patterns. Reconstruct the same
    two sorted tables independently, ignoring the known restored signs.
    """
    start, a, b, i, j = program
    patterns = sorted(product(range(1 << h), range(2), range(4)),
                      key=lambda x: -x[0].bit_count())
    rank1 = {x: n for n, x in enumerate(x for x in patterns if x[1])}
    risks = []
    for law in range(2):
        table = []
        for label in range(2):
            charge = [F(0), F(0)]
            fail = F(0)
            for rank, pattern in enumerate(patterns):
                word, w, _ = pattern
                noise = (word ^ ((1 << h)-1 if law else 0)).bit_count()
                wt = p**noise*(1-p)**(h-noise)/8
                end = int(rank < (a, b)[label])
                require(0 <= end < 2)
                charge[end] += wt
                if w and (rank1[pattern] < (i, j)[label]) != law:
                    fail += wt
            require(sum(charge) == 1)
            table.append((charge, fail))
        m = [F(1-start), F(start)]
        cost = F(0)
        for _ in range(N):
            cost += sum(m[s]*table[s][1] for s in range(2))
            m = [sum(m[s]*table[s][0][t] for s in range(2)) for t in range(2)]
        risks.append(cost/N)
    return risks


def binary_clock_stress():
    """ROC bounds (34a-h). Test the crossing search and compare direct
    shell order to unrestricted deterministic event trees."""
    cert = []
    swept = trees = cells = lists = 0
    for h, N, p in ((1, 5, F(1, 4)), (2, 6, F(1, 4)), (3, 9, F(1, 4)),
                    (2, 5, F(1, 3)), (2, 11, F(49, 100))):
        risk, prog, count = binary_counts(h, N, p)
        if h <= 2 and N <= 6:
            brute, _, n = binary_counts(h, N, p, exhaustive=True)
            require(brute == risk)
            swept += n
        costs = binary_replay(h, N, p, prog)
        require(max(costs) == risk)
        tails = []
        x = y = F(0)
        for j in range(h, -1, -1):
            x += comb(h, j)*p**j*(1-p)**(h-j)
            y += comb(h, j)*p**(h-j)*(1-p)**j
            tails.append((x+F(1, N))/y)
        m = min(F(1, 2), min(tails))
        val = bsc_test((1-m, m), 1, p, h)
        require(val/44 <= risk <= val/2)
        v = F(1, 2)
        seq = []
        for _ in range(N):
            v = bsc_test((1-v, v), 1, p, h)
            seq.append(v)
        require(sum(seq)/(4*N) <= risk)
        cert.append(dict(h=h, N=N, p=p, aut=risk, witness=prog, risks=costs,
                         evaluated=count, public_upper=sum(seq)/(2*N),
                         winner_ratio=m))

    for h in range(1, 4):
        p = F(1, 4)
        # Integer terminal event weights. Both orientations, both possible
        # rows at every internal node, and every leaf subset.
        bank = {(0, 0, 0), (1, 1, 1)}
        for depth in range(h):
            bank = {(a+b, 3*x+y, (3*u+v if row == 0 else u+3*v))
                    for (a, x, u), (b, y, v), row in product(bank, bank, range(2))}
        weights = sorted(3**i.bit_count() for i in range(1 << h))
        for size, x, y in bank:
            low, high = sum(weights[:size]), sum(weights[len(weights)-size:])
            require(low <= min(x, y) <= max(x, y) <= high)
            trees += 1
    # Test the unnormalized multiclass cuts on all nonempty four-entry
    # profiles with weights 0, 1, 2, 3 on each law.
    for h, p in product(range(4), (F(1, 4), F(1, 3), F(49, 100))):
        e = majority(h, p)
        for weights in product(range(4), repeat=4):
            if not sum(weights):
                continue
            a = max(weights)
            b = sum(weights)-a
            loss = sum(bsc_test(weights, w, p, h) for w in range(4))/4
            require(2*loss >= bsc_test((a, b), 1, p, h))
            require(2*loss >= b*e)
            cells += 1
    for h, p in product(range(1, 19), (F(1, 4), F(1, 3), F(49, 100))):
        # (34h), y measured in integer likelihood steps. Knapsack over
        # all ordered sublists of aggregate length <=h.
        odds = (1-p)/p
        surv = []
        v = F(0)
        for j in range(h, -1, -1):
            v += comb(h, j)*(1-p)**j*p**(h-j)
            surv.append(v)
            require(v >= 0)
        require(all(b*b >= a*c for a, b, c in zip(surv, surv[1:], surv[2:])))
        require(odds > 1)
        for cut in range(h+1):
            tail = [sum((comb(d, j)*(1-p)**j*p**(d-j)
                         for j in range(d+1) if 2*j-d > cut), F(0))
                    for d in range(h+1)]
            if tail[h] > F(1, 256):
                continue
            best = [F(0)]
            for i in range(1, h+1):
                best.append(max(best[i-j]+tail[j] for j in range(1, i+1)))
            require(best[-1] <= 4*tail[h])
            lists += 1
    return dict(exact=cert, four_count_full=swept, event_data=trees,
                incoming_profiles=cells, tail_knapsacks=lists)


def null_and_cap_stress():
    """(88-89). Construct the derivative array for binary transition
    events and replay the nonrecurring paid offset without float arithmetic.
    """
    bank = {(0, 0, 0), (1, 0, 0)}
    checked = 0
    for h in range(1, 5):
        bank = {(a+b, dx+dy+a-b, du+dv+(1-2*row)*(a-b))
                for (a, dx, du), (b, dy, dv), row in product(bank, bank, range(2))}
        scores = sorted((h-2*j.bit_count() for j in range(1 << h)), reverse=True)
        for size, dx, du in bank:
            bound = sum(scores[:size])
            require(abs(dx) <= bound and abs(du) <= bound)
            require((size, bound, -bound) in bank)
            checked += 1
    theta = []
    for h, N in ((1, 3), (2, 4), (2, 7)):
        delta = F(1, 4096)
        exact, _, _ = binary_counts(h, N, (1-delta)/2)
        tangent, prog, _ = binary_counts(h, N, F(1, 2), tangent_den=4096)
        true = max(binary_replay(h, N, (1-delta)/2, prog))
        # Direct finite remainder: the full length N*h score has second
        # moment N*h/(1-t^2) throughout [0,delta].
        require(abs(tangent-exact) <= 2*delta**2*N*h)
        require(abs(tangent-true) <= 2*delta**2*N*h)
        theta.append(dict(N=N, h=h, delta=delta, optimal=exact,
                          affine=tangent, affine_program_exact=true))

    def below(bits, limit, yes):
        # Probability a string of independent bits is below an integer.
        require(0 <= limit <= 1 << bits)
        if limit == 1 << bits:
            return F(1)
        value, equal = F(0), F(1)
        for i in range(bits-1, -1, -1):
            if (limit >> i) & 1:
                value += equal*(1-yes)
                equal *= yes
            else:
                equal *= 1-yes
        return value

    caps = []
    for n in (3, 4, 5, 6):
        N = 1 << n
        delta = F(1, 1 << N)
        x = F(N-1, N)**N
        target = -x/(2*(1-x))
        count = round((1+target)*2**(N+1))
        coarse, fine = divmod(count, 1 << (N-n))
        require(coarse < 4*((1 << n)-1) and fine < (1 << (N-n)))
        require(abs(F(count, 1 << (N+1))-1-target) <= F(1, 1 << (N+1)))
        gain = []
        for sign in (-1, 1):
            yes = (1+sign*delta)/2
            move = yes**n
            # In the absorbing label the mean on the nonzero request
            # is 1/2, independently of the channel.
            g1 = F(1, 2)
            # Use the first 'coarse' nonswitch leaves in order of most
            # positive replies. There are four patterns of b,Z per word.
            q, cost = coarse, F(0)
            for j in range(n-1, -1, -1):
                take = min(q, 4*comb(n, j))
                cost += F(take, 4)*yes**j*(1-yes)**(n-j)
                q -= take
            require(q == 0)
            r = below(N-n, fine, (1+delta)/2)
            cost += move*r/4
            g0 = 2*cost-1
            prob = [F(1), F(0)]
            mix = F(0)
            peak = [0, -1]
            for _ in range(N):
                mix += prob[0]*g0+prob[1]*g1
                prob = [prob[0]*(1-move), prob[1]+prob[0]*move]
                peak = [peak[0]+n, max(peak[0]+N, peak[1])]
            require(sum(prob) == 1 and max(peak) == (N-1)*n+N <= 2*n*N)
            gain.append(sign*mix/(4*N*delta*n))
        require(min(gain) > F(1, 64))
        caps.append(dict(n=n, N=N, worst_spend=max(peak), coarse=coarse, fine=fine,
                         gain_over_n_delta_floor=[int(v*10**8) for v in gain]))
    return dict(event_data=checked, tangent=theta, offsets=caps)


def one_public_bit_stress():
    """(27b) Check every autocorrelation and both public schedules.
    The only mutable datum entering any later root is an integer in [0,2).
    """
    spectra = paths = checked = 0
    fixtures = []
    for k in range(2, 11):
        h = next(h for h in range(1, k) if 2**h >= k-h+(k-h)//2)
        m, H = 2**k, 2**h
        require(H <= m//2 and H < 3*k)
        pieces = {}
        signs = {}
        for v in range(1, m//H):
            first = (v & -v).bit_length()-1
            left = k-h-1-first
            prefix = (first, ((v >> (first+1)) & 1) if left % 2 else 0)
            tail = v >> (first+1+left % 2)
            i = pieces.setdefault(prefix, len(pieces))
            require(i < H)
            paired = sum(((tail >> j) & 3) == 3 for j in range(0, left-1, 2))
            for z in range(H):
                signs[v*H+z] = (-1)**(paired+dot(i, z))
        require(len(pieces) == k-h+(k-h)//2)
        require(len(signs) == m-H)
        # Include zero coefficient and frequencies claimed to vanish.
        coeff = [sum(value*signs.get(x ^ b, 0) for x, value in signs.items())
                 for b in range(m)]
        require(coeff[0] == m-H and not any(coeff[H:]))
        spectra += m
        for t in range(m):
            g = sum(y*(-1)**dot(w, t) for w, y in signs.items())
            require(g*g == sum(coeff[b]*(-1)**dot(b, t) for b in range(H)))

        for N in (2, max(3, m-1), m, m+1, 2*m+3):
            upper = 1+F(N-2, m)
            full = F(N, m)+F(m-2, m-1)*(1-F(1, m)**N)
            lower = upper-F(H-1, m)*min(1, F(N-1, m))
            require(max(F(m-1, m), F(N, m)) < lower < upper < full)
            require(full-upper == F(m-2, m*(m-1))*(1-F(1, m)**(N-1)))
            require(2*(upper-lower) <= upper-max(F(m-1, m), F(N, m)))
            checked += 1
        if k > 5:
            continue
        for keep, N, p in ((False, m-1, F(1, 4)), (True, m+3, F(49, 100))):
            delta = 1-2*p
            zeta = F(1) if keep else F(m-H+1, m)
            gain = F(m-H if keep else m-1, m)+(N-1)*zeta/m
            expected = F(m-1, 2*m)-delta*gain/(2*N)
            for truth in range(m):
                state = defaultdict(F)
                first = future = 0
                # b and the reference cancel. Uniform w and one call.
                for w in range(m):
                    use_sub = not w or (keep and w < H)
                    rows = signs.keys() if use_sub else (w,)
                    first += (F(0) if not w else (F(1, 2) if use_sub else p))/m
                    for a in rows:
                        for f, prob in ((0, 1-p), (1, p)):
                            y = f ^ dot(truth, a)
                            weight = prob/(m*len(rows))
                            if a in signs:
                                label = y ^ int(signs[a] < 0)
                                state[label] += weight
                            else:
                                state[0] += weight/2
                                state[1] += weight/2
                            paths += 1
                require(sum(state.values()) == 1 and set(state) == {0, 1})
                # Frozen service uses no calls on any continuation.
                for s, prob in state.items():
                    require(type(s) is int and 0 <= s < 2)
                    for w in range(1, m):
                        mean = ((1-2*s)*signs[w] if w in signs else
                                -delta*zeta*coeff[w]/(m-H))
                        require(-1 <= mean <= 1)
                        future += prob*(1-mean*(-1)**dot(truth, w))/(2*m)
                require((first+(N-1)*future)/N == expected)
            fixtures.append(dict(k=k, W=1, N=N, Q=1, q=1, p=p, fixed_laws=m,
                                 first_and_path_spend=1, risk=expected, gain=gain))
    return dict(frequencies=spectra, comparisons=checked, paid_branches=paths,
                fixed_risks=fixtures)


def corrected_bit_stress():
    """(27c). Test the 2 mod 4 obstruction on all sign assignments in
    small dimensions and replay the actual two-label probability law.
    """
    residues = paths = checked = 0
    for k in (2, 3, 4):
        m = 1 << k
        for signs in product((-1, 1), repeat=m-1):
            v = (0,)+signs
            for b in range(1, m):
                coeff = sum(v[j]*v[j ^ b] for j in range(m))
                require(coeff % 4 == 2)
                residues += 1
    results = []
    for k in range(2, 7):
        r, m = 1 << (k-1), 1 << k
        N = m-1
        v = [(-1)**sum(((i >> j) & 3) == 3 for j in range(0, k-1, 2))
             for i in range(m)]
        for p in (F(1, 4), F(3, 10), F(1, 3), F(49, 100)):
            d = 1-2*p
            even, weak = k % 2 == 0, d <= F(1, 3)
            if even:
                const = 2*d*m/(m-1+2*d)
                b = 2*d*m/(m-1+2*d)
            elif weak:
                const = d*(1+d)/(1-d)
                b = 3*d+d*d
            else:
                const = 2*d
                b = F(2)
            require(0 <= const <= 1 and 0 < b <= 6*d)
            predicted = F(m-1, 2*m) - d*(F(m-1, m)+F(N-1, m)*(1-b/m))/(2*N)
            for t in range(m):
                states = [F(0), F(0)]
                first = future = F(0)
                for w in range(m):
                    # Constant vs substitute at zero. At large odd bias
                    # also answer r by the actual reply but store a coin.
                    if not w:
                        if even or weak:
                            states[0] += const/m
                            rows = range(1, m) if even else (r,)
                            weight = (1-const)/(len(rows)*m)
                        else:
                            states[0] += (1+const)/(2*m)
                            states[1] += (1-const)/(2*m)
                            continue
                    else:
                        rows, weight = (w,), F(1, m)
                    for a in rows:
                        for f, pf in ((0, 1-p), (1, p)):
                            prob = weight*pf
                            y = dot(t, a) ^ f
                            if w:
                                require(w == a)
                                first += prob*(y != dot(t, w))
                            if not even and not weak and w == r:
                                states[0] += prob*(1+const)/2
                                states[1] += prob*(1-const)/2
                            else:
                                label = y ^ int(v[a] < 0)
                                require(type(label) is int and 0 <= label < 2)
                                states[label] += prob
                            paths += bool(prob)
                require(sum(states) == 1)
                for s, prob in enumerate(states):
                    for w in range(1, m):
                        mean = v[w]*(1-2*s)
                        if not even and w == r:
                            mean = (-d*(m-2)/m if not weak else
                                    (1-d)*(1-2*s)-(d*(m-2)+(1-d)*const)/m)
                        require(-1 <= mean <= 1)
                        future += prob*(1-mean*(-1)**dot(t, w))/(2*m)
                require((first+(N-1)*future)/N == predicted, (k, p, t))
                checked += 1
            if k == 4 and p == F(1, 4):
                require(predicted == F(225, 512) < F(3389, 7680))
            results.append(dict(k=k, W=1, N=N, Q=1, q=1, p=p, fixed_laws=m,
                                max_spend=1, risk=predicted))
    return dict(autocorrelations=residues, paid_branches=paths,
                fixed_laws=checked, risks=results)


def dimension_free_bit_stress():
    """Constant loss design (27d). The state 0/1 is the saved sign.
    Use an integer Walsh transform for the full XOR convolution and for the
    time-two correlations at all fixed laws, with the uniform zero removed.
    """
    def transform(v):
        a = list(v)
        stride = 1
        while stride < len(a):
            for j in range(0, len(a), 2*stride):
                for i in range(j, j+stride):
                    x, y = a[i], a[i+stride]
                    a[i], a[i+stride] = x+y, x-y
            stride *= 2
        return a

    def phi(z):
        a, b = z & 3, z >> 2
        # Multiply two two-bit field elements modulo X^2+X+1.
        f = (a*(b & 1)) ^ (((a << 1) ^ (7*(a >> 1)))*(b >> 1))
        return z+(f << 4)

    laws = coeffs = checked = literal = 0
    tests = []
    for j in (1, 2):
        J = 64 << j
        base = 16*J
        r = [sum(1-2*dot(t, phi(z)) for z in range(16)) for t in range(J)]
        A = [t for t in range(J) if t & 64 and t & 15 and not t & 48]
        require(128*len(A) == 15*J)
        require(Counter(r) == Counter({16: J//64, 0: 15*J//64,
                                       4: 30*J//64, -4: 18*J//64}))
        # 5 times each acquisition coefficient, 210 times the slope.
        small_l = [64*int(t in A) for t in range(J)]
        small_c = [(210 if t in A else {16: 0, 0: 150, 4: 179, -4: -75}[r[t]])
                   for t in range(J)]
        for z in range(16):
            require(sum((42*x+y)*(1-2*dot(i, phi(z))) for i, (x, y)
                        in enumerate(zip(small_l, small_c))) == 420*J*(z == 0))
        small_prod = [sum(small_l[i]*small_c[t ^ i] for i in A) for t in range(J)]
        require(all(small_prod[t] == 1050*J for t in A))
        for free in (0, 2):
            m = 1 << free
            M = base*m
            l, c = [], []
            for w in range(M):
                t, z, v = w % J, (w//J) & 15, w//base
                sign = (1-2*dot(t, phi(z)))*(-1 if v == 3 else 1)
                l.append(small_l[t] if w < J else 5*sign)
                c.append(small_c[t] if w < J else 210*sign)
            den = sum(map(abs, l))
            require(den == 5*(M+J//2))
            # Exact maximum coupling of a requested w and the sampled row.
            same = [min(F(1), F(M*abs(x), den)) for x in l]
            left = [1-u for u in same]
            demand = [F(M*abs(x), den)-u for x, u in zip(l, same)]
            require(sum(left) == sum(demand) and all(a*b == 0
                    for a, b in zip(left, demand)))
            D1 = sum(left)-1
            require(0 < D1 == J-1-len(A)+(M-J)*F(J, 2*M+J) < 353)
            require(all(c[i] == 210*(1 if x > 0 else -1)
                        for i, x in enumerate(l) if x))
            L, C = transform(l), transform(c)
            prod = transform([x*y for x, y in zip(L, C)])
            require(all(x % M == 0 for x in prod))
            product_lc = [x//M for x in prod]
            require(product_lc[0] == 210*den)
            for t, coeff in enumerate(product_lc):
                pred = 1050*J*(m*r[t]-1)+small_prod[t] if t < J else 0
                require(pred == coeff and (not l[t] or not coeff))
                coeffs += 1
            # Independent direct correlation at every omitted row (m=1).
            if not free:
                for t in range(J):
                    require(product_lc[t] == sum(x*c[t ^ a] for a, x in enumerate(l)))
                    literal += 1
            # The frozen label uses no fresh information. Test both predictions
            # for all requests, then use the two conditional Walsh totals.
            for p in (F(1, 4), F(49, 100)):
                delta = 1-2*p
                totals = []
                for state in range(2):
                    v = [(1-2*state)*delta.denominator*den*a-delta.numerator*d
                         for a, d in zip(c, product_lc)]
                    v[0] = 0
                    denom = delta.denominator*210*den
                    require(all(abs(y) <= denom for y in v))
                    totals.append(transform(v))
                    checked += M
                # The first call is guaranteed, even on a zero request.
                # Evaluate the two-state mixture for every fixed law.
                for i, n in enumerate(L):
                    mu = delta*n/den
                    prob = [(1+mu)/2, (1-mu)/2]
                    require(min(prob) >= 0 and sum(prob) == 1)
                    correlation = sum(prob[s]*totals[s][i] for s in range(2))/denom
                    require(correlation == delta)
                    laws += 1
                if free == 0:
                    N = 1000*M
                    gain = F(M-1, M)-D1/M+F(N-1, M)
                    risk = F(M-1, 2*M)-delta*gain/(2*N)
                    tests.append(dict(k=M.bit_length()-1, N=N, W=1, q=1, Q=1,
                                      p=p, risk=risk, fixed_laws=M, scaled_loss=D1))
    return dict(coefficients=coeffs, literal_convolutions=literal,
                kernel_entries=checked, fixed_laws=laws, risks=tests)


def weak_signal_stress():
    """(84)-(87). Public tree serialization, finite-horizon homogeneous
    perturbations, and the price of deterministic startup.
    """
    # At the end of leaf i (one based), propagate an event up as far
    # as possible.  0 is live, j>0 is a waiting level.  Only the public
    # leaf index and the charged label carry over.
    def advance(s, i, event, ends):
        if s:
            if i % ends[s-1]:
                return s
            j = s
            event = 0
        else:
            j = 0
        while j < len(ends):
            if i % ends[j]:
                return j+1 if event else 0
            event = 1-event
            j += 1
        require(i == ends[-1])
        return event

    trees = leaves = edges = 0
    layouts = []
    for K, m, h in product((2, 4), (1, 2), (1, 2, 6, 9)):
        d = min(h, m)
        l = (h//d-1)//2*2+1
        a = F(1, 2**d)
        branching = []
        ends = []
        for j in range(1, K):
            target = 2**(m if j < K-1 else 1)
            u = 1
            while (1-a)**u > F(1, target):
                u += 1
            a = (1-a)**u
            require(F(1, 2*target) <= a <= F(1, target))
            branching.append(u)
            ends.append(u*(ends[-1] if ends else 1))
        require(l*d <= h)
        for p in (F(1, 4), F(49, 100)):
            vals = []
            for true in (0, 1):
                # Probability that every block votes for sign +.
                q = (1-majority(l, p if true else 1-p))**d
                ref = q
                for u in branching:
                    ref = (1-ref)**u
                state = {0: F(1)}
                for i in range(1, ends[-1]+1):
                    nxt = defaultdict(F)
                    for s, mass in state.items():
                        for outcome in (0, 1):
                            c = advance(s, i, outcome, ends)
                            require(type(c) is int and 0 <= c < K)
                            nxt[c] += mass*(q if outcome else 1-q)
                            edges += 1
                    state = nxt
                    require(sum(state.values()) == 1)
                    leaves += 1
                require(set(state) == {0, 1} and state[1] == ref)
                vals.append(state[1])
                trees += 1
            # Two equal service windows. K-1 NOR gates reverse orientation.
            require(vals[1] < vals[0])
            for true in (0, 1):
                err1 = vals[true] if true else 1-vals[true]
                err2 = vals[1-true] if not true else 1-vals[1-true]
                require(1-(err1+err2) == vals[0]-vals[1])
            if p == F(1, 4) and h in (1, 6) and m == 2:
                # N=4*leaf count, half the roots devoted to training.
                risk = F(1, 4)-(vals[0]-vals[1])/8
                layouts.append(dict(K=K, h=h, N=4*ends[-1], fanouts=branching,
                                    gain_times_1e6_floor=int((F(1, 4)-risk)*10**6)))

    def mat_vec(P, x):
        return [sum(a*b for a, b in zip(row, x)) for row in P]

    # Include transient and periodic kernels. Test (85) by exact potential
    # propagation and (86) against differentiation of the full forward flow.
    terms = matrices = 0
    for K in (2, 3, 4):
        for i in range(63):
            plus = [(i//(s+1)+s+1) % K for s in range(K)]
            minus = [((i >> s)+i*s+1) % K for s in range(K)]
            t = (F(0), F(1, 2), F(1, 16))[i % 3]
            a = (1+t)/2
            P = [[a*(u == c)+(1-a)*(v == c) for c in range(K)]
                 for u, v in zip(plus, minus)]
            f = [F((s*3+i) % 5, 4) for s in range(K)]
            N = 5+i % 11
            values = [[F(0)]*K]
            mu = [F(1)]+[F(0)]*(K-1)
            diff = [F(0)]*K
            masses = []
            deriv = F(0)
            for _ in range(N):
                masses.append(mu)
                deriv += sum(x*y for x, y in zip(diff, f))
                values.append([x+y for x, y in zip(f, mat_vec(P, values[-1]))])
                net = [sum(mu[s]*((plus[s] == c)-(minus[s] == c))/2
                           for s in range(K)) for c in range(K)]
                diff = [x+y for x, y in zip(mat_vec(zip(*P), diff), net)]
                mu = mat_vec(zip(*P), mu)
                require(sum(diff) == 0 and sum(mu) == 1)
            nu = [sum(row)/N for row in zip(*masses)]
            for s, c in product(range(K), repeat=2):
                require(nu[s]*P[s][c]*max(abs(v[c]-v[s]) for v in values) <= 2)
                terms += 1
            other = F(0)
            for probs, val in zip(masses, reversed(values[:-1])):
                for s in range(K):
                    for c, x, score in ((plus[s], a, 1/(1+t)),
                                        (minus[s], 1-a, -1/(1-t))):
                        other += probs[s]*x*score*(val[c]-val[s])
            require(other == deriv)
            matrices += 1

    # Every dyadic switch pair with a>0 and a+b<1 on the smallest grid,
    # all null conditional error columns compatible with the k=1 prior.
    D = 16
    N = 2*D**2
    nulls = 0
    for u in range(1, D):
        for v in range(D-u):
            gamma = F(u+v, D)
            share = F(u, u+v)
            mass = share*(1-(1-(1-gamma)**N)/(N*gamma))
            for x, y in product(range(D//2+1), repeat=2):
                bi = abs(F(x, D)+mass*F(y-x, D)-F(1, 4))
                require(bi >= F(abs(x-y), D)*share/(2*N*gamma))
                nulls += 1

    h, N = 16, 2**39
    D = 2**(h+3)
    delta = F(1, N**4)
    require(N == 2*D**2 and 8*N*delta < F(1, N**2))
    require(4 <= F(204, 100)**2*(1-delta**2))
    a = ((1+delta)/2)**h
    b = ((1-delta)/2)**h
    lower = (a-b)*(1-1/(N*(a+b)))/(4*(a+b))
    require(lower > F(39, 10)*delta and F(3, 2)*F(204, 100) < F(31, 10))
    gap = dict(k=1, W=1, h=h, N=N, delta=delta, private_over_delta_min=F(39, 10),
               deterministic_over_delta_max=F(31, 10))

    # Dummy paid offset. Include two small cases with the exact finite
    # geometric remainder, then enclose it using rho^N <= 2^(-N gamma).
    offsets = []
    for n in (8, 12, 16, 32, 64):
        j = n//4
        l = n+1-j
        N = 2**n
        delta = F(1, N**2)
        a = ((1+delta)/2)**j
        b = ((1-delta)/2)**j
        rate = a+b
        align = (a-b)/rate
        offset = ((1+delta)/2)**l
        require(j+l <= 2*n and N*rate >= 2**l)
        tail = (1-rate)**N if n <= 12 else F(1, 2**min(4*n, 2**l))
        lo = (1-tail)/(N*rate)
        hi = 1/(N*rate)
        # Worst fixed-law agreement on the only nonzero row, including
        # the selector probability half. Risk improvement divides by four.
        gain = ((1-hi)*align-max(abs(lo-offset), abs(hi-offset)))/8
        require(gain > j*delta/10)
        offsets.append(dict(n=n, h=2*n, j=j, dummy=l, ratio_over_j_delta_ppm=
                            int(10**6*gain/(j*delta))))
    return dict(public_trees=trees, leaves=leaves, labeled_edges=edges,
                examples=layouts, homogeneous_matrices=matrices, edge_checks=terms,
                null_imbalances=nulls, finite_coin_gap=gap, paid_offsets=offsets)


def stopped_stream_stress():
    """(43a-e). Test both stopping layers. Use small barriers to cover
    many truncations, with intentionally coarse roundings as well.
    """
    steps = durations = changed = clocks = 0
    for p in (F(1, 4), F(1, 3), F(49, 100), F(511, 1024)):
        delta = 1-2*p
        ratio = (1-p)/p
        for b in range(1, 10):
            # Mean exit times, without the common positive factor in G.
            hit = {j: (1-ratio**(-j-b))/(1-ratio**(-2*b))
                   for j in range(-b, b+1)}
            dur = {j: (b*(2*x-1)-j)/delta for j, x in hit.items()}
            logical = (ratio**b-1)/(ratio**b+1)
            require(dur[0] == b*logical/delta)
            potential = {j: 1-v/dur[0] for j, v in dur.items()}
            require(potential[0] == 0 and potential[-b] == potential[b] == 1)
            for j in range(-b+1, b):
                require(dur[j] == 1+p*dur[j-1]+(1-p)*dur[j+1])
                nxt = p*potential[j-1]+(1-p)*potential[j+1]
                require(nxt-potential[j] == 1/dur[0])
                steps += 1
            for step, span in product(range(1, min(4, b)+1), (3, 8, 13)):
                # Integer forward weights avoid any floating-point likelihoods.
                live = {0: 1}
                stopped = 0
                for t in range(1, 4*span+1):
                    pos = neg = 0
                    nxt = defaultdict(int)
                    for state, mass in live.items():
                        for x, w in ((state+1, p.denominator-p.numerator),
                                     (state-1, p.numerator)):
                            if x == b:
                                pos += mass*w
                            elif x == -b:
                                neg += mass*w
                            else:
                                if t % span == 0:
                                    y = (1 if x >= 0 else -1)*(abs(x)//step)*step
                                    require(abs(y) < b and abs(x-y) < step)
                                    x = y
                                nxt[x] += mass*w
                    stopped = p.denominator*stopped+pos+neg
                    require(stopped+sum(nxt.values()) == p.denominator**t)
                    live = nxt
                    clocks += 1
                    if not pos+neg:
                        continue
                    # At fixed duration compare the two signs before and
                    # after rounding, with the exact discrete path bound.
                    gap = ((t-1)//span)*(step-1)
                    r = F(pos, neg)
                    require(ratio**(b-gap) <= r <= ratio**(b+gap))
                    require(2*pos <= (pos+neg)*(1+logical)*ratio**gap)
                    require(2*neg <= (pos+neg)*(1-logical)*ratio**gap)
                    if r != ratio**b:
                        require(gap > 0)
                        changed += 1
                    durations += 1
    require(changed > 0)

    # Sequential crossings for a complete random linear design on two bits.
    # Under an independent fair competing word the mean stopped likelihood
    # is exactly one. Check the conditional counting argument for EVERY
    # relative truth word and the union over the three differences.
    crossings = identities = lists = 0
    for cap, threshold in ((5, 2), (6, 3)):
        hit = []
        for y in range(1 << cap):
            weight = 1
            success = False
            for t in range(1, cap+1):
                weight *= 3 if (y >> (t-1)) & 1 else 1
                if weight >= 2**(threshold+t):
                    success = True
                    break
            hit.append((success, weight*2**(cap-t)))
            crossings += int(success)
        require(sum(v for _, v in hit) == 4**cap)
        flags = [int(a) for a, _ in hit]
        require(0 < sum(flags)*2**threshold <= 2**cap)
        col = [[0]*(1 << cap) for _ in range(3)]
        for u in range(1 << cap):
            for v in range(1 << cap):
                masks = (u, v, u ^ v)
                for row, mask in zip(col, masks):
                    row[mask] += 1
                lists += 1
        for noise in range(1 << cap):
            counts = [sum(n*flags[u ^ noise] for u, n in enumerate(row))
                      for row in col]
            require(all(n == sum(flags)*2**cap for n in counts))
            require(sum(counts)*2**threshold <= 3*4**cap)
            identities += 3

    # Integer ledger test over deliberately stretched sizes. This checks
    # the two calendars after capacity scaling, not the asymptotic constants.
    schedules = raw = 0
    for L, S in ((400000, 80000), (240000, 8000), (120000, 114000)):
        for inv_c in (8, 64, 1024, 2**24):
            T = L*inv_c
            for h in (1, 17, inv_c+1, S*inv_c//16-1, S*inv_c//16,
                      T//3, T//2+1, T-1, T):
                J = (T+h-1)//h
                v = h*S//(16*L)
                if 16*h >= S*inv_c:
                    total = T-h-(J-1)*v
                    if total < 0:
                        require(J == 2)
                        total = 0
                    require(0 <= total <= (J-1)*(h-v))
                    # Allow up to S/32 units for the last-root code.
                    require(h >= S*inv_c//32)
                    stream = total+h-S*inv_c//32
                    require(total+h+(0 if total == 0 else (J-1)*v) <= T)
                else:
                    jp = ((3*L-S)*T+3*L*h-1)//(3*L*h)
                    require(jp <= J and 4*(T-jp*h) > S*inv_c)
                    stream = jp*(h-v)
                require((2*L-S)*inv_c <= 2*stream <= 2*T)
                raw += int(J > 2**30)
                schedules += 1
    return dict(potential_steps=steps, time_layers=clocks, duration_odds=durations,
                odds_changed=changed, crossed_words=crossings, linear_lists=lists,
                conditional_identities=identities, slot_schedules=schedules,
                schedules_over_2_to_30=raw)


def short_retry_stress():
    """(44d-n) using rational log intervals, actual integer N, exhaustive
    type tests, and a separate clockless verification layout.
    """
    def ln_pair(x):
        if x < 1:
            a, b = ln_pair(1/x)
            return -b, -a
        a = log_lo(x)
        return a, a+F(3*(x.numerator.bit_length()+1), 3**43)

    l2, u2 = ln_pair(F(2))
    p = F(1, 4)

    def rates(x, j):
        # D(x||p), c_j(x)*ln 2. All signs in these two affine
        # combinations are positive, including the coefficient of ln x.
        al, ah = ln_pair(x/p)
        bl, bh = ln_pair((1-x)/(1-p))
        low, high = x*al+(1-x)*bl, x*ah+(1-x)*bh
        u = x if j == 0 else p
        nl, nh = ln_pair(u)
        ml, mh = ln_pair(1-u)
        return low, high, l2+x*nl+(1-x)*ml, u2+x*nh+(1-x)*mh

    def threshold(k, m, j):
        # t=m*ln 2 so compare k*d(x) and m*c_j(x)*ln 2.
        lo, hi = F(1, 64), p
        dl, dh, cl, ch = rates(lo, j)
        require(k*dl > m*ch)
        for _ in range(43):
            mid = (lo+hi)/2
            dl, dh, cl, ch = rates(mid, j)
            if k*dl > m*ch:
                lo = mid
            else:
                require(k*dh < m*cl)
                hi = mid
        nlo, nhi = k*l2/rates(lo, j)[3], k*u2/rates(hi, j)[2]
        require(0 < nhi-nlo < F(1, 10**5))
        return nlo, nhi

    roots, profiles = [], []
    for j in (10, 15, 20):
        k, m = 2**j, 2**(3*j//5)
        a, b = threshold(k, m, 0)
        c, d = threshold(k, m, 1)
        require(k < a < b < c < d < k*l2/rates(p, 0)[3])
        roots.append(dict(k=k, time_power=m,
                          n0_floors=[a//1, b//1], n1_floors=[c//1, d//1]))
    # Preserve the last bracket. Shift by over a million bits without
    # decimal conversion. Its signed rounding is independently bounded.
    T, kD = k*(2**m), 2**(4*j//5)
    K = 2**k*kD
    T_K = T*K
    right = k*l2/rates(p, 0)[3]
    require(right//1 == (k*u2/rates(p, 0)[2])//1)
    mg = isqrt(kD)
    require(mg*mg == kD)
    values = [right//1-16*kD, a//1+2**(7*j//10), right//1]
    for idx, target in enumerate(values):
        N = (2*T_K+target)//(2*target)
        require(N >= T and 2*abs(N*target-T_K) <= target)
        # Avoid transporting the large N through all rational operations.
        err = F(1, 10**6)
        require(abs(N*target-T_K)*10**6 < N)
        sl, sh = F(k, kD)+sqrt_up(F(k, m)/u2)-F(1, 2**48), F(k, kD)+sqrt_up(F(k, m)/l2)
        fl = min(m*l2, max(0, target-err-b)/sh)
        fh = min(m*u2, max(0, target+err-a)/sl)
        require(fl <= fh and fh-fl < F(1, 10000))
        if idx == 0:
            require(fh == 0)
        elif idx == 1:
            require(mg < fl < fh < m*l2)
        else:
            require(fl == m*l2)
        profiles.append(dict(desired_budget=target, N_bits=N.bit_length(),
                             F0_milli=[int(1000*fl), -(-1000*fh//1)]))
    # All binary matrices here, repeated or zero rows included. Linear
    # translation makes the count independent of the transmitted block.
    matrices = count_types = counted = 0
    for dim, length in ((1, 6), (2, 4), (3, 3)):
        M = 1 << dim
        for num in range(length//2+1):
            ties = mass = 0
            for code in product(range(M), repeat=length):
                matrices += num == 0
                offsets = [sum(dot(x, row) << j for j, row in enumerate(code))
                           for x in range(1, M)]
                for word in range(1 << length):
                    error = word.bit_count()
                    a0 = sum((word ^ off).bit_count() == num for off in offsets)
                    ties += a0
                    mass += a0*3**(length-error)
                    counted += 1
            # First moment for any noise word. No union approximation
            # when taking the expectation of the number of wrong words.
            single = comb(length, num)
            require(ties == (M-1)*M**length*single)
            require(mass*2**length == ties*4**length)
            type_p = F(single*3**(length-num), 4**length)
            likelihood = F(3**(length-num), 4**length)
            equality = F(M, 2**length)*type_p/likelihood
            require(F(ties*M, (M-1)*M**length*2**length) == equality)
            count_types += 1

    # Correct-prefix type transfer and wrong-prefix statistic. Exact
    # polynomials through depth 8, with wordwise transfer through depth 3.
    cases = powers = words = 0
    for depth in range(1, 9):
        length = (2 << depth)-1
        for p_alt, p_true in ((F(1, 5), F(1, 4)), (F(1, 4), F(1, 3))):
            gap = 1-2*p_true
            alt = complementary_density(depth, 1-2*p_alt, 0)
            right = complementary_density(depth, gap, 0)
            wrong = complementary_density(depth, gap, 1)
            require(complementary_test(depth, alt) == complementary_test(depth, right) == 0)
            delta = (complementary_test(depth, right)+complementary_test(depth, wrong))/2
            require(delta <= -gap**(depth+1)/216)
            powers += 1
            if depth > 3:
                continue
            counts = [[0]*3 for _ in range(length+1)]
            for word in range(1 << length):
                x = word.bit_count()
                bits = complementary_trace(depth, word, 0)
                Z = (1-2*(bits >> depth))*complementary_plan(depth, bits)[2]
                counts[x][Z+1] += 1
                words += 1
            for x, row in enumerate(counts):
                require(sum(row) == comb(length, x))
                f = p_true**x*(1-p_true)**(length-x)
                g = p_alt**x*(1-p_alt)**(length-x)
                for val in row:
                    require(val*f/(sum(row)*f) == val*g/(sum(row)*g))
                    cases += 1

    # Test the compression of potential intervals at popular landing
    # states, with every supported move and every rounded shift.
    steps = contacts = boundaries = 0
    for n in range(2, 9):
        for popular_mask in range(1 << n):
            for num, den in ((1, 3), (2, 3), (3, 2)):
                pop = {v for v in range(n) if popular_mask >> v & 1}
                # V'(v)=num*v/den. On this lattice the compressed
                # coordinate is the sum of nonpopular unit runs.
                J = [num*sum(w not in pop for w in range(1, v+1))
                     for v in range(n)]
                for v in range(n):
                    hits = 0
                    for shift in range(den):
                        labels = [(t+shift)//den for t in J]
                        hits += any(labels[w] < labels[v]
                                    for w in range(max(v-1, 0), n))
                        for w in range(n):
                            if labels[v] == labels[w]:
                                require(num*abs(w-v) <= den+num*len(pop))
                                contacts += 1
                            if v in pop and w+1 >= v:
                                require(labels[v] <= labels[w])
                                steps += 1
                    require(hits <= num and (v not in pop or hits == 0))
                    boundaries += 1

    # Worst path through actual delay, trial, compact final verification
    # and service intervals, simulated at integer labels only.
    layouts = transitions = 0
    for N, Q, J in product((26, 37, 91), (9, 20, 51), (2, 4, 8)):
        T = min(N, Q)
        delay = -(-J*N//T)
        absorbing = delay+2*(J-1)+2
        width = 1 << absorbing.bit_length()
        require(absorbing < width)
        live = {0: 0}
        for _ in range(N):
            nxt = {}
            for s, cost in live.items():
                if s < delay:
                    options, fee = [s+1], 0
                elif s == delay:
                    options, fee = [0, s+1, s+2], 1
                elif s < absorbing-1:
                    options, fee = [0, s+2], 1
                else:
                    options, fee = [s], 0
                for w in options:
                    require(0 <= w <= absorbing and cost+fee <= T)
                    nxt[w] = max(nxt.get(w, 0), cost+fee)
                    transitions += 1
            live = nxt
        layouts += 1
    return dict(brackets=roots, profiles=profiles,
                exhaust_matrices=matrices, weight_checks=count_types,
                weighted_paths=counted, frame_depth_checks=powers,
                conditional_words=words, type_transfers=cases,
                compression_pairs=contacts, landing_edges=steps,
                landing_shifts=boundaries, delay_layouts=layouts,
                hard_cost_transitions=transitions)


def list_feedback_stress():
    """Stopped density comparison in (59j-l). Small cutoffs let both
    separated sets appear at short lengths, where the asymptotic constants
    would give empty sets.
    """
    trials = paths = deviations = transfers = pairs = early = edges = 0
    for h in (5, 7):
        for p in (F(1, 4), F(1, 3)):
            assignments = ((0, 2), (1, 3))
            weights = ((F(1, 2), F(1, 2)), (F(2, 5), F(3, 5)))
            for rule in range(3):
                base = tuple(1 if rule == 0 or j % 3 else 3 for j in range(h))
                ratio = (1-p)/p
                def hist(y, j):
                    return y & ((1 << j)-1)

                @lru_cache(None)
                def prefix(b, y, j):
                    prob = F(0)
                    for a, theta in zip(weights[b], assignments[b]):
                        m = sum(((y >> z) & 1) != dot(base[z], theta)
                                for z in range(j))
                        prob += a*p**m*(1-p)**(j-m)
                    return (1 << j)*prob

                for b in (0, 1):
                    for y in range(1 << h):
                        for pos in range(h):
                            u = prefix(b, y, h)
                            v = prefix(b, y ^ (1 << pos), h)
                            require(u <= ratio*v)
                            edges += 1
                for cap in (0, 1, 2):
                    trials += 1
                    # Up to 'cap' changes, stop before any further change.
                    laws = {b: [] for b in (0, 1)}
                    for y in range(1 << h):
                        j = spent = vote = 0
                        rows = []
                        while j < h and abs(vote) < 3:
                            bit = (y >> j) & 1
                            change = rule > 0 and j > 0 and (
                                (y >> (j-1)) & 1) == (rule % 2)
                            if change and spent == cap:
                                break
                            rows.append(base[j] ^ (2 if change else 0))
                            spent += change
                            vote += 1-2*bit
                            j += 1
                        deviations += spent > 0
                        early += j < h
                        paths += 1
                        for b in (0, 1):
                            mass = F(0)
                            for a, theta in zip(weights[b], assignments[b]):
                                misses = sum(((y >> z) & 1) != dot(row, theta)
                                             for z, row in enumerate(rows))
                                mass += a*p**misses*(1-p)**(j-misses)
                            mass /= 1 << (h-j)
                            ref = prefix(b, hist(y, j), j)/(1 << h)
                            low = min(prefix(b, hist(y, r), r) for r in range(j+1))
                            other = prefix(1-b, hist(y, j), j)
                            laws[b].append((mass, ref, j, low, other, int(vote < 0)))
                    sets = [[], []]
                    for b in (0, 1):
                        law = laws[b]
                        require(sum(a for a, *_ in law) == 1)
                        require(sum(q for _, q, *_ in law) == 1)
                        limit = (1 + (1-2*p)**2/(p*(1-p)))**cap
                        require(sum(a*a/q for a, q, *_ in law) <= limit)
                        require(sum(q*q/a for a, q, *_ in law) <= limit)
                        transfers += 2
                        require(sum(q for _, q, _, m, *_ in law if m < F(2, 3)) <= F(2, 3))
                        leak = 0
                        for y, (_, _, _, low, opp, pred) in enumerate(law):
                            if pred == b and low >= F(2, 3):
                                if opp > F(1, 6):
                                    leak += 1
                                else:
                                    sets[b].append(y)
                        wrong = sum(q for _, q, *_, out in laws[1-b] if out == b)
                        require(F(leak, 1 << h) <= 6*wrong)
                    for y, w in product(*sets):
                        j = min(laws[0][y][2], laws[1][w][2])
                        a = ((y ^ w) & ((1 << j)-1)).bit_count()
                        require(ratio**a >= 4 and a >= 2)
                        pairs += 1
    require(early and pairs and deviations)
    # Check the L1 cube-gradient bound on every indicator up to four bits.
    # Multiply by a lower rational estimate of pi/2 and of sqrt(degree).
    cubes = 0
    for h in range(1, 5):
        n = 1 << h
        roots = [isqrt(d*10**8) for d in range(h+1)]
        adj = [sum(1 << (y ^ (1 << j)) for j in range(h)) for y in range(n)]
        for mask in range(1 << n):
            total = 0
            for y, nb in enumerate(adj):
                opposite = ~mask if (mask >> y) & 1 else mask
                total += roots[(nb & opposite).bit_count()]
            m = mask.bit_count()
            require(40000*m*(n-m) <= 3*total*n)
            cubes += 1
    return dict(trials=trials, padded_words=paths, stopped_early=early,
                changed_lists=deviations, hamming_edges=edges,
                second_moment_bounds=transfers, separated_pairs=pairs,
                cube_indicators=cubes)


def calendar_stress():
    """Test (77a-f). Rational signs, integer convolution with clipping,
    a literal serialized toy tree, and symbolic larger schedule ledgers.
    """
    means = 0
    for k in range(1, 5):
        M = 1 << k
        for prefix in range(k+1):
            for diff in range(1 << prefix):
                for h in (1, 3, 5):
                    for p in (F(1, 4), F(49, 100)):
                        bias = 1-2*majority(h, p)
                        total = 0
                        for b, Z, w in product(range(2), range(2), range(M)):
                            if b == 0:
                                total += bias*(-1)**dot(w, diff)
                            elif not Z:
                                total -= bias
                            else:
                                total += (-1)**(w & 1)
                        require(total/(4*M) == bias*(1 if diff == 0 else -1)/4)
                        means += 1

    def truncate(x, l):
        return (1 if x >= 0 else -1)*(abs(x)//l)

    def convolve(lengths, G, A, up, down):
        current = {G: up, -G: down}
        rounded = lost = multiplications = 0
        for l in lengths:
            # None denotes a crossed partial boundary. A full unused suffix
            # can be integrated even after a crossing.
            states = {0: 1}
            for _ in range(l*l):
                updated = defaultdict(int)
                for old, mass in states.items():
                    for atom, weight in current.items():
                        nxt = None if old is None else old+atom
                        if nxt is not None and abs(nxt) > A*l*G:
                            nxt = None
                            lost += 1
                        updated[nxt] += mass*weight
                        multiplications += 1
                states = updated
            new = defaultdict(int)
            for old, mass in states.items():
                y = 0 if old is None else truncate(old, l)
                rounded += int(old is not None and old % l != 0)
                require(abs(y) <= A*G)
                new[y] += mass
            current = new
        return dict(current), rounded, lost, multiplications

    examples = []
    products = changes = 0
    for mu, lengths in ((F(1, 2), (3, 3, 2)), (F(1, 3), (3, 3, 2)),
                        (F(1, 2), (2, 2, 2, 2)), (F(1, 4), (2, 2, 2, 2, 2))):
        n = 1
        for l in lengths:
            n *= l*l
        require(25 <= mu*mu*n <= 100)
        d = len(lengths)
        G, A = 512*d, 32+d
        pos = (1+mu)/2
        u, v = pos.numerator, pos.denominator-pos.numerator
        good, rnd, overflow, m = convolve(lengths, G, A, u, v)
        bad, rnd2, overflow2, m2 = convolve(lengths, G, A, v, u)
        require(good == {-s: a for s, a in bad.items()})
        require(sum(good.values()) == (u+v)**n)
        require(m == m2 and rnd == rnd2 and overflow == overflow2)
        err = F(sum(mass for s, mass in good.items() if s <= 0), (u+v)**n)
        # e^-8 < (2/5)^8
        require(0 < err < F(2, 5)**8+F(22*d, G)**2 < F(1, 100))
        examples.append(dict(n=n, gap=mu, rounded_cells=rnd,
                             upper_error_per_trillion=-(-err*10**12//1)))
        products += 2*m
        changes += 2*rnd
    require(changes > 0)
    # A toy tree with l_1=l_2=2, deliberately low clip A=1 and odd grid.
    # For each parent position serialize the child for all 13 partials.
    G, A, width = 3, 1, 64
    bins = 4*G+1
    waits = bins+1  # last label in a range is the crossed state
    base = 2*waits
    require(base+waits <= width)
    calls = bins*16
    states_checked = skips = paid_max = 0
    for up, down in ((3, 1), (1, 3), (2, 2)):
        dist = {2*G: (F(1), 0)}
        for i in range(calls):
            j, a = divmod(i, bins*4)
            sid, slot = divmod(a, 4)
            nxt = {}
            def deposit(s, mass, paid):
                nonlocal paid_max
                require(0 <= s < width)
                v, mx = nxt.get(s, (F(0), 0))
                nxt[s] = (v+mass, max(mx, paid))
                paid_max = max(paid_max, paid)
            for label, (mass, cost) in dist.items():
                states_checked += 1
                if label == sid and slot == 0:
                    label = base+2*G
                if label < base:
                    if a == bins*4-1 and waits <= label:
                        label -= waits
                    else:
                        require(label == bins or label > sid)
                    deposit(label, mass, cost)
                    skips += 1
                    continue
                require(slot > 0 or label == base+2*G)
                old = label-base
                if old == bins:  # crossed at the child, silence
                    options = [(bins, F(1), 0)]
                else:
                    options = [(old+G, F(up, 4), 1), (old-G, F(down, 4), 1)]
                for y, prob, fee in options:
                    y = y if 0 <= y < bins else bins
                    if slot < 3:
                        dst = base+y
                    else:
                        report = 0 if y == bins else truncate(y-2*G, 2)
                        score = sid+report
                        dst = score if 0 <= score < bins else bins
                        if sid < bins-1:
                            dst += waits
                    deposit(dst, mass*prob, cost+fee)
            dist = nxt
            require(sum(v for v, _ in dist.values()) == 1)
        out = defaultdict(F)
        for label, (mass, cost) in dist.items():
            require(label <= bins and cost <= 16)
            out[0 if label == bins else truncate(label-2*G, 2)] += mass
        expected, rounded, crossed, _ = convolve((2, 2), G, A, up, down)
        require(crossed > 0 and rounded > 0)
        require(dict(out) == {s: F(v, 4**16) for s, v in expected.items()})
    require(paid_max == 16 and skips > 0)
    # One explicit finite square ledger at truly weak bias. Use a smaller
    # depth-specific counter estimate than the asymptotic O_gamma notation.
    k, t = 512, 64
    K, N, Q = 2**k, 2**(4*k), 2**(2*k+34)
    errors = F(0)
    paid = calendar = peak = levels = stages = 0

    def stage(j, ell, count, workspace, parked, repetitions, per_path):
        nonlocal paid, calendar, peak, levels, stages, errors
        s = 2*(ell+t)
        tree_nodes = (2+s)*2**ell
        # Use b as large as possible with this conservative pre-allocation
        # for nine levels, including pending and finished ranges.
        per_b = tree_nodes*2*12*512*9*41*9
        b = min(K, workspace//(2*per_b))
        require(b >= 2 and j+ell <= k)
        cost = duration = labelmax = 0
        for want in (5*K, 20*K):   # 5/mu, q=1
            ls, root_n = [], 1
            while root_n < want:
                a = min(b, -(-want//root_n))
                ls.append(a)
                root_n *= a
            d = len(ls)
            levels = max(levels, d)
            require(d <= 9 and want <= root_n < 2*want)
            G, A = 512*d, 32+d
            length, slots = 1, 0
            for i, l in enumerate(ls):
                bins = 2*G*A*l+2
                slots += 2*bins
                length *= l*l*(bins if i else 1)
            cost += root_n**2
            duration += length
            labelmax = max(labelmax, 2*tree_nodes*slots)
        require(labelmax <= per_b*b)
        simultaneous = workspace//(per_b*b)
        batches = -(-count//simultaneous)
        high = parked+simultaneous*labelmax
        require(batches >= 1 and simultaneous >= 1 and high <= K)
        peak = max(peak, high)
        paid += per_path*cost*s
        calendar += repetitions*batches*duration*s
        # exp(-2(ell+t)/5) <= 2^(-floor((ell+t)/2))
        errors += F(per_path, 2**((ell+t)//2))
        stages += 1

    j = 0
    while j < k-1:
        remaining = k-1-j
        ell = remaining//2 if remaining > 2*t else remaining
        stage(j, ell, 2**j, K//2, 2**(j+ell), 1, 1)
        j += ell
    classes = 2**t
    B = K//(2*classes)
    stage(k-1, 1, B, B, K-B, 2*classes-2, 2)
    require(paid <= Q and calendar < N)
    total = errors+F(1, classes)+F(calendar+1, N)
    require(total < F(1, 2**30))
    require(2*4000000*k*K*K < Q)
    return dict(mask_mean_checks=means, examples=examples, products=products,
                rounding_cells=changes, toy_layers=calls,
                toy_label_checks=states_checked, toy_peak_paid=paid_max,
                toy_waiting_labels=skips, square_ledger_only=dict(
                    k=k, W=k, q=1, gap_negative_log2=k, N_log2=4*k,
                    Q_log2=2*k+34, t=t, stages=stages, max_levels=levels,
                    paid_below_power_2=paid.bit_length(),
                    calendar_below_power_2=calendar.bit_length(),
                    peak=F(peak, K), risk_upper=F(1, 2**30)))


@lru_cache(None)
def normal_scale():
    """Outward enclosure of 1/sqrt(2*pi)."""
    def arctan(x):
        lo = sum((-1)**n*x**(2*n+1)/(2*n+1) for n in range(64))
        return lo, lo+x**129/129
    a0, a1 = arctan(F(1, 5))
    b0, b1 = arctan(F(1, 239))
    lo, hi = 16*a0-4*b1, 16*a1-4*b0
    den = 10**58
    num = isqrt((den**2*hi.denominator)//(2*hi.numerator))
    require(2*hi*num**2 < den**2 < 2*lo*(num+1)**2)
    return F(num, den), F(num+1, den)


@lru_cache(None)
def normal_pos(x):
    """Simultaneous rational intervals for phi(x), Phi(x) on [0,8].
    Taylor terms are monotone decreasing after index 32. Use an even
    truncation and the next odd partial sum. Integral bounds follow
    by integrating the two polynomials in the original argument x.
    """
    x = F(x)
    require(0 <= x <= 8)
    u, term = x*x/2, F(1)
    n = 180 if x > 2 else 76
    upper, integ = F(0), F(0)
    for j in range(n+1):
        upper += term
        integ += term/(2*j+1)
        term *= -u/(j+1)
    a, b = normal_scale()
    lo, hi = a*(upper+term), b*upper
    c0 = F(1, 2) + a*x*(integ+term/(2*n+3))
    c1 = F(1, 2) + b*x*integ
    require(0 < lo <= hi and 0 <= c0 <= c1 <= 1)
    require(max(hi-lo, c1-c0) < F(1, 10**45))
    return lo, hi, c0, c1


def normal_certificate():
    # At c=0, nu=2, p=1/4, K0(0)=1/2. Let b=-x at the contact.
    def values(x):
        fl, fu, pl, pu = normal_pos(x)
        kl, ku = (1+x*x)*pl+x*fl, (1+x*x)*pu+x*fu
        left = 2*(pl-F(1, 2))*(x*pl+fl)-fu*ku
        right = 2*(pu-F(1, 2))*(x*pu+fu)-fl*kl
        return left, right, pl, pu, kl, ku
    low, high = F(0), F(2)
    for _ in range(48):
        x = (low+high)/2
        v = values(x)
        if v[1] < 0:
            low = x
        else:
            require(v[0] > 0)
            high = x
    # v(0) = (Phi(x)-1/2)/(2*K0(-x)).
    ll, hh = values(low), values(high)
    v0, v1 = (ll[2]-F(1, 2))/(2*hh[5]), (hh[3]-F(1, 2))/(2*ll[4])
    lo, hi = (1-v1)/4, (1-v0)/4
    unit = 10**10
    require(hi-lo < F(1, unit))
    return dict(negative_contact=[low, high],
                risk=[F((unit*lo)//1, unit), F(-((-unit*hi)//1), unit)])


def stopping_grid(steps=64, m=64):
    """Rigorous (12t),(12w) correlations on the q=1, nu=2, c=0, p=1/4 slice.

    Full real-line Gaussian convolution of piecewise linear interpolants.
    Use integer lower approximations to Gaussian tent weights, plus an
    explicit sup norm envelope (see the proof after (12x)). All packed
    products have strictly carry-free base 2**64 columns.
    """
    from struct import iter_unpack

    scale = (1 << 32)-1
    limit = 8*m*isqrt(steps)
    require(isqrt(steps)**2 == steps and steps >= 2 and m >= 1)
    width, rad = 2*limit+1, 8*m-1
    g, cdfs = [], []
    for j in range(rad+2):
        x = F(j, m)
        dl, du, pl, pu = normal_pos(x)
        g.append((x*pl+dl, x*pu+du))
        cdfs.append((pl, pu))
    tail = 1-cdfs[-1][0]
    require(tail < F(1, 10**13))
    half = []
    for j in range(rad+1):
        plus, mid = g[j+1], g[j]
        minus = g[j-1] if j else (g[1][0]-F(1, m), g[1][1]-F(1, m))
        low = m*(plus[0]+minus[0]-2*mid[1])
        high = m*(plus[1]+minus[1]-2*mid[0])
        require(0 <= low <= high)
        half.append((scale*low)//1)
    ws = half[:0:-1]+half
    miss = 1-F(sum(ws), scale)
    require(0 <= miss < F(1, 10**5))

    def pack(xs):
        return int.from_bytes(b''.join(x.to_bytes(8, "little") for x in xs), "little")
    weight = pack(ws)

    def convolve(values, left, right, check=False):
        padded = [left]*rad+values+[right]*rad
        prod = (pack(padded)*weight).to_bytes(8*(len(padded)+len(ws)), "little")
        out = [col//scale for col, in iter_unpack(
            "<Q", prod[16*rad:16*rad+8*width])]
        if check:
            for j in (0, limit//2, limit-1, limit, limit+1, limit+rad, width-1):
                require(out[j] == sum(w*v for w, v in zip(ws, padded[j:]))//scale)
        return out

    def phi_step(j):
        if j > rad+1:
            return scale
        if j < -rad-1:
            return 0
        lo, hi = cdfs[abs(j)]
        return (scale*(lo if j >= 0 else 1-hi))//1

    p = [phi_step(j) for j in range(-limit, limit+1)]
    a = scale//(4*steps)
    cold = [max(a, x//2) for x in p]
    warm = [max(a, x) for x in p]
    big = [max(x, (scale+(4*steps-2)*x)//(4*steps)) for x in p]
    for r in range(2, steps+1):
        check = r in (2, steps)
        p = convolve(p, 0, scale, check)
        cold = convolve(cold, a, scale//2, check)
        warm = convolve(warm, a, scale, check)
        big = convolve(big, a, scale, check)
        a = scale*r//(4*steps)
        cold = [max(x, a) for x in cold]
        warm = [max(x, a) for x in warm]
        big = [max(x, (r*scale+(4*steps-2*r)*y)//(4*steps))
               for x, y in zip(big, p)]
        for col in (p, cold, warm, big):
            require(0 <= col[0] <= col[-1] <= scale)
            require(all(x <= y for x, y in zip(col, col[1:])))

    err = steps*(F(1, 10*m**2)+miss+F(5, scale))
    t_err = F(1, 4*steps)
    require(abs(F(p[limit], scale)-F(1, 2)) <= err)
    def risk(col):
        corr = F(col[limit], scale)
        den = 10**5
        lo, hi = (1-corr-err-t_err)/2, (1-corr+err)/2
        return [F((den*lo)//1, den), F(-((-den*hi)//1), den)]
    cr, wr, br = (risk(col) for col in (cold, warm, big))
    root = normal_certificate()
    bl, bh = root["risk"]
    require(br[0] < bl < bh < br[1] < wr[0] < wr[1] < F(1, 4))
    require(F(5, 16) < cr[0] < cr[1] < F(3, 8))
    return dict(time_steps=steps, space_denominator=m, nodes=width, scale=scale,
                kernel_deficit=miss, grid_correlation_error=err, time_error=t_err,
                center_columns=[col[limit] for col in (p, cold, warm, big)],
                cold_subquadratic_risk=cr, warm_subquadratic_risk=wr,
                warm_quadratic_risk=br, warm_quadratic_contact=root,
                cold_quadratic_risk=F(1, 4))


def positive_exp(x):
    """Outward exponential bounds for a compact rational argument."""
    x = F(x)
    require(abs(x) <= 10)
    if x < 0:
        lo, hi = positive_exp(-x)
        return 1/hi, 1/lo
    term = val = F(1)
    for j in range(1, 129):
        term *= x/j
        val += term
    # All remaining ratios are at most 10/129 < 1/11.
    require(term/10 < F(1, 10**70))
    return val, val+term/10


def transition_constant():
    """Contact solution at p=1/4, sigma=1, q=1, and the pair-price sum."""
    low, high = normal_certificate()["negative_contact"]
    _, du, pl, _ = normal_pos(low)
    dl, _, _, pu = normal_pos(high)
    # phi(x) decreases, Phi(x) and K0(-x) increase on x>=0.
    kl = (1+low**2)*pl+low*dl
    ku = (1+high**2)*pu+high*du
    al, au = (pl-F(1, 2))/ku, (pu-F(1, 2))/kl
    rl, ru = normal_pos(1+low)[2], normal_pos(1+high)[3]
    el, eu = positive_exp(-high-F(1, 2))[0], positive_exp(-low-F(1, 2))[1]
    sub_l = rl - eu*((1+high)*pu+du)
    sub_u = ru - el*((1+low)*pl+dl)
    require(0 < sub_l < sub_u)
    ll, uu = rl/2-au*sub_u, ru/2-al*sub_l
    direct = normal_pos(1)
    require(F(3871089186, 10**10) < ll < uu < F(3871089187, 10**10))
    require(F(4206723730, 10**10) < direct[2]/2 <= direct[3]/2 <
            F(4206723731, 10**10))
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        diff, t, e = 1-2*p, p*(1-p), F(1, 2)
        for i in range(31):
            e -= diff*comb(2*i, i)*t**i/2
            require(majority(2*i+1, p) == majority(2*i+2, p) == e)
    return dict(p=F(1, 4), sigma=1, q=1, B_infinite=F(3, 4),
                full_times_1e10=[3871089186, 3871089187],
                one_decision_times_1e10=[4206723730, 4206723731])


def weighted_normal_certificate(steps=144, m=64):
    """(12ay), p=1/4, q=sigma=1. Weighted integral of a grid gain.
    The manuscript gives the interpolation and mesh inequalities.
    """
    from struct import iter_unpack
    d = steps
    root = isqrt(d)
    require(d == root*root and d >= 64 and m >= 64)
    S = (1 << 48)-1
    size = m*root
    h = F(1, size)
    rad = 8*m-1
    outer = 8*size
    gs, cs = [], []
    for j in range(rad+2):
        x = F(j, m)
        dl, du, pl, pu = normal_pos(x)
        gs.append((dl+x*pl, du+x*pu))
        cs.append((pl, pu))
    half = []
    for j in range(rad+1):
        prev = gs[j-1][0] if j else gs[1][0]-F(1, m)
        half.append((S*m*(gs[j+1][0]+prev-2*gs[j][1]))//1)
    weights = half[:0:-1]+half
    missing = 1-F(sum(weights), S)
    require(min(weights) >= 0 and 0 < missing < F(1, 10**9))

    def pack(values):
        return int.from_bytes(b''.join(x.to_bytes(12, 'little') for x in values),
                              'little')

    mult = pack(weights)

    def conv(col, left, check):
        padded = [left]*rad+col+[S]*rad
        value = pack(padded)*mult
        raw = value.to_bytes(12*(len(padded)+len(weights)), "little")
        start = 24*rad
        out = [(a+(b << 64))//S for a, b in
               iter_unpack('<QI', raw[start:start+12*len(col)])]
        if check:
            for i in (0, outer-1, outer, outer+1, len(col)-1):
                require(out[i] == sum(x*y for x, y in zip(padded[i:], weights))//S)
        return out

    def first(j):
        if abs(j) > rad+1:
            return S if j > 0 else 0
        lo, hi = cs[abs(j)]
        return (S*(lo if j >= 0 else 1-hi))//1

    cdf = [first(j) for j in range(-outer, outer+1)]
    obstacle = S//(2*d)
    val = [max(x, obstacle) for x in cdf]
    for r in range(2, d+1):
        cdf = conv(cdf, 0, r in (2, d))
        val = conv(val, obstacle, r in (2, d))
        obstacle = S*r//(2*d)
        val = [max(x, obstacle) for x in val]
        require(all(0 <= x <= y <= S for x, y in zip(cdf, val)))
    # Node weights bracket exp(x-1/2) using integer arithmetic only.
    unit = 10**25
    u, v = positive_exp(-F(17, 2))
    lo, hi = (unit*u)//1, -((-unit*v)//1)
    u, v = positive_exp(h)
    a, b = (unit*u)//1, -((-unit*v)//1)
    lsum = usum = 0
    for x, y in zip(cdf, val):
        lsum += lo*(y-x)
        usum += hi*(y-x)
        lo, hi = (lo*a)//unit, -((-hi*b)//unit)
    require(hi-lo < unit//10**10 and 0 < lsum <= usum)
    klo = F(1)
    khi = 1+h*h
    # kappa_h h times the sum of normalized exponential weights over
    # [-8,8] is bounded by exp(8+h-1/2)<2000.
    require(positive_exp(8+h-F(1, 2))[1] < 2000)
    require(F(242, 100)*positive_exp(h)[1] < F(5, 2))
    # Ideal node errors vs rounded arithmetic. Outside nodes have
    # limiting-column error at most 10^-12 by the subgaussian tail.
    rounding = 4000*d*(missing+F(1, 10**12)+F(4, S))
    tails = F(11, 10**5)
    require(khi*(positive_exp(-F(17, 2))[1]/2+
                 positive_exp(-8)[1]**3) < tails)
    # Two interpolated functions. Variation bound <= 2.5 sqrt(d)
    # after the step's exponential normalization.
    factor = khi*(1+F(1, 4*m*m))
    interp = F(5, 16)*root*h*h*(factor**d-1)/(factor-1)
    time = F(1, d)
    gain_low = klo*h*F(lsum, unit*S)-rounding-interp
    gain_high = khi*h*F(usum, unit*S)+rounding+tails+interp+time
    den = 10**6
    low = ((1-gain_high)*den/2)//1
    high = -((-(1-gain_low)*den/2)//1)
    require(390000 < low < high < 420000)
    return dict(steps=d, m=m, nodes=len(val), scale=S, deficit=missing,
                interval_times_1e6=[low, high],
                time=time, tails=tails, rounding=rounding,
                interpolation_ceil_times_1e9=-((-interp*10**9)//1),
                weighted_lower_sum=lsum, weighted_upper_sum=usum,
                weight_scale=unit)


def provisional_stress():
    """Stress the two-list rule before taking any asymptotics.
    k=2, n=6, R0=2, prefix is the low law bit. The prefix tests
    allow zero mistakes at t=2 or one at t=4. All masks and tapes.
    """
    p, M, W, q, N, T = F(1, 4), 4, 3, 1, 2, 6
    count = 16**3
    cost = [3**(T-f.bit_count()) for f in range(1 << T)]
    require(sum(cost) == 4**T)
    # Tapes are indexed low slot first. a is the prefix list.
    # x,y are the two columns of independent full masks after slot 2.
    hist = [[Counter(), Counter()] for _ in cost]
    cases = Counter()
    best = witness = None
    lock_best = None
    simultaneous = 0
    recovered = 0
    for a, x, y in product(range(16), repeat=3):
        tied = erased = corrected = 0
        failures, locked = [0]*M, [0]*M
        for f, weight in enumerate(cost):
            first = f & 3
            prefix = f & 15
            step = 2 if first in (0, a & 3) else 4
            mask = (1 << step)-1
            allowed = int(step == 4)
            diff = (f ^ a) & mask
            hit = min((f & mask).bit_count(), diff.bit_count()) <= allowed
            # Hypothetical completion also on a miss, solely for the
            # full-word competitor test.
            lo = (a & mask) | ((x << 2) & ~mask)
            hi = (y << 2) & ~mask
            word = (0, lo, hi, lo ^ hi)
            for j, delta in enumerate((1, 3)):
                hist[f][j][word[delta] ^ f] += 1
            cases[step if hit else 0] += 1
            if not hit:
                require(step+N*q == T and 4 < (1 << W))
                erased += weight
                continue
            distance = tuple((v ^ f).bit_count() for v in word)
            bad = min(distance[1:]) <= distance[0]
            tied += weight*bad
            wrong_only = ((f & mask).bit_count() > allowed)
            if wrong_only and not bad:
                corrected += weight
                recovered += 1
            # Replay actual prefix decisions and joint alternatives,
            # including ties, at every fixed law. No supplied clock.
            for theta in range(M):
                resp = word[theta] ^ f
                qualifies = [b for b in range(2)
                             if ((resp ^ (a*b)) & mask).bit_count() <= allowed]
                require(qualifies)
                if step == 4:
                    require((resp & 3) not in (0, a & 3))
                provisional = qualifies[0]
                scores = tuple((resp ^ v).bit_count() for v in word)
                frozen = scores.index(min(scores))
                subset = [provisional, provisional+2]
                lock = min(subset, key=scores.__getitem__)
                require(0 <= frozen < M < 1 << W)
                require(scores[theta] == distance[0] and (bad or frozen == theta))
                require(not (wrong_only and not bad) or
                        (frozen == theta and lock != theta))
                failures[theta] += weight*(frozen != theta)
                locked[theta] += weight*(lock != theta)
        # d*e_1=3/16 on the single alternative label. A wrong frozen
        # estimate makes an error on exactly half the current rows.
        denom = 16*sum(cost)
        joint = [3*erased+8*z for z in failures]
        old = [3*erased+8*z for z in locked]
        limit = 3*erased+8*tied
        require(max(joint) <= limit)
        simultaneous += max(joint) == min(joint)
        item = (max(joint), -corrected, a, x, y, joint, old, limit, erased)
        if best is None or item < best:
            best = item
        if lock_best is None or max(old) < lock_best:
            lock_best = max(old)
        if corrected and max(joint) < max(old) and (witness is None or item < witness):
            witness = item
    for pair in hist:
        for table in pair:
            require(len(table) == 1 << T and set(table.values()) == {count >> T})
    require(best[0] == lock_best and F(lock_best, denom) == F(143, 1024))
    risk, neg, a, x, y, joint, old, limit, erase = witness
    require(0 < -neg and recovered and simultaneous and min(cases.values()) > 0)
    require(risk < max(old) and 0 < erase)
    require(F(risk, denom) == F(653, 4096) and F(max(old), denom) == F(85, 512))
    require((a, x, y) == (15, 7, 8) and F(-neg, sum(cost)) == F(81, 4096))
    require(recovered == 1344)
    return dict(k=2, W=W, n=T, N=N, q=q, p=p, mask_pairs=count,
                different_prefix_uniformity_checks=2*len(cost),
                switch_paths={str(z): cases[z] for z in sorted(cases)}, simultaneous=simultaneous,
                unique_corrections=recovered, witness_masks=[a, x, y],
                best_each_decoder=F(lock_best, denom), best_joint_design=best[2:5],
                fixed_law=[F(z, denom) for z in joint],
                locked=[F(z, denom) for z in old], charged_upper=F(limit, denom),
                miss=F(erase, sum(cost)), correction=F(-neg, sum(cost)))


def pair_label_stress():
    """(12bb) tests only the public label allocation and recovery phase.
    Initialize with correct identity as in the proof on its good branch.
    The pre-session identification error is separate.
    """
    p, q, N, k, W = F(1, 4), 1, 3, 5, 5
    M, K = 1 << k, 1 << W
    counts, when = [], {}
    for i in range(N):
        d = 1+sum((q*(i-r)+1)*dr for r, dr in enumerate(counts))
        counts.append(d)
        for t in range(d):
            when[len(when)] = i
    require(counts == [1, 3, 10] and 2*len(when) <= M)
    index, words = [], []
    for i in range(N):
        labels = [('fallback',)]
        for pair in range(M//2):
            start = when.get(pair, N)
            if start <= i:
                labels.extend(('pair', pair, j) for j in range(i-start+1))
            else:
                labels.extend(('law', 2*pair+t) for t in range(2))
        require(len(labels) <= K and len(set(labels)) == len(labels))
        index.append({label: s for s, label in enumerate(labels)})
        words.append(labels)

    def given(i, t):
        r = when.get(t//2, N)
        require(i <= r)
        return index[i][('law', t) if i < r else ('pair', t//2, 0)]

    def kernel(i, s, w, reply):
        require(type(s) is int and 0 <= s < K)
        label = words[i][s]
        if label[0] == 'law':
            return dot(w, label[1]), (given(i+1, label[1]) if i+1 < N else 0)
        if label[0] == 'fallback':
            return w if reply is None else (reply if w else 0, 0)
        if reply is None:
            return 1
        _, pair, count = label
        num = count+reply
        diff = 2*num-(i-when[pair]+1)
        nxt = index[i+1][('pair', pair, num)] if i+1 < N else 0
        if not diff and w & 1:
            return None, nxt  # independent fair tie
        return dot(w, 2*pair+int(diff > 0)), nxt

    results = []
    for t in range(M):
        for init in (given(0, t), 0):
            law = {init: F(1)}
            risk = F(0)
            for i in range(N):
                updated = Counter()
                for s, prob in law.items():
                    for w in range(M):
                        move = kernel(i, s, w, None)
                        if isinstance(move, tuple):
                            nxts = [(1, move)]
                        else:
                            b = dot(t, move)
                            nxts = [(1-p, kernel(i, s, w, b)), (p, kernel(i, s, w, 1-b))]
                        for wt, (bit, nxt) in nxts:
                            require(type(nxt) is int and 0 <= nxt < K)
                            mass = prob*wt/M
                            updated[nxt] += mass
                            risk += mass*(F(1, 2) if bit is None else
                                          int(bit != dot(t, w)))
                require(sum(updated.values()) == 1)
                law = updated
            if init == 0:
                require(risk == N*p*(1-F(1, M)))
            else:
                want = sum((majority(j, p) for j in
                            range(1, 1+N-when.get(t//2, N))), F(0))/2
                require(risk == want)
                results.append(risk/N)
    require(max(results) == F(7, 64))
    return dict(k=k, N=N, q=q, W=W, p=p, new_pairs=counts,
                labels=[len(row) for row in words], ideal_start_worst=max(results),
                all_laws=len(results), fallback_label=0)


def stopped_tape_stress():
    """(12bq-r) experiment. All prefix stopping trees of depth <=4,
    including immediate stop. Use a second construction of the weight
    by successive conditional reply probabilities.
    """
    def tree(r):
        if r == 0:
            return [((0, 0),)]
        sub = tree(r-1)
        return [((0, 0),)] + [tuple((j+1, f*2+b)
                                    for b, t in enumerate((left, right)) for j, f in t)
                              for left in sub for right in sub]

    programs = tree(4)
    require(len(programs) == 677)
    thresholds = [F(i, 16) for i in range(1, 16)]
    laws = checks = crossed = kernels = 0
    for k, n, p in ((1, 8, F(1, 4)), (2, 9, F(1, 4)),
                    (1, 9, F(1, 3)), (3, 7, F(49, 100))):
        _, _, z, _, top = cap_tape(k, n, p)
        caps = [top]
        while len(caps) <= n:
            last = caps[-1]
            caps.append([x+y for x, y in zip(last, last[1:])])
        caps.reverse()
        density = {}
        for j in range(5):
            for m in range(j+1):
                density[j, m] = caps[j][m]/(p**m*(1-p)**(j-m))
                require(0 < density[j, m] <= 1)
        for pol in programs:
            laws += 1
            require(sum(1 << (4-j) for j, f in pol) == 16)
            require(sum(caps[j][f.bit_count()] for j, f in pol) == z)
            for r in thresholds:
                event = sum((caps[j][f.bit_count()] for j, f in pol
                             if density[j, f.bit_count()] > r), F(0))
                fixed = sum((comb(4, m)*wt for m, wt in enumerate(caps[4])
                             if density[4, m] > r*r), F(0))
                # The event of crossing early yet landing below r^2
                # at step 4 has mass at most r in the normalized cap.
                low = F(0)
                for j, f in pol:
                    m = f.bit_count()
                    if density[j, m] > r:
                        low += sum(comb(4-j, a)*caps[4][m+a] for a in range(5-j)
                                   if density[4, m+a] <= r*r)
                require(low <= z*r and event <= fixed+low)
                crossed += low > 0
                checks += 1
        # A nonconstant spend chosen on adaptive reply bits, not on truth.
        for t in range(1 << k):
            total = F(0)
            lengths = set()
            for noise in range(1 << n):
                out = 0
                tau = None
                m = 0
                prob = F(1)
                for j in range(n):
                    b = (noise >> j) & 1
                    u = (3*out+2*j+1) % (1 << k)
                    out |= (dot(t, u) ^ b) << j
                    prob *= (caps[j+1][m+b]/caps[j][m] if tau is None
                             else p if b else 1-p)
                    m += b
                    if tau is None and ((j >= 1 and out % 3 == 0) or j == 3):
                        tau, mt = j+1, m
                paid = p**m*(1-p)**(n-m)
                require(prob*z == paid*density[tau, mt])
                lengths.add(tau)
                total += prob
                kernels += 1
            require(total == 1 and lengths == {2, 3, 4})
    require(crossed > 0)
    return dict(trees=len(programs), models=laws, cutoff_checks=checks,
                nonzero_crossing=crossed, switched_paths=kernels)


def confidence_terms(k, n, distances):
    """Unnormalized counts with denominator 4^n * 2^(n-k), p=1/4.
    For every potential radius j <= m, accumulate the error union
    over (true weights <=j), then append the rest at volume V_j.
    """
    volume = 1 << (n-k)
    total = 1 << (2*n)
    seen = 0
    v = 0
    union = 0
    targets = set(distances)
    vals = {}
    choose, w = 1, 3**n
    for j in range(n+1):
        v += choose
        seen += choose*w
        union += v*choose*w
        if j in targets:
            require(v <= volume)
            vals[j] = (seen, union+v*(total-seen))
        if v >= volume:
            m = j
            rho = total-seen+(v-volume)*w
            break
        choose = choose*(n-j)//(j+1)
        w //= 3
    else:
        raise AssertionError("radius")
    return m, total, volume, rho, vals


def one_reserve(k, n, q, cuts):
    """Finite sum (12bv). Factor two in the denominator includes the
    half-disagreement penalty. Compare at each possible opposing count.
    """
    m, total, vol, rho, vals = confidence_terms(k, n, cuts)
    require(m > cuts[0] and all(r > s for r,s in zip(cuts, cuts[1:])))
    vote = 0
    points = []
    for j in range(q+1):
        u, v = comb(q,j)*3**(q-j), comb(q,j)*3**j
        points.append((u,v))
        vote += min(u,v)
    den = 1 << (2*q+1)
    require(F(vote, den) == majority(q, F(1, 4)))
    numerator = (total-vals[cuts[0]][0])*vol*vote
    thresholds = []
    for r, r1 in zip(cuts, (*cuts[1:], -1)):
        A = (vals[r][0]-vals.get(r1,(0,0))[0])*vol
        F0 = vals[r][1]
        cost = sum(min((2*A+F0)*u, F0*v) for u,v in points)
        numerator += cost
        thresholds.append(next((j for j,(u,v) in enumerate(points)
                                if (2*A+F0)*u < F0*v), q+1))
    return F(numerator, total*vol*den), F(numerator, rho*vol*vote), thresholds


def prefix_optimum(k, n, h, p):
    """(12bs). Keep unnormalised *integer* costs, permit every mask.
    At entry to the record the alphabet of current decisions is binary.
    """
    M = 1 << k
    d = p.denominator
    probs = [p.numerator**j*(d-p.numerator)**(h-j) for j in range(h+1)]
    gains = tuple((comb(h,j)*probs[j], comb(h,j)*probs[h-j]) for j in range(h+1))

    @lru_cache(None)
    def value(mass, left):
        if left:
            return min(sum(value(child, left-1) for child in split(mass, u, p))
                       for u in range(M))
        risk = 0
        for w in range(M):
            a = sum(v for t, v in enumerate(mass) if dot(t, w))
            b = sum(mass)-a
            risk += sum(min(a*x, b*y) for x, y in gains)
        return risk

    r = F(value((1,)*M, n), M*M*d**(n+h))
    count = value.cache_info().currsize
    value.cache_clear()
    return r, count


def warm_unrestricted(k, h, p):
    """Independent full-history benchmark. Pre-queries can stop at any
    depth. The within-record tree may start on an arbitrary address.
    """
    M = 1 << k
    stage, tree, identify = solver(k, p, h)

    @lru_cache(None)
    def before(mass, left):
        cost = stage(mass, 1, left)
        if left:
            for u in range(M):
                cost = min(cost, sum(before(t, left-1) for t in split(mass, u, p))
                           / p.denominator)
        return cost

    return before, (stage, tree, identify)


def single_label(a, b):
    return int(a | b)


def odd_local(s, b, w, z, word):
    if w == 0:
        return b ^ z
    count = sum(word)
    v = int(2*count > len(word))
    if (w == 1 and abs(len(word)-2*count) == 1 and v != s
            and 2*b+z < 3-2*s):
        v = s
    return b ^ z ^ v


def odd_label_replay(k, h, p):
    """Literal deterministic pre-label and local decisions at one deadline.
    Only the current seal, ticket, reply word and one bit reach odd_local.
    """
    require(h % 2 == 1)
    M = 1 << k
    require(single_label.__closure__ is None and odd_local.__closure__ is None)
    require(set(single_label.__code__.co_names) == {"int"})
    require(set(odd_local.__code__.co_names) == {"sum", "int", "len", "abs"})
    states = set()
    d, a = p.denominator, p.numerator
    risks = []
    words = [(e, a**sum(e)*(d-a)**(h-sum(e))) for e in product(range(2), repeat=h)]
    for t in range(M):
        loss = 0
        for f, g in product(range(2), repeat=2):
            s = single_label(f ^ dot(t, 1), g ^ dot(t, 1))
            states.add(s)
            mass = a**(f+g)*(d-a)**(2-f-g)
            for w in range(M):
                x = dot(t, w)
                for flips, prob in words:
                    word = tuple(x ^ e for e in flips)
                    for b, z in product(range(2), repeat=2):
                        loss += mass*prob*(odd_local(s, b, w, z, word) != (b ^ x ^ z))
        risks.append(F(loss, 4*M*d**(h+2)))
    require(states == set(range(1 << 1)))
    gain = (majority(h,p)-majority(h+2,p))/(4*M)
    require(risks == [F(M-1,M)*majority(h,p)-gain]*M)
    return risks


def last_cap_stress():
    tests = states = warm_cases = table_cases = cold_cases = posterior = 0
    literal = []
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        for k, local, maxn in ((1, 4, 3), (2, 5, 4), (3, 4, 2)):
            M = 1 << k
            d = F(M-1,M)
            for h in range(local+1):
                eh = majority(h,p)
                before, solvers = warm_unrestricted(k, h, p)
                at = []
                for n in range(maxn+1):
                    opt, count = prefix_optimum(k, n, h, p)
                    tests += 1
                    states += count
                    at.append(opt)
                    require((n == 0 and opt == d*eh) or (n > 0 and opt <= at[n-1]))
                    _, _, z, square, _ = cap_tape(k,n,p)
                    residue = d*z-opt/eh
                    require(residue <= 0 or residue**2 <= d*(square-z*z/M))
                    if k == 1:
                        require(opt == majority(h+n,p)/2)
                    if k >= 2 and 1 <= n <= 2:
                        if h % 2 == 0:
                            gap = 1-2*p
                            cent = comb(h,h//2)*(p*(1-p))**(h//2)
                            gain = cent*(gap if n == 1 else 2*gap+gap**2)/(2*M)
                        else:
                            gain = 0 if n == 1 else (eh-majority(h+2,p))/M
                        require(d*eh-opt == gain)
                        table_cases += 1
                    if k+h+n <= 7 and h+n <= 5:
                        require(before((1,)*M, h+n)/M == opt)
                        warm_cases += 1
                for N in range(1,4):
                    for T in range(h, min(h*N, h+maxn, 5)+1):
                        if k+h+T > 8:
                            continue
                        # A suffix reservation is used for *each individual*
                        # lower comparison, never as a shared optimization.
                        floor = sum(at[min(i*h,T-h)] for i in range(N))/N
                        stage = solvers[0]
                        require(stage((1,)*M,N,T) >= N*M*floor)
                        cold_cases += 1
                before.cache_clear()
                for tree in solvers:
                    tree.cache_clear()
                if k > 1 and h % 2 == 1:
                    r = odd_label_replay(k,h,p)
                    require(at[2] < max(r) < d*eh)
                    literal.append(dict(k=k,h=h,p=p,risks=r,paid=h+2,width=1,
                                        full_label_optimum=at[2]))
        for h in range(17):
            for a in (1,2,3,10,42,1000):
                # t=ln a. Square the weighted test comparison (12bu).
                risk = sum(comb(h,j)*min(a*p**j*(1-p)**(h-j), p**(h-j)*(1-p)**j)
                           for j in range(h+1))
                require(risk*risk <= 12*a*majority(h,p)**2)
                posterior += 1
    require(literal[0]["risks"] == [F(93,512)]*4)
    require(literal[0]["full_label_optimum"] == F(21,128))
    # The certified large-case interval, with the same integer lattice
    # enclosure for the lower bound as in finite_shell_window.
    k, n, h = 1600, 10000, 200
    j = [2691, 2686, 2673]
    cost, factor, counts = one_reserve(k,n,h,j)
    require(counts == [102,105,115] and len(j)*(1 << k)+1 <= 1 << 1602)
    code = finite_shell_window(k,n)
    frozen = finite_shell_window(k,n+h)
    require(frozen["risk_in_billionths"] > 280)
    vote = majority(h,F(1,4))
    require(178147 < 10**19*vote < 178148)
    lo = F(code["risk_in_billionths"], 10**9)*F(2*code["over_sphere_low"],10**9)*vote
    require(7018 < 10**23*lo < 10**23*cost < 13166)
    require(1781413625 < 10**9*factor < 1781413626)
    return dict(cutoff_tests=tests, prefix_states=states, free_pre_stops=warm_cases,
                parity_cases=table_cases, cold_deadlines=cold_cases,
                vote_weights=posterior, one_bit=literal,
                certificate=dict(k=k, N=1, Q=n+h, q=h, W=1602, p=F(1,4),
                                 cutoffs=j, override_counts=counts,
                                 lower_1e23=7018, upper_1e23=13166,
                                 upper_over_product_billionths=1781413626,
                                 frozen_sphere_billionths=frozen["risk_in_billionths"]))


def suffix_constants():
    """Rational enclosures in (12cg), including the limiting relative risk
    for Y=1. Log series remainder after reduction is bounded at 1/3.
    """
    ulp = F(1, 2**48)

    def interval(x):
        require(1 <= x <= 4)
        l = log_lo(x)
        return l, l+F(12, 3**43)

    def floor_both(lo, hi, target):
        require(target < lo*10**10 <= hi*10**10 < target+1)
        return [target, target+1]

    a, b = interval(2)
    r, s = interval(3)
    # At crossover 1/4, C = 3 log2(3)/4 - 1.
    c0, c1 = 3*r/(4*b)-1, 3*s/(4*a)-1
    d0, d1 = r/2, s/2
    e0, e1 = a-s/2, b-r/2
    v0, v1 = F(3,16)*(r/b)**2, F(3,16)*(s/a)**2
    q0 = sqrt_up(2*e0**2/(v1*d1))-ulp
    q1 = sqrt_up(2*e1**2/(v0*d0))
    w0 = c0/sqrt_up(2*v1*d1)
    w1 = c1/(sqrt_up(2*v0*d0)-ulp)
    return dict(p=F(1,4), scale=10**10,
                reserve=floor_both(e0/d1, e1/d0, 2618595071),
                coefficient=floor_both(q0, q1, 3999179935),
                cap_sqrt_N=floor_both(w0, w1, 2623495901),
                factor=floor_both(positive_exp(q0)[0], positive_exp(q1)[1], 14917023634))


def suffix_switch_stress():
    """Switch a final segment alone, or switch only up to an adaptive
    pre-stop. Post-stop calls all use a fixed production address.
    Test the likelihoods on actual reply words with a changing address.
    """
    length = 7
    checks = late = restored = 0
    for p, pt in ((F(1,4), F(1,3)), (F(1,3), F(49,100))):
        factor = 1+(pt-p)**2/(p*(1-p))
        require(pt*pt/p+(1-pt)**2/(1-p) == factor)
        for end in range(1, length+1):
            for t in range(4):
                masses = [F(0)]*3
                crossing = [F(0)]*3
                chi, chi_adaptive = F(0), F(0)
                for prefix in range(1 << length):
                    current = 0
                    stop = None
                    wt = total = miss = 0
                    base = full = alt = F(1)
                    for j in range(length):
                        reply = (prefix >> j) & 1
                        u = (3*current+2*j+1) % 4 if stop is None else 2
                        flip = reply ^ dot(t,u)
                        current |= reply << j
                        use = j >= length-end
                        use_alt = use and stop is None
                        weight = p if flip else 1-p
                        other = pt if flip else 1-pt
                        base *= weight
                        full *= other if use else weight
                        alt *= other if use_alt else weight
                        wt += use and flip
                        total += use_alt
                        miss += use_alt and flip
                        if stop is None and ((j >= 1 and current % 3 == 1) or j == length-2):
                            stop = j+1
                    require(stop is not None and total == max(0, stop-(length-end)))
                    require(full == base*(pt/p)**wt*((1-pt)/(1-p))**(end-wt))
                    require(alt == base*(pt/p)**miss*((1-pt)/(1-p))**(total-miss))
                    chi += full*full/base
                    chi_adaptive += alt*alt/base
                    for i, v in enumerate((base, full, alt)):
                        masses[i] += v
                        if stop >= length-end:
                            crossing[i] += v
                    restored += 0 < total < end
                    checks += 1
                require(masses == [1,1,1] and chi == factor**end)
                require(1 <= chi_adaptive <= chi)
                require(crossing[0] == crossing[1] == crossing[2])
                late += 0 < crossing[0] < 1
    require(late and restored)

    # Check whole-unit credits for every prefix, maximizing the charge
    # subject to each cumulative original cost. At equality no charge is
    # due for an unmade call.
    ledgers = cases = 0
    for N in (2,5,9):
        for h in (5,13,24):
            for unit in range(1,h+1):
                peak = {0: 0}
                for j in range(N):
                    layer = defaultdict(int)
                    for bill, old in peak.items():
                        for n in range(h+1):
                            x = n if n % unit == 0 else (1+n//unit)*unit
                            require(x == -(-n//unit)*unit and n <= x < n+unit)
                            layer[bill+n] = max(layer[bill+n], old+x)
                    require(all(t <= m <= t+(j+1)*(unit-1) for t,m in layer.items()))
                    cases += len(layer)
                    peak = layer
                for reserve in (N*h//3, N*h//2, N*h):
                    nominal = reserve-(N+1)*unit
                    if nominal >= 0:
                        require(max(m for t,m in peak.items() if t <= nominal)
                                <= reserve//unit*unit)
                        ledgers += 1
    return dict(changed_tapes=checks, switched_back=restored,
                nontrivial_entry_laws=late, prefix_costs=cases, ledgers=ledgers,
                constants=suffix_constants())


def five_call_flag(s, b, w, z, replies):
    """Only the fact that a third call was spent crosses the boundary."""
    if not w:
        return b ^ z, s
    if s:
        if not replies:
            return w
        return b ^ z ^ replies[0], s
    if len(replies) < 2:
        return w
    if replies[0] == replies[1]:
        return b ^ z ^ replies[0], 0
    if len(replies) == 2:
        return w
    return b ^ z ^ replies[2], 1


def finite_deadline_certificate():
    """Outward enclosures at p=1/4. Candidate positions and arguments
    are only hints. Each value of Phi is bounded by its value at the
    supplied argument and a tangent covering the entire feasible interval.
    """
    scale = 10**24
    def down(x):
        return F((x*scale).__floor__(), scale)

    def up(x):
        return -down(-x)

    def logarithm(x):
        require(1 <= x <= 3)
        # At most two tails. Each is bounded at argument 1/3.
        err = 4*F(1, 3)**43/43*F(9, 8)
        val = log_lo(x)
        return down(val), up(val+err)

    ll, lu = logarithm(F(3))
    el, eu = (z/2 for z in logarithm(F(4, 3)))

    def curve(u):
        require(0 <= u <= F(1, 2))
        xl, xu = ((F(1, 2)-u)*z for z in (ll, lu))
        l, r = down(positive_exp(xl)[0]), up(positive_exp(xu)[1])
        require(l >= 1)
        # ln(cosh x) and tanh x are increasing on this interval.
        cl = logarithm((l+1/l)/2)[0]
        cu = logarithm((r+1/r)/2)[1]
        dl, du = ((t*t-1)/(t*t+1) for t in (l, r))
        return (down(1-cu/el), up(1-cl/eu),
                down(ll*dl/eu), up(lu*du/el))

    def scaled(a):
        return F(a, 10**10)

    a, b = 7470403996, 7470403998
    require(curve(1-scaled(a))[0] > scaled(a))
    require(curve(1-scaled(b))[1] < scaled(b))
    results = {"unbounded": [a, b]}
    hints = [
        ([390661605000699, 609338394999301],
         [380134507435927], 6093383949, 6093383951),
        ([317215583225613, 403791457739252, 512463123582690, 682784416774389],
         [271312164699562, 354888511896385, 426066820217758],
         6827844166, 6827844169),
        ([278067166726636, 316253115744382, 349890687350239, 385635255995909,
          428857063828204, 487220494427486, 574879193729735, 721932833273368],
         [196146290502444, 248824735308978, 286931084785637, 321229339457401,
          356319383533640, 395556639671543, 442277033467063],
         7219328331, 7219328334)]
    for x, u, a, b in hints:
        x = [F(v, 10**15) for v in x]
        require(len(x) == len(u)+1 and all(s < t for s, t in zip(x, x[1:])))
        require(scaled(a) < 1-x[0] < scaled(b) and scaled(a) < x[-1] < scaled(b))
        for i, d in enumerate(u):
            d = F(d, 10**15)
            vl, vu, dl, du = curve(d)
            y = 1-x[i+1]
            slope = max(abs(x[i]*dl-y), abs(x[i]*du-y))
            require(scaled(a) < x[i]*vl+(1-d)*y)
            require(x[i]*vu+(1-d)*y+slope/2 < scaled(b))
        # A competing list that improves both endpoints must cross
        # one of these adjacent pairs in the unfavourable direction.
        results[str(len(x))] = [a, b]

    ul, uu = F(380134507435, 10**12), F(380134507437, 10**12)
    require(curve(ul)[2] > 1 > curve(uu)[3])
    ml, mu = curve(ul)[0]+1-uu, curve(uu)[1]+1-ul
    a, b = 6210788240, 6210788242
    require(scaled(a) < (1-uu/2+ml/2)/(1+mu))
    require((1-ul/2+mu/2)/(1+ml) < scaled(b))
    power = [a, b]

    # Public alternation (24Y). All inequalities certify achievable durations
    # from below on Phi. Directed cycles are enumerated independently.
    low, high = F(613,1000), F(669,1000)
    t, u, g = F(659462,10**6), F(622517,10**6), F(281985,10**6)
    for a, b, time, h in ((1,low,t,388667), (1,high,u,371068),
                          (high,low,g,233565)):
        w = F(h, 10**6)
        require(time*curve(w)[0]+b*(1-w) > a)
    # state code = 2*phase + high-label indicator. Low prices alternate.
    links = {0:{2:low}, 1:{2:F(1),3:u},
             2:{0:high,1:g}, 3:{0:F(1),1:t}}
    cycles = set()

    def check_cycle(word, weight):
        for v, cost in links[word[-1]].items():
            if v == word[0]:
                cycles.add((word, (weight+cost)/len(word)))
            if v not in word and v > word[0]:
                check_cycle(word+(v,),weight+cost)

    for j in range(4):
        check_cycle((j,),F(0))
    bound = max(x for _, x in cycles)
    require(len(cycles) == 4 and bound == F(641,1000) and bound*mu < 1)
    require(mu < F(155977,100000) and 1/bound > F(156006,100000))
    finite = {s:F(0) for s in links}
    for j in range(1, 4097):
        finite = {s:max(w+finite[v] for v,w in links[s].items()) for s in links}
        require(max(finite.values()) <= bound*j+3)
    alternate = dict(cycles=sorted(cycles), peak=bound, horizons=j)

    # Single-gap lower bound (24Z) in the same experiment.
    w = F(34,100)
    phi0 = curve(w)[0]
    require(1/phi0 < F(112,100))
    require(w/phi0+1-2*el/lu < F(112,100))
    for b, r, h in ((F(568,1000), -1, 401224), (F(71248,100000), 1, 355486)):
        x, h = b-r*F(12,100), F(h,10**6)
        _, vu, dl, du = curve(h)
        require(x*vu+(1-h)*b+max(abs(x*dl-b),abs(x*du-b))/2 < 1)
    require(2/F(128048,100000) < F(156192,100000))

    # Integer weights on a finite price alphabet. Prove clipping and the
    # rate ledger agree by testing against uncut pairwise longest paths.
    tests = fragments = overflow = drops = 0
    W = {0:10**6, 613000:659462, 669000:622517}
    base = 10**6

    def solve(seq, clip):
        front = {int(i):0 for i in range(int(seq[0] > 0)+1)}
        # Vertex 0 is high. Vertex 1 is present only with a low price.
        gap = length = 0
        over = drop = 0
        for b,c in zip(seq,seq[1:]+(0,)):
            nxt = {0:front[0]+W[c]}
            if c:
                nxt[1] = front[0]+base
            if b:
                low_cost = front[1]+b
                nxt[int(c>0)] = max(nxt[int(c>0)],low_cost)
                if b > c and c:
                    require((b,c) == (669000,613000))
                    nxt[0] = max(nxt[0],front[1]+281985)
            lo = max(base-gap,b)
            hi = W[c]-gap
            if b > c:
                hi = max(hi,b if not c else 281985)
                drop += gap >= base
            length += lo
            gap = lo-hi
            over += gap > base
            gap = min(base,gap) if clip else gap
            require(length == max(nxt.values()) and gap >= 0)
            front = nxt
        return length, over, drop

    seen = {}
    for n in range(1, 9):
        for seq in product(W, repeat=n):
            cost, hi, d = solve(seq, True)
            raw = solve(seq, False)
            require(cost == raw[0])
            tests += 1
            overflow += hi
            drops += d
            if n <= 7:
                seen[seq] = cost
            for i in range(1,n):
                require(seen[seq[:i]]+seen[seq[i:]]-base <= cost <=
                        seen[seq[:i]]+seen[seq[i:]])
                fragments += 1
    for suffix in product(W,repeat=5):
        seq = (669000,)*18 + suffix
        cost, hi, d = solve(seq,True)
        require(cost == solve(seq,False)[0])
        overflow += hi
        drops += d
        tests += 1
    require(overflow and drops)
    alternate.update(price_words=tests, splits=fragments,
                     clipped=overflow, drops=drops, V2_upper=F(156192,100000))
    # Three deadlines, then a competing cycle of period three.
    def duration(a, b, lower, h):
        # Scale costs by 1e12. Upper by substitution, lower by the
        # maximum of a tangent in the dual experiment.
        x = F(lower,10**12)
        y = F(lower+1,10**12)
        u = F(h,10**15)
        vl, vu, dl, du = curve(u)
        require(y*vl+(1-u)*b > a)
        err = max(abs(x*dl-b),abs(x*du-b))/2
        require(x*vu+(1-u)*b+err < a)
        return x, y

    bp, bm = F(66899480763,10**11), F(61299144136,10**11)
    wp = duration(1,bp,622519412333,371069799507985)
    wm = duration(1,bm,659466836666,388669688665343)
    jump = duration(bp,bm,281986248996,233571371113180)
    lower = min(wp[0]+wm[0],bp+bm,1+jump[0])
    upper = max(wp[1]+wm[1],bp+bm,1+jump[1],wp[1]+bm)
    require(F(12819862489,10**10) < lower <= upper < F(12819862491,10**10))
    require(2/mu > upper)

    period = [F(x,10**11) for x in (67574358502,64072831580,60649929305)]
    high = [duration(1,b,t,h)[1] for b,t,h in zip(
        period,[617943440103,641385282388,663642471377],
        [368773542104626,380258706957481,390560102595427])]
    cross = [duration(period[i], period[i+1], t, h)[1] for i,(t,h) in
             enumerate([(259328722499,194577626205908),
                        (247227608841,196907267521845)])]
    # Low/high states in consecutive phases. Every simple cycle is tested.
    links = {}
    for j in range(3):
        nxt = (j+1)%3
        links[2*j+1] = {2*nxt:F(1),2*nxt+1:high[nxt]}
        links[2*j] = {2*nxt:period[j]}
        if j < 2:
            links[2*j][2*nxt+1] = cross[j]
    cycles = set()
    for j in range(6):
        check_cycle((j,),F(0))
    limit = max(x for _, x in cycles)
    require(limit < F(6409904,10**7) < lower/2)
    require(1/limit > F(15600857,10**7))
    alternate.update(three_steps=[1+lower,1+upper], period_three=period,
                     high=high, cross=cross, long_cycles=sorted(cycles),
                     period_three_peak=limit)
    return dict(alternate=alternate, p=F(1, 4), rho_times_1e10=results,
                power_K2_times_1e10=power)


def deadline_lists():
    """(24K) by Bayes recursion, and a second recursion that can stop
    at ANY time before the latest allowed review. Test all ladders in a
    finite box. The proof uses the posterior minority, never true errors
    hidden in a controller.
    """
    laws = lists = active = 0
    tight = Counter()
    examples = {}
    flags = []
    for p in (F(1, 4), F(1, 3), F(49, 100)):
        for k in (2, 3):
            d = 1-F(1, 1 << k)
            case = replay(five_call_flag, k, 2, 5, 3, 1, p, {0:F(1)})
            a = majority(3, p)
            expected = d*(a+d*p*(1-p)*(p-a))
            require(set(case["risks"]) == {expected})
            require(case["path_max"] == 5 and case["first_max"] == 3)
            require(case["reachable"] == 2 and expected < d*allocation(2, 5, 3, p))
            gap = 1-2*expected/d
            require(gap > 0 and gap**2*((1 << k)-1) > (1-2*majority(5, p))**2)
            if p == F(1, 4):
                require(expected == {2: F(1041, 8192), 3: F(4921, 32768)}[k])
            flags.append(case)
            laws += len(case["risks"])

        @lru_cache(None)
        def e(t):
            return majority(t, p)

        @lru_cache(None)
        def state(t, u):
            a, b = p**u*(1-p)**(t-u), (1-p)**u*p**(t-u)
            return min(a, b)/(a+b), (p*a+(1-p)*b)/(a+b), comb(t,u)*(a+b)/2

        @lru_cache(None)
        def charge(t, v):
            return sum(state(t, u)[2]*min(e(v), state(t, u)[0]) for u in range(t+1))

        # A fixed list can be legal at several caps. The test of a
        # given list is the same for all such caps.
        @lru_cache(None)
        def value(times, T, early):
            @lru_cache(None)
            def go(t, u):
                loss, nxt, _ = state(t, u)
                price = loss+e(T-next(j for j in times if j >= t))
                if t == times[-1]:
                    return price
                cont = nxt*go(t+1, u+1)+(1-nxt)*go(t+1, u)
                return min(price, cont) if early or t in times else cont
            result = go(0, 0)
            go.cache_clear()
            return result

        for T in range(12):
            for q in range((T+1)//2, T+1):
                possible = range(T-q, q+1)
                best = 1
                for K in range(1, min(4, len(possible))+1):
                    for times in combinations(possible, K):
                        cost = value(times, T, False)
                        require(cost == value(times, T, True))
                        terms = [e(T-times[0]), e(times[-1])]
                        terms.extend(charge(a, T-b) for a, b in zip(times, times[1:]))
                        require(max(terms) <= cost <= sum(terms))
                        tight["lower"] += max(terms) == cost
                        tight["upper"] += sum(terms) == cost
                        lists += 1
                        best = min(best, cost)
                    require(best <= 2*allocation(2,T,q,p))
                    if K == 1:
                        require(best == 2*allocation(2,T,q,p))
                    elif best < 2*allocation(2,T,q,p):
                        active += 1
                    if p == F(1, 4) and (T,q) in ((5,3), (10,9), (11,11)):
                        examples[str((T,q,K))] = best/2
        e.cache_clear()
        charge.cache_clear()
        state.cache_clear()
        value.cache_clear()

    require(tight["upper"] and active > 0)
    return dict(lists=lists, equalities=dict(tight), active=active,
                fair_pair_average=examples, flags=flags, replayed_laws=laws,
                enclosure=finite_deadline_certificate())


def feedback_score_stress():
    """(12cn-p). Integer character cuts and a literal parity tree.
    All two-bit lists are also optimized (even with a separate
    posterior decision for each requested direction).
    """
    def choose(scores):
        k = len(scores).bit_length()-1
        M = 1 << k
        require(len(scores)==M)
        total = sum(scores)
        pair = sum(x*(total-x) for x in scores)//2
        # Numerators of 3 U Z times the partial derivatives of f_b.
        deriv = [x*(2*total*(total-x)-pair) for x in scores]
        require(sum(deriv)==3*pair*total and min(deriv)>=0)
        for i,v in enumerate(deriv):
            require(any(i!=j and v-w<=pair*total
                        for j,w in enumerate(deriv)))
        vals = [(abs(sum((-1)**dot(t,u)*g for t,g in enumerate(deriv))),u)
                for u in range(1,M)]
        cut,u = min(vals)
        require(cut<=pair*total)
        return u
    vectors = 0
    for k,r in [(1,20),(2,10),(3,3)]:
        for scores in product(range(1,r+1),repeat=1<<k):
            choose(scores)
            vectors += 1

    @lru_cache(None)
    def row(y):
        lo = min(y)
        hi = max(y)
        return choose([11**(x-lo)*10**(hi-x) for x in y])
    # All tapes by layer. Likelihood weights recovered by the score,
    # independently from the direct recursion on all four laws.
    nmax = 16
    states = {((0,0,0,0),0): (1,(1,1,1,1))}
    exact = []
    for n in range(1,nmax+1):
        nxt = defaultdict(lambda:[0,[0]*4])
        for (y,origin),(ct,mass) in states.items():
            u = row(y)
            if n<=2:
                require(u==1 << (n-1))
            for a in (0,1):
                diffs = [a^dot(u,t) for t in range(4)]
                after = tuple(y[t]+1-2*diffs[t] for t in range(4))
                base = origin^u if a and n<=2 else origin
                v = nxt[after,base]
                v[0] += ct
                for t,err in enumerate(diffs):
                    v[1][t] += mass[t]*(1 if err else 3)
        states = nxt
        losses = [0]*4
        for (y,origin),(ct,mass) in states.items():
            decoded = min(range(4),key=lambda t:(-y[t],t^origin))
            for t,l in enumerate(mass):
                require(l==ct*3**((n+y[t])//2))
                losses[t] += l*int(t!=decoded)
        require(sum(z[0] for z in states.values())==2**n)
        if n>=2:
            require(len(set(losses))==1)
            exact.append(F(losses[0],2*4**n))

    def list_risk(counts):
        total = 0
        for hits in product(*(range(a+1) for a in counts)):
            count,like = 1,[1]*4
            for j,(x,a) in enumerate(zip(hits,counts),1):
                count *= comb(a,x)
                for t in range(4):
                    like[t] *= 3**(x if dot(t,j) else a-x)
            for w in range(1,4):
                left = sum(like[t] for t in range(4) if dot(w,t))
                total += count*min(left,sum(like)-left)
        return F(total,16*4**sum(counts))
    curves = []
    for n,active in enumerate(exact,2):
        a,menu = min((list_risk((i,j,n-i-j)),[i,j,n-i-j])
                     for i in range(n//3+1) for j in range(i,(n-i)//2+1))
        curves.append(dict(n=n,active=active,lists=a,menu=menu))
    require(curves[5]['n']==7 and curves[5]['active']==F(1955,16384)
            and curves[5]['lists']==F(2097,16384))
    require(curves[6]['active'] > curves[6]['lists'])
    return dict(vectors=vectors, terminal=len(states), curves=curves)


def three_message_test():
    """Three unrestricted messages. n=2 tests the literal finite
    prefactor independently of the asymptotic tilted-walk argument.
    """
    @lru_cache(None)
    def total(n,counts):
        if n==0:
            return sum(counts)-max(counts)
        # Three singleton splits, and the unanimous option.
        return min(sum(total(n-1,tuple(sorted(w*(1 if ((i==j)^a) else 3)
                                              for i,w in enumerate(counts))))
                       for a in (0,1)) for j in range(4))
    risks = [F(total(n,(1,1,1)),3*4**n) for n in range(13)]
    code = (0,1,2)
    count = sum(max(3**(2-(x^y).bit_count()) for x in code) for y in range(4))
    require(count==30 and risks[2]==1-F(count,48)==F(3,8))
    # Half of ((3^(1/3)+3^(2/3))/4)^2 exceeds 3/8.
    z = F(144,100)
    lo = (z+z*z)**2/32
    require(z**3<3 and lo>F(3,8))
    # All legal signed account updates, quotienting identical scores.
    states = 0
    steps = 0
    end = 24
    for m in range(1,9):
        # (discarded, sorted live accounts, peak)
        dp = {(False,(0,0,0),0)}
        for i in range(1,end+1):
            fresh = set()
            for done,live,peak in dp:
                for y in (-1,1):
                    for h in range(1 if done else 3):
                        accounts = list(live)
                        accounts[h] += y
                        new = sum(accounts)+m*int(done)
                        peak2 = max(peak,new)
                        hit = not done and m in accounts
                        if hit:
                            accounts.remove(m)
                        seen = done or hit
                        if seen:
                            require(len(accounts)==2 and
                                    2*max(accounts)<=max(2*m,peak2-m+2))
                        if new>=3*m:
                            require(seen and new-2*max(accounts)>=m-(peak2-new)-2)
                            states += 1
                        steps += 1
                        fresh.add((seen,tuple(sorted(accounts)),peak2))
            dp = fresh

    # Independent enumeration of signed paths before division by each
    # endpoint probability, for every overshoot height up to n.
    reflected = 0
    paths = {(0,0):1}
    for n in range(1,65):
        nxt = Counter()
        for (a,z),weight in paths.items():
            for y in (-1,1):
                nxt[a+y,max(a+y,z)] += weight
        paths = nxt
        for w in range(n%2,n+1,2):
            bad = 0
            for u in range(n,0,-1):
                bad += paths[w,w+u]
                require(bad==comb(n,(n+w)//2+u))
                reflected += 1

    # Rational enclosures for p=1/4 and b=ln(101/100).
    e = F(1,10**20)
    require(40*F(1,3)**43/43*F(9,8)<e)
    l = log_lo(3)
    affinity_exp = log_lo(F(4,3))/2
    b = log_lo(F(101,100))
    lo_exp = 10000*(affinity_exp-(l+e)**2/72)-(l+e)/2*(
        (log_lo(18)+e)/(3*b)+4*(b+e)*10000/3)
    up_exp = 6666*(affinity_exp+e)+log_lo(8*6667)+e
    require(lo_exp>1130>971>up_exp)
    return dict(fixed_three=risks,success_count=count,den=48,
                literal_lower_strictly_above=lo,
                steps=steps,certified=states,reflections=reflected,
                active_above=1130,list_below=971)


def tail_expense_stress():
    """(24AV) with discrete masses, all pairs of ternary expenses and
    binary destinations on four atoms, arbitrary cuts through tied rows.
    """
    checks = splits = strict = 0
    for a in range(4):
        starts = [a,3-a]
        for w in ((1,2,2,1),(3,1,1,1)):
            units = [s for s,n in enumerate(w) for _ in range(n)]
            for moves in product(range(6),repeat=4):
                atoms = [(i//2,moves[i]//3,moves[i]%3) for i in units]
                nxt = [max([starts[s]+v for s,t,v in atoms if t==j] or [0])
                       for j in range(2)]
                after = sorted([nxt[t] for _,t,_ in atoms],reverse=True)
                saved = sorted(atoms,key=lambda m: (starts[m[0]],m[2]),reverse=True)
                for size in range(1,len(atoms)+1):
                    # Maximum new weight over all submeasures of this
                    # integer size. The old one first maximizes prefix
                    # expense, then takes the largest durations.
                    prev = sum(starts[s] for s,_,_ in saved[:size])
                    cost = sum(v for _,_,v in saved[:size])
                    excess = sum(after[:size])-prev-cost
                    require(excess>=0)
                    strict += int(excess>0)
                    checks += 1
                    if size<len(atoms) and saved[size-1]==saved[size]:
                        splits += 1
    return dict(cuts=checks,splits=splits,slack=strict)


def calendar_path_stress():
    """(24AZ1). Check a public-time calendar including all errors of
    classification. Endpoint levels of a paid stretch may be arbitrary.
    Prefix costs and chosen routes are audit data, never learner inputs.
    """
    k,W,N,r = 18,15,65537,1 << 28
    Q,q,p = r*N,20*r,F(1,4)
    M,K,J = 1 << k,1 << W,512
    G = 8*M//J
    P,R = M//K,K//G
    L = P.bit_length()-1
    require(P == 1 << L and P==R==8 and J**2==M)
    require(N >= J*(1+N.bit_length()) and J>=16*P and K>=2*G)
    alpha = F(K-G,M)
    cap = N*(1-alpha)+F(32*N,J)+6*L+18*(J.bit_length()-1)+20
    unit = (N-20*(L+2))*r/cap
    require(cap==62664+F(61,64) and unit/r>F(10442,10000))
    require(cap*unit+20*r*(L+2)==Q)
    classify = 20*r//(M-1)*(M-1)
    require(classify <= q and M*F(classify,M-1)/2 >=9*r)
    H = [F(0),F(0)]
    for i in range(1,J):
        H.append(H[-1]+F(6,i+8))

    def rate(j):
        return (1+F(8,j))*unit

    js = [J,J]+[J >> (d//2) for d in range(1,L+1)]
    # Disjoint integer ranges. Bucket zero serves the slot, bucket
    # one the suffix. Later buckets are the left-child depths.
    offsets = [K-G+sum(js[:i]) for i in range(len(js))]
    start = K-G+sum(js)
    require(start<K)

    def encode(i,s):
        require(1<=s<=js[i])
        out = offsets[i]+s-1
        require(K-G<=out<start)
        return out
    controls = {}
    for i,j in enumerate(js):
        for s in range(1,j+1):
            require(encode(i,s) not in controls)
            controls[encode(i,s)] = (i,s)
    require(set(controls)==set(range(K-G,start)))

    def store_law(identity, period, slot):
        z = identity-period*K
        require(0<=z<K and z//G!=slot)
        zz = z-G*int(z//G>slot)
        require(0<=zz<K-G)
        return zz

    def restore_law(z, period, slot):
        require(0<=z<K-G)
        return period*K+z+G*int(z>=slot*G)

    law_steps = 0
    for period in range(P):
        for slot in range(R):
            for z in range(K-G):
                v = restore_law(z,period,slot)
                require(store_law(v,period,slot)==z)
                if slot+1==R:
                    require(controls[encode(1,J)]==(1,J))
                elif v%K//G == slot+1:
                    require(controls[encode(0,J)]==(0,J))
                else:
                    nz = store_law(v,period,slot+1)
                    require(restore_law(nz,period,slot+1)==v)
                law_steps += 1
            # On the last date the classifier can return ANY member
            # of this cohort. None pays twice when the slot advances.
            for rem in range(G):
                v = period*K+slot*G+rem
                if slot+1 < R:
                    z = store_law(v,period,slot+1)
                    require(restore_law(z,period,slot+1)==v)
                law_steps += 1

    # The classifier can choose any group allowed by the date and
    # incoming range. Future choices do not consult the old estimate.
    # Quotient these choices by the resulting paid left child or
    # selected cohort. The low G identities and all LLR outcomes
    # are irrelevant to the routing quotient.
    cuts = [i*N//(P*R) for i in range(P*R+1)]
    require(min(b-a for a,b in zip(cuts,cuts[1:]))>=3)

    def search(a,z,candidate):
        if z==start:
            require(a==0)
            depth,span,s = 0,P,J
        else:
            bucket,s = controls[z]
            depth = bucket-1
            span = P >> depth
            require(depth>=1 and a%(2*span)==span)
        require(a<=candidate//R<a+span)
        while span>1:
            span //= 2
            depth += 1
            if candidate//R>=a+span:
                return a+span,encode(1+depth,min(s,js[1+depth]))
        slot = candidate % R
        # First checked identity among the possible G members is
        # enough here by the separate verification of all law maps.
        identity = candidate*G
        return a,store_law(identity,a,0) if slot else encode(0,J)

    @lru_cache(None)
    def skip_extra(prev,bucket):
        # Exact maximum of the level-dependent terms at a join,
        # allowing every level at the end of the previous stretch.
        if prev<0:
            return rate(js[bucket])*H[js[bucket]]
        j,j0 = js[bucket],js[prev]
        require(j<=j0)
        terms = []
        for s in range(1,j0+1):
            ss = min(controls[encode(prev,s)][1],j)
            require(controls[encode(bucket,ss)]==(bucket,ss))
            terms.append(rate(j)*H[ss]-rate(j0)*H[s])
        require(max(terms)<=6*unit)
        return max(terms)

    frontier = {(0,-1):(0,0,F(0))}
    tested = expand = 0
    complete = {}
    while frontier:
        later = {}
        for (a,prev),(past,ncls,cost) in frontier.items():
            span = P if prev<0 else P >> (prev-1)
            require(past+ncls==cuts[a*R])
            codes = [start] if prev<0 else [encode(prev,s) for s in range(1,js[prev]+1)]
            for cand in range(a*R,(a+span)*R):
                where = None
                for z in codes:
                    b,z0 = search(a,z,cand)
                    require(0<=z0<K)
                    if where is None:
                        where = b
                    require(where==b)
                    if b>a:
                        bucket,s = controls[z0]
                        level = J if prev<0 else controls[z][1]
                        require(bucket>max(1,prev) and s==min(level,js[bucket]))
                        require(b-a==P >> (bucket-1))
                    elif cand%R==0:
                        require(z0==encode(0,J))
                    else:
                        require(restore_law(z0,b,0)==cand*G)
                    tested += 1
                expand += 1
                if b>a:
                    n = cuts[b*R]-cuts[a*R]-1
                    v = cost+classify+rate(js[bucket])*n+skip_extra(prev,bucket)
                    dest = (b,bucket)
                    obj = (past+n,ncls+1,v)
                    require(dest not in later or obj==later[dest])
                    later[dest] = obj
                    continue
                active = cuts[cand+1]-cuts[cand]-1-int(cand%R==0)
                suffix = N-cuts[(a+1)*R]
                paid = past+active+suffix
                require(ncls+2<=L+2 and paid<=N*(1-alpha)+2)
                v = cost+2*classify+rate(J)*(active+suffix)
                v += skip_extra(-1,0)+int(suffix>0)*skip_extra(-1,1)
                require(v<=Q and cand not in complete)
                complete[cand]=(v.__floor__(),ncls+2,paid)
        frontier = later
    require(set(complete)==set(range(P*R)))
    # Uniform parameter and score checks. Enclose each logarithm by
    # the atanh expansion of log_lo plus at most two tails.
    err = F(1,10**20)
    require(4*F(1,3)**43/43*F(9,8)<err)
    ll,el = log_lo(3),log_lo(F(4,3))/2
    lu,eu = ll+err,el+err
    dl,du = F(38188416793,10**10), F(38188416794,10**10)
    require(F(7,2)<dl<ll/(2*eu)<lu/(2*el)<du<4)
    require(lu**2<10*el and M*eu<=2*r*el and r*el>38000000)
    require(el*unit >= 4*(J+8)**2)
    require(ll*unit/2-50*J>F(3987,1000)*eu*r+2)
    require((L+2)*M<2**21)
    require(21+2<(9-F(3987,1000))*el*r and q*el>F(3987,1000)*eu*r+2)
    require(du*F(M,M-1)+F(4,38000000)<F(3821,1000))
    require(F(1,8)+F(4,31)+F(32,1024)<1)
    require(H[-1]<6*(J.bit_length()-1))
    tested_prices = thresholds = clipped = 0
    for j in sorted(set(js)):
        scale = rate(j)
        require(0<scale<q and 8*H[j] <= 6*j)
        for s in range(1,j+1):
            last = -1
            for i in range(min(j,s+1),0,-1):
                f = 1+H[s]-H[i]
                tick = (f*scale).__floor__()
                require(last<=tick and tick>=0)
                last = tick
                margin = (F(i-1,2*(i+7))*scale).__ceil__()
                require(margin>=0 and (margin==0)==(i==1))
                thresholds += 1
                clipped += int(tick>q)
                if i>s:
                    require(ll*tick/2-du*F(s,s+8)*eu*scale > 0)
                    require((ll*tick/2-du*F(s,s+8)*eu*scale)**2>8*lu**2*tick)
                elif j==J:
                    u = F(3,i+7)
                    phi = dl*u-5*u*u
                    require(phi*f+(1-u)*dl*F(i-1,i+7)>=du*F(s,s+8))
                    tested_prices += 1
    return dict(k=k,W=W,N=N,r=r,q=q,Q=Q,p=p,unit_ratio=unit/r,
                levels=js,laws=law_steps,decision_pairs=tested,
                routes=len(complete),merged_searches=expand,
                max_call_bound=max(x[0] for x in complete.values()),
                max_classifications=max(x[1] for x in complete.values()),
                tested_prices=tested_prices,thresholds=thresholds,
                clipped=clipped,exponent_lower=F(3987,1000),
                law_independent_upper=F(3821,1000))


def rotation_price_check():
    """A finite upper bound at six bits and a large binding total.
    Verify review exponents and the support graph by rational arithmetic.
    This is a proof certificate, not a traversal of huge noise tapes.
    """
    r, N, k, W, p = 100000, 1000000, 6, 5, F(1, 4)
    Q, q = r*N, 20*r
    M, K = 1 << k, 1 << W
    # Following log_lo. At most two positive atanh tails with y <= 1/3.
    err = F(1, 10**20)
    require(4*F(1,3)**43/43*F(9,8) < err)
    ll = log_lo(3)
    lu = ll+err
    el = log_lo(F(4,3))/2
    eu = el+err
    require(F(14,100) < el < eu < F(15,100))
    require(lu < F(11,10) and ll/2 > F(38,10)*eu)
    # ln cosh(x) >= x^2/2 - x^4/12 by integration of tanh(x).
    mu = F(53,50)
    require(mu*(1-(lu/2)**2/6) > 1)
    prices = [F(0)]
    phi = [None]
    for j in range(1,11):
        x = prices[-1]
        u = F(1,2)-x/(8*mu)
        f = 1-mu*(1-2*u)**2
        y = f+(1-u)*x
        require(y == 1+x/2+x*x/(16*mu))
        prices.append(F((10**6*y).__floor__(),10**6))
        require(0 < u <= F(1,2) and prices[-1]-x >= F(6,100))
        phi.append((u,f))
    require(prices[10]+prices[6]/2 > F(4119,1000))
    gaps = [65,49,40,34,29,26,23,21,19]
    levels = [None,F(0)]
    for c in gaps:
        levels.append(levels[-1]+F(c,100))
    require(levels[10] < 4)

    def ceiling(y):
        return -((-y).__floor__())

    reviews = 0
    ledgers = {}
    # X0 >= 14000. Review probabilities use the tilt at a prescribed u.
    for J, unit in ((10,143800),(6,163600)):
        require(unit >= r and prices[J]*unit > F(4115,1000)*r)
        cuts = []
        for j in range(J):
            threshold = ceiling(unit*prices[j]*el/lu)
            require(threshold == ceiling(unit*prices[j]*eu/ll))
            cuts.append(threshold)
        max_cost = 0
        for s in range(1,J+1):
            old = -1
            for i in range(min(s+1,J),0,-1):
                duration = unit*(1+levels[s]-levels[i])
                require(duration.denominator == 1 and old < duration < q)
                old = int(duration)
                max_cost = max(old,max_cost)
                if i <= s:
                    u,f = phi[i]
                    require(f*duration+(1-u)*prices[i-1]*unit >= prices[s]*unit)
                else:
                    # At the up review use the mean log margin and Chebyshev.
                    slack = ll*duration/2-prices[s]*unit*eu
                    require(slack > 0 and 8*lu**2*duration < slack**2)
                reviews += 1
        # Charge plus the destination potential never exceeds the
        # incoming potential plus one unit. The review times above are exact.
        ledgers[J] = dict(unit=unit, thresholds=cuts, local_peak=max_cost)

    # Scaled occupancy induction with base 16. exp(-0.06 X0) <= 1/128.
    require(F(6,100)*r*el > 7 and F(1,8)+F(3,15)+F(16,128) < 1)
    service_prefactor = 3*10**2*16**9
    require(service_prefactor < 2**46)
    class_len = (q//(M-1))*(M-1)
    class_distance = (q//(M-1))*(M//2)
    require(class_distance >= 10*r and class_len <= q)
    # 2^46 e^(-4.115 X0) + 192 e^(-10 X0) < e^(-4.11 X0)
    require(log_lo(2)+err < 1 and F(5,1000)*r*el > 47)
    # d/8 exp(-D r/d) > exp(-3.89 X0).
    d = 1-F(1,M)
    require(d/8 > F(1,16) and (F(389,100)*el-lu/(2*d))*r > 4)

    # At the boundary, the only live data are a count in {0,1} and
    # the new estimate. Enumerate all 64^3 possible estimate sequences
    # by merging labels with the same continuation and prefix charge.
    periods = ((347500,10), (304997,6), (347500,10))
    require(sum(n+1 for n,_ in periods) == N)

    def group(t):
        return int(t >= 22)+int(t >= 42)

    frontier = Counter({(0,0):1})
    sizes = []
    for j,(n,J) in enumerate(periods):
        assigned = [t for t in range(M) if group(t) == j]
        allowed = [(0,), (0,1), (1,)][j]
        # Count choices on the paying paths after this classification.
        tags = [("law",t) for t in assigned]+[(c,i) for c in allowed for i in range(J)]
        require(len(set(tags)) == len(tags) == K)
        sizes.append(len(tags))
        new = Counter()
        for (c,paid),count in frontier.items():
            consistent = [t for t in range(M) if int(group(t) < j) == c]
            require(consistent)
            for estimate in range(M):
                t = estimate if estimate in consistent else consistent[0]
                take = group(t) == j
                dst = c+int(take)
                tag = ("law",t) if take else (dst,J-1)
                label = tags.index(tag)
                require(label in range(K) and int(group(t) <= j) == dst)
                amount = 0 if take else (n+4)*ledgers[J]["unit"]
                require(2*amount <= Q-3*q)
                new[dst,paid+amount+q] += count
        frontier = new
    require(sum(frontier.values()) == M**3)
    require(all(c == 1 and cost <= Q for c,cost in frontier))
    payments = max(cost for _,cost in frontier)
    return dict(k=k, W=W, p=p, Q=Q, q=q, N=N, r=r, first_max=class_len,
                service_lengths=[n for n,J in periods], potential_differences_percent=gaps,
                sizes=sizes, paths=M**3, peak_bound=payments, reviews=reviews,
                classification_distance=class_distance, service=ledgers,
                exponents=prices[1:], achieved_over_Er_gt=F(411,100),
                law_independent_over_Er_lt=F(389,100))


def balanced_dates():
    """Two possible counts at any public date, even on erroneous paths.
    Use compressed laws only for collecting equivalent prefix transitions.
    """
    layouts = cases = peak = changed = 0
    for k in range(3,13):
        M = 1 << k
        P = 1 << ((k+1)//2)
        for W in range(1,k):
            K = 1 << W
            for J in sorted({1,2,3,P}):
                if K < 2*J:
                    continue
                H = (K-2*J)*P//M
                previous = [0]*M
                ways = {0:1}
                for j in range(1,P+1):
                    current = [(j*H*M+P*t)//(P*M) for t in range(M)]
                    owner = [t for t in range(M) if current[t] > previous[t]]
                    require(len(owner) == H*M//P)
                    counts = sorted(set(current))
                    require(len(counts) <= 2)
                    size = len(owner)+len(counts)*J
                    require(size <= K)
                    peak = max(peak,size)
                    fresh = Counter()
                    require(set(ways) == set(previous))
                    # All candidates with the same pair of counts have
                    # the same effect. A mismatched candidate is replaced
                    # by the first identity at the incoming count c.
                    pairs = Counter(zip(previous, current))
                    for c,prob in ways.items():
                        fallback = current[previous.index(c)]
                        for (old,new),mult in pairs.items():
                            z = new if old == c else fallback
                            require(z-c in (0,1))
                            fresh[z] += mult*prob
                            if old != c:
                                changed += mult
                            cases += mult
                    previous = current
                    ways = fresh
                require(ways == {H:M**P})
                layouts += 1
    return dict(layouts=layouts, choices=cases, corrections=changed, peak_labels=peak)


def graph_prices():
    """Independent exhaustive reduction for (24AF).
    Test the limiting parabola. The exact duration times 4*mesh is
    a+d+2*sqrt(a*d). Floor at 1e-12, without a numerical library.
    Rounding each edge DOWN preserves the two monotonicities.
    """
    from itertools import permutations
    unit = 10**12

    def cost(a, d):
        require(0 <= d <= a)
        return (a+d)*unit + isqrt(4*a*d*unit**2)

    def check(K, mesh, N):
        names = range(K)

        def rows(a):
            for m in range(1, min(K, max(a, 1))+1):
                for ds in combinations(range(1, a), m-1):
                    delta = (0,) + ds + (a,)
                    for dest in permutations(names, m):
                        yield a, tuple((dest[j], delta[j], cost(a, delta[j+1]))
                                       for j in range(m))

        @lru_cache(None)
        def menu_path(prices):
            prev = (0,) + prices
            table = (0,)*len(prices)
            for _ in range(N):
                table = tuple(max(table[j]+cost(a, a-prev[j])
                                  for j in range(i+1))
                              for i, a in enumerate(prices))
            return table[-1]

        menu = min(menu_path(q+(mesh,)) for i in range(min(K, mesh))
                   for q in combinations(range(1,mesh),i))
        configs = passed = witnesses = 0
        best = (N+1)*4*mesh*unit
        other = [z for a in range(mesh+1) for z in rows(a)]
        for graph in product(rows(mesh), *([other]*(K-1))):
            configs += 1
            # The price requirement and the cost test are independent DPs.
            need = [mesh]+[0]*(K-1)
            future = [0]*K
            for _ in range(N):
                if any(x > row[0] for x,row in zip(need,graph)):
                    break
                later = [0]*K
                past = []
                for u, (_, links) in enumerate(graph):
                    past.append(max(t+future[v] for v, _, t in links))
                    for v, d, t in links:
                        later[v] = max(later[v], need[u]-d)
                need, future = later, past
            else:
                passed += 1
                best = min(best, future[0])
                if K <= N:
                    # Independent all-pairs closure proves the distance test.
                    dist = [[0 if i == j else mesh for j in names] for i in names]
                    for i, (_, links) in enumerate(graph):
                        for v, d, t in links:
                            dist[i][v] = min(dist[i][v], d)
                    for middle in names:
                        for row in dist:
                            for v in names:
                                row[v] = min(row[v],row[middle]+dist[middle][v])
                    prices = [mesh-d for d in dist[0]]
                    require(all(price <= graph[i][0]
                                for i, price in enumerate(prices)))
                    graded = tuple(sorted(set(prices)-{0}))
                    require(menu_path(graded) <= future[0])
                    witnesses += 1
        require((K > N or best == menu) and best <= menu)
        # The exact lower bound 1/alpha_N for the parabola.
        alpha = F(1)
        for _ in range(1, N):
            alpha *= 1-alpha/4
        require((best+N)*alpha >= 4*unit*mesh)
        return dict(mesh=mesh, K=K, N=N, tested=configs, passed=passed,
                    reductions=witnesses, menu_floor=menu, graph_floor=best,
                    denominator=4*unit*mesh)

    return [check(*x) for x in [(2,16,2),(2,16,5),(3,3,2),(3,3,4),(4,2,4)]]


def grid_digit_stress():
    """(52g-h). XOR all physical slot masks in the grid, then
    integrate a two-use gate circuit, including rejected checks.
    The last part tests alignment, signed columns and outer weights.
    """
    @lru_cache(None)
    def make_grid(axes):
        u = len(axes)
        shape = list(product(*(range(n) for n in reversed(axes))))
        pts = [v[::-1] for v in shape]
        masks = [[0]*n for n in axes]
        first = []
        odd = []
        total = 0
        for v in pts:
            f = o = 0
            for subset in range(1 << u):
                both = 3 << total
                f |= 1 << total
                if subset.bit_count() % 2:
                    o |= both
                for i,z in enumerate(v):
                    if subset & (1 << i):
                        masks[i][z] |= both
                total += 2
            first.append(f)
            odd.append(o)
        stride = 1
        for i,n in enumerate(axes):
            for z in range(n):
                masks[i][z] |= ((1 << ((stride-1)*z))-1) << total
            total += (stride-1)*(n-1)
            stride *= n
        words = []
        for j,v in enumerate(pts):
            mask = 0
            for i,z in enumerate(v):
                mask ^= masks[i][z]
            words.append((sum(v),mask))
        return words, first, odd, total

    def selector(axes, code):
        _,first,odd,_ = make_grid(axes)
        out = 0
        for j,(f,o) in enumerate(zip(first,odd)):
            out ^= o if code & (1 << j) else f
        return out

    def grid_poly(axes, code):
        words,_,_,_ = make_grid(axes)
        other = selector(axes,code)
        return [z+(mask ^ other).bit_count() for z,mask in words]

    combinations_checked = words_checked = 0
    for axes in [(1,),(2,),(3,),(2,2),(2,3),(3,2),(2,1,3),
                 (2,2,2),(1,2,2,2),(2,3,2)]:
        m = len(make_grid(axes)[0])
        for code in range(1 << m):
            for j,power in enumerate(grid_poly(axes,code)):
                require(power == j+(1 << len(axes))*(m-((code >> j) & 1)))
                words_checked += 1
            combinations_checked += 1

    # Directly condition a one-axis two-cell example. There is only
    # one Z for both of the dependent columns. Check all 16 ordered
    # pairs of selectors at each noise, including equal ones.
    traces = pairs = 0
    for p in (F(1,4), F(1,3), F(2,5)):
        x = 1-2*p
        r, law, _ = calibrated_pair(3,p)
        b = x*r
        kernels = {}
        for left,right in product((1,-1), repeat=2):
            dist = Counter()
            for (s,t),prob in law.items():
                for fresh,mass in [(1,1-p),(-1,p)]:
                    y = left*right*s*t*fresh
                    dist[y,s*left] += prob*mass
            for y in (1,-1):
                require(dist[y,1]+dist[y,-1]==F(1,2))
            # Summing over all retry counts multiplies the accepted
            # kernel by 2, independently of both inputs.
            kernels[left,right] = [(a,2*dist[1,a]) for a in (-1,1)]

        def condition(d,z):
            out = Counter()
            for a,t in d.items():
                for b0,mass in kernels[a,z]:
                    out[b0] += t*mass
            return out
        words,_,_,n = make_grid((2,))
        require(n == 8)
        zero = {-1:F(1,2),1:F(1,2)}
        # Precompute final conditional means by the two column signs.
        tab = {}
        for s,t in product((-1,1),repeat=2):
            # Positive column at position 1. Negative at 0 needs
            # one independent padding slot to have the same weight.
            y = condition(zero,s)
            tab[s,t] = F(0)
            for pad,prob in [(1,1-p),(-1,p)]:
                h = condition(y,-pad*t)
                tab[s,t] += prob*(h[1]-h[-1])
        tags = defaultdict(F)
        for bits in range(1 << n):
            wt = bits.bit_count()
            signs = [(-1)**dot(bits,selector((2,),c)) for c in range(4)]
            raw = zero
            for _,mask in reversed(words):
                raw = condition(raw,(-1)**dot(bits,mask))
            for a,prob in raw.items():
                tags[tuple(a*z for z in signs)] += prob*p**wt*(1-p)**(n-wt)
                traces += 1
        require(sum(tags.values())==1)
        for c,e in product(range(4),repeat=2):
            want = sum(x**j*(((c >> j) & 1)-((e >> j) & 1))
                       for j in range(2))
            got = sum(prob*tab[s[c],s[e]] for s,prob in tags.items())
            require(got == b*b*x**3*(1-x*x)*want)
            pairs += 1

    examples = []
    for p,axes,t,sign in [(F(1,4),(4,4),320,1), (F(3,10),(2,4),200,-1),
                           (F(1,3),(2,4,2),512,1), (F(49,100),(2,2),600,-1)]:
        x = 1-2*p
        d = -(-2//x)
        b = x*calibrated_pair(5,p)[0]
        w = 3*d-1
        u = len(axes)
        m = len(make_grid(axes)[0])
        mul = b**(u+1)*x**(w+(1 << u)*(m-1))*(1-x**(1 << u))
        pad = 0
        need = x**t
        require(mul >= need)
        while mul*x>=need:
            pad += 1
            mul *= x
        require(need<=mul<need/x)
        target = sign*need*F(17,19)
        cur = target/mul
        codes = [0]*(2*d)
        for j in range(m):
            digit = round(cur)
            require(abs(digit)<=d)
            cur = (cur-digit)/x
            for i in range(abs(digit)):
                codes[2*i+int(digit<0)] |= 1 << j
        y = F(0)
        for i,code in enumerate(codes):
            z = b**u * sum(x**e for e in grid_poly(axes,code))
            tap = d+i
            y += (-1)**i*b*x**tap*x**(w-tap+pad)*z
        require(abs(y-target)<=x**(t+m-2))
        examples.append(dict(p=p,t=t,m=m,columns=2*d,pad=pad,verified=t+m-2))

    ledgers = 0
    for u in range(1,13):
        for a in range(1,41):
            H = 1 << a
            t = 16*(1 << u)
            j = 0
            while t < H:
                m = 1 << ((t//(4 << u)).bit_length()-1)
                require(4 <= m and (4 << u)*m<=t<(8 << u)*m)
                require((m-2)*(16 << u) >= t)
                # All stages up to the next dyadic boundary have
                # this same step. Certify the last, tightest ratio.
                limit = min(H,(8 << u)*m)
                count = -((t-limit)//(m-2))
                t += count*(m-2)
                require(t-(m-2)<limit<=t and (m-2)*(16 << u)>=t-(m-2))
                j += count
                ledgers += count
            # ln(e H) >= 1 + a/2.
            require(j <= (64 << u)*(2+a))
    return dict(selectors=combinations_checked, terms=words_checked, paths=traces,
                pairs=pairs, stages=ledgers, outer_examples=examples)


def shorter_parity_stress():
    """(52c-f), conditioned signs, projection and the sparse digit ledger.
    The exact reference groups at large orders test calibration algebra,
    independent of the small nested groups. A scalar is an analytic
    input here, not an assumption of free calls in the controller.
    """

    @lru_cache(None)
    def moment(x, r, t):
        return (x**t-x**(2*r-t))/(1-x**(2*r))

    def walsh(vals):
        a = list(vals)
        d = 1
        while d < len(a):
            for i in range(len(a)):
                if not i & d:
                    a[i],a[i+d] = a[i]+a[i+d],a[i]-a[i+d]
            d *= 2
        return a

    def conditioned(r, p):
        rows = nested_masks(r)
        n = rows[-2].bit_length()
        singles = [1 << j for j in range(n) if (rows[-1] >> j) & 1]
        require(len(singles) == r)
        # Count noise words by their syndromes and individual retained flips.
        # No use of the moment formula in computing this distribution.
        freq = Counter()
        for j in range(n):
            col = sum(((mask >> j) & 1) << i for i,mask in
                      enumerate(rows[:-1]+tuple(singles)))
            freq[col] += 1
        a, b = p.numerator, p.denominator
        dp = {0:1}
        for col,n0 in freq.items():
            twice = b**n0
            even = (twice+(b-2*a)**n0)//2
            fresh = defaultdict(int)
            for name, count in dp.items():
                fresh[name] += count*even
                fresh[name ^ col] += count*(twice-even)
            dp = fresh
        require(sum(dp.values()) == b**n)
        all_bits = (1 << r)-1
        proj = [dp[all_bits | (v << r)] for v in range(1 << r)]
        normalizer = sum(proj)
        x = 1-2*p
        require(F(normalizer,b**n) == (1-x**(1 << r))/(1 << r))
        return [F(z,normalizer) for z in proj]

    paths = updates = moments = count_gates = 0
    for p in (F(1,4),F(1,3),F(2,5),F(49,100)):
        x = 1-2*p
        for r in range(3,8):
            original = conditioned(r,p)
            z = walsh(original)
            whole = len(z)-1
            require(z[-1] == 0 and min(z) >= 0)
            for mask,val in enumerate(z):
                t = mask.bit_count()
                require(abs(val-moment(x,r,t)) <= x**(2*r+t-20))
                moments += 1
            for D in range(r//2+1,r):
                subset = (1 << D)-1
                v = z[subset]/(x*z[subset ^ whole])
                if abs(v)>1:
                    continue
                reduced = [F(0)]*(1 << D)
                # Keep the rejected branch to test its price and normalization.
                rejected = F(0)
                for word,prob in enumerate(original):
                    sign = (-1)**word.bit_count()
                    for side, flip in product((1,-1),repeat=2):
                        wgt = prob*(1+v*side)*(1+x*flip)/4
                        if sign*side*flip<0:
                            reduced[word & subset] += 2*wgt
                        else:
                            rejected += wgt
                        paths += 1
                require(rejected == F(1,2) and sum(reduced)==1)
                actual = walsh(reduced)
                require(actual[-1] == 0)
                for T,u in enumerate(actual):
                    require(u == z[T]-x*v*z[whole ^ T])
                updates += 1
            # Both signs of a two-input gate preserve the inputs exactly.
            for i in (1,2):
                mask = (1 << i)-1
                a, b = z[mask], x*z[mask ^ whole]
                for l1,l2 in product((1,-1),repeat=2):
                    accepted = plus = F(0)
                    for word,prob in enumerate(original):
                        u = (-1)**dot(word,mask)
                        s = (-1)**word.bit_count()*l1*l2
                        accepted += prob*(1+s*x)/2
                        plus += prob*u*l1*(1+s*x)
                    require(accepted == F(1,2) and plus == a*l1+b*l2)
                    count_gates += 1

    # Check all subset sizes with symmetric reference moments.
    reductions = 0
    for r in range(2,45):
        for D in range((r+1)//2, r):
            for x in (F(1,2),F(1,3),F(1,50)):
                v = moment(x,r,D)/moment(x,r,r-D)
                for t in range(D+1):
                    require(moment(x,r,t)-v*moment(x,r,r-t)==moment(x,D,t))
                    reductions += 1

    # Nontrivial large-order starting bounds by translating the check masks.
    # At fixed r an integer polynomial on moments suffices. Compute in
    # columns, avoiding giant raw words at the highest order.
    weights = 0
    for r in range(9,17):
        for choice in range(1 << r):
            ones = used = 0
            for j in reversed(range(r)):
                if (choice >> j) & 1:
                    used = (1 << (r-j))-used
                ones += used
            if choice == 0:
                need = 0
            elif choice in (1 << (r-1), 3 << (r-2)):
                need = 2*r
            elif choice % (1 << (r-3)) == 0:
                need = 4*(r-2)
            else:
                need = 8*(r-3)
            require(ones >= need)
            weights += 1
    ledgers = []
    for x,r in [(F(1,2),128),(F(1,3),120),(F(1,5),128),(F(1,10),160)]:
        D = 49*r//50
        d = -(-2//x)
        j = 2*D-r-3
        a = moment(x,r,1)
        b = x*moment(x,r,r-1)
        a2 = moment(x,r,2)
        b2 = x*moment(x,r,r-2)
        v = moment(x,r,D)/(x*moment(x,r,r-D))
        t0 = ((v+b2)/a2-a**j)/b
        u = list(range(1,3*r//2+1,2))
        slots = [i for i in range(j) if i>=2*d or i%2][:len(u)]
        require(len(slots)==len(u) and all(i<=y for i,y in zip(slots,u)))
        # Horner evaluation of the packed polynomial on a common denominator.
        # x has numerator 1 and u-i is nonnegative.
        m = x.denominator
        coeff = [0]*j
        for i,y in zip(slots,u):
            coeff[i] = -(m**(2*r-y+i))
        A, B = a.numerator, a.denominator
        num = 0
        den = 1
        for c in reversed(coeff):
            num = num*A+c*den
            den *= B
        packed = F(num, m**(2*r)*(den//B))
        diff = t0-packed
        require(abs(diff)<=b*a**(2*d))
        require(abs(t0+x/(1-x*x))<=x**(17*r//10))
        require(0 < v < 1 and b*b*a**d >= x**(3*r))
        ledgers.append(dict(x=x,r=r,D=D,d=d,taps=len(slots),places=j,
                            remaining=j-len(slots)-d))
    return dict(paths=paths,weights=weights,orders=updates,initial_moments=moments,
                gates=count_gates,reference_identities=reductions,
                ledgers=ledgers)


def refresh_block_stress():
    """Tiny literal versions of the corrected-equation operation (59g7).
    Two 4-call roots then a frozen root, W=7. A root uses a direct
    deadline vote and three offset rows. At the second deadline only
    one raw word and one paid direction have crossed the boundary.
    """

    def packet(y, g):
        return (y >> 1) ^ (g*6)

    def closest(word):
        plans = [((x*15) ^ (g*12)) + (((y*15) ^ (g*12)) << 4)
                 for g,x,y in product(range(2), repeat=3)]
        return min(range(8), key=lambda i:(word ^ plans[i]).bit_count()) >> 2

    def kernel(s, w, y):
        require(0 <= s < 128)
        if s < 4:
            return dot(s,w),s
        if s==4:
            return y & 1,8+16*w+y
        require(8<=s<72)
        u,a = divmod(s-8,16)
        g = closest(a+16*y)
        # Recompute rights after short-code decoding. Old outputs do not enter.
        votes = [int(packet(v,g).bit_count()>=2) for v in (a,y)]
        est = min((g,g+2), key=lambda b:
                  int(dot(b,u)!=votes[0])+int(dot(b,w)!=votes[1]))
        return y & 1,est

    cases = corrected = decoded = 0
    rates = []
    for law in range(4):
        raw = fixed = tail = good_mass = 0
        for u,w in product(range(4),repeat=2):
            x,z = dot(law,u),dot(law,w)
            g = law & 1
            for noise in range(256):
                r = law & 1
                y = x*15 ^ r*12 ^ (noise & 15)
                yy = z*15 ^ r*12 ^ (noise >> 4)
                out,s = kernel(4,u,y)
                now,end = kernel(s,w,yy)
                require(s in range(8,72) and end in range(4))
                require(out == (x ^ (noise & 1)))
                require(now == (z ^ ((noise >> 4) & 1)))
                # Independent audit with the actual block coordinates.
                genied = packet(y,g).bit_count()>=2
                nextgen = packet(yy,g).bit_count()>=2
                require(genied == bool(x ^ (((noise>>1)&7).bit_count()>=2)))
                require(nextgen == bool(z ^ ((noise>>5).bit_count()>=2)))
                if end & 1 == g:
                    decoded += 1
                    if (u|w)&2 and genied == x and nextgen == z:
                        require(end == law)
                        corrected += out!=x
                weight = 3**(8-noise.bit_count())
                raw += weight*(out!=x)
                fixed += weight*(genied!=x)
                good_mass += weight*((out!=x) and (genied==x) and end==law)
                tail += weight*sum(kernel(end,i,0)[0]!=dot(i,law)
                                   for i in range(4))
                cases += 1
        den = 16*4**8
        require(F(raw,den)==F(1,4) and F(fixed,den)==F(5,32))
        require(good_mass > 0)
        rates.append(dict(law=law,corrected_and_learned=F(good_mass,den),
                          final=F(tail,4*den)))
    return dict(k=2,W=7,Q=8,q=4,N=3,p=F(1,4),cases=cases,
                prefix_right=decoded,first_repaired_with_rank=corrected,
                first=F(1,4),genie=F(5,32),laws=rates)


def late_block_stress():
    """Exact integer capacity-unit ledgers for the variable blocks.
    Deliberately test early stops, exhaustion and nonconstant true scores.
    No claim that the particular score sequences are BSC realizations.
    """
    walks = blocks = premature = fills = 0
    for logF,z_shift,invC in product((59,68), (22,26), (8,64)):
        for scale,ratio in ((1,2),(1,5),(2,8)):
            f,z = 1 << logF, 1 << z_shift
            rc,J0 = scale*f,ratio*f
            L = J0*z
            S = f+J0-2*rc
            k,T,W = L-S, L*invC, z*rc*rc
            h = z*invC
            J,E = J0-1, 2*rc-f//16
            require(W>=k and 2*rc<=J0 and S-J0 < f//8)
            n0 = (J-E)*(z-1)-f//16
            goal = J*(z-1)-f//4
            b = f//10000
            y = z//64
            require(0 < n0 < goal < k and k-goal <= E-f//2)
            u = b*(z-1)
            total = (goal-n0+u-1)//u
            require(total*(y+2*z)*1024 <= f)
            require(J*h<=T and (2*b)*(z-1)-f//512 > u+y)
            require(n0+J-E+y < (J-E)*z-f//1024)
            require(goal-n0+E+total*(y+2*z) < E*z-f//512)

            def fits(i, t, cols):
                require(i+t<=E and cols <= (E-i)*z+i+z)
                r = min(i,cols//2)
                require(r*(cols-r)+t*cols+16*(T+k) <= W)

            for event in ('on_score','vary_score','early','timeout'):
                walks += 1
                i = 0
                todo = goal-n0
                score = 0
                got = n0
                for j in range(total):
                    v = min(todo,u)
                    hard = min(2*b,E-i)
                    fits(i,hard,k-got)
                    if event=='timeout':
                        require(i+hard<=E and (J-E+i+hard)*h<=T)
                        premature += 1
                        break
                    # First root of a variable block can differ by +/-z/2.
                    bonus = (1-2*(j&1))*(z//2) if event=='vary_score' else 0
                    length = 1 if event=='early' else (v+y-bonus+z-2)//(z-1)
                    require(0 < length <= hard)
                    credited = length*z+bonus
                    if event!='early':
                        require(credited>=v+length+y)
                        require(length==1 or credited-z<v+length-1+y)
                    require(credited <= v+length+y+2*z)
                    score += credited
                    i += length
                    require(abs(score-i*z)*1024<=f)
                    todo -= v
                    got += v
                    blocks += 1
                else:
                    require(todo==0 and i<=E)
                    fits(i,0,k-got)
                    fits(E,0,k-got)
                    fills += int(i<E)
    return dict(walks=walks,closed=blocks,failed=premature,filled=fills)


def block_exponent_game(k,s,m,j,cap,n,price,canonical=True):
    """Integer (12cy), at d=2 and i(v)=v^2. Units of 1/(m*j^2).
    n=0 denotes the long rule. price is the integer terminal log weight.
    The score vector here omits common subtractions.
    """
    require(k in (1,2) and 1<=cap<=m and (not n or 1<=n<=4*s))
    M = 1<<k
    neg = -10*(m*j*j+price+1)
    sides = tuple(tuple(tuple(t for t in range(M) if dot(w,t)==b)
                        for b in (0,1)) for w in range(M))
    moves = tuple(tuple((tuple((1-2*dot(u,t))*2*a*j for t in range(M)),j*j+a*a)
                        for a in range(-j,j+1)) for u in range(M))

    def choose(x,cont):
        return min(max(cont(tuple(a+b for a,b in zip(x,delta)))-cost
                       for delta,cost in options) for options in moves)

    def second(x):
        return sorted(x)[-2]

    def pair(x):
        return tuple(sorted(x)) if canonical else x

    def oriented(x,w):
        if not canonical or not w:
            return (pair(x) if not w else x),w
        # For k<=2 every permutation of the hypotheses is affine.
        # Canonicalize the halves separately, w'=1.
        a,b = sorted(tuple(sorted(x[t] for t in half)) for half in sides[w])
        y = tuple(v for z in zip(a,b) for v in z)
        return y,1

    @lru_cache(None)
    def finish(x,r):
        if not r:
            return price+second(x)
        return choose(x,lambda y:finish(pair(y),r-1))

    @lru_cache(None)
    def start(x,r,a):
        switch = neg if n else max(second(x),finish(x,r))
        if not a:
            return switch
        regular = max(date(*oriented(x,w),r,a,min(cap,r)) for w in range(M))
        return regular if n else min(switch,regular)

    @lru_cache(None)
    def date(x,w,r,a,left):
        cur = min(max((x[t] for t in half),default=neg) for half in sides[w])
        stop = max(cur,start(pair(x),r,a-1))
        if not left:
            return stop
        pay = choose(x,lambda y:date(*oriented(y,w),r-1,a,left-1))
        return min(stop,pay)

    value = start((0,)*M,m,n or s)
    size = sum(f.cache_info().currsize for f in (finish,start,date))
    for f in (finish,start,date):
        f.cache_clear()
    return F(price-value,m*j*j),size


def block_exponent_stress():
    # Compare literal labelings with canonical states in the weak-noise game.
    # A zero n asks for the long horizon version.
    sizes = []
    comparisons = 0
    for m in range(1,5):
        for cap in range(1,m+1):
            for j,n,price in [(1,2,0),(1,0,1)]:
                args = (2,2,m,j,cap,n,price)
                a,r = block_exponent_game(*args)
                b,t = block_exponent_game(*args,canonical=False)
                require(a==b and r<=t)
                sizes += [r,t]
                comparisons += 1

    binary = 0
    for m in (4,5,6):
        for j in (1,2):
            for cap in range((m+1)//2,m+1):
                for n,price in [(2,0),(0,1),(0,3),(0,m*j*j)]:
                    gamma,count = block_exponent_game(1,2,m,j,cap,n,price)
                    require(gamma==min(1,F(cap,m)+F(price,m*j*j)))
                    binary += 1

    rows = []
    for m,j,n,price in ((4,1,2,0),(4,2,2,0),(4,3,2,0),(6,2,2,0),(5,2,0,6)):
        vals = []
        for cap in range((m+1)//2,m+1):
            v,count = block_exponent_game(2,2,m,j,cap,n,price)
            vals.append(v)
        require(vals==sorted(vals))
        rows.append(dict(m=m,J=j,dates=n or "finish",weight=price,values=vals))
    require(rows[1]['values']==[F(1,2),F(5,8),F(11,16)])
    require(rows[3]['values']==[F(1,2),F(2,3),F(3,4),F(19,24)])

    # Durations in the comparison proof. For all regular cap and total
    # patterns track (used single slots, used blocks, skipped slots).
    cut = 0
    for T in range(4,15):
        for m in range(4,T+1):
            d = T//m
            z = (T+m-1)//m
            for h in range((T+1)//2,T+1):
                cap = m*h//T
                old = {(0,0,0)}
                for n in range(1,6):
                    new = set()
                    for a,b,r in old:
                        for paid in range(min(h,T-a)+1):
                            consumed = min(cap,m-b,(paid+d-1)//d)
                            rest = max(0,paid-d*consumed)
                            y = (a+paid,b+consumed,r+rest)
                            require(y[2]<=m+n*z)
                            last = T-y[0]
                            omitted = max(0,last-d*(m-y[1]))
                            require(y[2]+omitted<=m+(n+1)*z)
                            cut += 1
                            new.add(y)
                    old = new
    return dict(s=2,binary=binary,comparisons=comparisons,
                states=sum(sizes),caps=cut,weak_limit=rows)


def release_certificate():
    """Twenty-bit two-date controller (12dh). Exact inequalities on
    log risks and legal symbols, including balanced rounding.
    """
    T,h,N,k,W,H,step = 100000,60000,1000,2,20,8000,1040
    e = F(1,10**20)
    require(64*F(1,3)**43/43*F(9,8)<e)
    lam = log_lo(3)
    E = log_lo(F(4,3))/2
    b = log_lo(F(501,500))
    rem = (lam+e)/2*((log_lo(18)+e)/(3*b)+4*(b+e)*T/3)
    f = E-(lam+e)**2/72
    # Divide excess cost by d*e_h/N, using the finite even tie bound.
    first = (E+e)*h-H*lam+log_lo(2*(h+1))+e
    late = ((E+e)*h-f*T+rem+(lam+e)*(F(H,3)+F(step,2))
            +log_lo(F(4*N*(h+1),3))+e)
    # The two individual terms are each smaller than 10^-63/2.
    require(first < -146 and late < -146)
    require(63*(log_lo(10)+e)+log_lo(2)+e<146)
    require(h-H==50*step and 0<T-h<=h)
    codes = 101**3+5
    require(codes<=1<<W)
    valid = 0
    for n in range(1,101**3+1):
        z,x = divmod(n-1,101)
        z,y = divmod(z,101)
        v = (x-50,y-50,z-50)
        require(1+sum((a+50)*101**i for i,a in enumerate(v))==n)
        valid += int(abs(sum(v))<=50)
    # The largest spread between an upward and a downward rounding
    # is step-r_up+r_down with r_down<=r_up. Check every remainder pair.
    margins = 0
    for up in range(step):
        for down in range(up+1):
            require(0<=step-up+down<=step)
            margins += 1
    # Exhaust the whole rounding algorithm on small residue moduli.
    quads = 0
    for unit in range(1,25):
        for x,y,z in product(range(unit),repeat=3):
            res = (x,y,z,(-x-y-z)%unit)
            up = sorted(range(4),key=lambda i:(-res[i],i))[:sum(res)//unit]
            err = [unit*int(i in up)-res[i] for i in range(4)]
            require(sum(err)==0 and max(err)-min(err)<=unit)
            require(all(res[i] for i in up))
            quads += 1
    return dict(k=k,N=N,Q=T,q=h,W=W,p=F(1,4),step=step,stop=H,
                total_labels=codes,zero_sum=valid,remainder_pairs=margins,
                residue_vectors=quads,log_first_below=-146,log_late_below=-146,
                relative_error_below=F(1,10**63))


def initial_bias_stress():
    """(53e). Check the fourth-moment step against the full Bayesian
    update, without generating the children via the Walsh formula.
    """
    tested = zeros = 0
    for k,r in ((1,7),(2,4),(3,2)):
        M = 1<<k
        H = [tuple(1-2*dot(t,u) for t in range(M)) for u in range(M)]

        def moments(p):
            total = sum(p)
            return tuple(F(sum(x*y for x,y in zip(p,row)),total) for row in H)

        for prob in product(range(r),repeat=M):
            if not any(prob):
                continue
            m = moments(prob)
            fourth = sum(x**4 for x in m[1:])
            for delta in (F(1,2),F(1,5),F(1,128)):
                for u in range(M):
                    new = 0
                    for y in (-1,1):
                        posterior = [a*(1+y*delta*b) for a,b in zip(prob,H[u])]
                        p = sum(posterior)/(2*sum(prob))
                        require(2*p==1+y*delta*m[u])
                        mu = moments(posterior)
                        for v in range(M):
                            require(2*p*mu[v]==m[v]+y*delta*m[v^u])
                        new += p*sum(x**4 for x in mu[1:])
                    t = abs(m[u])
                    factor = (1+2*delta*(1+t))**2*(1+t)**2/(1-(delta*t)**2)
                    require(6*factor<=6+1024*(delta+t))
                    require(fourth<=new<=fourth*(1+6*delta**2*factor)
                            +6*delta**2*(t+2*delta)**2)
                    zeros += int(not u)
                    tested += 1
    # Finite example in (53g). The square root term uses sqrt(8)<3.
    delta = F(1,2**64)
    cap = 48+1024*(8*delta+3*F(1,2**32))
    require(cap<71*log_lo(2))
    bound = 2*delta+4**4*2**71*(24+8)*delta**2
    require(bound<F(1,2**40))
    return dict(posterior_steps=tested,zero_calls=zeros,delta=delta,
                entropy_at_most=delta**2,scaled_calls=8,
                any_quarter_bias_below=F(1,2**40))


def mixed_stop_stress():
    """(59g9). Adaptive logical trace and its arbitrary prefixes.
    First reply is the pilot. Each projected check is a triple
    of the target plus two fresh masks, with the last mask forced.
    Use the second check only if the first disagrees with the pilot.
    """
    a,b = 13,12
    den = a*a+b*b
    delta = F(a*a-b*b,den)
    require(delta==F(25,313))
    # At each even time direct raw path counts for a barrier of two.
    live = {(0,()):1}
    durations = pairs = 0
    for j in range(1,23):
        after = Counter()
        for (v,word),m in live.items():
            for t,w in ((v+1,a),(v-1,b)):
                if abs(t)==2:
                    after[0,word+(int(t<0),)] += m*w
                else:
                    after[t,word] += m*w
        live = after
        require(sum(live.values())==(a+b)**j)
        # Discard the incomplete last observation. The conditional law
        # of all completed logical signs is still a product BSC.
        counts = Counter()
        for (_,word),m in live.items():
            counts[word] += m
        total = Counter()
        for word,m in counts.items():
            total[len(word)] += m
        for word,m in counts.items():
            l = len(word)
            require(m*den**l==total[l]*b**(2*sum(word))*a**(2*(l-sum(word))))
            pairs += 1
        durations += 1

    limit = 1+2*delta**4+delta**6
    # k=2. C_delta >= delta^2/2 bits.
    require(limit <= (1+delta**2/128)**7)
    prefix = options = branches = 0
    peak = F(0)
    for l in range(1,8):
        for true in product((0,1),repeat=l):
            check2 = l>=4 and (sum(true[:4])%2==1)
            # Differences in free row bits for a fixed competing word
            # average over the installed-design ensemble. Include both
            # formal target bit differences even on interrupted traces.
            free = [i for i in range(l) if i not in (0,3) and (i!=6 or not check2)]
            like = 0
            for assignment in product((0,1),repeat=len(free)+1):
                dif = [0]*l
                dif[0] = assignment[0]
                for i,d in zip(free,assignment[1:]):
                    dif[i] = d
                if l>=4:
                    dif[3] = sum(dif[:3])%2
                if check2 and l==7:
                    dif[6] = (dif[0]+dif[4]+dif[5])%2
                alt = tuple(y^d for y,d in zip(true,dif))
                if l>=4:
                    require(bool(sum(alt[:4])%2)==check2)
                    branches += 1
                like += a**(2*(l-sum(alt)))*b**(2*sum(alt))
                options += 1
            ratio = F(like*2**l,den**l * 2**(len(free)+1))
            require(ratio<=limit)
            peak = max(peak,ratio)
            prefix += 1

    # Capacity-unit block arithmetic. Synthetic deterministic score
    # paths, including a block straddling the first retained equation.
    walks = crossings = blocks = 0
    for shift,zshift in ((55,15),(66,24)):
        f,z = 2**shift,2**zshift
        for u,v in [(1,3),(2,5)]:
            rc,j0 = u*f,v*f
            L,W = z*j0,z*rc**2
            k = L-(f+j0-2*rc)
            j,e = j0-1, 2*rc-f//16
            batch = f//10000
            y = z//64
            goal = j*(z-1)-f//4
            per = batch*(z-1)
            l = (goal+per-1)//per
            require(l*1024*(y+3*z)<=f and 0<k-goal<=e-f//2)
            # Logical inverse capacity, independent of raw bias.
            rate = (L//f)*(1<<18)
            overhead = 2*batch*(3*z*rate+1)+128*(k+batch*k.bit_length())
            require((1<<160)*L>W)
            for offset in (0,1):
                i = got = score = 0
                walks += 1
                for t in range(l):
                    size = min(per,goal-got)
                    bonus = (1-2*(t&1))*offset*(z//2)
                    length = (size+y-bonus+z-2)//(z-1)
                    require(0<length<=2*batch and i+length<=j)
                    cols = k-got
                    earlier = max(0,i-(j-e))
                    open_rows = max(0,min(2*batch,j-i)-max(0,j-e-i))
                    if earlier:
                        require(cols <= (e-earlier)*z+earlier+z)
                    elif open_rows:
                        require(cols <= (e+2*batch)*z+z)
                    r = min(earlier,cols//2)
                    require(r*(cols-r)+open_rows*cols+overhead<=W)
                    crossings += int(i<j-e<i+length)
                    i += length
                    got += size
                    score += length*z+bonus
                    require(abs(score-i*z)*1024<=f)
                    require(got+f//512>=i*(z-1))
                    blocks += 1
                require(got==goal)
    require(crossings)
    return dict(raw_bias=F(1,25),logical_bias=delta,
                discarded_tail_lengths=durations,stopped_sign_tapes=pairs,
                prefix_tapes=prefix,competitors=options,second_branches=branches,
                peak_density=peak,upper=limit,walks=walks,straddled=crossings,
                variable_blocks=blocks)


def interval_two_tests(m, J, cap, labels=2):
    """Exact (24BL) in the formal fair limit. Return integer units of 1/(m J^2)."""
    d = 2*J-1
    require(1<=J and 0<=cap<=m and labels>=1)

    def square(i, z):
        if not i:
            require(z==0)
            return 0
        a, r = divmod(z, i)
        return i*a*a+r*(2*a+1)

    price = [square(i,(d*i+1)//2) for i in range(m+1)]
    if 2*cap<=m:
        return price[cap], (cap,)

    def cross(i,b):
        lo,hi = 0,i*d//2
        while lo<hi:
            z = (lo+hi)//2
            if square(i,i*d-z)>=square(i,z)+b:
                lo = z+1
            else:
                hi = z
        return min(max(square(i,i*d-z),square(i,z)+b)
                   for z in (lo,max(0,lo-1)))

    # Append a new latest review. Rows remember a maximizing predecessor.
    paths = {i:(price[m-i],(i,)) for i in range(m-cap,cap+1)}
    answer = max((min(x,price[i]),schedule)
                 for i,(x,schedule) in paths.items())
    for _ in range(1,labels):
        nxt = {}
        for j in range(m-cap,cap+1):
            lst = [(min(x,cross(i,price[m-j])),schedule+(j,))
                   for i,(x,schedule) in paths.items() if i<j]
            if lst:
                nxt[j] = max(lst)
                answer = max(answer,(min(nxt[j][0],price[j]),nxt[j][1]))
        paths = nxt
    return answer


def small_interval_optimum(m, J, cap, threshold):
    """Independent feasibility search in (24BK) at k=2 W=1, N=2 cold public.
    Quantify over both branches' directions and all addresses, including zero.
    Unit 1/(m J^2). Treat last-date per-law costs as a four-entry vector.
    """
    M,d = 4,2*J-1
    # Each choice of address produces one cost vector per adverse interval.
    rows = tuple(tuple(tuple((a if dot(u,t) else d-a)**2 for t in range(M))
                       for a in range(d+1)) for u in range(M))

    def wins(x,w,y):
        return any(all(x[t]>=y for t in range(M) if dot(w,t)!=b)
                   for b in (0,1))

    def branches(x,u):
        return (tuple(min(threshold,a+b) for a,b in zip(x,inc))
                for inc in rows[u])

    @lru_cache(None)
    def last(w,r,x):
        if wins(x,w,threshold):
            return True
        if not r:
            return False
        return any(all(last(w,r-1,x1) for x1 in branches(x,u)) for u in range(M))

    # Last-date feasible entry vectors form an upper set, invariant under
    # the full permutation group on four laws (AGL(2,2)). Find its minima
    # by testing the sorted representatives and then expand permutations.
    def minimal(r):
        from itertools import permutations
        good = []
        for x in combinations_with_replacement(range(threshold+1),M):
            if any(all(a>=b for a,b in zip(x,y)) for y in good):
                continue
            if all(last(w,r,x) for w in range(1,M)):
                good.append(x)
        return sorted({y for x in good for y in permutations(x)})

    tables = [minimal(r) for r in range(cap+1)]
    for v in range(cap+1):
        for u in range(v,cap+1):
            # Even impossible labels may be assigned zero capacity.
            for lower in product(tables[v],tables[u]):
                @lru_cache(None)
                def first(i,x):
                    # Test every direction with the SAME lower pair.
                    if wins(x,w,threshold) and any(
                            i+r<=m and all(a>=b for a,b in zip(x,lo))
                            for r,lo in zip((v,u),lower)):
                        return True
                    if i==cap:
                        return False
                    return any(all(first(i+1,x1) for x1 in branches(x,a))
                               for a in range(M))

                for w in range(M):
                    first.cache_clear()
                    if not first(0,(0,)*M):
                        break
                else:
                    first.cache_clear()
                    last.cache_clear()
                    return True
                first.cache_clear()
    last.cache_clear()
    return False


def interval_price_stress():
    """Independent checks for (24BA-BL). No noisy samples in the interval game."""
    tiny = []
    for m,j,cap in [(4,1,2),(5,1,4),(5,2,3),(6,2,4),(7,2,6),(4,3,3)]:
        a,steps = interval_two_tests(m,j,cap)
        require(small_interval_optimum(m,j,cap,a))
        require(not small_interval_optimum(m,j,cap,a+1))
        tiny.append([m,j,cap,a,steps])
    a,steps = interval_two_tests(41,1<<20,41)
    g = F(a,41<<40)
    require(g==F(13743882240007,22539988369408) and steps==(16,25))
    require(0<F(25,41)-g<F(6,10**7))

    # All ordered costs for the rank rule, with ties and zero gaps.
    # The external path tracks the first rank only for checking.
    def update(label,prices,accept):
        require(0<=label<4 and len(prices)==4)
        if not accept:
            return label
        return max(range(label,4),key=lambda i:prices[i])

    transitions = 0
    for prices in product(range(3),repeat=4):
        for entry in range(4):
            label = update(entry,prices,True)
            require(entry<=label<4 and prices[label]==max(prices[entry:]))
            require(update(label,prices,True)==label)
            for wrong in product(range(3),repeat=4):
                bad = update(label,wrong,True)
                require(label<=bad<4 and update(bad,prices,False)==bad)
                transitions += 1

    # Check the full 12-call classification trial under each fixed law.
    # y=12E, at p=1/4 both log-likelihood tests require margin 2.
    # Use direction 1. One trial per nonzero mask, plus one dummy.
    E = log_lo(F(4,3))/2
    lo = log_lo(3)
    tol = F(1,10**18)
    require(lo+tol<12*E<12*(E+tol)<2*lo)
    counts = []
    for theta in range(8):
        result = Counter()
        for noise in range(1<<12):
            def vote(n):
                return n-2*(noise % (1<<n)).bit_count()
            weight = 3**(12-noise.bit_count())
            if abs(vote(4))<2:
                accepted = None
                err = vote(12)
            else:
                err = vote(4)
                out = [dot(u,theta)^((noise>>(u+3))&1) for u in range(1,8)]
                scores = sorted((sum(dot(u,t)!=out[u-1] for u in range(1,8)),t)
                                for t in range(8))
                accepted = scores[0][1] if scores[1][0]-scores[0][0]>=2 else None
            result['right' if accepted==theta else
                   'none' if accepted is None else 'wrong'] += weight
            result['double_loss'] += weight*(2*(err<0)+(err==0))
        a,b,c = (F(result[s],4**12) for s in ('right','wrong','none'))
        risk = F(result['double_loss'],2*4**12)
        require(a+b+c==1 and a*b*c>0)
        require(risk<=2*F(3,4)**6 and b<=7*F(3,4)**6)
        counts.append((a,b,c,risk))
    require(len(set(counts))==1)

    # Nonasymptotic constant check for the 2000-date refresh at k=6.
    y,M = 10000,64
    m = y//E
    require(m==y//(E+tol))
    t = m//3
    v = ((m-t)//(M-1))*(M//2)
    for length in (t,v):
        require(length*lo/2>=F(6,5)*y)
        require((F(y,5)**2)/(2*m*(lo+tol)**2)>=F(y,500))
    require(log_lo(M)+tol<F(y,1000))

    # Test exact slack restoration on the fair-limit parabolas. Use
    # integer degrees and rational erasures to avoid square roots.
    repairs = 0
    for scale in (4,8,16,32):
        for u in range(-scale,scale+1):
            for w in range(u,scale+1):
                d0,d1 = (scale-u)**2,(scale-w)**2
                change = (scale+w)**2-(scale+u)**2
                require(d0>=d1 and (w-u)**2<=2*(d0-d1))
                require(change*change<=32*scale**2*(d0-d1))
                repairs += 1
    # Rounding with a common offset. A rank maximum commutes with rounding.
    table = 0
    for h in (4,6,10):
        gamma = F(1,h*h)
        grid = [F(2*i+1,2*h) for i in range(h)]
        values = [(v,F(sum(v>t for t in grid),h)) for v in
                  (F(s,2*h*h) for s in range(2*h*h+1))
                  if all(abs(v-t)>gamma for t in grid)]
        for x,a in values:
            for y0,b in values:
                for wrong in (0,1):
                    raw = max(x*wrong,x-y0)
                    new = max(a*wrong,a-b)
                    require(new<=raw+F(2,h) and (not new or raw>=2*gamma))
                    table += 1
    return dict(grids_m_J_cap_value_reviews=tiny, high_resolution=g,
                high_reviews=steps, four_label_rank_paths=transitions,
                toy_right_wrong_none_error=counts[0], trial_paths=8*2**12,
                classification_calls=m, direct_count=t, differing_count=v,
                erased_cost_pairs=repairs, price_tests=table)


def schedule_word_stress():
    """(24BO) Numerical test of conversion only, not the comparison theorem.
    Two labels, three transfer letters, and a binary break indicator.
    The last step always merges to one label. Unit denominator D=1.
    """
    A,U = 2000,4096
    letters = (((3,1),(5,None)), ((None,4),(0,2)), ((2,0),(None,1)))
    starts = (0,1)
    total = failures = paths = 0
    best = {}
    for n in range(1,6):
        top = F(0)
        value = U
        for w in product(range(6),repeat=n-1):
            # End at a common terminal with costs 1 or 3.
            matrices = []
            for kind in w:
                orig = letters[kind%3]
                if kind>=3:
                    # A leaf naming rank j permits every higher rank.
                    mat = tuple((r[0],max(v for v in r if v is not None))
                                for r in orig)
                    require(all(t[0]==r[0] and t[1] is not None
                                for t,r in zip(mat,orig)))
                else:
                    mat = orig
                matrices.append(mat)
            matrices.append(((1,None),(3,None)))
            surcharge = [A*(i==0)+A*(i<n-1 and w[i]>=3) for i in range(n)]
            mx = -1
            for labels in product(starts,repeat=n):
                spent = sum(surcharge)
                for mat,s,t in zip(matrices,labels,labels[1:]+(0,)):
                    if mat[s][t] is None:
                        failures += 1
                        break
                    spent += mat[s][t]
                else:
                    mx = max(mx,spent)
                    paths += 1
            dist = [0,0]
            for M,extra in zip(matrices,surcharge):
                dist = [min((dist[s]+U-M[s][t]-extra for s in starts
                             if M[s][t] is not None),default=U*(n+1))
                        for t in starts]
            require(mx>0 and mx+dist[0]==n*U)
            value = min(value,F(mx,n))
            top = max(top,F(dist[0],n))
            total += 1
        require(value+top==U)
        best[str(n)] = value
    return dict(valid_words=total, complete_paths=paths, forbidden=failures,
                smallest_mean=best, weight_ceiling=U)


def main():
    require(sys.argv[1:] in ([], ["--check"]), "usage: python audit.py [--check]")
    book = fixtures()
    checks = 0
    for c in book["one_bit"] + book["spare"] + [
            book["one_call"], book["global_cold"], book["credits"]]:
        bounds(c["k"], c["N"], c["Q"], c["q"], c["p"], c["worst"], c["W"])
        checks += 1
    artifact = dict(fixed_law_replay=book, bounded_width_checks=checks,
                    five_call_switch=five_call_switch(),
                    endpoint_switches=switch_stress(),
                    two_root=one_bit_bayes(), exact_dp=dp_audit(),
                    deterministic_optima=deterministic_two_roots(),
                    two_root_minimax=[two_root_controller(p) for p in
                                      (F(1, 4), F(1, 3), F(49, 100))],
                    spectra=two_call_spectra(), quadratic=quadratic_check(),
                    rigidity=[two_root_rigidity(p) for p in
                              (F(1, 4), F(1, 3), F(49, 100))],
                    stationary_optimum=[stationary_two_root(p) for p in
                                        (F(1, 4), F(1, 3), F(49, 100))],
                    public_layers=transition_stress(), occupation=occupation_stress(),
                    grouped_jumps=grouped_jump_stress(),
                    rotation=rotation_stress(), walk=walk_stress(),
                    guard=guard_stress(), sequential=envelope_checks(),
                    mixed_frames=mixed_frame_stress(), nested=nested_stress(),
                    complementary=complementary_stress(),
                    bisection=ancestry_stress(),
                    long_segments=long_segment_stress(),
                    posterior_grid=posterior_grid_stress(),
                    rounding=rounding_stress(), area=area_stress(),
                    derivative=derivative_stress(),
                    retries=retry_stress(), retry_ledger=retry_ledger(),
                    balances=balance_stress(), cycles=cycle_obstruction_stress(),
                    public_schedule=capacity_schedule_stress(),
                    sparse_ledger=stage_ledger(), geometry=partition_stress(),
                    lattice=lattice_stress(), spectral_dual=spectral_certificate(),
                    eight_laws=eight_law_witness(), sixteen_laws=sixteen_witness(),
                    compressed=compressed_menu_stress(), erasures=erasure_stress(),
                    production_reserve=reserve_stress(),
                    owner_tests=owner_stress(),
                    normal_two_roots=normal_two_root_stress(),
                    normal_stopping=stopping_grid(),
                    noisy_rank=noisy_rank_stress(),
                    systematic=systematic_stress(),
                    second_payments=second_payment_stress(),
                    capped_tape=cap_shell_stress(),
                    last_local_cap=last_cap_stress(),
                    suffix_switch=suffix_switch_stress(),
                    fixed_deadlines=deadline_lists(),
                    rotation_prices=rotation_price_check(),
                    public_tails=tail_expense_stress(),
                    feedback_scores=feedback_score_stress(),
                    three_messages=three_message_test(),
                    macro_game=block_exponent_stress(),
                    first_release=release_certificate(),
                    acquisition_moments=initial_bias_stress(),
                    mixed_stops=mixed_stop_stress(),
                    calendar_path=calendar_path_stress(),
                    balanced_dates=balanced_dates(),
                    graph_prices=graph_prices(),
                    public_exponent=interval_price_stress(),
                    schedule_words=schedule_word_stress(),
                    shorter_parities=shorter_parity_stress(),
                    grid_digits=grid_digit_stress(),
                    refresh_block=refresh_block_stress(),
                    late_blocks=late_block_stress(),
                    horizon=dict(contact=transition_constant(),
                                 weighted=weighted_normal_certificate(),
                                 switched=provisional_stress(),
                                 stopped_tape=stopped_tape_stress(),
                                 pair_schedule=pair_label_stress()),
                    displaced_owners=displaced_owner_stress(),
                    formal_rows=nuisance_stress(), streaming=streaming_stress(),
                    calibrated=calibrated_stress(), direction_cut=direction_cut_stress(),
                    cut_schedules=cut_schedule_stress(), echelon=echelon_stress(),
                    window_ledgers=window_schedule_stress(),
                    lines=field_line_stress(), projection=projection_stress(),
                    conditional_paths=conditional_path_stress(),
                    sequential_cuts=sequential_cut_stress(),
                    public_powers=public_powers(), survival=transient_stress(),
                    rectangles=rectangle_stress(), stages=staged_sign_stress(),
                    rounded_votes=rounded_vote_stress(),
                    public_integer=public_integer_stress(),
                    public_noisy=noisy_public_stress(),
                    calendar=calendar_stress(),
                    list_feedback=list_feedback_stress(),
                    short_retries=short_retry_stress(),
                    relative_sensitivity=sensitivity_stress(),
                    block_summaries=block_summary_stress(),
                    two_scores=two_score_stress(),
                    full_vote=full_vote_stress(),
                    binary_clock=binary_clock_stress(),
                    startup_tangents=null_and_cap_stress(),
                    stopped_stream=stopped_stream_stress(),
                    weak_signals=weak_signal_stress(),
                    corrected_bit=corrected_bit_stress(),
                    uniform_bit=dimension_free_bit_stress(),
                    one_public_bit=one_public_bit_stress())
    rendered = json.dumps(artifact, default=str, sort_keys=True, indent=2) + "\n"
    # Match the EOL of the checkout, including a fresh Git for Windows checkout.
    crlf = b"\r\n" in Path(__file__).read_bytes()
    data = rendered.replace("\n", "\r\n" if crlf else "\n").encode("ascii")
    if sys.argv[1:]:
        require(data == Path(__file__).with_name("audit.json").read_bytes(),
                "audit.json byte mismatch")
        print("PASS: all checks and exact byte comparison")
    else:
        sys.stdout.buffer.write(data)


if __name__ == "__main__":
    main()
