from fractions import Fraction as F
from itertools import combinations, product

ARMS = ((1, 1), (-1, -1), (1, -1), (-1, 1))


def raw(epoch, offsets, slopes, arm):
    return tuple(epoch + offset + slope * setting
                 for offset, slope, setting in zip(offsets, slopes, arm))


def delta_reports(vals):
    return vals[0] - vals[1]


def rank(rows):
    a = [[F(x) for x in row] for row in rows]
    r = 0
    for c in range(len(a[0]) if a else 0):
        if next((k for k in range(r, len(a)) if a[k][c]), None) is None:
            continue
        k = next(k for k in range(r, len(a)) if a[k][c])
        a[k], a[r] = a[r], a[k]
        a[r] = [x / a[r][c] for x in a[r]]
        for j in range(r + 1, len(a)):
            a[j] = [u - a[j][c] * v for u, v in zip(a[j], a[r])]
        r += 1
    return r


point_checks = 0
for e, a, b, p, q in product(range(-2, 3), repeat=5):
    beta, mu, gap = a-b, F(p+q, 2), F(p-q, 2)
    obs = [raw(e, (a, b), (p, q), arm) for arm in ARMS]
    assert tuple(map(delta_reports, obs)) == (
        beta+2*gap, beta-2*gap, beta+2*mu, beta-2*mu)
    assert all(x == raw(e-7, (a+7, b+7), (p,q), arm) for x,arm in zip(obs,ARMS))
    point_checks += len(ARMS)


mask_checks = 0
for size in range(5):
    for subset in combinations(ARMS, size):
        rows = [(1, arm[0], -arm[1]) for arm in subset]
        assert rank(rows) == min(size, 3)
        mask_checks += 1


aliases = 0
for order in product(ARMS, repeat=2):
    true = [raw(0, (0, 0), (1, 1), arm) for arm in order]
    # Search alternate physical slopes and offset difference; do not use
    # the symbolic witnesses from the proof.
    for beta, a, b in product(range(-4, 5), repeat=3):
        if a == b and a != 0:
            continue
        offset = (beta, 0)
        bare = [raw(0, offset, (a,b), arm) for arm in order]
        if tuple(map(delta_reports, bare)) == tuple(map(delta_reports, true)):
            offsets_in_epoch = [obs[0] - estimate[0] for obs, estimate in zip(true,bare)]
            replay = [raw(e, offset, (a,b), arm) for e,arm in zip(offsets_in_epoch,order)]
            assert replay == true
            aliases += 1
            break
    else:
        raise AssertionError(order)


def estimate(pairs):
    d = {k: delta_reports(v) for k,v in pairs.items()}
    have_gap, have_mean = set(ARMS[:2]) <= d.keys(), set(ARMS[2:]) <= d.keys()
    assert have_gap or have_mean
    beta = F(d[ARMS[0]]+d[ARMS[1]], 2) if have_gap else F(d[ARMS[2]]+d[ARMS[3]], 2)
    def axis(positive, negative):
        if positive in d and negative in d:
            return F(d[positive]-d[negative], 4)
        if positive in d:
            return F(d[positive]-beta, 2)
        return F(beta-d[negative], 2)
    return axis(*ARMS[2:]), axis(*ARMS[:2])


corner_checks = 0
for size in (3, 4):
    for subset in combinations(ARMS,size):
        for eta in (1, 2, 3):
            maxima = [0, 0]
            for errors in product((-eta, eta), repeat=2*size):
                r = estimate({arm: errors[2*i:2*i+2] for i,arm in enumerate(subset)})
                maxima = [max(curr,abs(x)) for curr,x in zip(maxima,r)]
                corner_checks += 1
            have_gap, have_mean = set(ARMS[:2]) <= set(subset), set(ARMS[2:]) <= set(subset)
            assert maxima == [eta if have_mean else 2*eta, eta if have_gap else 2*eta]


def fit_zero_halfwidth(subset, eta):
    # Independent exact zero-fiber search. Grid contains the handproof's
    # extremal points; this is a replay, not real-valued proof.
    widest = [0,0]
    for beta, a, b in product(range(-4*eta, 4*eta+1), repeat=3):
        reps = []
        for arm in subset:
            bare = raw(0,(F(beta,2),F(-beta,2)),(a,b),arm)
            mean = sum(bare)/2
            reps.append(raw(-mean,(F(beta,2),F(-beta,2)),(a,b),arm))
        if any(max(map(abs, row)) > eta for row in reps):
            continue
        widest = [max(widest[0],F(abs(a+b),2)), max(widest[1],F(abs(a-b),2))]
    return widest


fiber_checks = 0
for size in (3, 4):
    for subset in combinations(ARMS,size):
        for eta in (1, 2):
            have_gap, have_mean = set(ARMS[:2]) <= set(subset), set(ARMS[2:]) <= set(subset)
            assert fit_zero_halfwidth(subset,eta) == [
                eta if have_mean else 2*eta, eta if have_gap else 2*eta]
            fiber_checks += (8*eta+1)**3


loop_checks = 0
for d in product(range(-3,4), repeat=4):
    for eta in (0,1,2):
        # Fit oracle compares the admissible intervals for the common
        # sum of parallel-arm and crossed-arm observations.
        s, t = sum(d[:2]), sum(d[2:])
        L = max(s-4*eta, t-4*eta)
        U = min(s+4*eta, t+4*eta)
        assert (L <= U) == (abs(s-t) <= 8*eta)
        if L <= U:
            correction = F(s-t,4)
            target = [d[0]-correction,d[1]-correction,d[2]+correction,d[3]+correction]
            assert sum(target[:2]) == sum(target[2:])
            assert all(abs(a-b) <= 2*eta for a,b in zip(d,target))
        loop_checks += 1


# Actual identical full reports, two opposed B slopes; role assignment
# s_B=-s_A is constant in every left-out episode in this schedule.
t = F(1,32)
for arm in ARMS[2:]:
    shared = raw(0, (0,0), (t,t), arm)
    confounded = raw(-2*t*arm[0], (0,0), (3*t,-t), arm)
    assert shared == confounded
    print(f"opposite-side alias {arm}: both={shared}, true held B slopes +1/32 vs -1/32")

print(f"raw report / gauge checks={point_checks}")
print(f"factorial subset ranks={mask_checks}")
print(f"full adaptive-path-compatible aliases by ordered two-arm sequence={aliases}")
print(f"bounded-error corners={corner_checks}; centered zero-fiber lattice checks={fiber_checks}")
print(f"exact four-arm consistency checks={loop_checks}")
