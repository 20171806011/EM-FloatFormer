#!/usr/bin/env python3
"""Deterministic CPU replay. Only the synthetic generator/evaluator sees elapsed time."""
import argparse, json, math, random
from collections import Counter
from fractions import Fraction as F
from itertools import product

N = 4096
B = 3072
MASK = (1 << B) - 1
BLOCK = 1024
TMAX = 262144

def seal(x, k):
    # k was drawn independently before x. Only 12 bits k and B bits m persist.
    return ((x | (x << N)) >> k) & MASK

def read(m, k, i):
    j = (i - k) % N
    return (m >> j) & 1 if j < B else None

class Ledger:
    """16 units pay one extra read. No explicit clock."""
    def __init__(self):
        self.credit = 0
        self.prev = 0
    def action(self):
        self.credit += 1
        return self.prev
    def pay(self, mode, miss, ask):
        self.prev = mode
        grant = ask and self.credit >= 16
        if grant:
            self.credit -= 16
        return grant

class TimeBlock:
    """Probability of using the uniform expert is level/64."""
    def __init__(self, prng):
        self.rng = prng
        self.prev = self.used = self.pos = self.level = self.allow = 0
    def action(self):
        # With uniform expert, switch w.p. 1/2; combine as one draw.
        return self.prev ^ int(self.rng.getrandbits(7) < self.level)
    def pay(self, mode, miss, ask):
        grant = ask and self.used < self.allow
        self.used += int(grant)
        self.level = min(64, max(0, self.level + (1 if mode != self.prev else -1)))
        self.prev = mode
        self.pos += 1
        if self.pos == BLOCK:
            self.pos = self.used = self.level = 0
            self.allow = BLOCK // 16
        return grant

class MissBlock:
    """Works only when safety is restricted to the drift class."""
    def __init__(self):
        self.prev = self.used = self.pos = self.allow = 0
    def action(self):
        return self.prev
    def pay(self, mode, miss, ask):
        self.prev = mode
        grant = ask and self.used < self.allow
        if miss:
            self.used += int(grant)
            self.pos += 1
            if self.pos == BLOCK:
                self.pos = self.used = 0
                self.allow = BLOCK // 4
        return grant

def one_path(seed):
    rngs = [random.Random(100 * seed + j) for j in range(8)]
    mode_rng, data_rng, query_rng, rotation_rng, first_rng, *guess = rngs
    agents = [Ledger(), TimeBlock(first_rng), MissBlock()]
    rows = [Counter() for _ in agents]
    switches = clipped = mode = 0
    for t in range(1, TMAX + 1):
        proposed = t > TMAX // 2 and mode_rng.getrandbits(1)
        if proposed and 4 * (switches + 1) <= t:
            switches += 1
            mode ^= 1
        elif proposed:
            clipped += 1
        assert 4 * switches <= t
        k = rotation_rng.getrandbits(12)
        x = data_rng.getrandbits(N)
        m = seal(x, k)
        assert m.bit_length() <= B
        i = query_rng.getrandbits(12)
        truth = (x >> i) & 1  # simulator only: valid sensor response
        del x
        fallback = read(m, k, i)
        assert fallback is None or fallback == truth
        for a, pol in enumerate(agents):
            row = rows[a]
            arm = pol.action()
            obs = truth if arm == mode else None
            miss = obs is None
            identified = arm ^ int(miss)
            ask = miss and fallback is None
            grant = pol.pay(identified, miss, ask)
            if miss:
                row["miss"] += 1
                if ask:
                    row["requested"] += 1
                if grant:
                    row["paid"] += 1
                obs = truth if grant else fallback
            if obs is None:
                row["refused"] += 1
                obs = guess[a].getrandbits(1)
            else:
                assert obs == truth
            if obs != truth:
                row["wrong"] += 1
            assert 16 * row["paid"] <= t
    out = {"seed":seed,"changes":switches,"clipped":clipped}
    for label, row in zip(["bank","finite_time","finite_miss"],rows):
        assert row["paid"] + row["refused"] == row["requested"]
        out[label] = {k:row[k] for k in ("miss","requested","paid","refused","wrong")}
    return out

def negative_control():
    pol = MissBlock()
    used = 0
    for t in range(1, 2 * BLOCK + 1):
        arm = pol.action()
        assert arm != t % 2
        used += int(pol.pay(t % 2, True, True))
        if 16 * used > t:
            return {"first_violation_t":t,"paid":used}
    raise AssertionError("in-class policy unexpectedly safe outside class")

def robust_ogd():
    # All binary switch sequences, not random simulation. b = h^2.
    count = 0
    for h in range(1, 5):
        b = h*h
        for bits in product(range(2), repeat=b):
            level = costs = 0
            for switch in bits:
                # Pr(miss|switch)=1-level/(4h); |no switch=level/(4h)
                costs += (4*h-level if switch else level)
                level = min(2*h,max(0,level+2*switch-1))
            assert costs <= min(sum(bits)*4*h,b*2*h) + 4*h*h
            count += 1
    return count

def ternary_certificate():
    # Complete game: three records, two labels, two decoder outputs in {0,1,2,read}.
    w = [F(1),F(1),F(1,5)]
    e = lambda y,x: F(0) if y == 3 or x == y else w[x]
    def scalar(enc,dec,mu,price):
        return sum((e(dec[enc[i]],i)+price*int(dec[enc[i]]==3))*mu[i] for i in range(3))
    values = [[],[],[]]
    counts = [0,0]
    for enc in product(range(2),repeat=3):
        isolated = int(enc[0] == enc[1] and enc[1] != enc[2])
        for dec in product(range(4),repeat=2):
            counts[isolated] += 1
            t = scalar(enc,dec,[F(1,4),F(1,4),F(1,2)],F(1,5))
            q = scalar(enc,dec,[F(1,7),F(1,7),F(5,7)],F(1,5))
            r = scalar(enc,dec,[F(1,2),F(1,2),F(0)],F(1,2))
            assert t >= F(1,10)
            assert q >= F(1,7) - F(3,35)*isolated
            assert r >= F(1,2)*isolated
            values[0].append(t)
            values[1].append((q,isolated))
            values[2].append((r,isolated))
    assert min(values[0])-F(1,5)*F(1,4)==F(1,20)
    # lambda*c/(lambda+c) <= c/4+lambda/4 from (lambda-c)^2 >= 0.
    c = F(1,5)
    for p in [F(i,j) for j in range(1,26) for i in range(0,50)]:
        assert (p+c)*(c/4+p/4)-c*p == (p-c)**2/4
    x = F(61,164)
    assert F(13,140)-F(3,35)*x == x/2-F(1,8) == F(5,82)
    return {"strategies":sum(counts),"partition_types":counts,"dynamic":"1/20",
            "fixed_lower_bound":"5/82","strict_gap_at_least":str(F(5,82)-F(1,20))}

def pump_supports():
    # All quiet-transition supports (including nondeterministic graphs) through 3 states.
    # Every reachable terminal from any start is reached in at most S-1 quiet edges.
    graphs = starts = 0
    for S in (1,2,3):
        for edges in product(range(1<<S),repeat=S):
            graphs += 1
            for q in range(S):
                starts += 1
                reachable = {q}
                for _ in range(S-1):
                    reachable |= {w for v in reachable for w in range(S) if edges[v]>>w & 1}
                assert all(w in reachable for v in reachable for w in range(S) if edges[v]>>w & 1)
    return {"graphs":graphs,"start_cases":starts}

def binary_dist(R,s):
    if R >= 1-s:
        return 0
    lo,hi = 0.,.5
    for _ in range(80):
        p=(lo+hi)/2
        if -p*math.log2(p)-(1-p)*math.log2(1-p)<1-R/(1-s):
            lo=p
        else:
            hi=p
    return (1-s)*(lo+hi)/2

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--certificates-only', action='store_true')
    args=ap.parse_args()
    result = {"counterexample":ternary_certificate(),"pumping":pump_supports(),
              "ogd_paths":robust_ogd(),"negative_control":negative_control(),
              "finite_asymptotic_optimum_rate_three_quarters":binary_dist(.75,.125)/4}
    if not args.certificates_only:
        paths = [one_path(seed) for seed in range(73001,73017)]
        assert sum(x["bank"]["miss"] != x["changes"] for x in paths) == 0
        means = {k:sum(x[k]["wrong"] for x in paths)/(len(paths)*TMAX)
                 for k in ("bank","finite_time","finite_miss")}
        result["simulation"] = {"paths":paths,"mean_error":means,
                                "root_count":len(paths),"packets_per_root":TMAX}
        assert means["bank"] < .002 and means["finite_miss"] < .002
        assert abs(means["finite_time"]-1/64)<.002
    print(json.dumps(result,sort_keys=True,indent=2))

if __name__=="__main__":
    main()
