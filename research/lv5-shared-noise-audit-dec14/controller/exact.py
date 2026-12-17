#!/usr/bin/env python3
"""Independent finite transcript replay, exact fractions only, no third-party modules."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import lcm
import json

HALF = Q(1, 2)
TIMINGS = ("feedback", "reserve", "batch")
# Observed receipts 0,1,2 represent visible 0, visible 1 and erasure.
# Draws 0,1,2 denote no inversion, inversion and erasure.
# - = stop, D = target, R = known-zero reference.
PLAYS = tuple(("-", (v, v, v)) for v in (0, 1)) + tuple(
    (kind, out) for kind in ("D", "R") for out in product((0, 1), repeat=3)
)


def see(kind, bit, n):
    return 2 if n == 2 else (bit if kind == "D" else 0) ^ n


@dataclass(frozen=True)
class Law:
    e: Q
    p: Q

    def __post_init__(self):
        assert type(self.e) is type(self.p) is Q and 0 < self.e < 1 and 0 < self.p < HALF

    @property
    def a(self): return 1 - self.e

    @property
    def g(self): return self.a * (HALF - self.p)

    @property
    def A(self): return HALF - self.g

    @property
    def X(self): return 1 / self.g + 2

    @property
    def Y(self): return 1 / self.p

    @property
    def theta(self): return self.a * self.e / (self.a * self.X + self.e * self.Y)

    @property
    def slope(self): return 1 / (self.X + self.Y)

    @property
    def U(self): return min(self.e / self.X, self.a / self.Y)

    @property
    def weights(self):
        return (self.a * (1 - self.p), self.a * self.p, self.e)

    def value(self, m, rho):
        return {"feedback": min(self.U, self.slope * rho),
                "reserve": min(self.theta, self.slope * rho),
                "batch": self.theta * rho}[m]

    def tax(self, m):
        return self.g * (2 if m == "feedback" else 2 + self.e / (self.a * self.p))

    def switch(self, m):
        h = self.tax(m)
        return h / (1 + h)

    def full_value(self, m, k):
        B, H = self.e * self.g, self.tax(m)
        s = Q(0) if k <= self.switch(m) else min(self.a * self.p, B / (1 + H))
        return k * s + (1 - k) * (B - H * s)


def truth_space(law):
    """All deterministic stopping/acting/answer trees, deduplicated after scoring.

    Coordinates: two sums of errors over equally weighted truth, extra
    paid acquisitions relative to one read. All denominators 2*D^2.
    """
    D = lcm(*(w.denominator for w in law.weights))
    weights = tuple(int(w * D) for w in law.weights)
    assert sum(weights) == D
    denom = 2*D*D
    n = Counter({m: 2 for m in TIMINGS})  # the two zero-read guesses
    rows = {m: {(denom // 2, denom // 2, -denom)} for m in TIMINGS}
    for first in ("D", "R"):
        scores = []
        for branch in range(3):
            acts = []
            for second, reply in PLAYS:
                S = F = cost = 0
                for truth, initial in product(range(2), range(3)):
                    if see(first, truth, initial) != branch:
                        continue
                    w = weights[initial]
                    cost += w * D * (second != "-")
                    for later in range(3):
                        error = reply[see(second, truth, later)] != truth
                        S += w * D * error * (later == initial)
                        F += w * weights[later] * error
                acts.append((second, S, F, cost))
            scores.append(acts)
        for a, b, c in product(*scores):
            kinds = {a[0], b[0], c[0]}
            row = tuple(a[i]+b[i]+c[i] for i in (1, 2, 3))
            n["feedback"] += 1
            rows["feedback"].add(row)
            if not {"D", "R"} <= kinds:
                n["reserve"] += 1
                rows["reserve"].add(row)
            if len(kinds) == 1:
                n["batch"] += 1
                rows["batch"].add(row)
    assert n == {"feedback": 11666, "reserve": 3986, "batch": 2066}
    return n, {m: {(law.A-Q(s,denom), law.A-Q(f,denom), Q(c,denom))
                   for s,f,c in entries} for m,entries in rows.items()}


def upper_test(l, m, s, f, c):
    x, y = f/l.g + 2*s, s/l.p
    assert x <= l.e and y <= l.a and x+y <= c
    assert f <= l.e*l.g and f <= l.g*c
    if m != "feedback":
        assert x/l.e + y/l.a <= 1
    if m == "batch":
        assert x/l.e + y/l.a <= c and f <= l.g*l.e*c
    # Full-cost support for any mixture of fresh and shared faults.
    assert f + l.tax(m)*s <= l.e*l.g


def exact_policy(l, m, s, f):
    """Canonical flags. The same flag distribution in both modes and truths."""
    u, v = (f/l.g + 2*s)/l.e, s/(l.p*l.a)
    assert 0 <= u <= 1 and 0 <= v <= 1
    if m == "feedback":
        flags = {(1,1):u*v, (1,0):u*(1-v), (0,1):(1-u)*v, (0,0):(1-u)*(1-v)}
    else:
        flags = {(1,0):u, (0,1):v, (0,0):1-u-v}
    assert min(flags.values()) >= 0 and sum(flags.values()) == 1
    return {r:w for r,w in flags.items() if w}


def run_policy(l, m, flags, truth, mode):
    """Score the protocol by transcript, without calling its gain formulas."""
    risk = count = Q(0)
    for (retry, calibrate), wt in flags.items():
        for i, wi in enumerate(l.weights):
            b = see("D", truth, i)
            if m == "batch":
                op = "D" if retry else "R" if calibrate else "-"
            elif b == 2:
                op = "D" if retry else "-"
            else:
                op = "R" if calibrate else "-"
            count += wi * wt * (1 + (op != "-"))
            for j, wj in enumerate(l.weights):
                weight = wt * wi * (wj if mode == "F" else int(i == j))
                last = see(op, truth, j)
                if b == 2:
                    answer = last if op == "D" else 2
                else:
                    answer = b ^ int(op == "R" and last == 1)
                risk += weight * (HALF if answer == 2 else int(answer != truth))
    return risk, count


def check_policy(l, m, s, f, rho):
    flags = exact_policy(l,m,s,f)
    x, y = f/l.g + 2*s, s/l.p
    c = x/l.e + y/l.a if m == "batch" else x+y
    assert c <= rho
    for t in (0,1):
        for mode, gain in (("S",s), ("F",f)):
            risk, count = run_policy(l,m,flags,t,mode)
            assert risk == l.A - gain
            assert count == 1+c


def imperfect(l, m, rho, k):
    """Exact finite-budget solution as the kink of a decreasing envelope.

    Every line is a pair (b,h) for f <= b - h*s. All arithmetic rational.
    """
    e, p, a, g = l.e, l.p, l.a, l.g
    lines = {
        "feedback": [(e*g,2*g), (rho*g,g*(2+1/p))],
        "reserve": [(e*g,g*(2+e/(a*p))), (rho*g,g*(2+1/p))],
        "batch": [(rho*e*g,g*(2+e/(a*p)))]
    }[m]
    cap = min([a*p] + [b/(1+h) for b,h in lines])
    points = {Q(0),cap}
    for b,h in lines:
        for d,j in lines:
            if h != j:
                z = (b-d)/(h-j)
                if 0 <= z <= cap:
                    points.add(z)
    opts = []
    for s in points:
        f = min(b-h*s for b,h in lines)
        assert f >= s
        opts.append((k*s+(1-k)*f, -s, f))
    val, neg, f = max(opts)
    return val,-neg,f


def pareto(rows):
    """Safe for any nonnegative dual weights on gains and charge."""
    keep = []
    for s,f,c in sorted(rows,key=lambda r:(-r[0],-r[1],r[2])):
        if not any(so >= s and fo >= f and co <= c for so,fo,co in keep):
            keep.append((s,f,c))
    return keep


def dual_certificate(rows, k, rho, upper):
    """Find an upper certificate directly from the raw transcript cloud.

    Any point of this polygon is a witness (alpha,beta) satisfying
    alpha*S+(1-alpha)*F - beta*(cost-rho) <= upper for every pure tree.
    This also bounds every mixture under the *weaker* uniform-pair budget.
    """
    vertices = [(Q(0),Q(0)),(k,Q(0)),(k,Q(1)),(Q(0),Q(1))]
    for s,f,c in rows:
        def slack(pt):
            return upper-f-(s-f)*pt[0]-(rho-c)*pt[1]
        nxt = []
        for p,q in zip(vertices,vertices[1:]+vertices[:1]):
            a,b = slack(p),slack(q)
            if a >= 0:
                nxt.append(p)
            if a*b < 0:
                t = a/(a-b)
                nxt.append((p[0]+t*(q[0]-p[0]),p[1]+t*(q[1]-p[1])))
        vertices = list(dict.fromkeys(nxt))
        assert vertices, (k,rho,upper,rows)
    alpha,beta = min(vertices)
    assert 0 <= alpha <= k and beta >= 0
    assert max(alpha*s+(1-alpha)*f+beta*(rho-c) for s,f,c in rows) == upper
    return alpha,beta


def partitions(n, prefix=(0,)):
    if len(prefix) == n:
        yield prefix
        return
    for y in range(max(prefix)+2):
        yield from partitions(n, prefix+(y,))



def mode_identification(law, k):
    """Adjunct: no exact oracle for the dependence mode, even with two pilots.

    Test H0:fresh versus H1:reuse with probability k. Under H1 choose
    non-fresh verdict with probability q on each receipt pair. Equalize the
    two type errors by buying cheapest cells first. Dual witnesses are
    mixture weights on those two errors, not presumed prior knowledge.
    """
    assert 0 <= k <= 1
    cells = []
    for i,j in product(range(3), repeat=2):
        f = law.weights[i]*law.weights[j]
        m = (1-k)*f + k*law.weights[i]*(i == j)
        cells.append((f/(f+m),i,j,f,m))
    remaining = Q(1)
    type_one = type_two = Q(0)
    qstar = Q(0)
    for price,i,j,f,m in sorted(cells):
        choose = min(Q(1),remaining/(f+m))
        if choose > 0:
            qstar = price
        remaining -= choose*(f+m)
        type_one += f*choose
        type_two += m*(1-choose)
    assert remaining == 0 and type_one == type_two
    eta = 1-qstar
    dual = sum(min(eta*f,(1-eta)*m) for _,_,_,f,m in cells)
    assert type_one == dual
    bayes = sum(min(f,m) for _,_,_,f,m in cells)/2
    assert bayes == (1-k+k*sum(w*w for w in law.weights))/2
    assert 0 < bayes <= type_one <= HALF
    return {"equal_prior_error":bayes,"minimax_error":type_one,"dual_weight_on_F":eta}

def memories():
    out = {}
    bit_rates = (Q(1,9),Q(1,8),Q(1,6))
    laws = [Law(Q(1,4),v) for v in bit_rates]
    for m in TIMINGS:
        errors = [l.A-l.value(m,HALF) for l in laws]
        hard = [j for j,r in enumerate(errors) if r > Q(3,16)]
        count = Counter()
        for labels in partitions(8):
            ok = all(labels[x] != labels[y] or all(((x^y)>>j)&1 == 0 for j in hard)
                     for x in range(8) for y in range(x))
            count[1+max(labels) if ok else "bad"] += 1
        assert sum(count.values()) == 4140
        n = min(i for i in count if i != "bad")
        assert n == 2**len(hard) == {"feedback":2,"reserve":4,"batch":8}[m]
        out[m] = {"errors":errors,"hard_zero_based":hard,
                  "minimum_old_names":n,"partitions_checked":sum(count.values()),
                  "minimizers_up_to_naming":count[n]}
    return out


def run():
    if not __debug__:
        raise RuntimeError("Assertions are required; do not use python -O.")
    target_law = Law(Q(1,4),Q(1,8))
    laws = [Law(e,p) for e in (Q(1,20), Q(1,4), Q(1,2), Q(9,10))
            for p in (Q(1,9), Q(1,8), Q(1,6), Q(7,16))]
    rows = []
    witnesses = {}
    count = 0
    mode_points = 0
    for l in laws:
        assert 0 < l.theta < l.U <= l.slope
        assert l.switch("feedback") < l.switch("reserve") == l.switch("batch")
        for k in (Q(0),HALF,Q(1)):
            mode_identification(l,k)
        n, tables = truth_space(l)
        summary = {"e":l.e,"p":l.p,"timings":{}}
        for m in TIMINGS:
            table = tables[m]
            for s,f,c in table:
                upper_test(l,m,s,f,c)
            keep = pareto(table)
            summary["timings"][m] = {"tree_count":n[m],"distinct":len(table),"undominated":len(keep)}
            ks = {Q(0),Q(1,4),Q(9,25),HALF,Q(21,37),Q(3,4),Q(1),l.switch(m)}
            for rho in (Q(0),Q(1,4),HALF,Q(3,4),Q(1)):
                t = l.value(m,rho)
                check_policy(l,m,t,t,rho)
                for k in sorted(ks):
                    v,s,f = imperfect(l,m,rho,k)
                    assert min(f,k*s+(1-k)*f) == v
                    check_policy(l,m,s,f,rho)
                    alpha,beta = dual_certificate(keep,k,rho,v)
                    count += 1
                    if k == 1:
                        assert v == t
                    if rho == 1:
                        assert v == l.full_value(m,k)
                        assert (v > (1-k)*l.e*l.g) == (k > l.switch(m))
                    if l == target_law and (rho,k) in {(HALF,Q(1)),(Q(1),HALF)}:
                        witnesses[f"{m},rho={rho},lambda={k}"] = {
                            "risk":l.A-v,"gain_S":s,"gain_F":f,
                            "retry_probability":(f/l.g+2*s)/l.e,
                            "reference_probability":s/(l.a*l.p),
                            "dual_alpha":alpha,"dual_beta":beta,
                            "paid_reads_each_history":run_policy(l,m,exact_policy(l,m,s,f),0,"S")[1]}
            # Separate non-diagonal useful-region points on a rational flag grid.
            for i,j in product(range(5), repeat=2):
                u,v = Q(i,4),Q(j,4)
                if m != "feedback" and u+v > 1:
                    continue
                s = v*l.a*l.p
                f = l.g*(l.e*u-2*s)
                if f < 0:
                    continue
                rho = u+v if m == "batch" else l.e*u+l.a*v
                check_policy(l,m,s,f,rho)
                mode_points += 1
        rows.append(summary)
    assert len(witnesses) == 6
    assert [target_law.A-target_law.value(m,HALF) for m in TIMINGS] == [
        Q(355,1952),Q(223,1184),Q(241,1184)]
    assert [target_law.switch(m) for m in TIMINGS] == [Q(9,25),Q(21,37),Q(21,37)]
    assert mode_identification(target_law, Q(1))["minimax_error"] == Q(257,848)
    assert mode_identification(target_law, HALF)["minimax_error"] == Q(593,1520)
    return {"status":"PASS","arithmetic":"exact integers and fractions; no floats",
            "mode":"synthetic analytical model; no measurements",
            "law_count":len(laws),"tree_count_per_law":n,
            "unique_feedback_tree_instances":len(laws)*n["feedback"],
            "pointwise_primal_and_pair_dual_checks":count,
            "additional_mode_region_policy_checks":mode_points,
            "illustration":{"law":[target_law.e,target_law.p],
                "A":target_law.A, "slope":target_law.slope,
                "U":target_law.U, "theta":target_law.theta,
                "switch":[target_law.switch(m) for m in TIMINGS],
                "witnesses":witnesses},
            "test_mode_checks":3*len(laws),
            "test_mode_examples":{str(k):mode_identification(target_law,k) for k in (Q(1),HALF)},
            "memory_triple":memories(), "audit":rows}


if __name__ == "__main__":
    print(json.dumps(run(),default=str,sort_keys=True,indent=2))
