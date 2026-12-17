"""Exact checks by a raw two-call transcript enumerator and separate policy replay.

Standard library only. No signal files, network, floating point, optimizer or solver.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
import json

if not __debug__:
    raise SystemExit("Assertions are required. Do not run with -O.")

E, C, P = F(1, 4), F(21, 32), F(3, 32)
g, half = (C-P)/2, F(1, 2)
a = C+P
target = F(9, 50)
# Noise and receipt codes: 0=erasure, 1=clean/zero, 2=flipped/one.
# Commands: -1=stop, 0=data, 1=pilot.


def reset(r, s):
    """Direct latent-pair construction, not the contrast formulas."""
    p = P/a
    def pair(i, j, prob, reuse):
        pi = prob if i else 1-prob
        pj = prob if j else 1-prob
        return pi*(reuse*(i == j)+(1-reuse)*pj)
    q = [[F() for j in range(3)] for i in range(3)]
    for i, j, u, v in product(range(2), repeat=4):
        q[0 if i else 1+u][0 if j else 1+v] += pair(i,j,E,r)*pair(u,v,p,s)
    return tuple(q[i][j] for i in range(3) for j in range(i,3))


def off(v, w, u):
    return E-v-w, v, w, C-v-u, u, P-u-w


def contrasts(q):
    ee, ec, ef, cc, cf, ff = q
    assert min(q) >= 0
    assert (ee+ec+ef, ec+cc+cf, ef+cf+ff) == (E,C,P)
    A, B, G, H = (ec-ef)/2, ff-cf, (cc-cf)/2, ee+cc+ff
    assert G == g-A+B/2
    return A,B,G,H


def cone(q):
    A,B,G,_ = contrasts(q)
    return 0 <= A <= E*g and E*B <= a*A and G >= max(0,B)


def matrix(q):
    ee, ec, ef, cc, cf, ff = q
    return ((ee,ec,ef), (ec,cc,cf), (ef,cf,ff))


def observe(cmd, x, i):
    if i == 0:
        return 0
    return 1+((x if cmd == 0 else 0) ^ (i-1))


def trees():
    for bit in (0,1):
        yield (-1, bit)
    opts = [(-1,(b,b,b)) for b in range(2)]
    opts += list(product(range(2), product(range(2), repeat=3)))
    yield from product(range(2), product(opts, repeat=3))


def raw_rows(tree):
    """For each noise cell, signed successes and spent calls, summed over truths."""
    root, arms = tree
    for i,j in product(range(3),repeat=2):
        sign = pay = 0
        for x in (0,1):
            if root == -1:
                ans = arms
            else:
                pay += 1
                k,resp = arms[observe(root,x,i)]
                if k == -1:
                    ans = resp[0]
                else:
                    pay += 1
                    ans = resp[observe(k,x,j)]
            sign += 1 if ans == x else -1
        yield sign, pay


def project(tree):
    """Twice the A,G,-B/2 coefficients of a raw pair score, and price in 4/32."""
    root, arms = tree
    def blind(arm):
        cmd,resp = arm
        return resp[2]-resp[1] if cmd == 0 else 0
    if root == -1:
        return 0,0,0,0
    paid = [int(cmd != -1) for cmd,_ in arms]
    if root == 1:
        return (*[2*blind(x) for x in arms],128+4*(8*paid[0]+21*paid[1]+3*paid[2]))
    L,M,N = 2*blind(arms[0]),0,0
    for b in range(2):
        k,resp = arms[1+b]
        def oriented(idx):
            return (2*b-1)*(2*resp[idx]-1)
        L += oriented(0)
        M += oriented(1+b if k == 0 else 1)
        N += oriented(1+b if k == 0 else 2)
    return L,M,N,128+32*paid[0]+48*(paid[1]+paid[2])


def cloud(laws):
    """All deterministic trees; no timing assumption beyond causality."""
    den = lcm(32, *(p.denominator for q in laws.values() for p in q))
    cached = {}
    for name,q in laws.items():
        cells = tuple(int(z*den) for row in matrix(q) for z in row)
        A,B,G,_ = contrasts(q)
        coefs = (2*A,2*G,-B)
        assert all((v*den).denominator == 1 for v in coefs)
        cached[name] = cells,tuple(int(v*den) for v in coefs)
    rows = set()
    seen = 0
    for t in trees():
        seen += 1
        L,M,N,pay = project(t)
        assert abs(L)<=4 and abs(M)<=2 and abs(N)<=2 and 0<=pay<=256
        raw = tuple(raw_rows(t))
        scores = []
        for cells,(x,y,z) in cached.values():
            u = sum(c*r[0] for c,r in zip(cells,raw))
            paid = sum(c*r[1] for c,r in zip(cells,raw))
            assert u == x*L+y*M+z*N, (t,u,x,y,z)
            assert paid*64 == pay*den
            scores.append(u)
        rows.add((F(pay,128),tuple(F(u,4*den) for u in scores)))
    assert seen == 11666
    return sorted(rows), {"trees":seen,"couplings":len(laws),
        "law_tree_pairs":len(laws)*seen,"common_cell_denominator":den,
        "distinct_joint_scores_including_cost":len(rows)}


def canonical(q,u,s,x,sigma=None):
    """Direct pointwise test. sigma=(x',y',z') instead implements the full cube."""
    utility = cost = F()
    for i,j in product(range(3),repeat=2):
        mass = matrix(q)[i][j]
        first = observe(0,x,i)
        cost += mass
        if not first:
            cost += u*mass
            second = observe(0,x,j)
            if second:
                bias = sigma[0] if sigma else F(1)
                utility += mass*u*bias*(half if second == x+1 else -half)
        else:
            cost += s*mass
            pilot = observe(1,x,j)
            bias = sigma[pilot] if sigma else (1-2*s if pilot == 2 else F(1))
            utility += mass*bias*(half if first == x+1 else -half)
    return utility, cost


def raw_dual(rows, indices, weights, cap, rhs):
    """Intersect all tree support constraints to solve for a nonnegative price."""
    assert sum(weights) == 1 and min(weights) >= 0
    lo,hi = F(0),None
    for cost,all_scores in rows:
        lhs = sum(w*all_scores[i] for i,w in zip(indices,weights))
        delta = cost-cap
        if delta > 0:
            lo = max(lo,(lhs-rhs)/delta)
        elif delta < 0:
            up = (lhs-rhs)/delta
            hi = up if hi is None else min(hi,up)
        else:
            assert lhs <= rhs
    assert hi is None or lo <= hi, (lo,hi,weights,cap,rhs)
    gaps = [rhs - (sum(w*U[i] for i,w in zip(indices,weights)) - lo*(cost-cap))
            for cost,U in rows]
    assert min(gaps) == 0
    return {"mixture":weights,"price":lo,"tight_rows":gaps.count(0)}


def check_pair(names,laws,rows,cap):
    """Absolute optimum and matched-budget regret vs the two law-specific optima."""
    indices = [list(laws).index(k) for k in names]
    neg,pos = [laws[k] for k in names]
    assert cone(neg) and cone(pos)
    A,B,*_ = contrasts(neg)
    A1,B1,*_ = contrasts(pos)
    assert B<0<B1
    u = min(F(1),(cap-1)/E)
    T = (cap-1-E*u)/a
    assert 0<=T<=1 and 0<=u<=1 and (u==1 or T==0)
    # No law indicator enters these choices.
    s = min(T,max(F(0),u*(A-A1)/(B1-B)))
    t = T*B1/(B1-B)
    cross = B1/(B1-B)
    known = [g+A*u,g+A1*u+B1*T]
    result = {"cap":cap,"u":u,"T":T,"aware_errors":[half-v for v in known]}
    for i,q in enumerate([neg,pos]):
        for x in range(2):
            U,cost = canonical(q,u,T*i,x)
            assert U == known[i] and cost <= cap
        # Separate support checks for both matched-budget comparators.
        raw_dual(rows,[indices[i]],[F(1)],cap,known[i])
    for label,duty in [("absolute",s),("regret",t)]:
        visible = []
        for i,q in enumerate([neg,pos]):
            left = canonical(q,u,duty,0)
            right = canonical(q,u,duty,1)
            assert left == right
            U,cost = left
            assert U == g+[A,A1][i]*u+[B,B1][i]*duty
            assert cost == 1+E*u+a*duty <= cap
            visible.append(U)
        low, high = visible
        if label == "absolute":
            w = F(1) if low < high else F(0) if low>high else cross
            rhs = min(visible)
        else:
            w = cross
            delta = -T*B*B1/(B1-B)
            assert [v-z for v,z in zip(known,visible)] == [delta,delta]
            rhs = w*known[0]+(1-w)*known[1]-delta
        cert = raw_dual(rows,indices,[w,1-w],cap,rhs)
        result[label] = {"duty":duty,"paid":cost,"errors":[half-v for v in visible],
            "worst_error":half-min(visible),"worst_regret":max(v-z for v,z in zip(known,visible)),
            "dual":cert}
    return result


def via(t, sign=1):
    return reset((1+t)/4, (1+2*t)/4 if sign>0 else (3-2*t)/4)


def continuous(laws,rows):
    """Pointwise replay on a rational grid, plus all-tree dual at each worst law.
    An all-rational continuum, not a sampled grid theorem, is proved in Lean.
    """
    result = []
    grid = sorted({F(i,64) for i in range(65)} | {F(5,14),F(15,28)})
    for T in [F(0), F(368,4725)-F(1,10**6), F(368,4725), F(48,205), F(1,4),
              F(48,191), F(48,187), F(3,4), F(1)]:
        cap = F(5,4)+F(3,4)*T
        d = min(T,F(48,187))
        r = F(1) if d <= F(48,205) else (144-531*d)/(84*d)
        assert r in grid
        if d <= F(48,205):
            gain = (288+378*d)/8192
        elif d < F(48,187):
            gain = (432-195*d-(144-531*d)**2/(168*d))/8192
        else:
            gain = F(333,7168)
        worst = g+gain
        witness = via(r)
        idx = list(laws.values()).index(witness)
        cert = raw_dual(rows,[idx],[F(1)],cap,worst)
        regret_duty = T*F(126,191)
        regret = F(195,8192)*regret_duty
        for t in grid:
            high,low = via(t),via(t,-1)
            assert cone(high) and cone(low)
            A,B,_,_ = contrasts(high)
            assert A == (27-9*t)/512 and B == (-195+531*t+42*t*t)/8192
            for bit in range(2):
                u,cost = canonical(high,F(1),d,bit)
                assert u >= worst and cost == F(5,4)+a*d <= cap
                if t == r:
                    assert u == worst
                u_reg,c_reg = canonical(high,F(1),regret_duty,bit)
                assert g + A + max(F(),T*B)-u_reg <= regret and c_reg<=cap
                off_score,off_cost = canonical(low,F(1),F(),bit)
                assert half-off_score <= F(47,256) and off_cost<=cap
                if t==1:
                    assert half-off_score == F(47,256)
        assert (half-worst <= target) == (cap >= F(8243,6300))
        result.append({"allowance":cap,"pilot_limit":T,"absolute_duty":d,"expected_paid":F(5,4)+a*d,
            "worst_t":r,"error":half-worst,"regret_duty":regret_duty,"regret":regret,"dual":cert})
    v = canonical(via(F(1,2)),F(1),F(48,191),0)[0]
    assert half-v > F(1235,7168) > F(4205,24448)
    return {"grid_count":len(grid),"cases":result,
            "endpoint_policy_error_at_half":half-v,"gap_if_only_endpoints":F(1235,7168)-F(4205,24448),
            "rising_min_cap_9_over_50":F(8243,6300),"rising_saturation":F(1079,748),
            "falling_error":F(47,256)}


def verify():
    laws = {
        "paired_minus":reset(F(1,4),F(1,4)),
        "paired_plus":reset(F(1,2),F(3,4)),
        "apart_minus":reset(F(1,2),F(1,4)),
        "apart_plus":reset(F(1,4),F(3,4)),
        "sameH_minus":reset(F(31,75),F(33,112)),
        "sameH_plus":reset(F(23,75),F(123,217)),
        "sameHE_minus":off(F(160,1600),F(32,1600),F(63,1600)),
        "sameHE_plus":off(F(176,1600),F(16,1600),F(63,1600)),
        "negativeA":off(F(),F(2,32),F()),
        "largeA":off(F(6,32),F(),F(2,32)),
        "wholeFresh":reset(F(),F()),
        "wholeShared":reset(F(1),F(1)),
        "interior_half":via(F(1,2)),
        "interior_transition":via(F(15,28)),
        "interior_plateau":via(F(5,14)),
    }
    rows,census = cloud(laws)
    checks = {}
    for name,q in laws.items():
        A,B,G,H = contrasts(q)
        checks[name] = {"ee_ec_ef_cc_cf_ff":q,"A":A,"B":B,"G":G,"H":H,"in_cone":cone(q)}
        # General sign oracle and deterministic tree enumeration agree.
        idx = list(laws).index(name)
        maximum = 2*abs(A)+abs(G)+abs(B)/2
        assert maximum == max(s[idx] for _,s in rows)
        checks[name]["two_call_known_error"] = half-maximum
    for suffix in ("minus","plus"):
        for prefix in ("sameH","sameHE"):
            assert checks[prefix+"_"+suffix]["H"] == F(109,160)
    assert laws["sameHE_minus"][0] == laws["sameHE_plus"][0]
    assert laws["sameHE_minus"][4] == laws["sameHE_plus"][4]
    # Generate factorized laws on a grid independently of the algebra.
    grid = 0
    for i,j in product(range(17),repeat=2):
        r,s = F(i,16),F(j,16)
        q = reset(r,s)
        A,B,G,H = contrasts(q)
        t = E-q[0]
        assert A == F(3,8)*t == F(9,128)*(1-r)
        assert B == H-F(29,32)+F(15,8)*t == (a-t)*(7*s-3)/32
        assert (B>0) == (s>F(3,7))
        grid += 1
    pairs = {}
    for k in ("paired","apart","sameH","sameHE"):
        pairs[k] = [check_pair((k+"_minus",k+"_plus"),laws,rows,cap)
            for cap in (F(1),F(9,8),F(5,4),F(21,16),F(3,2),F(29,16),F(2))]
    paired,apart = pairs["paired"][-2],pairs["apart"][-2]
    assert paired["absolute"]["worst_error"] == F(4205,24448) < target
    assert apart["absolute"]["worst_error"] == F(47,256) > target
    assert paired["absolute"]["duty"] == F(48,191)
    assert paired["regret"]["duty"] == F(189,382)
    assert paired["regret"]["worst_regret"] == F(36855,3129344)
    # Negative rescue contrast: use the cube, not the clipped positive rule.
    outside = ("negativeA","largeA")
    sigma = (F(3,4),F(1),F(-1))
    adv = g+F(1,64)
    for name in outside:
        assert not cone(laws[name])
        for x in range(2):
            assert canonical(laws[name],F(1),F(1),x,sigma) == (adv,F(2))
    sep = raw_dual(rows,[list(laws).index(k) for k in outside],[F(3,4),F(1,4)],F(2),adv)
    # A deliberately invalid oracle picking the mode after Nature commits.
    assert max(paired["aware_errors"]) < paired["absolute"]["worst_error"]
    # All inputs to the old-name profile theorem, one late bit, no side record.
    profiles = {}
    for key,d in [("paired",paired),("apart",apart)]:
        need = d["absolute"]["worst_error"] > target
        profiles[key] = len({h if need else () for h in product(range(2),repeat=8)})
    assert profiles == {"paired":1,"apart":256}
    smooth = continuous(laws,rows)
    return {"census":census,"matched_regret_and_absolute_cases":sum(map(len,pairs.values())),
        "raw_duals":sum(map(len,pairs.values()))*4+1+len(smooth["cases"]),
        "continuous_pairing":smooth,"reset_grid":grid,"laws":checks,
        "budget_cases":pairs,"outside_cube":{"sigma":sigma,"error":half-adv,"dual":sep},
        "old_profiles_at_8_bits":profiles,"epsilon":target,"status":"PASS"}


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True, indent=2, default=str))
