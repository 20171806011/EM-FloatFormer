"""Physical minimax matching, finite menus and perturbations over rationals."""
from fractions import Fraction as F
import json

from profiles import ZERO, ONE, coin, law, pair, phi, two, knots
from frontier import least, optimize_path
from margin import sweep
from market import affordable, best_price, joint_width
from market import challenges, severity, verify_code, evaluate, shifted
from ordered import suffix_prices

if not __debug__:
    raise RuntimeError("enable assertions")


def geo(n):
    return law(F(2**i, 2**n-1) for i in range(n))


def checks(q, c, s, code, H):
    edges = verify_code(q, c, s, code)
    p = code["output"]
    losses = [evaluate(p, q, C) for C in H]
    assert all(row["regret"] == two((p, q), C) for row, C in zip(losses, H))
    return dict(paths=edges, losses=losses)


def table(code):
    return {k: code[k] for k in ("hit", "writer", "decoder", "output", "names")}


def finite():
    result = []
    refs = [coin(1, 1), coin("2/3", "1/3"), coin("2/5", "1/4"),
            pair(["2/5", "1/3", "4/15"], ["1/3", "1/2", "1/6"]),
            pair([0, "1/2", "1/3", "1/6"], ["1/4", "1/3", "1/6", "1/4"])]
    for a, B in enumerate(refs):
        n = (3, 5, 6, 7, 9)[a]
        raw = [((i+1)**2+3*a*i+7) % 13+1 for i in range(n)]
        q = law(F(w, sum(raw)) for w in raw)
        for d in (ZERO, F(1, 53), F(2, 9)):
            H = challenges(q, B, d)
            tau = phi(B)+d
            rates = [severity(B, C, d) for C in H] if tau else None
            menus = []
            for c, s in [(list(range(n)), ZERO), ([i*i+i+1 for i in range(n)], F(15, 2))]:
                out = sweep(q, c, s, B, d)
                # sweep returns a feasible code, possibly not at the lower hull.
                # Install a pointwise least row for its thresholds before evaluating.
                code = least(q, c, s, out["code"]["hit"])
                runs = checks(q, c, s, code, H)
                assert all(t["regret"] <= two(B, C)+d for t, C in zip(runs["losses"], H))
                if rates:
                    assert all(t["regret"]*w <= tau for t, w in zip(runs["losses"], rates))
                assert out["names"] == code["names"]
                menus.append(dict(c=c, slack=s, code=table(code), **runs))
            result.append(dict(q=q, B=B, d=d, challenges=H, rates=rates, tau=tau,
                               bound=len(knots(B))*(1+len(knots(B))), cases=menus))
    return result


def offers():
    rows = []
    B, D = shifted(0), coin(1, "1/2")
    assert two(B, B) == ONE/3 and two(B, D) == ONE/2
    for name, k in [("geo", j) for j in range(1, 6)]+[("uniform", j) for j in range(1, 4)]:
        n = 2*k if name == "geo" else 4*(2**k-1)
        q = geo(n) if name == "geo" else law([F(1, n)]*n)
        d = q[0]/3
        one, both = (k, 2*k) if name == "geo" else (2*k, 2*k+1)
        c = list(range(1, n+1))
        out = optimize_path(q, c, ZERO, one, suffix_prices(B))
        tau = ONE/3+d
        assert out["names"] == one and out["value"] <= tau
        if one > 1:
            assert out["frontier"][one-2] > tau
        code = least(q, c, ZERO, out["witness"]["hit"])
        base = checks(q, c, ZERO, code, [B, D])
        weight = severity(B, D, d)
        assert base["losses"][0]["regret"] <= tau < weight*base["losses"][1]["regret"]
        targets = sweep(q, c, ZERO, B, d)
        common = least(q, c, ZERO, targets["code"]["hit"])
        assert common["names"] == both
        joint = checks(q, c, ZERO, common, [B, D])
        assert max(u["regret"]*w for u, w in zip(joint["losses"], [1, weight])) <= tau
        rows.append(dict(kind=name, k=k, n=n, d=d, tau=tau, rate=weight,
                         first=dict(code=table(code), **base), both=dict(code=table(common), **joint)))
    return rows


def direct(n, hit, tasks):
    # The purchased report is the first retained rank. Charge and
    # probability checks do not use a lower-hull decoder.
    q = geo(n)
    p = [ZERO]*n
    assert hit == sorted(set(hit)) and hit[-1] == n-1 and hit[0] >= 0
    for i, z in enumerate(q):
        j = next(v for v in hit if i <= v)
        assert i+1+(n-j-1) <= n
        p[j] += z
    return [evaluate(law(p), q, shifted(x))["regret"] for x in tasks]


def shifts():
    rows = []
    for n in range(2, 13):
        q, c = geo(n), list(range(1, n+1))
        S, rmax = 2**n-1, n//2
        tau = ONE/3+q[0]/3
        for x in sorted({ZERO, F(1, 10**50), F(1, 1000), F(1, 7), F(1, 3)-F(1, 10**8)}
                        | {F(2, 3*4**(r-1)) for r in range(2, rmax+1)}):
            C = shifted(x)
            assert phi(C) == ONE/3
            assert min(min(r) for r in C) > 0
            opt = optimize_path(q, c, ZERO, n, suffix_prices(C))
            risk = opt["frontier"]
            assert risk[-1] == ONE/3
            price = 1+next(i for i, v in enumerate(risk) if v <= tau)
            if x > 0 or n % 2 == 0:
                assert price == (n if x else n//2)
            # All widths and inverse breakpoints, including exact ties.
            splits = []
            for m, optimum in enumerate(risk, 1):
                win = best_price(n, m, x)
                assert win["regret"] == optimum and len(win["hit"]) == m
                vals = direct(n, win["hit"], (ZERO, x/2, x))
                assert max(vals) == vals[-1] == optimum
                cut = affordable(n, x, optimum-ONE/3)
                min_width = 1+risk.index(optimum)
                assert n-sum(cut)//2 == min_width
                splits.append((win["isolated"], min_width))
            winners = []
            for r in range(1, rmax+1):
                if x*4**(r-1) > 2*ONE/3:
                    continue
                keep = [j for j in range(n) if j >= 2*r or j % 2 == 1]
                code = least(q, c, ZERO, keep)
                trial = checks(q, c, ZERO, code, [shifted(z) for z in (ZERO, x/2, x)])
                claim = ONE/3+(ONE/3+x*4**(r-1))/S
                assert risk[n-r-1] == claim
                assert [t["regret"] for t in trial["losses"]] == [
                    ONE/3+(ONE/3+z*4**(r-1))/S for z in (ZERO, x/2, x)]
                sample = dict(code=table(code)) if (n == 8 and x == F(1, 1000)) else {}
                winners.append(dict(r=r, regret=claim, **trial, **sample))
            rows.append(dict(n=n, x=x, frontier=risk, at_target=price, splits=splits, winners=winners))
    return rows


def shared():
    rows = []
    for n in range(1, 11):
        S = 2**n-1
        for h in range(5):
            menu = []
            for j, x in enumerate((ZERO, F(1, 10**17), F(1, 16), F(1, 6), F(1, 4))):
                t = (7*h+3*j+n*n) % (n+1)
                if (h+j) % 2:
                    v = (ONE/3+x)*(2**t-1)
                else:
                    v = ONE/3+x*2**max(t-1, 0)
                menu.append((x, v/S))
            result = joint_width(n, menu)
            scores = direct(n, result["hit"], [x for x, _ in menu])
            for w, (x, d), g in zip(result["individual"], menu, scores):
                assert g/(1+3*d) <= ONE/3
                assert best_price(n, w, x)["regret"] <= ONE/3+d
                if w > 1:
                    assert best_price(n, w-1, x)["regret"] > ONE/3+d
            rows.append(dict(n=n, tasks=menu, scores=scores, plan=result))
    sharp = []
    for k in (2, 3, 4, 5, 6, 8, 12, 16, 32, 64, 128, 512, 1024):
        n = 2*k
        tasks = [(ZERO, F(1, 3*(2**n-1))), (F(1, 4), F(2**k, 3*(2**n-1)))]
        result = joint_width(n, tasks, construct=n<=64)
        assert result["cuts"] == [(1, n-1), (k-1, k+1)]
        assert result["individual"] == [k, k] and result["names"] == (3*k-1)//2
        scores = direct(n, result["hit"], [x for x, d in tasks]) if n <= 64 else None
        if scores:
            assert all(z/(1+3*d) <= ONE/3 for z, (_, d) in zip(scores, tasks))
        sharp.append(dict(k=k, plan=result, scores=scores))
    return dict(families=rows, sharp=sharp)


def reopt():
    # A fixed noncanonical row is not certified individually by upper tests.
    q = law(["1/4"]*4)
    C = coin("3/5", "2/5")
    code = dict(names=2, hit=[1, 3], writer=[0, 0, 1, 1],
                decoder=[[0, 1, 0, 0], [0, 0, 0, 1]],
                output=law([0, "1/2", 0, "1/2"]))
    c = list(range(4))
    verify_code(q, c, ZERO, code)
    old = evaluate(code["output"], q, C)
    bound = two((code["output"], q), C)
    new = least(q, c, ZERO, code["hit"])
    cert = checks(q, c, ZERO, new, [C])
    assert bound == ONE/2 > old["regret"] == F(7, 20) == cert["losses"][0]["regret"]
    return dict(q=q, C=C, fixed=code, costs=old, bound=bound, revised=table(new), **cert)


def fmt(x):
    if isinstance(x, F):
        return str(x)
    raise TypeError(str(type(x)))


if __name__ == "__main__":
    print(json.dumps(dict(menus=finite(), offers=offers(), shifts=shifts(), shared=shared(), reopt=reopt()),
                     default=fmt, sort_keys=True, indent=2))
