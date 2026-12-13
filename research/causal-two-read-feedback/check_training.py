"""Independent primal evaluation and exact dry runs for the price solver."""
from fractions import Fraction as Q
from hashlib import sha256

import prices
import training
import triad
import wedge


def assess(laws, rows, t, k, rounds=None):
    lifts = [(Q(4),)+wedge.scale(3, wedge.mean(law)) for law in laws]
    v = training.train(k, lifts, rows, t, rounds)
    code = training.encode(k, t, v.table)
    physical = []
    for law, row in zip(laws, rows, strict=True):
        n = 1+2*len(law[0][1])**2
        panels, reports = training.execution(code, row)
        outputs = {key: (u, wedge.anchor(n, a)) for key, (u, a) in reports.items()}
        physical.append(wedge.run(law, 1, panels, outputs).extra)
    assert max(physical) <= v.upper+Q(120, 1 << k)
    if rounds is None:
        assert max(physical) <= v.lower+Q(440, 1 << k)
    result = {
        "rounds": v.length, "distinct_prices": v.observed_weights, "k": k,
        "lower": prices.lower_decimal(v.lower, 14),
        "largest_step_lower": prices.lower_decimal(v.best_step_lower, 14),
        "upper_continuous": prices.upper_decimal(v.upper, 14),
        "digital_max": prices.upper_decimal(max(physical), 14),
        "integer_table": tuple(code),
        "table_sha256": sha256(repr(tuple(code)).encode("ascii")).hexdigest(),
    }
    return result


def check_training():
    p = (Q(1), Q(0))
    q = (Q(3, 5), Q(4, 5))
    # Seven word prefix. An online one-name writer covers it and any continuation.
    # Reuse the first two symbols. Once both are known the world ignores older data.
    laws = [wedge.poles(p), wedge.poles(wedge.scale(-1, p)), wedge.poles(p),
            wedge.poles(p), wedge.poles(p), wedge.poles(q), wedge.poles(q, Q(5, 9))]
    rows = (0,)*7
    out = {}
    exact = []
    for l, truth in [(3, 17), (4, 9)]:
        t, = prices.layouts(1, 2, l)
        data = assess(laws, rows, t, 3)
        out["full_L"+str(l)] = data
        assert data["lower"] <= truth <= data["upper_continuous"]
        # Discrete active and inactive outputs provide matching raw upper bounds.
        panels = dict.fromkeys(wedge.B, (Q(1), Q(0), Q(0)))
        answers = {(z, y): (8*z, wedge.anchor(9, 4*y if z > 0 or l == 4 else 0))
                   for z, y in wedge.PAIR}
        assert len(set(answers.values())) == l
        actual = [wedge.run(law, 1, panels, answers).extra for law in laws]
        # A single mixed price suffices for this one-state writer.
        lifts = [(Q(4),)+wedge.scale(3, wedge.mean(law)) for law in laws]
        assert prices.dual([Q(1, 2)]*2+[Q()]*5, lifts, rows, t) == max(actual) == truth
        exact.append(truth)
    assert out["full_L4"]["distinct_prices"] > 1
    # Tied and untied channels, with an actual mixed sign law.
    t = triad.witness((Q(29, 100),)*2, 6)[0]
    out["staggered"] = assess(laws, (0, 2, 1, 2, 1, 1, 0), t, 10, 13)
    # A dyadic angle on the lower boundary must not be rounded down one step.
    assert training.stereographic_floor(8, Q(-4, 5), Q(9, 25)) == -4
    assert training.stereographic_floor(8, Q(4, 5), Q(9, 25)) == 4
    assert training.stereographic_floor(8, Q(-1, 2), Q(3, 4)) == -3
    assert training.stereographic_floor(8, Q(1), Q()) == 8
    out["exact_M1_K2_L3_L4"] = exact
    return out


if __name__ == "__main__":
    print(check_training())
