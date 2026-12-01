"""Replay the rational tent certificate and finite Gaussian decoder checks."""

import argparse
import json
from fractions import Fraction as F
from math import ceil, cos, erfc, exp, floor, isqrt, log, pi, sin, sqrt
from pathlib import Path


OUT = Path(__file__).with_name("results.json")
SCALE = 10**18
RADIUS = F(21, 5)
LAYERS = 1536
MESH = 384


def ceildiv(x, y):
    return -(-x // y)


def exp_bounds(y):
    """Enclose exp(-y) in integer units, via alternating series and squaring."""
    z = y / 256
    assert 0 <= z <= 1
    term = partial = F(1)
    for k in range(1, 10):
        term *= -z / k
        partial += term
    lo = floor(SCALE * partial)
    hi = ceil(SCALE * (partial - term * z / 10))
    for _ in range(8):
        lo = lo * lo // SCALE
        hi = ceildiv(hi * hi, SCALE)
    return lo, hi


def normalization():
    """Bounds for 1/sqrt(2*pi), using Machin's arctangent identity."""
    def atan(inv):
        x = F(1, inv)
        lo = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(12))
        return lo, lo + x**25 / 25
    a, b = atan(5)
    c, d = atan(239)
    low_pi, high_pi = 16*a-4*d, 16*b-4*c
    lo = isqrt(floor(SCALE**2 / (2*high_pi)))
    hi = isqrt(floor(SCALE**2 / (2*low_pi))) + 1
    return lo, hi


def overlap_encloser():
    """Simultaneous trapezoid enclosures of the Gaussian binary overlap."""
    mesh = MESH
    base = [exp_bounds(F(k*k, 2*mesh**2)) for k in range(8*mesh+1)]
    norm_lo, norm_hi = normalization()
    # integral_8^infty exp(-x^2/2) dx <= exp(-32)/8.
    tail = F(exp_bounds(F(32))[1], 8*SCALE)

    def bounds(radius):
        assert 0 <= radius <= 6
        pref_lo, pref_hi = exp_bounds(radius**2 / 8)
        step_lo, step_hi = exp_bounds(radius / (2*mesh))
        # h(x) = exp(-x^2/2)*2u/(1+u^2), u=exp(-radius*x/2).
        # 2u/(1+u^2) is increasing on [0,1].
        u_lo = u_hi = SCALE
        sum_lo = sum_hi = SCALE  # twice the composite trapezoid numerator at x=0
        for k, (g_lo, g_hi) in enumerate(base[1:], 1):
            u_lo = u_lo * step_lo // SCALE
            u_hi = min(SCALE, ceildiv(u_hi * step_hi, SCALE))
            f_lo = (2*g_lo*u_lo*SCALE) // (SCALE**2 + u_lo*u_lo)
            f_hi = ceildiv(2*g_hi*u_hi*SCALE, SCALE**2 + u_hi*u_hi)
            weight = 1 if k == 8*mesh else 2
            sum_lo += weight * f_lo
            sum_hi += weight * f_hi
        # |h''| <= 1 + radius + radius^2/4: both |(x^2-1) exp(-x^2/2)|
        # and x exp(-x^2/2) are <=1, |sech'| and |sech''| are <=1.
        err = F(8, 12*mesh**2) * (1 + radius + radius**2/4)
        integral_lo = F(sum_lo, 2*mesh*SCALE) - err
        integral_hi = F(sum_hi, 2*mesh*SCALE) + err + tail
        lo = floor(integral_lo * pref_lo * norm_lo / SCALE)
        hi = ceil(integral_hi * pref_hi * norm_hi / SCALE)
        assert 0 < lo < hi
        return lo, hi

    return bounds


def upper_sqrt(value):
    """A rational upper enclosure, including exact square arguments."""
    return F(isqrt(floor(SCALE**2 * value)) + 1, SCALE)


def ray_check(enclose):
    delta = RADIUS / LAYERS
    # For V(x)=(d-x)H(x), |V''|<8 on [0,4.2]. Subtract delta^2
    # at nonterminal nodes. On the final cell |H'|<1 handles its zero endpoint.
    heights = []
    for j in range(LAYERS):
        x = j * delta
        lo, _ = enclose(x)
        heights.append((RADIUS-x) * F(lo, SCALE) - delta**2)
    heights.append(F(0))
    slopes = [(a-b)/delta for a, b in zip(heights, heights[1:])]
    assert min(slopes) > 0
    n = max(range(1, LAYERS+1), key=lambda k: (heights[0]-heights[k])/k)
    pooled = (heights[0]-heights[n])/(n*delta)
    assert all(heights[0]-heights[k] <= pooled*k*delta for k in range(1, n+1))
    slopes[:n] = [pooled] * n
    upper = delta/RADIUS**2 * sum(upper_sqrt(24/slope) for slope in slopes)
    assert upper < F(229, 100), float(upper)
    return {
        "certified_ray_product": "229/100",
        "tent_radius": str(RADIUS),
        "integration_subdivisions_per_unit": MESH,
        "radial_layers": LAYERS,
        "pooled_layers": n,
        "upper_bound_times_1e9_ceil": ceil(upper*10**9),
    }


def pair_barrier(enclose):
    # Monotonic H: (j+1)^2 H(j/J)/J^2 bounds a full interval.
    grid = 64
    peak = max(F((j+1)**2, grid**2) * F(enclose(F(j, grid))[1], SCALE)
               for j in range(6*grid))
    # For d>=6, d^2 exp(-d^2/8)/2 decreases.
    tail = F(18*exp_bounds(F(9, 2))[1], SCALE)
    assert max(peak, tail) < 1
    return {"mesh": "1/64", "upper_times_1e6_ceil": ceil(max(peak, tail)*10**6)}


def normal_cdf(x):
    return erfc(-x/sqrt(2)) / 2


def normal_pdf(x):
    return exp(-x*x/2)/sqrt(2*pi)


def rounded(x):
    return round(x, 11)


def periodic_checks():
    # Dimensionless units sigma=1. Conditional expectations via normal bin masses.
    # The staircase m*P on bin [(m-.5)P,(m+.5)P) has mean x-smoothed_saw(x).
    rows = []
    for period in (1.0, 2.0, 4.0, 8.0, 16.0):
        x = .19 * period
        terms = [(j, (-1)**(j+1)*period/(pi*j)*exp(-2*(pi*j/period)**2))
                 for j in range(1, 80)]
        phase = 2*pi*x/period
        saw = sum(a*sin(j*phase) for j, a in terms)
        q = x - saw
        qp = 1-sum(a*(2*pi*j/period)*cos(j*phase) for j, a in terms)
        qpp = sum(a*(2*pi*j/period)**2*sin(j*phase) for j, a in terms)
        mean = second = score1 = score2 = total = 0.
        for k in range(floor((x-14)/period)-1, ceil((x+14)/period)+2):
            left, right = (k-.5)*period-x, (k+.5)*period-x
            mass = (normal_cdf(-left)-normal_cdf(-right) if left >= 0
                    else normal_cdf(right)-normal_cdf(left))
            height = k*period
            mean += height*mass
            second += height**2*mass
            score1 += height*(normal_pdf(left)-normal_pdf(right))
            score2 += height*(left*normal_pdf(left)-right*normal_pdf(right))
            total += mass
        assert abs(total-1) < 1.e-13
        assert max(abs(q-mean), abs(qp-score1), abs(qpp-score2)) < 5.e-13
        variance = second-mean**2
        lower = qp**2 + qpp**2/2
        assert variance >= lower-2.e-13
        rows.append(dict(period_over_sigma=period, phase_fraction=.19,
                         first_harmonic_damping=rounded(exp(-2*(pi/period)**2)),
                         smoothed_saw=rounded(saw), staircase_gain=rounded(qp),
                         variance=rounded(variance), two_chaos_floor=rounded(lower)))
    return rows


def replica_checks():
    """Actual residue-and-pilot decoder. Integrate over sensor noise for each state."""
    r, kappa, radix = 1/64, 1.5, 128
    fine, period = r/4, radix*r/4
    queries = (0., .125, .5, .8, 1.)
    rows = []
    for delta in (0, 1):
        worst = 0.
        tested = 0
        for i in range(9):
            s = log(1+(i+.5)/9)
            anchor = floor(s/sqrt(r))*sqrt(r) if delta else 0.
            gain = 1+delta*exp(anchor)
            intercept = delta*exp(anchor)*(1-anchor)
            f = s+delta*exp(s)
            for j in range(7):
                v = (j+.25)/7
                for k in range(11):
                    z = (k+.4)/11
                    pilot_bin = floor((z-gain*v)/r+.5)
                    residues = [floor((z-t*f)/fine+.5) % radix for t in queries]
                    for t, digit in zip(queries, residues):
                        target = z-t*f
                        center = r*pilot_bin+gain*(v-t*s)-t*intercept
                        noise = kappa*r*gain
                        origin = fine*digit
                        near = floor((center-origin)/period+.5)
                        risk = mass_sum = 0.
                        span = ceil(16*noise/period)+2
                        for rep in range(near-span, near+span+1):
                            height = origin+rep*period
                            a = (height-period/2-center)/noise
                            b = (height+period/2-center)/noise
                            mass = (normal_cdf(-a)-normal_cdf(-b) if a >= 0
                                    else normal_cdf(b)-normal_cdf(a))
                            risk += mass*((height-target)/r)**2
                            mass_sum += mass
                        assert abs(mass_sum-1) < 2.e-14
                        assert risk < 1
                        worst = max(worst, risk)
                        tested += 1
        rows.append(dict(delta=delta, query_state_pairs=tested,
                         maximum_tested_risk_over_r_squared=rounded(worst)))
    return dict(r=r, kappa=kappa, radix=radix, queries=queries, diagnostics=rows)


def generate():
    enclose = overlap_encloser()
    return {"certified_tent": ray_check(enclose), "binary_overlap": pair_barrier(enclose),
            "gaussian_periodic_readout": periodic_checks(), "finite_query_replicas": replica_checks()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    data = generate()
    serialized = json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    if args.check:
        if OUT.read_bytes() != serialized.encode("utf-8"):
            raise SystemExit("FAIL: results.json differs from recomputation")
        print("PASS: rational certificates and Gaussian decoder checks")
    else:
        OUT.write_bytes(serialized.encode("utf-8"))
        print("Wrote results.json")


if __name__ == "__main__":
    main()
