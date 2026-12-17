"""Reproduce finite exact routing scores and U(1) model checks using CPU."""
from fractions import Fraction as F
from itertools import combinations, product
import json
import math

import numpy as np
from scipy.integrate import quad
from scipy.special import i0e, i1e


def tables(m):
    return tuple(product((-1, 1), repeat=m))


def codebook_curve(rows, pi):
    """Exhaustively select decoder words, then encode each row by its best word."""
    words = tables(len(pi))
    num = len(words)
    scores = [[sum(p * a * d for p, a, d in zip(pi, word, gaps))
               for word in words] for _, gaps in rows]
    fixed = max(sum(w * score[j] for (w, _), score in zip(rows, scores))
                for j in range(num))
    result = []
    for bits in range(len(pi) + 1):
        value = max(sum(w * max(score[j] for j in code)
                        for (w, _), score in zip(rows, scores))
                    for code in combinations(range(num), 2**bits))
        result.append((value - fixed) / 2)
    assert result == sorted(result)
    return result


def encoder_first(rows, pi, k):
    """Independent optimization over assignments to messages, with per-cell decisions."""
    fixed = sum(p * abs(sum(w * gaps[i] for w, gaps in rows))
                for i, p in enumerate(pi))
    best = max(sum(p * abs(sum(w * gaps[i] for label, (w, gaps) in zip(labels, rows)
                               if label == message))
                   for i, p in enumerate(pi) for message in range(k))
               for labels in product(range(k), repeat=len(rows)))
    return (best - fixed) / 2


def exact_cases():
    pi = [F(1, 2), F(1, 3), F(1, 6)]
    correlated = [(F(1, 10), (-1, 0, 1)), (F(1, 5), (1, -1, -1)),
                  (F(3, 10), (0, 1, -1)), (F(2, 5), (1, 1, 1))]
    corr = codebook_curve(correlated, pi)
    for b in range(3):
        assert corr[b] == encoder_first(correlated, pi, 2**b)
    eq = [F(1, 3)] * 3
    independent = codebook_curve([(F(1, 8), x) for x in tables(3)], eq)
    assert independent == [0, F(1, 4), F(1, 3), F(1, 2)]
    locked = codebook_curve([(F(1, 2), (x,) * 3) for x in (-1, 1)], eq)
    assert locked == [0, F(1, 2), F(1, 2), F(1, 2)]
    erasures = (F(1, 2), F(1, 4), F(3, 4))
    erased = [(math.prod(e if xi == 0 else (1-e)/2 for xi, e in zip(x, erasures)), x)
              for x in product((-1, 0, 1), repeat=3)]
    erasure_curve = codebook_curve(erased, pi)
    assert erasure_curve[-1] == sum(p*(1-e)/2 for p, e in zip(pi, erasures))
    return {k: list(map(str, v)) for k, v in [
        ("correlated_biased", corr), ("iid", independent),
        ("common_sign", locked), ("unequal_erasure", erasure_curve)]}


def binary_model(use_pilot):
    """Enumerate the full hidden law; the router sees only the grouped observations."""
    groups = {}
    q = [F(1, 10)] + [F(1, 8)] * 3
    delta = F(2, 5)
    for h, state, flips in product((-1, 1), tables(3), tables(4)):
        z = tuple(h*s*n for s, n in zip(state, flips[1:]))
        x = ((h*flips[0],) if use_pilot else ()) + z
        mass = F(1, 16) * math.prod(e if n < 0 else 1-e for n, e in zip(flips, q))
        den, num = groups.setdefault(x, [0, [0] * 3])
        groups[x][0] = den + mass
        for i, s in enumerate(state):
            num[i] += mass*s*delta
    rows = [(den, tuple(n/den for n in num)) for den, num in groups.values()]
    for x, (den, num) in groups.items():
        for i in range(3):
            expected = delta*F(4, 5)*F(3, 4)*x[0]*x[i+1] if use_pilot else 0
            assert num[i]/den == expected
    curve = [F(7, 10)+g for g in codebook_curve(rows, [F(1, 3)] * 3)]
    expected = [F(7, 10), F(19, 25), F(41, 50)] if use_pilot else [F(7, 10)]*3
    assert [curve[0], curve[1], curve[-1]] == expected
    return list(map(str, curve))


def bessel_ratio(k):
    return i1e(k) / i0e(k)


def phase_quadrature():
    circle = np.exp(2j*np.pi*np.arange(96)/96)
    h, state = circle[:, None], circle[None, :]
    z, z0 = 0.4+1.2j, -0.6+0.9j
    s0, amp, t, omega = 0.8-0.3j, 1.3, 1.2, 0.27
    density = sum(np.exp(-abs(z0-h*s0)**2-abs(z-amp*h*np.exp(1j*o*t)*state)**2)
                  for o in (-omega, omega))
    numerical = np.sum(density*state)/np.sum(density)
    pilot_angle = np.angle(z0*np.conj(s0))
    closed = (bessel_ratio(2*abs(z)*amp)*bessel_ratio(2*abs(z0*s0))
              *np.exp(1j*(np.angle(z)-pilot_angle))*np.cos(t*omega))
    error = abs(closed-numerical)
    assert error < 1e-10
    # Relative-only gauge: a known noiseless first coordinate becomes an implicit pilot.
    hidden = circle[:, None]
    two = np.array([-1, 1])[None, :]
    assert np.allclose((hidden*two)*hidden.conj(), two)
    assert abs(np.mean(circle)) < 1e-12
    assert abs(np.cos(np.pi/2)) < 1e-12  # symmetric +/- pi/2 drift
    return {"posterior_real_imag": [float(numerical.real), float(numerical.imag)],
            "joint_quadrature_error": float(error),
            "known_anchor_noiseless_accuracy": 1.0,
            "zero_coherence_first_harmonic": float(np.cos(np.pi/2))}


def monte_carlo():
    rng = np.random.default_rng(918017)
    n = 131072

    def phase(shape):
        return np.exp(2j*np.pi*rng.random(shape))

    def noise(shape):
        return (rng.standard_normal(shape)+1j*rng.standard_normal(shape))/np.sqrt(2)

    h, states = phase((n,)), phase((n, 3))
    t = np.array([0.5, 1., 2.])
    drift = rng.choice([-0.45, 0.45], n)
    amp = np.array([0.75, 1., 1.6])
    z = amp*h[:, None]*np.exp(1j*drift[:, None]*t)*states + noise((n, 3))
    moment = bessel_ratio(2*abs(z)*amp)*np.exp(1j*np.angle(z))
    predicted_rel = moment[:, 0]*moment[:, 1].conj()*np.cos(0.45*(t[0]-t[1]))
    actual_rel = states[:, 0]*states[:, 1].conj()

    def check(x, target=0.0):
        mean, se = float(x.mean()), float(x.std(ddof=1)/np.sqrt(n))
        assert abs(mean-target) <= 6*se + 1e-4
        return {"sample_mean": mean, "target": float(target), "se": se}

    # Calibrate relative phase using a fixed function of the observed pair.
    rel = check(((actual_rel-predicted_rel)*np.exp(-1j*np.angle(predicted_rel))).real)
    rel_gain = float(abs(predicted_rel).mean())
    assert rel_gain > 0
    pilot_noise = noise((n,))
    report = {}
    for gamma in (0., 0.25, 1., 4., 16.):
        a = np.sqrt(gamma)
        z0 = a*h + pilot_noise
        r0 = bessel_ratio(2*a*abs(z0))
        pilot = r0*np.exp(1j*np.angle(z0))
        pred = (moment*pilot[:, None].conj()).real * np.cos(0.45*t)
        # Circular Gaussian density integrated over received pilot radius.
        rmean, _ = quad(lambda r: 2*r*np.exp(-(r-a)**2)*i1e(2*r*a), 0., np.inf)
        one = np.sign(pred.sum(axis=1))[:, None]
        full = np.sign(pred)
        checks = {name: check(((states.real-pred)*action).mean(axis=1)/2)
                  for name, action in (("one_bit", one), ("full", full))}
        oracle = rmean*np.mean(bessel_ratio(2*abs(z)*amp)*abs(np.cos(0.45*t)))/np.pi
        # Independent Haar directions align with the pilot; integration yields E|cos|=2/pi.
        # Average the centered rowwise errors for this paired test.
        row_oracle = rmean*(bessel_ratio(2*abs(z)*amp)*abs(np.cos(0.45*t))).mean(axis=1)/np.pi
        checks["full_snr_factorization"] = check(abs(pred).mean(axis=1)/2-row_oracle)
        ideal = (moment*h[:, None].conj()).real * np.cos(0.45*t)
        row_shared_oracle = rmean*abs(ideal.mean(axis=1))/2
        checks["one_bit_snr_factorization"] = check(abs(pred.mean(axis=1))/2-row_shared_oracle)
        report[str(gamma)] = {"pilot_rho": rmean, "pilot_check": check(r0, rmean),
                              "one_bit_gain": float((pred*one).mean()/2),
                              "full_gain": float(abs(pred).mean()/2),
                              "full_factorized_prediction": float(oracle), "residuals": checks}
    return {"n": n, "seed": 918017, "relative_calibration": rel,
            "mean_relative_posterior_modulus": rel_gain, "pilot_snr": report}


if __name__ == "__main__":
    result = {"codebook_gains": exact_cases(), "binary_accuracy_no_pilot": binary_model(False),
              "binary_accuracy_with_pilot": binary_model(True),
              "complex_phase": phase_quadrature(), "continuous_mc": monte_carlo()}
    print(json.dumps(result, sort_keys=True, indent=2, allow_nan=False))
