"""Rational certificates with a deadline and a cumulative-hazard budget."""
from fractions import Fraction as Q
from itertools import product


def energy(alpha, power, times):
    return sum(a/t + b*t for a, b, t in zip(alpha, power, times, strict=True))


def exposure(rates, times):
    return sum(h*t for h, t in zip(rates, times, strict=True))


def check_candidate(alpha, power, rates, times, D, H, price, risk_price):
    assert all(a > 0 for a in alpha) and all(b >= 0 for b in power + rates)
    assert all(t > 0 for t in times) and price >= 0 and risk_price >= 0
    slack = D-sum(times)
    spare = H-exposure(rates, times)
    assert slack >= 0 and spare >= 0 and price*slack == risk_price*spare == 0
    effective = [b+price+risk_price*h for b,h in zip(power, rates, strict=True)]
    assert all(c*t*t == a for c,t,a in zip(effective, times, alpha, strict=True))
    for t in product([Q(k, 12) for k in range(1, 19)], repeat=len(times)):
        if sum(t) > D or exposure(rates, t) > H:
            continue
        gap = sum(c*(u-s)**2/u for c,u,s in zip(effective,t,times,strict=True))
        gap += price*(D-sum(t)) + risk_price*(H-exposure(rates,t))
        assert gap == energy(alpha, power, t) - energy(alpha, power, times)
        assert gap > 0 or list(t) == times
    return energy(alpha, power, times)


def main():
    one = Q(1)
    a, p = [one, one], [Q(0), Q(0)]
    assert check_candidate(a,p,[Q(0),Q(3)],[one,Q(1,2)],Q(3,2),Q(3,2),one,one) == 3
    assert energy(a,p,[Q(3,4),Q(3,4)]) == Q(8,3)
    assert exposure([0,3],[Q(3,4),Q(3,4)]) > Q(3,2)
    assert energy(a,p,[Q(2),Q(1,2)]) == Q(5,2)
    # Coincident budgets have unique clocks but many valid price vectors.
    for lam in (Q(0),Q(1,2),one):
        assert check_candidate(a,p,[one,one],[one,one],Q(2),Q(2),lam,one-lam) == 2
    print("M7 joint deadline/hazard optimum 3 at times (1, 1/2), prices (1, 1).")
    print("Separate constraints and nonunique multiplier example verified with exact fractions.")


if __name__ == "__main__":
    main()
