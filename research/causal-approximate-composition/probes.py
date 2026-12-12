"""Source-independent challenges for mirror experiments. No floating point."""
from profiles import F, ZERO, ONE, exact, coin, pair, phi, two
from margin import margins

HALF, BASE = F(1, 2), F(1, 8)


def mirror(c):
    c = exact(c)
    if not 0 < c < 1:
        raise ValueError("need odds in (0,1)")
    return coin(1/(1+c), c/(1+c))


def menu(c, rho):
    """The three tests. Their order is left, middle, rare."""
    c, rho = exact(c), exact(rho)
    B = mirror(c)
    if not 0 < rho <= min(1-c, c/(1+c)):
        raise ValueError("positive floor outside the three-test range")
    H = coin(1, c), B, coin((1-rho)*c, 1-rho)
    assert all(min(V) >= rho for U, V in H)
    return H


def prices(A, c, rho):
    """Exact maximal J(A,C)-J(B,C) with and without the right-atom floor."""
    A, c, rho = pair(*A), exact(c), exact(rho)
    H = menu(c, rho)
    B = H[1]
    X, Y = phi(A[::-1], 1/c)*c, phi(A, 1/c)*c
    R = c+(1-c)/rho
    extra = phi(A[::-1], R)
    values = (X, (X+Y)/(1+c), (1-rho)*Y+rho*extra)
    all_tests = max(X, Y, values[1])
    assert R >= 1/c
    assert tuple(two(A, C)-two(B, C) for C in H) == values
    assert (1-rho)*all_tests <= max(values) <= all_tests == margins([A], B)["fee"]
    return dict(c=c, floor=rho, A=A, probes=H, deficits=(X, Y), values=values,
                restricted=max(values), unrestricted=all_tests)


def trial(t):
    t = exact(t)
    if not 0 <= t < BASE:
        raise ValueError("out of the three-rank range")
    return pair((F(1, 4), F(1, 4), HALF), (HALF, 3*BASE+t, BASE-t))


def miss(probes, radius):
    """Return a single positive perturbation defeating the supplied finite tests."""
    H, radius = [pair(*C) for C in probes], exact(radius)
    if radius <= 0:
        raise ValueError("positive radius required")
    reserves = [max(v for u, v in zip(U, V) if u >= v > 0)/12 for U, V in H]
    t = min([BASE, radius, *reserves])/2
    A, B = trial(t), mirror(HALF)
    gaps = [two(A, C)-two(B, C) for C in H]
    assert all(a+v <= BASE+t for a, v in zip(gaps, reserves))
    assert all(a < BASE for a in gaps) and 0 < t < radius
    assert margins([A], B)["fee"] == BASE+t
    return dict(probes=H, t=t, radius=radius, A=A, reserves=reserves, gaps=gaps)
