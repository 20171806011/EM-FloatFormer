"""Finite-action, exact-output-support minimax cross-check; no numeric tolerances."""
from functools import lru_cache
from itertools import product

STATES = tuple(product((-1, 1), repeat=2))

def probes(cuts):
    """One representative of every interval and boundary, scaled by 2."""
    cuts = sorted(set(cuts))
    return [2 * cuts[0] - 1, 2 * cuts[-1] + 1] + [2 * a for a in cuts] + [
        a + b for a, b in zip(cuts, cuts[1:])
    ]

@lru_cache(None)
def report_masks(t, eta, bias):
    centers = [(s1*t[0], s2*t[1]) for s1,s2 in STATES]
    # World supports are closed strips in d=y1-y2 and, if B is finite,
    # closed axis-aligned strips in y1 and y2. Pairwise intervals suffice.
    ds = [x-y+q for x,y in centers for q in (-2*eta,2*eta)]
    if bias is None:
        ys = ((d, 0) for d in probes(ds))
    else:
        radius = eta+bias
        xs = [x+q for x,y in centers for q in (-radius,radius)]
        zs = [y+q for x,y in centers for q in (-radius,radius)]
        # Sweep the hyperplane arrangement, including its boundaries.
        # x representatives have denominator 2; y representatives denominator 4.
        xs = xs + [z+d for z in zs for d in ds]
        ys = ((2*x,y) for x in probes(xs)
              for y in probes([2*z for z in zs] + [x-2*d for d in ds]))
    k = 2 if bias is None else 4
    r = None if bias is None else eta+bias
    masks = set()
    for x,y in ys:
        mask = 0
        for i,(a,b) in enumerate(centers):
            if abs(x-y-k*(a-b)) <= k*2*eta and (
                r is None or (abs(x-k*a) <= k*r and abs(y-k*b) <= k*r)
            ):
                mask |= 1 << i
        if mask:
            masks.add(mask)
    return tuple(sorted(masks))

def minimum(eta, bias, price):
    # Both signs of each nonzero pilot are allowed. An all-zero action can
    # be skipped: all its possible readouts are compatible with all worlds.
    threshold = eta + min(eta, eta if bias is None else bias)
    upper = (threshold+1)*sum(price)
    actions = [((a,b), abs(a)*price[0]+abs(b)*price[1])
               for a in range(-upper//price[0],upper//price[0]+1)
               for b in range(-upper//price[1],upper//price[1]+1)
               if 0 < abs(a)*price[0]+abs(b)*price[1] <= upper]
    actions.sort(key=lambda row: row[1])
    @lru_cache(None)
    def can(mask, budget):
        if mask.bit_count() <= 1:
            return True
        for t, charge in actions:
            if charge > budget:
                break
            successors = {mask & r for r in report_masks(t,eta,bias)} - {0}
            if mask not in successors and all(can(r,budget-charge) for r in successors):
                return True
        return False
    lo, hi = 0, upper
    assert can(15,hi)
    while lo < hi:
        mid = (lo+hi)//2
        if can(15,mid):
            hi = mid
        else:
            lo = mid+1
    return lo, upper

if __name__ == "__main__":
    for eta, bias in [(0,0),(0,None),(1,0),(1,1),(1,2),(1,None),
                      (2,0),(2,1),(2,2),(2,3),(2,None),(4,1),(4,None)]:
        for price in [(1,1),(2,1),(1,3)]:
            observed, expected = minimum(eta,bias,price)
            assert observed == expected, (eta,bias,price,observed,expected)
            print(eta, "inf" if bias is None else bias, *price, observed, sep="\t")
