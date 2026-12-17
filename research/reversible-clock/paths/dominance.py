"""First-departure certificates on the clean line. Python 3.10+ stdlib."""
from fractions import Fraction
from heapq import heappop, heappush
from math import isqrt

SCALE = 10**12


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def graph(n):
    adjacency = []
    for mask in range(1 << n):
        neighbors = []
        for j in range(n):
            if j and not mask & (1 << (j - 1)):
                continue
            other = mask ^ (1 << j)
            level = min(mask.bit_count(), other.bit_count())
            neighbors.append((other, level))
        adjacency.append(neighbors)
    return adjacency


def integer_bounds(x):
    scaled = x * SCALE**2
    lo = isqrt(scaled.numerator // scaled.denominator)
    hi = lo if lo**2 == scaled else lo + 1
    require(lo**2 <= scaled <= hi**2, "invalid square-root bounds")
    return lo, hi


def potential(adjacency, goal, weights):
    distance = {goal: 0}
    queue = [(0, goal)]
    while queue:
        value, state = heappop(queue)
        if value != distance[state]:
            continue
        for neighbor, level in adjacency[state]:
            candidate = value + weights[level][0]
            if neighbor not in distance or candidate < distance[neighbor]:
                distance[neighbor] = candidate
                heappush(queue, (candidate, neighbor))
    require(len(distance) == len(adjacency) and distance[goal] == 0, "goal distances")
    for state, edges in enumerate(adjacency):
        for neighbor, level in edges:
            require(distance[state] <= weights[level][0] + distance[neighbor],
                    "invalid Bellman inequality")
    return distance


def alternative_margin(n, adjacency, weights):
    goal = 1 << (n - 1)
    h = potential(adjacency, goal, weights)
    path = list(range(n)) + list(range(n - 2, -1, -1))
    state = prefix_lo = path_hi = 0
    deviation_lowers = []
    for toggle in path:
        target = state ^ (1 << toggle)
        matched = False
        for neighbor, level in adjacency[state]:
            lo, hi = weights[level]
            if neighbor == target:
                matched = True
                step_lo, step_hi = lo, hi
            else:
                deviation_lowers.append(prefix_lo + lo + h[neighbor])
        require(matched, "invalid baseline")
        prefix_lo += step_lo
        path_hi += step_hi
        state = target
    require(state == goal, "invalid termination")
    if not deviation_lowers:
        require(n == 1, "unexpected deterministic line")
        return None
    return min(deviation_lowers) - path_hi


def verify():
    for n in range(1, 10):
        adj = graph(n)
        levels = [Fraction(2*k+1, 2) for k in range(n)]
        if n <= 8:
            # Unrestricted minimum clock energy per edge equals sqrt(4m).
            weights = [integer_bounds(4*m) for m in levels]
            gap = alternative_margin(n, adj, weights)
            require(gap is None or gap > 0, "alternative energy not separated")
            margin = "no first departure" if gap is None else f"gap >= {gap}/{SCALE}"
            print(f"N={n}: unconstrained A strictly best ({margin})")
        for price in (Fraction(0), Fraction(1, 2), Fraction(10)):
            # Time at price lambda is sqrt(1/(m+lambda)).
            weights = [integer_bounds(1/(m+price)) for m in levels]
            gap = alternative_margin(n, adj, weights)
            require(gap is None or gap > 0, "alternative time not separated")
    print("Time dominance sanity: all walks, sizes 1..9, lambda in {0, 1/2, 10}.")


if __name__ == "__main__":
    verify()
