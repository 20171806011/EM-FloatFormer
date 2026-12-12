"""Public task disclosure after writing. Coordinates of thresholds are zero-based."""
from fractions import Fraction as F
from profiles import law, exact, phi, weaker
from ordered import normalize, floor_row, bands
from frontier import least


def late(tasks):
    """Each task = (probabilities, sorted costs, slack, target dictionary).
    The dictionary uses exactly one of box=pair, tv=epsilon or caps={z:limit}.
    Rows must already use the same record order. The writer sees the old
    record, not the task. Only the decoder receives the public task index.
    """
    all_rows, table = [], []
    for t, row in enumerate(tasks):
        q, c, b = normalize(*row[:3])
        if table and len(q) != len(table[0][0]):
            raise ValueError("all tasks need the same old record alphabet")
        goal = row[3]
        floor = floor_row(q, **goal)
        for i, lo, hi in bands(q, c, b, floor):
            all_rows.append((hi, lo, t, i))
        table.append((q, c, b, goal))
    if not table:
        raise ValueError("empty task list")
    hit, packing = [], []
    for hi, lo, t, i in sorted(all_rows):
        if not hit or lo > hit[-1]:
            hit.append(hi)
            packing.append((t, i, lo, hi))
    assert len(hit) == len(packing)
    assert all(x[3] < y[2] for x, y in zip(packing, packing[1:]))
    assert all(any(lo <= x <= hi for x in hit) for hi, lo, _, _ in all_rows)
    proof = []
    for q, c, b, goal in table:
        ref = least(q, c, b, hit)
        if proof:
            assert ref["writer"] == proof[0]["writer"]
        A = (ref["output"], q)
        if "tv" in goal:
            assert phi(A) <= exact(goal["tv"])
        if "box" in goal:
            assert weaker(A, goal["box"])
        if "caps" in goal:
            assert all(phi(A, z) <= exact(v) for z, v in goal["caps"].items())
        proof.append(ref)
    return dict(names=len(hit), hit=hit, packing=packing, writer=proof[0]["writer"],
                witnesses=proof)


def spike_rows(cost, epsilon):
    """The same rows for early, late or withheld task labels."""
    n = len(cost)
    eps = exact(epsilon)
    if n < 2 or cost[-1] <= max(cost[:-1]) or not 0 < eps < F(1, 2):
        raise ValueError("need unique most expensive record and tolerance in (0,1/2)")
    a = min(eps, (F(1, 2)-eps)/2)
    out = []
    for i in range(n-1):
        q = law((1-a)*(j == i)+a/n for j in range(n))
        assert q[i] > F(1, 2)+eps and 1-q[i] <= eps
        out.append((q, cost, 0, dict(tv=eps)))
    return out
