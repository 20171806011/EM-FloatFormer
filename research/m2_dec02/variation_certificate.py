"""Exact integer certificates for the two variational collision tests."""

import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "m2_stein_closure"))
from verify import SCALE, overlap_encloser, upper_sqrt


UNIT = 10**12
ETA = F(1, 10**7)
LAYERS = 1024


def ceil_div(x, y):
    return -(-x // y)


def shell(height):
    radius = F(171, 50)
    step = radius / LAYERS
    curvature = ((radius + ETA)**2 / 16 + (radius + ETA) / 4 + F(1, 2)) / 2
    assert curvature < 2
    correction = ceil(UNIT * step**2 / 4)
    heights = [height(j * step) for j in range(LAYERS + 1)]
    assert min(heights) > correction
    inverses = [ceil_div(UNIT**2, h - correction) for h in heights]
    twice_sum = 2 * sum(inverses) - inverses[0] - inverses[-1]
    cost = step * twice_sum / (2 * UNIT)
    threshold = F(1621026597, 10**9)
    assert 6 * cost < threshold**2 * radius**3
    print(f"flat/flat: {LAYERS + 1} nodes, radius={radius}, eta={ETA}")
    print(f"inverse-overlap integral <= {cost}")
    print(f"sqrt(6*cost/radius^3) < {upper_sqrt(6 * cost / radius**3)} < {threshold}")
    return heights


def asymmetric(height):
    # The ordinary-risk endpoint is weighted by (d-z)_+.  The other endpoint
    # uses a piecewise constant weight.  All interval tests use the smaller
    # value of the tent and of H at the right end of the cell.
    d, end, switch = F(524, 100), F(459, 100), F(170, 100)
    ratio = F(23, 20)
    step = end / LAYERS
    den = 100 * LAYERS
    previous = floor(ratio * (d - switch) * height(switch))
    rows = []
    moment = F(0)
    cost = d**2 / 2
    for j in range(LAYERS):
        left, right = j * step, (j + 1) * step
        tent_numerator = 524 * LAYERS - 459 * (j + 1)
        h = height(right)
        level = min(previous, floor(ratio * (d - right) * h))
        divisor = 2 * tent_numerator * h - level * den
        assert divisor > 0 and level > 0
        good_weight = ceil_div(level * tent_numerator * UNIT, divisor)
        assert level * (good_weight * den + tent_numerator * UNIT) <= (
            2 * good_weight * tent_numerator * h
        )
        rows.append((h, level, good_weight))
        moment += F(level, UNIT) * (right**3 - left**3) / 3
        cost += F(good_weight, UNIT) * step
        previous = level
    threshold = F(1846213033, 10**9)
    assert cost < threshold**2 * moment
    print(f"one flat risk: {LAYERS} cells, d={d}, cutoff={end}, eta={ETA}")
    print(f"risk cost = {cost}; grid variance moment = {moment}")
    print(f"sqrt(cost/moment) < {upper_sqrt(cost / moment)} < {threshold}")
    return rows


def lean_list(items, render):
    chunks = []
    for start in range(0, len(items), 32):
        chunk = ", ".join(render(item) for item in items[start : start + 32])
        chunks.append(f"    [{chunk}]")
    return "List.flatten [\n" + ",\n".join(chunks) + "]"


def emit_lean(path, heights, rows):
    # Only integers are supplied. Lean independently checks chord corrections,
    # reciprocal rounding, all cell inequalities, monotonicity and both sums.
    hs = lean_list(heights, str)
    rs = lean_list(rows, lambda row: "⟨" + ", ".join(map(str, row)) + "⟩")
    content = f"""import Variation

namespace M2Variation.Nodes

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def shellHeights : List Nat := {hs}

def hybridRows : List Row := {rs}

theorem checkedShell : shellCertified {LAYERS} shellHeights = true := by decide +kernel

theorem checkedHybrid : hybridCertified {LAYERS} hybridRows = true := by decide +kernel

#print axioms checkedShell
#print axioms checkedHybrid

end M2Variation.Nodes
"""
    path.write_bytes(content.encode("utf-8"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-lean", type=Path, metavar="PATH")
    args = parser.parse_args()
    enclose = overlap_encloser()

    @lru_cache(maxsize=None)
    def height(z):
        lo, _ = enclose(z + ETA)
        return lo * UNIT // SCALE

    heights = shell(height)
    rows = asymmetric(height)
    if args.emit_lean is not None:
        emit_lean(args.emit_lean, heights, rows)


if __name__ == "__main__":
    main()
