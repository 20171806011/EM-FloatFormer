# What does an uncertain calibration cost in exact endpoint recovery?

**Conditional mathematical diagnostic.** Given the correct start, phase and
sign, suppose the row vector really is an affine image of an ideal rectangular
occupancy profile with certified, simultaneous absolute residual bounds. We
derive the optimal worst-case endpoint span over all possible observations,
and a per-observation exact inverse. A previously hidden distinction is that
**a single shared offset can make the feasible set disconnected**. At the
first ambiguity one can be certain that the endpoint is either 127 or 129,
but not 128.

This is motivated by [the pinned public reader](https://github.com/20171806011/EM-FloatFormer/blob/68f8f36357a24eb9cd8d9936de318cb5d10ece70/research/lv5-falsification-dec14/01-dense-iq/dense_reader.py)
(blob `774af76a3e0ac181a2eafd60cf095b365a1e86e4`).
That reader's `sample` uses start + 769; `measured_stop` is a different,
least-squares fit **after** choosing start, phase and sign. Here the estimator
is a set-valued inverse, *not* a guarantee for either output of that code.
The [0.036 transfer budget](https://github.com/20171806011/EM-FloatFormer/blob/68f8f36357a24eb9cd8d9936de318cb5d10ece70/research/lv5-falsification-dec14/01-dense-iq/DERIVATION.md)
compares two implementations under conditions; it is not an absolute bound
from ideal occupancy. No physical calibration, capture, training or holdout
was performed. This does not modify the pinned experiment or its gates.

## Setup

Partition a record of length N into complete rows of R samples (the motivating
values are 8192 and 128). Fix a correct known start s. The possible ends are
**all** integers s < e ≤ N. Let x_j(e) be the length of [s,e) intersected with
row j, **divided by R**. Assume the following *joint* uncertainty model:

    |z_j − (b + g x_j(e))| ≤ ε                 for every data row
    |z₀* − b| ≤ η₀,    |z₁* − (b + g)| ≤ η₁    auxiliary zero/full readings
    β ≤ b ≤ β + W,     G ≤ g ≤ G + V,          G > 0
    0 ≤ η₀,η₁ ≤ ε,    W,V ≥ 0.

The two auxiliary readings are available independently of the choice of end,
not rows assumed empty or full just because a fit predicted them to be.
One (g,b) must work for every row and both anchors within a hypothesis.
Different candidate ends may require different calibrations. We allow every
residual vector inside these boxes, not just a stochastic noise family.
Repeated readings with no stronger assumptions need not reduce these bounds.
If a real process further constrains the errors, impossibility statements apply
to the specified enlarged model, not automatically to that process.

## Sharp uniform price

Put

    H = 2ε,    A = min(W, 2η₀),    B = 2η₁,
    c₀ = min(A, B + V),     c₁ = min(B, A + V),
    C(t) = (1−t)c₀ + t c₁.

Provided there are two complete rows after the row containing s, *some*
estimator can guarantee the exact end for every admissible observation **iff**

    G > R H + (R−1) max(c₀,c₁) + min(c₀,c₁).                  (1)

Equality is ambiguous. This recovers the known-calibration radius ε < G/(2R).
If W ≥ 2ε and η₀ = η₁ = ε, even with fixed gain, the threshold tightens to
ε < G/(4R), or 1/512 for G=1 and R=128. At fixed gain, c₀=c₁=c=
min(W,2η₀,2η₁): the design must meet **2ε+c < G/R**. For instance ε=0.003,
G=1 and R=128 require c < 0.0018125. By contrast if the pedestal is exactly
known, V ≥ 2ε and η₁ = ε, the radius is G/(4R−2), only 1/510 in the same
example. A precise low anchor alone cannot rescue an uncertain full scale.

### Proof by overlapping observation sets

For earlier and later fractional profiles x ≤ y, observational confusion
means that **one common observation vector including the anchors** is possible
under both, allowing separate legal nuisance pairs (b,g) and (d,k).
This happens iff for every row

    G (y_j − x_j) ≤ H + min(C(x_j), C(y_j)).                    (2)

Necessity: intersection of two equal-radius closed intervals requires their
centers to differ by at most twice the radius. The zero and full center
differences b−d and b+g−d−k are bounded above by c₀ and c₁, using the
gain-width constraint too. Their interpolation at t is bounded by C(t).
The later minus earlier row center is at least G(y−x)−C(x), by using gain
k on the increment, and at least G(y−x)−C(y), by using g instead.

Sufficiency is simultaneous, not a separate parameter fit per coordinate.
Pick

    b = β + c₀,    g = G + max(0, c₁−c₀),
    d = β,         k = G + max(0, c₀−c₁).

These attain both anchor differences, obey the box, and on each row give
exactly G(y−x)−min(C(x),C(y)) for the later minus earlier center. It is ≤ H
by (2) and ≥ −H because c₀,c₁ ≤ H. The componentwise midpoint, including
both anchors, fits both candidates. This supplies a testable ambiguity witness.

For a one-tick change, the largest possible minimum of C across its two ends
is max(c₀,c₁)−|c₀−c₁|/R. The corresponding first or last tick of a full
row is legal. A larger change cannot reduce the left side of (2) or evade
this upper bound on the minimum. Every pair of distinct legal ends differs
by at least one tick in some row, including when s is fractional. This proves
(1). The *local* test (2) does not require room for additional rows.

## Exact worst-case ambiguity diameter

For any observation, let F be its full set of feasible integer ends.
An empty set rejects the assumed bounds or input model. A singleton certifies
the endpoint conditionally. For a nonempty set use max F − min F as diameter;
**do not fill its holes**. The maximum such diameter D over observations is
also the largest separation of two confusable ends by (2).

If G ≤ H + min(c₀,c₁), every pair is confusable, since a whole-row change
passes (2). Thus D=N−floor(s)−1. This does **not** say one observation works
for all ends simultaneously. Otherwise set

    L = R − (s mod R),     rise = max(0, c₁−c₀),   fall = max(0, c₀−c₁),
    Q(z) = floor( [R H + (R−z)c₀ + z c₁] / [G + rise] ),
    P    = floor( R(H+c₀) / (G + fall) ),
    J    = min(ceil(L)−1, Q(L)).

With at least two complete rows after the start row,

    D = P + max(Q(R), J).                                        (3)

Q(z) is the largest increment allowed by (2) for a row ending at occupancy
z/R, before clipping by available ticks. Indeed a change from (z−k)/R to
z/R subtracts k·rise/R from C(z/R) in the minimum. Similarly a change from
0 to k/R permits exactly k≤P. Both P and Q(R) are < R in this regime.
A single changed row therefore contributes at most max(P,Q(R)) ticks:
translate towards the high-C side to maximize overlap. If two endpoints
span an intervening complete row that row would change by R, impossible.
When straddling a boundary, the later row starts empty and contributes ≤ P.
The earlier row ends full and contributes ≤ Q(R), except that the first
row ends at L/R and can contribute at most J because the earlier end must be
an integer strictly greater than s. These bounds are attained: straddle
the boundary after the first row by J and P ticks, or the boundary after
the next row by Q(R) and P. Use (2)'s *same* pair of nuisance values on
both rows. Unchanged rows pose no obstacle. For shorter captures use the
per-end certificate or maximize (2) over legal pairs, not (3) blindly.

The truncation matters. For R=128, G=1, V=W=1, ε=η₀=0.3 and η₁=0,
the diameter at start 0 is 172, but at start 32 is 191. The shortened first
row never reaches the tightly anchored full level.

As a decision consequence, minimax *deterministic integer* absolute error is
ceil(D/2) if the report may be any legal integer (not necessarily feasible):
round the center of the extrema, and use the indistinguishable extreme pair
for the converse. With randomization and worst-case **expected** absolute
error, D/2 is sharp even if outputs must be feasible: mix the two feasible
extrema equally. This distinction is real: deterministic feasible-only
reporting in the example below can miss by two instead of one.

### A sharp hole

Set R=128, s=0, g=1, b in [−1/512,1/512], ε=η₀=η₁=1/512. Give the
zero/full readings 0 and 1, the first two data readings (510,2)/512, and
all subsequent readings zero. e=127 works at b=+1/512; e=129 works at
b=−1/512. But e=128 forces b ≤ −1/512 and b ≥ +1/512 simultaneously.
No farther candidate can fit by (3). Hence F={127,129}; reporting the
midpoint as a *feasible* end is wrong.

## Inverting actual observations

`tail.py` accepts exact integers and `fractions.Fraction` inputs, not binary
floats. All data and both anchor readings are required. Example:

```python
from fractions import Fraction as F
from tail import Law, intervals, witness
d = F(1,512)
p = Law(128, 1, 0, -d, 2*d, d, d, d)
z = (1-2*d, 2*d) + (0,)*62
print(intervals(p, 0, z, 0, 1))     # ((127, 127), (129, 129))
print(witness(p, 0, 128, z, 0, 1))  # None
```

1. `witness` fixes e. Each row, anchor and pedestal constraint is a strip
   lᵢ ≤ b+g tᵢ ≤ uᵢ. Intersect [G,G+V] with **every**
   (tⱼ−tᵢ)g ≤ uⱼ−lᵢ. This eliminates b exactly: choose any surviving g
   and b=maxᵢ(lᵢ−g tᵢ). Failure rejects only that endpoint.
2. `intervals` instead fixes the row j containing the final occupied sample,
   i.e. jR < e ≤ (j+1)R. Other rows and the anchors give a closed bounded
   convex polygon of admissible (g,b), possibly a point or a segment.
   Within j, e = max(s,jR)+R(zⱼ+δ−b)/g for |δ|≤ε. Its continuous image is
   an interval because g>0 and the domain is connected. The endpoints occur
   at vertices and extreme δ: on any convex combination the ratio is a
   weighted mean of vertex ratios with weights proportional to positive
   gains. The code enumerates boundary intersections and both gain faces,
   then intersects the projected interval with the legal integer range.
   Merge only adjacent runs across rows. There are at most as many runs as
   rows. This avoids scanning every integer sample; the simple implementation
   recomputes fixed rows for each possible final row.

## Verification and limits

Run in this directory on a zero-cost CPU. Python 3.11+ standard library;
for Lean put the actual Linux Lean 4.36.0 release binaries, not shims, on PATH.
The fresh replay may take several minutes. No network or Mathlib needed.

```sh
sha256sum -c SHA256SUMS
python3 -B audit.py > /tmp/affine-tail-audit.txt && diff -u audit.txt /tmp/affine-tail-audit.txt
python3 -B verify.py > /tmp/affine-tail-lean.txt && diff -u kernel.txt /tmp/affine-tail-lean.txt
```

- `Tail.lean`: 29 named theorems, `--trust=0`, axiom reports and ordinary
  and `--fresh` leanchecker replay captured in `kernel.txt`. Core Int arithmetic
  uses a common scale for G,V,W,H and the two **doubled** anchor errors
  (`Law.A` is 2η₀ before min with W). The pedestal origin is translated out.
  `confuse_iff` proves (2) for arbitrary ordered tick vectors via intersection
  inequalities and an **explicit common** calibration construction. The
  integer-start geometry normalizes away whole rows before the start; the
  profile is zero outside its support. `span_upper`, `span_attained`,
  `broad_all`, `exact_threshold` prove the span theorem and exact criterion.
  `hole_iff` checks the two-row example on the scaled integer pedestal grid.
  Printed dependencies are drawn from propext, Classical.choice, Quot.sound.
- **Written, not Lean:** passage from common-scale integer overlaps to real
  parameters (including arbitrary real nuisances and midpoint observations),
  fractional starts, the real-valued hole exclusion, minimax loss consequences,
  strip/vertex inversion and its implementation. The cap proof above works
  directly in real arithmetic; there is no rounding of the pedestal to make
  an infeasibility claim.
- `audit.py` uses rational arithmetic throughout. 434 parameter/start cases
  (196 with nonintegral starts), 38,374 endpoint pairs against independent
  three-variable Fourier–Motzkin feasibility in offset difference and both
  gains, 10,300 overlapping. All 434 spans and thresholds match; three cases
  strictly exceed the corresponding aligned-start span due to truncation.
  1,198 observed inversions match 15,406 separate candidate tests. On the
  64×128 grid, 1,834 attained spans across all 128 integer start phases plus
  three fractional starts and 14 laws were checked by constructing candidate
  pairs near two seams or in the broad case at the extremes and verifying
  their intersection independently. This is not an exhaustive large-grid
  pair enumeration. These are synthetic arithmetic checks, not independent
  physical draws or a post hoc calibration of an existing detector.
