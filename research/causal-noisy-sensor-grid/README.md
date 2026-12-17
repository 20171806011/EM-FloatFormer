# Exact value of letting the cache choose one noisy sensor

Consider two predetermined loads of u and v in {0,…,n−1}. The physical
coordinates are X=u and Y=u+v. The controller no longer sees the history
after loading. It holds one finite label and reads either X or Y−X once,
with adversarial additive noise in the closed interval [−η,η]. Its task
is exact recovery of X and Y, or uniform error strictly less than 1/2 in
each, followed by rounding. Selecting a sensor means that the particular
held label determines the one sensor before seeing its receipt. No
shared seed, extra observations, scratch retained after a load, write
graph constraint, or noise distribution is assumed. Load identity is a
fixed external port. This is a square-grid example with equal noise;
the change of coordinates itself is invertible and not a source of
unobserved coupled dynamics.

Let d = min(n, floor(2η)+1), and write n = k d + r, 0 ≤ r < d, k ≥ 1.

| Contract | Exact peak number of labels |
|---|---:|
| No read | n² |
| Either one predetermined sensor | n d |
| One sensor chosen from the charged label | **n d − r(d−r)** |

For n=11 and η=2.5, the selectable read needs 61 labels (6 bits), either
fixed read needs 66 (7 bits), and no read needs 121 (7 bits). At n=10,
d=6 the exact result is 52, strictly above the cardinality-only lower
bound 50. When d divides n selection has no advantage. These are
worst-case guarantees for adversarial bounded noise, not error rates
for Gaussian noise or energy estimates.

## Proof

Each cache label carries a set of all states consistent with that
label. Under the sensor for coordinate u, two states are confusable
exactly when their closed receipt intervals overlap. Thus the label is
legal iff the u coordinates of its distinct points differ by at least
d, including the clipping convention at n. Likewise for v. If the
sensor is predetermined, the states in d consecutive columns (or
rows) form a clique of size nd. There is a matching code using the
complete other coordinate and the observed coordinate modulo d.
This uses the familiar fixed-sensor confusability principle of
[Witsenhausen (1976)](https://ieeexplore.ieee.org/document/1055607/);
the selectable case does not reduce to the intersection of two
confusability graphs. For n=3,d=2 the triple (0,0),(0,2),(2,0) can
distinguish every pair by some sensor, but neither alone distinguishes
all three. Without a read every distinct state must have a distinct
label.

**Lower bound for arbitrary joint labels.** Call a coordinate long if
its residue mod d is less than r. There are g=(k+1)r long coordinates
and b=n−g=k(d−r) short coordinates. A strided list along either axis
has size at most k+1. If it has size k+1, write its sorted coordinates
as a_0,…,a_k. The available room before and after a_j forces

    jd ≤ a_j ≤ jd+r−1.

So every point of such a label must have a long coordinate along its
selected axis. This is stricter than simply bounding the label size.
Charge 1/(k+1) to every grid point with either coordinate long, and
1/k to all other grid points. Every permissible label pays at most
one: it either has ≤k points, or all k+1 are charged the smaller
amount. The total charge, a universal lower bound, is

    (n²−b²)/(k+1) + b²/k = n r + b r + b(d−r) = n d − r(d−r).

**Matching partition.** First code all long-u columns by one
u-sensed class per u residue and per row v (nr labels). For each of
the b remaining u columns code long-v points by v residue, with
the v sensor (br labels). Finally for each remaining short-v row
code the remaining short-u points by u residue, with the u sensor
(b(d−r) labels). These disjoint classes cover the grid, and any one
class has the required spacing. Each class can be decoded using
one read and disjoint closed intervals. The initial stage stores u
in n labels; final width is at least n because each class has at
most n points. Hence these constructions attain peak as well as
terminal widths. No extra state is needed to store the sensor
identity separately. With literal zero error, finite states and
private random choices, any label's support must be legal for
every sensor it chooses with positive probability: for a conflicting
receipt no randomized answer can be correct almost surely on both
possible worlds. Picking any one such sensor and selecting one
label per input from its support gives the same lower bound. This
argument excludes hidden randomness shared across stages or
nonzero tolerated error.

**How big is the gain?** The exact label saving is r(d−r), regardless
of the quotient k. The fractional saving is
x(1−x)/(k+x), x=r/d, maximized in the continuous bound at k=1 and
x=√2−1; its maximum is 3−2√2 by completing the square. Thus the
fixed-to-selectable label ratio is at most (1+√2)/2, approached
along integer grids. Rounding to a storage width saves at most one
bit and can attain one, as in the n=11 case. No general statement
about a nonsquare grid with unequal sensor noise, repeated sensing
or finite-time physical costs is implied.

## Reproduction and proof scope

The initial odd-grid fixture was independently proposed and checked
before this remainder law. A separate exact subset-partition solver
does not use the residue construction or the dual bound; it enumerates
all permitted classes up to n=4 and checks the resulting optima for
both predetermined and label-selected sensors. The construction is
checked on 820 n,d combinations with n≤40.

Use Python 3.10+, Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
and built Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 in LEAN_PATH.
With Lean and leanchecker on PATH, run `bash verify.sh`. The 10 Lean
declarations cover telescoping spacings, the length bound, the
stripe necessity/residue, the cell-price inequality, summed weak
duality, the exact mass identity and the algebra of the saving.
Mapping possible noisy receipts to legal cells, constructing the
partition, and timing/bit consequences are written; these are not
claimed to be an end-to-end Lean compiler for the sensor model.
