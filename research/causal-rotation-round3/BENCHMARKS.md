# Finite audit and preregistered rotating holdout

This completes the replay step following committed PREDICTION.md at
5a923029b30d83d3a51fd50a5d2e465681949631. The script enumerates all 511
nonempty candidate label sets for each case. A mask passes by actual
receipt compatibility and the existence of a common answer (the
intersection of all permitted answer intervals). The script knows
neither the prediction's partition nor the theorem's cover construction.
It then finds an optimal exact partition. For a deterministic free write,
overlapping valid cover cells can always be made into a partition by
assigning points to one cell, because removing points preserves validity.

## Provided three-band problem

The bands are [0,1/16], [1/2,9/16], [1,17/16]; absolute loss tolerance
is 1/16. Only one reading is allowed, with noise radius σ. In each
rectangle of two bands, if the measured coordinate is the queried
coordinate, the possible answer interval at receipt r is its band
intersected with [r−σ,r+σ]. Otherwise the entire answer band is feasible
whenever the receipt is feasible. Midrange decodes if the combined
range has diameter at most 1/8. Exhaustion of the exact endpoints and
each adjoining open span is sufficient: in each span the relevant
pieces have affine endpoints with fixed eligibility and fixed clipping
rules, so the diameter bound is checked at their limits. At an exact
endpoint the set of feasible band rectangles is at least as large as
either one-sided set. No convention discards equality at a closed
endpoint.

The exact *continuous* band laws are:

| Noise radius | No read | Complementary | Label-preselect | Label-postselect | Either fixed sensor |
|---|---:|---:|---:|---:|---:|
| 0 ≤ σ < 7/32 | 9 | 3 | 3 | 1 | 3 |
| 7/32 ≤ σ < 15/32 | 9 | 7 | 5 | 4 | 6 |
| 15/32 ≤ σ | 9 | 9 | 9 | 9 | 9 |

At σ=1/4 the centers and whole bands give the same widths, but the
first critical value would incorrectly move from 7/32 to 1/4 if the
centers alone were used for the whole noise sweep.

**Proof and machine.** Any band alone has width 1/16 and any two
distinct bands are separated by more than 2ε. A receipt can be shared by
adjacent bands iff σ≥7/32 and by the outer bands iff σ≥15/32.
Hence it suffices and is necessary to classify the band pairs in
a 3×3 index grid with these respective overlap relations. For low
noise, the meter identifies its band, so direct queried-coordinate
reading needs no memory. A three-way Latin label (i+j mod 3)
works for both complementary reads; knowing the complementary band
decodes the requested one. Retaining the unmeasured index suffices
for fixed or preselected sensing, and a common sensor can serve at
most three grid cells per label. High noise leaves no useful
distinction under either sensor, so all nine band pairs need
distinguishing under every protocol.

In the middle regime, complementary reading can group distinct pairs
only if both their indices are outer and opposite: there are exactly
two such pairs, giving seven labels. For preselection every nonsingleton
must be a pair distinguishable by a common chosen sensor, hence eight
points plus the mandatory singleton center need at least five labels.
Use the three outer-column pairs in each row, one outer-row pair in
the middle column, and the center. For a fixed axis, its central
three cells must remain singleton, and the six remaining can be
paired, giving six. For postselection the four corners can share
one label (read the requested coordinate), opposite edge midpoints
can be paired in two labels, and the center is alone. Fewer than four
is impossible because each label can contain at most two of the
four edge midpoints (and only if opposite), and any pair of opposite
edge midpoints already excludes every corner. With three labels,
one for the center and two for the edge midpoints, no corner would
fit. These pair obstructions and the constructive colorings in
the middle regime are checked in Lean.

For all regimes other than low-noise postselect, the controller
can simply store the first band's index and write the indicated
class upon the second load. The allowed peak is never below three in
those regimes, and no unquantized first observation persists. In
low-noise postselect it keeps a single state throughout. For a given
receipt the answer is a midpoint of the feasible target range.
Finite deterministic states and public clock only; no shared seeds.

## New rational holdout

For the nine genuine finite-input worlds of PREDICTION.md, outputs of
the independent oracle in protocol order are **9, 3, 3, 3**, with
**3 and 6** for the two predetermined sensor choices. All six
predictions matched. Three labels already suffice via sensor A alone
or the designated cross policy; delaying the selection does not
improve this example. Witnesses, counts of all valid label sets and
exact boundary results are in EXACT.json. The proof in the precommit
plus this replay distinguish the finite-input holdout from any
continuum lower bound or a claim about the asymptotic separation.

## Commands and scope

Python 3.10+ standard library. Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9); Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
and dependencies on LEAN_PATH. Run `bash replay.sh` from the benchmark
directory. The 12 Lean declarations check finite pair implications
and witness label maps. Translating the physical intervals into
the finite grid, global counting, and the precommitted holdout
reasoning are written; no full implementation or universal
continuous storage theorem is inferred from the benchmark.
