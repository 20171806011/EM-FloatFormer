# Which calibration readings make a late phase question answerable?

**Exact sparse-fault model.** For an arbitrary additive phase at
each vertex, store measured pair differences along edges. Only
later learn which relative phase, from s to t, must be answered.
The decisive quantity is the smallest way to separate **those
two vertices**, not the number of stored measurements. With
uncertain readout provenance, count how many *failure sources*
can cover a cut, not just how many edges it has.

Two examples each have nine readings and a smallest s–t edge
cut of three. Either withstands one arbitrary bad edge. But if
all readings touching one unknown relay can be bad, the network
with one common relay can give two different answers from the
very same stored data; the one with three separate routes still
answers exactly. That is a distinction between extra measurements
and independent evidence, in this model.

## Sharp rules

Fix an additive abelian group with at least two elements (for
example integer ticks, or phase modulo (2\pi)). Orient each edge
once and record (x_v-x_u). Parallel records are distinct edges.
The target is (x_t-x_s).

1. **Per-reading faults.** With at most e arbitrary unmarked errors
   and z marked erasures, the target is universally identifiable
   exactly when its minimum edge cut has size greater than (2e+z).
   For a *fixed* marked-erasure set, delete those edges and use
   the threshold (2e). If the current minimum cut equals
   (2e+z), a single new independently faultable read closes
   the gap exactly when it crosses **every** minimum s–t cut.
2. **Grouped faults.** A failure source is a known subset of
   record indices (e.g. all readings from one relay). It can
   change any subset of those values. Remove known erased
   edges. Then the target withstands e unknown faulty sources
   exactly when no separating cut of the remaining graph is
   covered by the union of at most (2e) candidate sources.
   The minimum cover can be infinite if an independent direct
   record is outside every source. If the sources are internal
   vertices and their incident records, this is the corresponding
   internal-vertex cut condition; endpoints are assumed honest.

These rules specify when exact readout is possible, not the running
time of a decoder. A decoder can return the common answer of all
compatible states or report ambiguity. If a direct read is not
physically available, test the legal candidates against the cut
condition, rather than assuming one additional observation will help.

## Proof

Compare two possible phase assignments (x,y). Put (d_v=y_v-x_v)
and let S be the vertices with (d_v=d_s). If the queries disagree,
S separates s and t. Every edge crossing S has different values
in the two clean records. Conversely, starting from all-zero
phases and shifting just one side of *any* separating cut gives
two clean records differing on exactly that cut, and opposing
query interpretations (zero versus a nonzero group element).

For the unit model two records can be compatible with the same
received data only if their differing entries are covered by
erased entries or the two candidate error sets, totaling at most
(2e+z). Conversely assign up to z of the cut entries as marked
erasures and split the remaining cut entries into two parts
of size at most e each. Choose the received value from one truth
on the first part and the other truth on the second. This yields
the required ambiguity. A new unit read increases each cut size
by one if it crosses that cut and zero otherwise.

For grouped faults use the same cut argument. If the cut is covered,
divide the covering source list into two lists of size at most e
each. For each surviving cut record, choose to differ from one
truth whose candidate source list covers that position. Such a
choice exists because the union covers it; shared membership
does not require assigning multiple values. Outside the cut the
two clean records agree. The resulting single record is compatible
with opposite query values. Conversely a common received record
implies every differing position surviving erasure lies in the
union of the two worlds' candidate source lists. For internal
vertices, removing the union leaves no crossing edge, and a
vertex separator conversely yields a cut with every crossing
edge touching the separator.

This uses standard error-correcting-code distance and
cut reasoning. Related work on recovering *all* variables
or anchored predictions includes
[Lerman and Shi, robust group synchronization](https://doi.org/10.1023/s10208-021-09532-w)
and [Agarwal et al., cut conditions for pairwise comparisons](https://proceedings.mlr.press/v119/agarwal20a.html).
The note specializes the question to late relative calibration,
and makes the assumed fault domains explicit. No novelty claim
about those underlying principles.

## Audit and limits

The Python checker directly enumerates compatible binary-phase
truths and received words, independently of the proof. It covers
1,640 combinations of small simple graphs, queries and budgets,
plus five concrete networks. One new direct read repairs a
two-cut example; one extra edge between untargeted relays does not.
The two nine-record fault-domain examples are checked in Lean,
along with integer difference and cut witness lemmas, error
budget arithmetic, the per-edge group-coverage implication and
the one-read threshold condition. The generic abelian group and
the full graph-level assembly of those lemmas are written, not
mechanized. No hardware, Gaussian noise tolerance, computation
cost or energy claims. Shared drift is not automatically a sparse
fault of the kind treated here.

```sh
set -o pipefail
lean --trust=0 -DwarningAsError=true QueryCut.lean | tee rerun-axioms.txt
cmp axioms.txt rerun-axioms.txt
python check.py > rerun.json
cmp results.json rerun.json
```

Lean 4.19.0 checked fourteen statements. Only standard axioms
shown in axioms.txt; no `sorry` or `native_decide`. Two exact
Python 3.12 enumeration runs agreed byte-for-byte.
