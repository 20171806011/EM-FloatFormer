# Q8/Q9: pay for crossed truth that can change the future answer

**Exact decision-specific audit choice is a graph cut.** If a held receiver
panel must support several prospective correction scores for one registered
pre-read group, an expensive archive count need not be requested merely
because it closes a cycle in the full truth table. What matters is whether
that cycle connects two post-read outcomes with different consequences for
the requested scores. The cheapest independent exact-audit set is a
weighted **multiway cut** on a graph built from their consequence vectors.
For a two-action accuracy task it is an ordinary two-terminal min-cut.
For the same calibrated panel, demanding one additional answer about
Brier improvement can increase the minimum from one audit to \(n-1\).

## 1. Freeze the target, available measurements and accounting

Start from the project's
[crossed-truth value certificate](https://github.com/20171806011/EM-FloatFormer/commit/c91257a852b3825899b2d8fd0f13a9697401ce66).
One registered finite panel has a single binary target \(Y\). Its rows
are admissible pre-read score/context groups and its columns are
post-read reports or fixed report groups. The paired incidence counts
\(w_{ij}\), independently known positive-target row and column totals
\(r_i,c_j\), and permitted per-cell bounds \(\ell_{ij}\le x_{ij}\le u_{ij}\)
are already fixed. Here \(x_{ij}\) is the hidden positive count and
\(\ell,u\) may be simply \(0,w\). This data describes one realized
read budget and fixed candidate policies. It does not let a live
policy use a post-read report to decide whether to take the read.
Complications of changing the population or acquiring another RF record
are out of scope.

Fix **one** pre-read row \(i_\ast\) and a family of future linear loss-change
queries about the same binary truth on that row. Before knowing which
query will be requested, obtain a shared certificate for all of them.
After removing known constants, their joint value is
\[
   \mathbf G(x)=\sum_j D_j\,x_{i_\ast j},\qquad D_j\in\mathbb R^h.
\]
Factors like the fixed row denominator can be included in \(D_j\). The
coordinates may score accuracy at different fixed thresholds, Brier
improvement, or change in probability on a named post-read transition
of that same group. The theorem does not assume every independent
physical question has the same binary truth table. Different targets
without declared links, or simultaneous selection across several
pre-read rows, require a different optimization.

An audit of a cell is an admissible, independently authenticated
**exact count** of positives in that registered cell, at known
nonnegative price \(a_{ij}\). E.g., it can be an approved archive join
that returns the aggregate only, and can cost more for a difficult
recording group. Counts may be requested in sequence; a repeated request
cannot produce extra information. The price measures this adjudication
work, not RF reads, wall time, privacy or energy unless independently
defined that way. A low-entropy sample truth label, a selectively
returned subset and a guessed cell total do not count as that control.
Choose legitimate independent sources before asking for any truth.

Remove counts already known exactly and subtract them from margins and
objective. For the **matching worst-case lower bound**, assume after this
preprocessing there exists a feasible integer table \(x^0\) with
\(\ell_{ij}<x^0_{ij}<u_{ij}\) on every remaining edge. This is satisfied
by many full-support count panels (both outcomes can be present in every
unknown cell); it is not assumed for every archive. Undirected cut
**sufficiency** below does not require this slack. Pointwise feasibility
after some audits can be tighter.

## 2. Minimum-cost theorem

Represent unknown cells by a bipartite graph, with old rows and new
columns as vertices and one priced edge per unknown cell. **Color**
each edge at \(i_\ast\) by its coefficient vector \(D_j\), identifying
exactly equal vectors. Delete the vertex \(i_\ast\) and replace each
of its former edges \((i_\ast,j)\) by an edge from terminal \(T_{D_j}\)
to column j, with the original cell identity and audit price. All other
edges remain unchanged. A graph edge is deleted by doing its audit.

**The minimum cost of certifying the exact entire vector is the cheapest
edge cut separating every pair of distinct color terminals**, among fixed
audit sets and in the adaptive worst case under the strict-interior
assumption. With no color or one color, the value is already known (a
single-color row sum determines it). With two colors an ordinary
weighted min-cut suffices. For a given cut, its component labels and
independent exact receipts give a checkable reconstruction. For the
two-terminal optimum there is also the usual matching feasible flow
certificate; `verify.py` verifies flow conservation, capacities and
cut cost on the exhaustive small fixture.

### Why the split excludes precisely the harmful cycles

If a simple cycle in the original un-audited graph meets \(i_\ast\)
through edges to \(j,j'\) with different vectors, removing \(i_\ast\)
turns the remaining path into a connection between their terminals.
In the reverse direction, a path between distinct terminals may go
through other terminals. Choose a shortest path between some pair of
distinct terminals, or an interior-terminal-free segment between
consecutive distinct terminals on such a path. There are no repeated
vertices, both endpoints attach via unaudited cells, and the interior
walk lies in the original graph minus \(i_\ast\). This makes a simple
original cycle through \(i_\ast\), with different color vectors at its
two incident edges. The Lean proof formalizes this terminal-path
separation equivalence for arbitrary paths using an invariant.

On such an un-audited cycle, alternately increase/decrease one count
by one along each cycle edge starting at \(x^0\). It preserves all old
and new marginals and bounds and leaves every audited count unchanged.
The vector of gains changes by \(D_j-D_{j'}\), up to sign, so some
future query differs. The same argument on the audit transcript
returned by \(x^0\) is a lower bound even if the next audited cell
depends on all earlier exact counts. A deterministic universally exact
policy cannot stop there without a cut. On a finite count panel,
zero-error randomized policies also have a full-measure set of seeds
correct on every feasible table (finite intersection); each such seed
must pay at least the cut price on \(x^0\), hence even the worst-case
**expected** cost is no smaller. No claim is made for policies
which permit positive error probability.

### How to reconstruct the answer after a successful cut

First subtract all audited counts from row and column margins and
add audited target-row contributions to the objective directly.
Every connected component of the remaining split graph has at most
one color terminal. For a component with label \(D\), compute
\[
   m_D=\sum_{\text{column }j\text{ in component}}c'_j
          -\sum_{\text{ordinary row }i\text{ in component}}r'_i .
\]
Here the old target row is not an ordinary row of the split graph.
All internal ordinary edges cancel; \(m_D\) is exactly the hidden
truth mass of the unaudited target-row edges attached to that terminal.
Multiply it by \(D\) and sum, plus the audited contributions.
A component without a terminal has zero difference and no contribution.
This procedure needs neither individual truth labels from other cells
nor an arbitrary completion chosen by an optimizer.

### Geometry, saturation and confidence intervals

A cut works even if some capacities saturate, but a cheapest structural
cut need not be necessary for a specific observed completion with no
slack. With more trustworthy counts or restrictive bounds, use the
[residual-cycle criterion](https://github.com/20171806011/EM-FloatFormer/commit/c91257a852b3825899b2d8fd0f13a9697401ce66)
to check exact value on the observed feasible polytope, and remove
cells forced by margins before using an interior structural argument.
For example, a full two-by-two table with capacity 2 and row-positive
totals \(4,0\) is already known from the margins, even though its raw
support can show a multicolor cycle. Do not require the purchase of
a control that is already forced.

The cut also gives a **safe but not necessarily sharp** interval
certificate if truthful parallel controls return simultaneous intervals
instead of exact totals. Set a potential \(P_K\) equal to a split
component's color vector or zero if it has none. In the original graph
take \(\alpha_{i_\ast}=0\), \(\alpha_i=-P_{K(i)}\) on ordinary rows,
\(\beta_j=P_{K(j)}\) on columns. The vector edge coefficient \(D_{ij}\)
(equal to zero off the target row) is \(\alpha_i+\beta_j\) on
unaudited edges. For audited edges define
\(\gamma_{ij}=D_{ij}-\alpha_i-\beta_j\). Then
\[
\mathbf G(x)=
 \sum_i\alpha_i r_i+\sum_j\beta_j c_j+
 \sum_{e\text{ audited}}\gamma_e x_e .
\]
Known audited count half-widths \(\delta_e\) about estimates give
a conservative error bound
\(\sum_{e}|\gamma_{e,h}|\delta_e\) for each objective \(h\),
on the event that all those intervals cover together. It is not a
product-of-confidence claim. With coupled margins and capacity bounds
the full residual-flow calculation can further narrow the intervals.
These formulas are not a decision tree optimal for sampled/interval
controls or for a threshold-only certificate: if only the sign is
requested, robust interval endpoints may suffice with a cheaper audit.

## 3. Concrete separations and fixed-budget example

### Same calibrated panel, one accuracy audit versus \(n-1\) for Brier

With exactly two old rows and n columns, every column j is a two-edge
path from its color terminal to the other old row. Let a path's cheapest
available edge price be \(m_j=\min(a_{i_\ast j},a_{\mathrm{other},j})\).
Only one color can leave complete paths, and all paths of the selected
color can remain. Therefore
\[
   C^\ast=\sum_j m_j-\max_D\sum_{j:D_j=D}m_j.
\]
The constructive plan chooses the maximal kept color and audits the
cheaper cell on each remaining path. An auditor's returned counts
reconstruct the colors by the component formula above, not by saying
that all target outcomes have become known.

For \(n\ge3\) let each cell have \(8n\) records, positive count
\(2n+j\) in each row for columns \(j=1,\ldots,n-1\), and \(6n\)
in the final column. This table is an interior witness for the
known row and column totals, not extra information available to the
pre-audit policy. Use the actual calibrated post-read
probabilities \(q_j=(2n+j)/(8n)\), \(q_n=3/4\), and old probability
\(p=5/16+7/(16n)<1/2\) in each of two distinct, known pre-read groups.
The old groups can have the same forecast p and still be separate
registered contexts. Both forecasts calibrate marginally and the
score-martingale relation holds in the common incidence. The indicated
cell counts are one feasible completion, not something the auditor
assumes.

For frozen 0/1 accuracy, the truth coefficient on the selected row is
\(2(\mathbf{1}\{q_j\ge1/2\}-\mathbf{1}\{p\ge1/2\})\):
n−1 columns have one color and the final column another. Unit cost:
one control. Brier **improvement** (old Brier loss minus new loss)
has truth coefficient \(2(q_j-p)\), genuinely distinct on all n
columns. Adding that metric to the required future family gives n
colors and requires \(n-1\) exact audits on the same panel, at that
same declared unit cost. These are minimum numbers for exact
objective values, not claim that correct signs require the same
numbers in each realized panel. The independent executable checks
n=6 with derived rational scores and exact recovered gains.

### Why “audit until the full unknown table is a forest” can waste work

Put the designated old row in a \(k\)-by-\(k\) complete bipartite
monochrome core with unit prices (\(k\ge2\)). Add one column of another
color connected to the designated row and to any one other old row.
Columns within a color here are different registered **report groups**
with equal scoring consequences, not different scores inferred out of
a single displayed reliability bucket. Assume the trusted column
counts have those group labels. One control on the added column's
other-row cell, or on its target-row cell, suffices, and the remaining
mixed cycle shows one is necessary. To learn every entry of the
full unknown table in the interior the spanning-forest criterion
requires \((k-1)^2+1\) exact audits. At \(k=16\) this is **one**
versus **226**. A large apparent cross-tabulation is not a sufficient
reason to spend the entire truth-acquisition budget.

### Computational boundary

For three colors the general exact optimization is NP-hard by the
classical [three-terminal multiway cut theorem](https://epubs.siam.org/doi/10.1137/S0097539792225297).
Map an arbitrary graph's existing vertices to new-column vertices
and subdivide each edge by a distinct ordinary old row. Both halves
of a subdivided edge inherit its price; removing at least one half
is exactly the simulated deletion, and an optimal cut does not pay
for both. Add the selected old row at the three terminal columns,
one per different color. Its three audit costs exceed the sum of
original prices, so cutting one of them is never optimal (cutting
one half of every original edge is cheaper). The split graph then
simulates the original terminal separation at the same optimal
cost. This uses an honest strict-interior finite count fixture:
give each column a rational score in \((0,1)\), with three distinct
scores at the special columns, choose a common divisible cell
count, set an interior witness's truth counts to its column score
times cell count, and set each row's old score to the witness's
row average. Brier coefficients at the three target-row cells
are distinct. A repeated old or new score may still have a
different registered context label. The known margins admit
an interior table; its actual entries are not supplied to the
policy except by audited controls.
This is a reduction, not a new hardness theorem for multiway cut.
Use min-cut for two effective colors, and explicit small exact
or integer-program optimization for multiple colors if needed.

## 4. Benchmark usage and relation to prior evidence audits

1. Before requesting any extra truth, freeze pre-read group, allowed
   future loss family, row/column grouping, physical evidence rights
   and prices of exact authenticated joins. Pick controls by a
   cut on those objective coefficients, not by inspecting the
   posthoc gain or choosing the coarsest available table. For one
   score direction with two colors the graph explicitly returns
   the proposed acquisition IDs and an optimality certificate.
2. Run a locked copy for the actual holdout. Separate a missing
   audit reply, an interval-only reply, an authenticated full count,
   and a fabricated join. Score only what each enables: exact
   estimates, interval bounds, and sign guarantees are different.
   No single-frame proof guarantees future devices, unlabeled
   lineage, or deployment effects.
3. Unlike [M8 rank-k whole-row audits](https://github.com/20171806011/EM-FloatFormer/blob/3760e26a4a2ac02dc5e3e237687675eb4c7be62e/research/m8_rank_k_audit/README.md),
   this has no bounded set of corrupt rows, no age-threshold target,
   and no disclosure of a complete row per action. All completions
   obey fixed two-sided count totals, an audit discloses one
   crossed cell, and on an interior transcript adaptive sequencing
   cannot improve the worst-case cost. This does not contradict their
   sharp separation between fixed and adaptive lineage audits.
4. Unlike the [grouped independent-truth sampling gate](https://github.com/20171806011/EM-FloatFormer/commit/d87b42f5f1729fdf68d88c9be38594a9b23c4cc9),
   exact aggregation here is not a probabilistic release call. Paired
   forecasts without trusted margins or with new-capture feature
   contamination (see the [Q8 support audit](https://github.com/20171806011/EM-FloatFormer/blob/f73a81190b5a129a46017775facb2aefe851198d/research/dec09_q8_prospective_support/README.md))
   cannot justify these exact cuts on their own.

## Reproduce

    python3 -B verify.py | cmp - exact-check.txt
    lean --version
    lean --trust=0 -DwarningAsError=true AuditCut.lean | cmp - lean-axioms.txt
    sha256sum -c SHA256SUMS

Fourteen Lean 4.19 declarations check general terminal path
separation, the weighted two-row construction and lower bound,
the component row/column balance formula, and the exact Brier
coefficient distinction. The integer truth-table/labeled-cycle
reduction, adaptive minimax argument, interval corollary and
hardness transfer are written mathematical proofs, not full
Lean formalizations. The exact independent replay instantiates
all 576 possible supports on 2-by-3 or 3-by-3, checks all support
audit masks and all 27 consequence assignments against direct
truth completions, and verifies 5,184 weighted two-terminal
flow/cut certificates. It separately validates 234 weighted
two-row closed forms, the n=6 calibration and the forest gap.
All examples are logical audits, not new RF/model trials.

